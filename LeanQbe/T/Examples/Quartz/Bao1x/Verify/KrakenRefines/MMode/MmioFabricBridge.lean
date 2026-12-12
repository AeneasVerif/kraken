/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Boot0QuartzInit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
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
/-! ## 1. M0 / M1 Aperture Predicates, Idle Fabric Invariants & Step Functions -/
@[expose] public def InM0Addr (pa : BitVec 32) : Prop :=
  0x4000_0000 ≤ pa.toNat ∧ pa.toNat < 0x6000_0000
@[expose] public def InM1CsrAddr (pa : BitVec 32) : Prop :=
  0xE000_0000 ≤ pa.toNat ∧ pa.toNat < 0xE004_0000
public theorem m0Aperture_extract_top4 (pa : BitVec 32) (h : InM0Addr pa) :
    pa.extractLsb' 28 4 = 4#4 ∨ pa.extractLsb' 28 4 = 5#4 := by
  have h1 : (pa.extractLsb' 28 4).toNat = pa.toNat / 2 ^ 28 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := pa.isLt; exact Nat.mod_eq_of_lt (by omega)
  rcases h with ⟨hLo, hHi⟩
  rcases (by omega : pa.toNat / 2 ^ 28 = 4 ∨ pa.toNat / 2 ^ 28 = 5) with h4 | h5
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h1, h4]; rfl))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h1, h5]; rfl))
public theorem m1CsrAperture_extract (pa : BitVec 32) (h : InM1CsrAddr pa) :
    pa.extractLsb' 28 4 = 0xE#4 ∧ (pa.extractLsb' 2 30).extractLsb' 16 14 = csrBaseTag := by
  rcases h with ⟨hLo, hHi⟩
  have hTop : (pa.extractLsb' 28 4).toNat = pa.toNat / 2 ^ 28 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := pa.isLt; exact Nat.mod_eq_of_lt (by omega)
  have hTag : ((pa.extractLsb' 2 30).extractLsb' 16 14).toNat = pa.toNat / 2 ^ 18 := by
    have hEq : (pa.extractLsb' 2 30).extractLsb' 16 14 = pa.extractLsb' 18 14 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, show 16 + i < 30 by omega,
        show 2 + (16 + i) = 18 + i by omega, Bool.true_and]
    rw [hEq, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := pa.isLt; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨BitVec.eq_of_toNat_eq (by rw [hTop]; change pa.toNat / 2 ^ 28 = 14; omega),
         BitVec.eq_of_toNat_eq (by rw [hTag]; change pa.toNat / 2 ^ 18 = 0x3800; omega)⟩
@[expose] public def AdapterRdIdleInv (rd : AdapterRdState.qtype.interp) : Prop :=
  qget(rd.state) = 0#1 ∧ qget(rd.sArready) = 1#1 ∧
  qget(rd.sR.rvalid) = 0#1 ∧ qget(rd.mAr.valid) = 0#1 ∧ qget(rd.mRready) = 0#1
@[expose] public def AdapterWrIdleInv (wr : AdapterWrState.qtype.interp) : Prop :=
  qget(wr.state) = AdapterWrFsm.idle.toQ ∧ qget(wr.sOut.awready) = 1#1 ∧
  qget(wr.sOut.wready) = 0#1 ∧ qget(wr.sOut.bvalid) = 0#1 ∧
  qget(wr.mAw.valid) = 0#1 ∧ qget(wr.mW.valid) = 0#1 ∧ qget(wr.mBready) = 0#1
public def CsrBridgeIdleInv (br : CsrBridgeState) : Prop :=
  br.axiliteState = .idle ∧ br.awReqCnt = 0#8 ∧ br.arReqCnt = 0#8
private theorem AdapterRdIdleInv.to_mRreadyInv {rd : AdapterRdState.qtype.interp}
    (h : AdapterRdIdleInv rd) : AdapterRdMRreadyInv rd := by
  intro h1; rw [h.2.2.2.2] at h1; exact absurd h1 (by decide)
private theorem AdapterWrIdleInv.to_isArch {wr : AdapterWrState.qtype.interp}
    (h : AdapterWrIdleInv wr) : AdapterWrStateIsArch wr := by
  unfold AdapterWrStateIsArch; rw [h.1]; trivial
private theorem CsrBridgeIdleInv.to_hwInv {br : CsrBridgeState} (h : CsrBridgeIdleInv br) :
    CsrBridgeHwInv br :=
  ⟨(by rw [h.1]; trivial), (by rw [h.1]; exact h.2.1), (by rw [h.1]; exact h.2.2),
   fun hc => (by rw [h.1] at hc; cases hc), fun hc => (by rw [h.1] at hc; cases hc)⟩
private noncomputable def stepAdRdFn (rst : BitVec 1) (sAr : AxiAdapterAddrChan.qtype.interp)
    (sRready mArready : BitVec 1) (mR : AxiLiteR.qtype.interp)
    (rd : AdapterRdState.qtype.interp) : AdapterRdState.qtype.interp :=
  (stepAdapterRd (var := QType.interp) (fn := QType.interpFn)
    (.var rst) (.var sAr) (.var sRready) (.var mArready) (.var mR) (.var rd)).interp
private noncomputable def stepAdWrFn (rst : BitVec 1) (sAw : AxiAdapterAddrChan.qtype.interp)
    (sW : AxiAdapterWChan.qtype.interp) (sBready mAwready mWready : BitVec 1)
    (mB : AxiLiteB.qtype.interp) (wr : AdapterWrState.qtype.interp) : AdapterWrState.qtype.interp :=
  (stepAdapterWr (var := QType.interp) (fn := QType.interpFn) (.var rst) (.var sAw) (.var sW)
    (.var sBready) (.var mAwready) (.var mWready) (.var mB) (.var wr)).interp
@[expose] public def cbAddrToAd (c : AxiAddrChan.qtype.interp) : AxiAdapterAddrChan.qtype.interp :=
  (qget(c.payload.id), qget(c.payload.addr), qget(c.payload.len), qget(c.payload.size),
   qget(c.payload.burst), qget(c.payload.lock), qget(c.payload.cache), qget(c.payload.prot),
   qget(c.valid), ())
@[expose] public def cbWToAd (c : AxiWChan.qtype.interp) : AxiAdapterWChan.qtype.interp :=
  (qget(c.payload.data), qget(c.payload.strb), qget(c.payload.last), qget(c.valid), ())
@[expose] public def adRdToCb (rd : AdapterRdState.qtype.interp) : AxiMasterRdIn.qtype.interp :=
  (qget(rd.sArready), qget(rd.sR.rid), qget(rd.sR.rdata), qget(rd.sR.rresp),
   qget(rd.sR.rlast), 0#1, qget(rd.sR.rvalid), ())
@[expose] public def adWrToCb (wr : AdapterWrState.qtype.interp) : AxiMasterWrIn.qtype.interp :=
  (qget(wr.sOut.awready), qget(wr.sOut.wready), qget(wr.sOut.bid),
   qget(wr.sOut.bresp), 0#1, qget(wr.sOut.bvalid), ())
private noncomputable def stepCsrBr (st : CsrBridgeState) (bus : CsrBusCore) (datR : BitVec 32) :
    CsrBridgeStepOut :=
  CsrBridgeStepOut.ofQ ((csrBridgeFn QType.interp QType.interpFn).interp
    (CsrBridgeStepIn.toQ { rst := 0#1, st := st, bus := bus, datR := datR }))
private noncomputable def m0RdCmd (rd : AdapterRdState.qtype.interp) : ExtSocPeriphsCmd :=
  { awValid := 0#1, awAddr := 0#32, wValid := 0#1, wData := 0#32, wStrb := 0#4, bReady := 0#1
  , arValid := qget(rd.mAr.valid), arAddr := qget(rd.mAr.addr), rReady := qget(rd.mRready) }
private noncomputable def m0WrCmd (wr : AdapterWrState.qtype.interp) : ExtSocPeriphsCmd :=
  { awValid := qget(wr.mAw.valid), awAddr := qget(wr.mAw.addr), wValid := qget(wr.mW.valid)
  , wData := qget(wr.mW.data), wStrb := qget(wr.mW.strb), bReady := qget(wr.mBready)
  , arValid := 0#1, arAddr := 0#32, rReady := 0#1 }
public noncomputable def stepM0RdSys (p1 p2 : AxiMasterRdIn.qtype.interp)
    (sAr : AxiSlaveAddrChan.qtype.interp)
    (st : CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × ExtSocPeriphsState) :
    (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × ExtSocPeriphsState) ×
    CrossbarRdOut.qtype.interp :=
  let (cb, ad, ext) := st
  let cbRes := stepCrossbarRdFn cb 0#1 sAr 1#1 (qv3 (adRdToCb ad) p1 p2, ())
  let adNext := stepAdRdFn 0#1 (cbAddrToAd (qvec3Get qget(cbRes.2 .mAr.ports) ⟨0, by decide⟩))
    (qvec3Get qget(cbRes.2 .mRready) ⟨0, by decide⟩) qget((ext.pAxiRsp) .arready)
    qget((ext.pAxiRsp) .r) ad
  ((cbRes.1, adNext, ext.step (m0RdCmd ad)), cbRes.2)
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
/-! ## 2. Low-Level Crossbar, Adapter & `CsrBridge` Evaluation Lemmas -/
private abbrev mkAdRd (st id : BitVec 1) (addr : BitVec 32) (b : BitVec 8) (sz : BitVec 3)
    (arR rId : BitVec 1) (rD : BitVec 32) (rRp : BitVec 2) (rL rV : BitVec 1)
    (arA : BitVec 32) (arP : BitVec 3) (arV mRr : BitVec 1) : AdapterRdState.qtype.interp :=
  (st, id, addr, b, sz, arR, (rId, rD, rRp, rL, rV, ()), (arA, arP, arV, ()), mRr, ())
private abbrev mkAdWr (st : BitVec 2) (id : BitVec 1) (addr : BitVec 32) (b : BitVec 8)
    (sz : BitVec 3) (bA fX awR wR bid : BitVec 1) (br : BitVec 2) (bV : BitVec 1)
    (awA : BitVec 32) (awP : BitVec 3) (awV : BitVec 1) (wD : BitVec 32) (wS : BitVec 4)
    (wV mBr : BitVec 1) : AdapterWrState.qtype.interp :=
  (st, id, addr, b, sz, bA, fX, (awR, wR, bid, br, bV, ()), (awA, awP, awV, ()),
   (wD, wS, wV, ()), mBr, ())
private abbrev mkBrSt (s : CsrBridgeFsm) (lr a0 a1 : BitVec 1) (wc rc : BitVec 8) :
    CsrBridgeState :=
  { axiliteState := s, lastWasRead := lr, awSel := a0, arSel := a1, awReqCnt := wc, arReqCnt := rc }
private abbrev mkCsrBus (awV wV bR arV rR : BitVec 1) (awA arA : BitVec 30)
    (wS : BitVec 4) (wD : BitVec 32) : CsrBusCore :=
  { awValid := awV, wValid := wV, bReady := bR, arValid := arV, rReady := rR,
    awAddr := awA, arAddr := arA, wStrb := wS, wData := wD }
private theorem priEnc4Eval_0_l : priEnc4Eval 0#4 = (0#1, 0#2, 0#4) := by decide
private theorem priEnc4Eval_1_l : priEnc4Eval 1#4 = (1#1, 0#2, 1#4) := by decide
private theorem priEnc4Eval_2_l : priEnc4Eval 2#4 = (1#1, 1#2, 2#4) := by decide
private theorem arb4Eval_m0_m1_cases :
    (∀ genc mask ack, arb4Eval (mkArb4 0#4 0#1 genc mask, mkArb4In 0#1 1#4 ack) =
      mkArb4 1#4 1#1 AxiAperture.m0.toQ 7#3) ∧
    (∀ mask, arb4Eval (mkArb4 1#4 1#1 0#2 mask, mkArb4In 0#1 0#4 1#4) = mkArb4 0#4 0#1 0#2 mask) ∧
    (∀ genc mask ack, arb4Eval (mkArb4 0#4 0#1 genc mask, mkArb4In 0#1 2#4 ack) =
      mkArb4 2#4 1#1 AxiAperture.m1.toQ 6#3) ∧
    (∀ mask, arb4Eval (mkArb4 2#4 1#1 1#2 mask, mkArb4In 0#1 0#4 2#4) =
      mkArb4 0#4 0#1 0#2 mask) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> (try intro _ _) <;>
    dsimp only [arb4Eval, mkArb4, mkArb4In, stepArbiter4, qResetIf, qMux4, AxiAperture.m0,
      AxiAperture.m1, Arbiter4State.qtype, Arbiter4StepIn.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  · rename_i mask _; have hM : (1#4 &&& BitVec.cast (by omega) (mask ++ 0#1)) = 0#4 := by
      rcases bv3_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases bv3_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [BitVec.zero_and, hM, priEnc4Eval_0_l, priEnc4Eval_1_l, quartz_simp] <;> rfl
  · rw [show (1#4 &&& 1#4) = 1#4 by decide]; simp only [priEnc4Eval_0_l, quartz_simp,
      bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · rename_i mask _; rcases bv3_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [BitVec.zero_and, priEnc4Eval_2_l, quartz_simp] <;>
      (first | rw [show (2#4 &&& BitVec.cast _ (_ ++ 0#1)) = 0#4 by decide, priEnc4Eval_0_l]
             | rw [show (2#4 &&& BitVec.cast _ (_ ++ 0#1)) = 2#4 by decide, priEnc4Eval_2_l]) <;>
      simp only [quartz_simp] <;> rfl
  · rw [show (2#4 &&& 2#4) = 2#4 by decide]; simp only [priEnc4Eval_0_l, quartz_simp,
      bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem addrRouterEval_ap_cases (ap : AxiAperture.qtype.interp) :
    (∀ sAid mAready extraHold mRcReady sCplId top4
        (_ : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
          (.var top4)).interp = (1#1, ap)) mSel t0id t1id t0m t1m,
      addrRouterEval 0#1 sAid top4 1#1 mAready extraHold mRcReady sCplId 0#1
        (mkAddrSt 0#1 0#1 0#1 mSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5) =
        (mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1id t1m 0#5, 1#1)) ∧
    (∀ sAid top4 sAv exH mRc sCp t1i t1m, addrRouterEval 0#1 sAid top4 sAv 0#1 exH mRc sCp 0#1
      (mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5) =
      (mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    (∀ sAid top4 sAv mRc sCp t1i t1m, addrRouterEval 0#1 sAid top4 sAv 1#1 0#1 mRc sCp 0#1
      (mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5) =
      (mkAddrSt 0#1 1#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    (∀ sAid top4 sAv mAr exH mRc sCp t1i t1m, addrRouterEval 0#1 sAid top4 sAv mAr exH mRc sCp 0#1
      (mkAddrSt 0#1 1#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5) =
      (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    (∀ sAid top4 mAr exH mRc sCp t1i t1m, addrRouterEval 0#1 sAid top4 0#1 mAr exH mRc sCp 0#1
      (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5) =
      (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    (∀ sAid top4 mAr exH mRc t1i t1m, addrRouterEval 0#1 sAid top4 0#1 mAr exH mRc sAid 1#1
      (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5) =
      (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 sAid ap 0#5 t1i t1m 0#5, 0#1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ top4 hDec _ _ _ _ _
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    rw [show (AddrMap.decodeCrossbarAperture (var := QType.interp)
      (fn := QType.interpFn) (.var top4)).interp = (1#1, ap) from hDec]
    simp only [show (0#1 : BitVec 1).toNat = 0 from rfl, show (1#1 : BitVec 1).toNat = 1 from rfl,
      show (0#5 : BitVec 5).extractLsb' 4 1 = 0#1 by decide,
      show (0#5 : BitVec 5) + 1#5 = 1#5 by decide, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  rotate_left 4; intro sAid _ _ _ _ _ _; rcases bv1_cases sAid with rfl | rfl
  all_goals
    intros
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [show (0#1 : BitVec 1).toNat = 0 from rfl, show (1#1 : BitVec 1).toNat = 1 from rfl,
      show (1#5 : BitVec 5) - 1#5 = 0#5 by decide, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
private theorem wrMasterEval_c3_anyW (mWr mBv : BitVec 1) (awPay mp tp : _)
    (sAw : AxiSlaveAddrChan.qtype.interp) (wData : BitVec 32) (wStrb : BitVec 4) :
    let wPay : AxiWPayload.qtype.interp := (wData, wStrb, 1#1, ())
    wrMasterEval (mkWrM 1#3 0#1 0#1 1#1 0#1 0#1 0#1 awPay 1#1 0#1 mp 0#1 1#1 tp 0#1,
                  mkWrIn 0#1 sAw wPay 0#1 1#1 0#1 1#1 mWr mBv) =
      (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 awPay 0#1 1#1 wPay 1#1 1#1 tp 0#1,
       (0#1, 1#1, (awPay, 0#1, 1#1, ()), (mp, 0#1, 0#1, ()), ())) := by
  rcases sAw with ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  rcases bv1_cases mWr with rfl | rfl <;>
  · dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    simp only [quartz_simp, show ((0#1 : BitVec 1) = 1#1) ↔ False by decide, ↓reduceIte]; rfl
private abbrev burstInc (sz : BitVec 3) : BitVec 32 :=
  (qBurstStepBytes (var := QType.interp) (fn := QType.interpFn) (.var sz)).interp
private theorem adapterRd_steps :
    (∀ id addr b bSz (sR : AxiRNoUserChan.qtype.interp) arAddr arProt
        (sAr : AxiAdapterAddrChan.qtype.interp) sRr mArr mR, qget(sAr.valid) = 0#1 →
      qget(sR.rvalid) = 0#1 → stepAdRdFn 0#1 sAr sRr mArr mR (0#1, id, addr, b, bSz, 1#1, sR,
        (arAddr, arProt, 0#1, ()), 0#1, ()) =
        (0#1, id, addr, b, bSz, 1#1, sR, (arAddr, arProt, 0#1, ()), 0#1, ())) ∧
    (∀ id addr b bSz (sR : AxiRNoUserChan.qtype.interp) arAddr arProt aId aAddr aSz aB aL aC aP
        sRr mArr mR, qget(sR.rvalid) = 0#1 → stepAdRdFn 0#1 (aId, aAddr, 0#8, aSz, aB, aL, aC, aP,
        1#1, ()) sRr mArr mR (0#1, id, addr, b, bSz, 1#1, sR, (arAddr, arProt, 0#1, ()), 0#1, ()) =
        (1#1, aId, aAddr, 0#8, aSz, 0#1, sR, (aAddr, aP, 1#1, ()), 0#1, ())) ∧
    (∀ aId aAddr aSz (sR : AxiRNoUserChan.qtype.interp) aP sAr sRr mR, qget(sR.rvalid) = 0#1 →
      stepAdRdFn 0#1 sAr sRr 1#1 mR (1#1, aId, aAddr, 0#8, aSz, 0#1, sR, (aAddr, aP, 1#1, ()),
        0#1, ()) = (1#1, aId, aAddr, 0#8, aSz, 0#1, sR, (aAddr, aP, 0#1, ()), 0#1, ())) ∧
    (∀ aId aAddr aSz (sR : AxiRNoUserChan.qtype.interp) aP sAr sRr mArr mR, qget(sR.rvalid) = 0#1 →
      stepAdRdFn 0#1 sAr sRr mArr mR (1#1, aId, aAddr, 0#8, aSz, 0#1, sR, (aAddr, aP, 0#1, ()),
        0#1, ()) = (1#1, aId, aAddr, 0#8, aSz, 0#1, sR, (aAddr, aP, 0#1, ()), 1#1, ())) ∧
    (∀ aId aAddr aSz (sR : AxiRNoUserChan.qtype.interp) aP sAr sRr mArr rData rResp,
      qget(sR.rvalid) = 0#1 → stepAdRdFn 0#1 sAr sRr mArr (rData, rResp, 1#1, ())
        (1#1, aId, aAddr, 0#8, aSz, 0#1, sR, (aAddr, aP, 0#1, ()), 1#1, ()) =
        mkAdRd 0#1 aId (aAddr + burstInc aSz) 0xFF#8 aSz 1#1 aId rData rResp 1#1 1#1
          aAddr aP 0#1 0#1) ∧
    (∀ aId addr b bSz rData rResp arAddr arProt (sAr : AxiAdapterAddrChan.qtype.interp)
        mArr mR sRr, qget(sAr.valid) = 0#1 →
      stepAdRdFn 0#1 sAr sRr mArr mR
        (mkAdRd 0#1 aId addr b bSz 1#1 aId rData rResp 1#1 1#1 arAddr arProt 0#1 0#1) =
        mkAdRd 0#1 aId addr b bSz 1#1 aId rData rResp 1#1 (BitVec.ofBool (sRr == 0#1))
          arAddr arProt 0#1 0#1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  intro _ _ _ _ ⟨_, _, _, _, rv, ⟨⟩⟩ _ _ ⟨_, _, _, _, _, _, _, _, av, ⟨⟩⟩ _ _ ⟨_, _, _, ⟨⟩⟩ hA hR
  dsimp only [QPath.get, QType.structGetAt] at hA hR; subst hA hR; rotate_left
  intro _ _ _ _ ⟨_, _, _, _, rv, ⟨⟩⟩ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, ⟨⟩⟩ hR
  dsimp only [QPath.get, QType.structGetAt] at hR; subst hR; rotate_left
  intro _ _ _ ⟨_, _, _, _, rv, ⟨⟩⟩ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ _ ⟨_, _, _, ⟨⟩⟩ hR
  dsimp only [QPath.get, QType.structGetAt] at hR; subst hR; rotate_left
  intro _ _ _ ⟨_, _, _, _, rv, ⟨⟩⟩ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ _ _ ⟨_, _, _, ⟨⟩⟩ hR
  dsimp only [QPath.get, QType.structGetAt] at hR; subst hR; rotate_left
  intro _ _ _ ⟨_, _, _, _, rv, ⟨⟩⟩ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ hR
  dsimp only [QPath.get, QType.structGetAt] at hR; subst hR; rotate_left
  intro _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, av, ⟨⟩⟩ _ ⟨_, _, _, ⟨⟩⟩ sRr hA
  dsimp only [QPath.get, QType.structGetAt] at hA; subst hA; rcases bv1_cases sRr with rfl | rfl
  all_goals
    dsimp only [stepAdRdFn, stepAdapterRd, qResetIf, burstInc, AdapterRdState.qtype,
      AxiRNoUserChan.qtype, AxiLiteAddr.qtype, AxiAdapterAddrChan.qtype, AxiLiteR.qtype,
      AdapterRdFsm.toQ, AdapterRdFsm.idle, AdapterRdFsm.burst, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    simp only [quartz_simp, beq_self_eq_true, show ((0#1 : BitVec 1) = 1#1) ↔ False by decide,
      ↓reduceIte]; rfl
private theorem adapterWr_steps :
    (∀ id addr b bSz bA fX bid br awA awP wD wS (sAw : AxiAdapterAddrChan.qtype.interp) sW sBr
        mAwr mWr mB, qget(sAw.valid) = 0#1 → stepAdWrFn 0#1 sAw sW sBr mAwr mWr mB
        (mkAdWr 0#2 id addr b bSz bA fX 1#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 0#1) =
        mkAdWr 0#2 id addr b bSz bA 1#1 1#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 0#1) ∧
    (∀ id addr b bSz bA fX bid br awA awP wD wS aId aAddr aSz aB aL aC aP sW sBr mAwr mWr mB,
      stepAdWrFn 0#1 (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, 1#1, ()) sW sBr mAwr mWr mB
        (mkAdWr 0#2 id addr b bSz bA fX 1#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 0#1) =
        mkAdWr 1#2 aId aAddr 0#8 aSz 1#1 1#1 0#1 1#1 bid br 0#1 aAddr aP 1#1 wD wS 0#1 0#1) ∧
    (∀ aId aAddr aSz bid br aP wD0 wS0 sAw wD wS wL sBr mAwr mWr mB,
      stepAdWrFn 0#1 sAw (wD, wS, wL, 1#1, ()) sBr mAwr mWr mB
        (mkAdWr 1#2 aId aAddr 0#8 aSz 1#1 1#1 0#1 1#1 bid br 0#1 aAddr aP 1#1 wD0 wS0 0#1 0#1) =
        mkAdWr 3#2 aId (aAddr + burstInc aSz) 0xFF#8 aSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP
          (BitVec.ofBool (mAwr == 0#1)) wD wS 1#1 0#1) ∧
    (∀ aId addr bSz bid br aAddr aP wD wS sAw sW sBr mAwr mB,
      stepAdWrFn 0#1 sAw sW sBr mAwr 1#1 mB
        (mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 0#1 wD wS 1#1 0#1) =
        mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 0#1 wD wS 0#1 1#1) ∧
    (∀ aId addr bSz bid br aAddr aP wD wS sAw sW sBr mB,
      stepAdWrFn 0#1 sAw sW sBr 1#1 1#1 mB
        (mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 1#1 wD wS 1#1 0#1) =
        mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 0#1 wD wS 0#1 0#1) ∧
    (∀ aId addr bSz bid br aAddr aP wD wS sAw sW sBr mAwr mWr mB,
      stepAdWrFn 0#1 sAw sW sBr mAwr mWr mB
        (mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 0#1 wD wS 0#1 0#1) =
        mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 0#1 wD wS 0#1 1#1) ∧
    (∀ aId addr bSz bid br aAddr aP wD wS sAw sW sBr mAwr mWr bResp,
      stepAdWrFn 0#1 sAw sW sBr mAwr mWr (bResp, 1#1, ())
        (mkAdWr 3#2 aId addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 aAddr aP 0#1 wD wS 0#1 1#1) =
        mkAdWr 0#2 aId addr 0xFF#8 bSz 0#1 0#1 1#1 0#1 aId bResp 1#1 aAddr aP 0#1 wD wS 0#1 0#1) ∧
    (∀ aId addr bSz fX bResp aAddr aP wD wS (sAw : AxiAdapterAddrChan.qtype.interp) sW mAwr mWr mB
        sBr, qget(sAw.valid) = 0#1 → stepAdWrFn 0#1 sAw sW sBr mAwr mWr mB
        (mkAdWr 0#2 aId addr 0xFF#8 bSz 0#1 fX 1#1 0#1 aId bResp 1#1 aAddr aP 0#1 wD wS 0#1 0#1) =
        mkAdWr 0#2 aId addr 0xFF#8 bSz 0#1 1#1 1#1 0#1 aId bResp (BitVec.ofBool (sBr == 0#1))
          aAddr aP 0#1 wD wS 0#1 0#1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, av, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ _ _ _
    ⟨_, _, ⟨⟩⟩ hAv; dsimp only [QPath.get, QType.structGetAt] at hAv; subst hAv; rotate_left
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, ⟨⟩⟩ _ _ _ ⟨_, _, ⟨⟩⟩; rotate_left
  intro _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ mAwr _ ⟨_, _, ⟨⟩⟩
  rcases bv1_cases mAwr with rfl | rfl; rotate_left 2
  intro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ _ _ ⟨_, _, ⟨⟩⟩
  rotate_left
  intro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ _ ⟨_, _, ⟨⟩⟩; rotate_left
  intro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ _ _ _ ⟨_, _, ⟨⟩⟩
  rotate_left
  intro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _; rotate_left
  intro _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, av, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ _ _ ⟨_, _, ⟨⟩⟩ sBr hAv
  dsimp only [QPath.get, QType.structGetAt] at hAv; subst hAv; rcases bv1_cases sBr with rfl | rfl
  all_goals
    dsimp only [stepAdWrFn, stepAdapterWr, qResetIf, burstInc, AdapterWrState.qtype,
      AxiWrSlaveOut.qtype, AxiLiteAddr.qtype, AxiLiteW.qtype, AxiAdapterAddrChan.qtype,
      AxiAdapterWChan.qtype, AxiLiteB.qtype, AdapterWrFsm.toQ, AdapterWrFsm.idle,
      AdapterWrFsm.data, AdapterWrFsm.resp, AdapterWrFsm.reserved2, AxiResp.toQ, AxiResp.okay,
      QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [quartz_simp, beq_self_eq_true, show ((0#1 : BitVec 1) = 1#1) ↔ False by decide,
      show (0#2 == 1#2) = false by decide, show (0#2 == 3#2) = false by decide,
      show (1#2 == 0#2) = false by decide, show (1#2 == 3#2) = false by decide,
      show (3#2 == 0#2) = false by decide, show (3#2 == 1#2) = false by decide, ↓reduceIte]; rfl
private theorem csrBridge_m1_steps :
    (∀ lr as0 as1 awV awA arA wS wD datR,
      let o := stepCsrBr (mkBrSt .idle lr as0 as1 0#8 0#8)
        (mkCsrBus awV 0#1 0#1 0#1 0#1 awA arA wS wD) datR
      o.next.axiliteState = .idle ∧ o.next.awReqCnt = 0#8 ∧ o.next.arReqCnt = 0#8 ∧
      o.rsp.awReady = 0#1 ∧ o.rsp.wReady = 0#1 ∧ o.rsp.bValid = 0#1 ∧
      o.rsp.arReady = 0#1 ∧ o.rsp.rValid = 0#1 ∧ o.txn.we = 0#1) ∧
    (∀ lr as0 as1 arA datR, arA.extractLsb' 16 14 = csrBaseTag →
      let o := stepCsrBr (mkBrSt .idle lr as0 as1 0#8 0#8)
        (mkCsrBus 0#1 0#1 0#1 1#1 0#1 0#30 arA 0#4 0#32) datR
      o.next = mkBrSt .readRsp lr 0#1 1#1 0#8 1#8 ∧ o.rsp.arReady = 1#1 ∧ o.rsp.rValid = 0#1 ∧
      o.txn.we = 0#1 ∧ o.txn.adr = arA.extractLsb' 0 16) ∧
    (∀ lr as0 arA datR rRdy,
      let o := stepCsrBr (mkBrSt .readRsp lr as0 1#1 0#8 1#8)
        (mkCsrBus 0#1 0#1 0#1 0#1 rRdy 0#30 arA 0#4 0#32) datR
      (rRdy = 0#1 → o.next = mkBrSt .readRsp 1#1 0#1 1#1 0#8 1#8 ∧ o.txn.we = 0#1 ∧
        o.txn.adr = arA.extractLsb' 0 16) ∧
      (rRdy = 1#1 → o.next = mkBrSt .idle 1#1 0#1 1#1 0#8 0#8 ∧ o.rsp.rValid = 1#1 ∧
        o.rsp.rResp = 0#2 ∧ o.rsp.rData = datR ∧ o.txn.we = 0#1 ∧ o.txn.re = 1#1 ∧
        o.txn.adr = arA.extractLsb' 0 16)) ∧
    (∀ lr as0 as1 awA wS wD datR, awA.extractLsb' 16 14 = csrBaseTag → wS ≠ 0#4 →
      let o := stepCsrBr (mkBrSt .idle lr as0 as1 0#8 0#8)
        (mkCsrBus 1#1 1#1 0#1 0#1 0#1 awA 0#30 wS wD) datR
      o.next = mkBrSt .writeRsp lr 1#1 0#1 1#8 0#8 ∧ o.rsp.awReady = 1#1 ∧ o.rsp.wReady = 1#1 ∧
      o.rsp.bValid = 0#1 ∧
      o.txn = { we := 1#1, re := 0#1, adr := awA.extractLsb' 0 16, wdata := wD }) ∧
    (∀ lr as1 awA wS wD datR bRdy,
      let o := stepCsrBr (mkBrSt .writeRsp lr 1#1 as1 1#8 0#8)
        (mkCsrBus 0#1 0#1 bRdy 0#1 0#1 awA 0#30 wS wD) datR
      (bRdy = 0#1 → o.next = mkBrSt .writeRsp 0#1 1#1 0#1 1#8 0#8 ∧ o.txn.we = 0#1) ∧
      (bRdy = 1#1 → o.next = mkBrSt .idle 0#1 1#1 0#1 0#8 0#8 ∧ o.rsp.bValid = 1#1 ∧
        o.rsp.bResp = 0#2 ∧ o.txn = { we := 0#1, re := 0#1, adr := 0#16, wdata := wD })) := by
  refine ⟨?_, ?_, fun _ _ _ _ _ => ⟨?_, ?_⟩, ?_, fun _ _ _ _ _ _ _ => ⟨?_, ?_⟩⟩
  intro lr _ _ awV _ _ _ _ _; rcases bv1_cases lr with rfl | rfl <;>
    rcases bv1_cases awV with rfl | rfl; rotate_left 4
  intro _ _ _ _ _ hTag; rotate_left
  intro hr; subst hr; rotate_left
  intro hr; subst hr; rotate_left
  intro _ _ _ _ wS _ _ hTag hStrb; have hNe : (!(wS == 0#4)) = true := by simp [hStrb]
  rotate_left
  intro hb; subst hb; rotate_left
  intro hb; subst hb
  all_goals
    dsimp only [stepCsrBr, csrBridgeFn, stepCsrBridgeCore, stepSatUpDown8,
      CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype,
      CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype,
      CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ, CsrBridgeState.toQ, CsrBridgeState.ofQ,
      CsrBusCore.toQ, CsrTxn.ofQ, CsrAxilRsp.ofQ, CsrBridgeFsm.toQ, CsrBridgeFsm.ofQ,
      CsrBridgeFsm.idle, CsrBridgeFsm.readRsp, CsrBridgeFsm.writeRsp,
      QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [quartz_simp, beq_self_eq_true, show ((0#1 : BitVec 1) = 1#1) ↔ False by decide,
      show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
      show (1#2 == 0#2) = false by decide, show (1#2 == 2#2) = false by decide,
      show (2#2 == 0#2) = false by decide, show (2#2 == 1#2) = false by decide,
      show (1#8 == 0#8) = false by decide, show (!((0#8 : BitVec 8) == 255#8)) = true by decide,
      show (0#8 + 1#8) = 1#8 by decide, show (1#8 - 1#8) = 0#8 by decide,
      show (BitVec.extractLsb' 16 14 (0#30 : BitVec 30) == csrBaseTag) = false by decide,
      Bool.false_eq_true, ↓reduceIte, and_self]
  · simp only [*, beq_self_eq_true, show (1#2 == 0#2) = false by decide,
      Bool.false_eq_true, Bool.true_and, quartz_simp, ↓reduceIte, and_self]
  · simp only [*, beq_self_eq_true, show (2#2 == 0#2) = false by decide,
      show (2#2 == 1#2) = false by decide, Bool.false_eq_true, Bool.true_and,
      quartz_simp, ↓reduceIte, and_self]
private theorem mkAddrSt_projs_l (st sa ma : BitVec 1) (ms : AxiAperture.qtype.interp)
    (dec rc : BitVec 1) (tc : BitVec 5) (t0id : BitVec 1) (t0m : AxiAperture.qtype.interp)
    (t0c : BitVec 5) (t1id : BitVec 1) (t1m : AxiAperture.qtype.interp) (t1c : BitVec 5) :
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mAvalid) = ma ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.sAready) = sa ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mSelect) = ms ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mRcValid) = rc ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mDecerr) = dec :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem m0_top4_dec (aAddr : BitVec 32) (hM0 : InM0Addr aAddr) :
    (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (aAddr.extractLsb' 28 4))).interp = (1#1, AxiAperture.m0.toQ) := by
  rcases m0Aperture_extract_top4 aAddr hM0 with h | h <;> rw [h] <;> rfl
private theorem m1_top4_dec (aAddr : BitVec 32) (hM1 : InM1CsrAddr aAddr) :
    (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (aAddr.extractLsb' 28 4))).interp = (1#1, AxiAperture.m1.toQ) := by
  rw [(m1CsrAperture_extract aAddr hM1).1]; rfl
private theorem m1_extract_csrAdr (pa : BitVec 32) :
    (pa.extractLsb' 2 30).extractLsb' 0 16 = pa.extractLsb' 2 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, show i < 30 by omega, Nat.zero_add,
    Bool.true_and]
private theorem cb_bv_facts :
    pack4Bits 0#1 0#1 0#1 0#1 = 0#4 ∧ pack4Bits 0#1 0#1 0#1 1#1 = 1#4 ∧
    pack4Bits 0#1 0#1 1#1 0#1 = 2#4 ∧ ((0#2 : BitVec 2) == 0#2) = true ∧
    ((0#2 : BitVec 2) == 1#2) = false ∧ ((0#2 : BitVec 2) == 2#2) = false ∧
    ((0#2 : BitVec 2) == 3#2) = false ∧ ((1#2 : BitVec 2) == 0#2) = false ∧
    ((1#2 : BitVec 2) == 1#2) = true ∧ ((1#2 : BitVec 2) == 2#2) = false ∧
    ((1#2 : BitVec 2) == 3#2) = false ∧ (@BEq.beq (BitVec 2) _ AxiAperture.m0.toQ 0#2) = true ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m0.toQ 1#2) = false ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m0.toQ 2#2) = false ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m0.toQ 3#2) = false ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m1.toQ 0#2) = false ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m1.toQ 1#2) = true ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m1.toQ 2#2) = false ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m1.toQ 3#2) = false ∧
    BitVec.extractLsb' 0 1 (AxiAperture.m0.toQ : BitVec 2) = 0#1 ∧
    BitVec.extractLsb' 1 1 (AxiAperture.m0.toQ : BitVec 2) = 0#1 ∧
    BitVec.extractLsb' 0 1 (AxiAperture.m1.toQ : BitVec 2) = 1#1 ∧
    BitVec.extractLsb' 1 1 (AxiAperture.m1.toQ : BitVec 2) = 0#1 ∧
    (0#2 : BitVec 2).extractLsb' 0 1 = 0#1 ∧ (0#2 : BitVec 2).extractLsb' 1 1 = 0#1 ∧
    (1#2 : BitVec 2).extractLsb' 0 1 = 1#1 ∧ (1#2 : BitVec 2).extractLsb' 1 1 = 0#1 ∧
    (0#4 : BitVec 4).extractLsb' 0 1 = 0#1 ∧ (0#4 : BitVec 4).extractLsb' 1 1 = 0#1 ∧
    (1#4 : BitVec 4).extractLsb' 0 1 = 1#1 ∧ (1#4 : BitVec 4).extractLsb' 1 1 = 0#1 ∧
    (1#4 : BitVec 4).extractLsb' 2 1 = 0#1 ∧ (1#4 : BitVec 4).extractLsb' 3 1 = 0#1 ∧
    (2#4 : BitVec 4).extractLsb' 0 1 = 0#1 ∧ (2#4 : BitVec 4).extractLsb' 1 1 = 1#1 ∧
    (2#4 : BitVec 4).extractLsb' 2 1 = 0#1 ∧ (2#4 : BitVec 4).extractLsb' 3 1 = 0#1 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) ∧ (QUnop.slice 1 1).interp 0#2 = 0#1 ∧
    (QUnop.slice 0 1).interp 0#2 = 0#1 ∧ (QUnop.slice 1 1).interp 1#2 = 0#1 ∧
    (QUnop.slice 0 1).interp 1#2 = 1#1 := by decide
private abbrev mkM3d {α : Type} (x y z : α) :=
  qv3 (x, 0#1, 0#1, ()) (y, 0#1, 0#1, ()) (z, 0#1, 0#1, ())
private abbrev mkM3 {α : Type} (x : α) := mkM3d x x x
private abbrev mkM3v0 {α : Type} (x : α) :=
  qv3 (x, 0#1, 1#1, ()) (x, 0#1, 0#1, ()) (x, 0#1, 0#1, ())
private abbrev mkM3v1 {α : Type} (x : α) :=
  qv3 (x, 0#1, 0#1, ()) (x, 0#1, 1#1, ()) (x, 0#1, 0#1, ())
private abbrev z3 : QVec (BitVec 1) 3 := qv3 0#1 0#1 0#1
private theorem rd_m2IdleInv_mk (ap t1m : AxiAperture.qtype.interp)
    (aId t1id dRid dRlast : BitVec 1) (rMk : BitVec 3) (dLen : BitVec 8)
    (payI : AxiAddrPayload.qtype.interp) :
    CrossbarRdM2IdleInv (mkRdSt (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 aId ap 0#5 t1id t1m 0#5)
      (mkArb4 0#4 0#1 0#2 rMk) (mkRdDec dRid dRlast 0#1 dLen)
      (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1) (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1)
      (mkRdM 0#3 0#1 0#1 0#1 payI 0#1 1#1)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ => ?_⟩
  match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
private theorem wr_m2IdleInv_mk (ap t1m : AxiAperture.qtype.interp) (aId t1id s0Bid : BitVec 1)
    (bMk : BitVec 3) (ws0 ws1 ws2 : BitVec 1) (payI : AxiAddrPayload.qtype.interp)
    (wPay tp0 tp1 tp2 : AxiWPayload.qtype.interp) :
    CrossbarWrM2IdleInv (mkWrSt (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 aId ap 0#5 t1id t1m 0#5)
      0#1 (mkArb4 0#4 0#1 0#2 bMk) (mkWrS0 ap 0#1 0#1 s0Bid 0#1)
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 0#1 payI 0#1 1#1 wPay 0#1 1#1 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 0#1 payI 0#1 1#1 wPay 0#1 1#1 tp1 0#1)
      (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 0#1 payI 0#1 1#1 wPay 0#1 1#1 tp2 0#1)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ => ?_⟩
  match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
set_option linter.unusedSimpArgs false in
private theorem cbRd_phases (isM1 : Bool)
    (aId aL aU t0id t1id ge0 ge1 ge2 sr0 sr1 sr2 : BitVec 1) (aAddr : BitVec 32)
    (cMSel t0m t1m : AxiAperture.qtype.interp)
    (hDec : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (aAddr.extractLsb' 28 4))).interp =
      (1#1, if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ))
    (rGe : BitVec 2) (rMk : BitVec 3) (dRid dRlast : BitVec 1) (dLen : BitVec 8)
    (p0a p1a p2a : AxiAddrPayload.qtype.interp) (aSz : BitVec 3) (aB : AxiBurst.qtype.interp)
    (aC aQ : BitVec 4) (aP : BitVec 3) (pOth p2 : AxiMasterRdIn.qtype.interp)
    (hPO : qget(pOth.rvalid) = 0#1) (hP2 : qget(p2.rvalid) = 0#1) :
    let sA : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
    let sI : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
    let ap := if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ
    let a0 := mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5
    let a1 := mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 aId ap 1#5 t1id t1m 0#5
    let a3 := mkAddrSt 0#1 1#1 0#1 ap 0#1 0#1 1#5 aId ap 1#5 t1id t1m 0#5
    let a4 := mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 aId ap 1#5 t1id t1m 0#5
    let a6 := mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 aId ap 0#5 t1id t1m 0#5
    let dec := mkRdDec dRid dRlast 0#1 dLen
    let payA := mkAddrPay sA aId; let payI := mkAddrPay sI aId
    let q0 := if (sr0 != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge0 == 0#1) &&& aId) else p0a
    let q1 := if (sr1 != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge1 == 0#1) &&& aId) else p1a
    let q2 := if (sr2 != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge2 == 0#1) &&& aId) else p2a
    let mi (p) := mkRdM 0#3 0#1 0#1 0#1 p 0#1 1#1; let r2 (a b) := if isM1 then (b, a) else (a, b)
    let st0 := mkRdSt a0 (mkArb4 0#4 0#1 rGe rMk) dec (mkRdM 0#3 0#1 0#1 ge0 p0a 0#1 sr0)
      (mkRdM 0#3 0#1 0#1 ge1 p1a 0#1 sr1) (mkRdM 0#3 0#1 0#1 ge2 p2a 0#1 sr2)
    let st1 := mkRdSt a1 (mkArb4 0#4 0#1 0#2 rMk) dec (mi q0) (mi q1) (mi q2)
    let m2 := r2 (mkRdM 0#3 1#1 1#1 0#1 payA 0#1 1#1) (mi payA)
    let m3 := r2 (mkRdM 1#3 0#1 0#1 0#1 payA 1#1 0#1) (mi payA)
    let st2 := mkRdSt a1 (mkArb4 0#4 0#1 0#2 rMk) dec m2.1 m2.2 (mi payA)
    let st3 := mkRdSt a3 (mkArb4 0#4 0#1 0#2 rMk) dec m3.1 m3.2 (mi payA)
    let st4 (pay : AxiAddrPayload.qtype.interp) :=
      let m4 := r2 (mkRdM 1#3 0#1 0#1 0#1 pay 0#1 1#1) (mi pay)
      mkRdSt a4 (mkArb4 0#4 0#1 0#2 rMk) dec m4.1 m4.2 (mi pay)
    let m5 := r2 (mkRdM 1#3 0#1 0#1 0#1 payI 0#1 1#1) (mi payI)
    let st5 := mkRdSt a4 (mkArb4 (if isM1 then 2#4 else 1#4) 1#1 (if isM1 then 1#2 else 0#2)
      (if isM1 then 6#3 else 7#3)) dec m5.1 m5.2 (mi payI)
    let st6 := mkRdSt a6 (mkArb4 0#4 0#1 0#2 (if isM1 then 6#3 else 7#3)) dec
      (mi payI) (mi payI) (mi payI)
    let ps (pAct : AxiMasterRdIn.qtype.interp) :=
      if isM1 then qv3 pOth pAct p2 else qv3 pAct pOth p2
    (∀ pA : AxiMasterRdIn.qtype.interp, qget(pA.rvalid) = 0#1 → ∃ sR : AxiRChan.qtype.interp,
      stepCrossbarRdFn st0 0#1 sA 1#1 (ps pA, ()) =
        (st1, (0#1, sR, (mkM3d p0a p1a p2a, ()), z3, ())) ∧ qget(sR.valid) = 0#1) ∧
    (∀ pA : AxiMasterRdIn.qtype.interp, qget(pA.rvalid) = 0#1 → ∃ sR : AxiRChan.qtype.interp,
      stepCrossbarRdFn st1 0#1 sA 1#1 (ps pA, ()) =
        (st2, (0#1, sR, (mkM3d q0 q1 q2, ()), z3, ())) ∧ qget(sR.valid) = 0#1) ∧
    (∀ pA : AxiMasterRdIn.qtype.interp, qget(pA.rvalid) = 0#1 → ∃ sR : AxiRChan.qtype.interp,
      stepCrossbarRdFn st2 0#1 sA 1#1 (ps pA, ()) = (st3, (0#1, sR, (mkM3 payA, ()), z3, ())) ∧
      qget(sR.valid) = 0#1) ∧
    (∀ pA : AxiMasterRdIn.qtype.interp, qget(pA.arready) = 1#1 → qget(pA.rvalid) = 0#1 →
      ∃ sR : AxiRChan.qtype.interp, stepCrossbarRdFn st3 0#1 sA 1#1 (ps pA, ()) =
        (st4 payA, (1#1, sR, (if isM1 then mkM3v1 payA else mkM3v0 payA, ()), z3, ())) ∧
        qget(sR.valid) = 0#1) ∧
    (∀ pay (pA : AxiMasterRdIn.qtype.interp), qget(pA.rvalid) = 0#1 → ∃ sR : AxiRChan.qtype.interp,
      stepCrossbarRdFn (st4 pay) 0#1 sI 1#1 (ps pA, ()) =
        (st4 payI, (0#1, sR, (mkM3 pay, ()), z3, ())) ∧ qget(sR.valid) = 0#1) ∧
    (∀ pA : AxiMasterRdIn.qtype.interp, qget(pA.rvalid) = 1#1 → qget(pA.rlast) = 1#1 →
      ∃ sR : AxiRChan.qtype.interp, stepCrossbarRdFn (st4 payI) 0#1 sI 1#1 (ps pA, ()) =
        (st5, (0#1, sR, (mkM3 payI, ()), z3, ())) ∧ qget(sR.valid) = 0#1) ∧
    (∀ pA : AxiMasterRdIn.qtype.interp, qget(pA.rvalid) = 1#1 → qget(pA.rlast) = 1#1 →
      qget(pA.rid) = aId → stepCrossbarRdFn st5 0#1 sI 1#1 (ps pA, ()) =
        (st6, (0#1, (aId, qget(pA.rdata), qget(pA.rresp), 1#1, 0#1, 1#1, ()), (mkM3 payI, ()),
          if isM1 then qv3 0#1 1#1 0#1 else qv3 1#1 0#1 0#1, ()))) := by
  have hF := cb_bv_facts; have rE := rdMasterEval_cases; have bE := arb4Eval_m0_m1_cases
  have ar0 := addrRouterEval_ap_cases AxiAperture.m0.toQ
  have ar1 := addrRouterEval_ap_cases AxiAperture.m1.toQ
  let sA : AxiSlaveAddrChan.qtype.interp := (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
  let sI : AxiSlaveAddrChan.qtype.interp := (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
  have hSaA : qget(sA.valid) = 1#1 ∧ qget(sA.addr) = aAddr ∧ qget(sA.id) = aId := ⟨rfl, rfl, rfl⟩
  have hSaI : qget(sI.valid) = 0#1 ∧ qget(sI.id) = aId := ⟨rfl, rfl⟩
  let dR (a g gv ge mk m0 m1 m2 s p0 p1) :=
    stepCrossbarRdFn_decompose a g gv ge mk dRid dRlast 0#1 dLen m0 m1 m2 0#1 s 1#1 p0 p1 p2
  cases isM1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hDec ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p0 hp0; exact ⟨_, (dR _ 0#4 0#1 rGe rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hp0, hPO, hP2, quartz_simp]; rw [rE.1, rE.1, rE.1]
        simp only [ite_self]; rw [ar0.1 _ _ _ _ _ _ hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hp0, hPO, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]; simp only [hp0, hPO, hP2, hF, quartz_simp]
        rw [rE.2.1, rE.1, rE.1]; simp only [hSaA, ite_self, quartz_simp]
        rw [ar0.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p0 hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hp0, hPO, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]; simp only [hp0, hPO, hP2, hF, quartz_simp]
        rw [rE.2.2.1, rE.1, rE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [hSaA, quartz_simp, ↓reduceIte]
        rw [ar0.2.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p0 hAr hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hAr, hp0, hPO, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaA, hAr, hp0, hPO, hP2, hF, quartz_simp]; rw [rE.2.2.2.1, rE.1, rE.1]
        simp only [hSaA, quartz_simp]; rw [ar0.2.2.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro _ p0 hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hp0, hPO, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hp0, hPO, hP2, hF, quartz_simp]; rw [rE.2.2.2.2.1, rE.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar0.2.2.2.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p0 hp0 hRl; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hp0, hRl, hPO, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hp0, hRl, hPO, hP2, hF, quartz_simp]; rw [rE.2.2.2.2.1, rE.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar0.2.2.2.2.1, bE.1]; rfl), rfl⟩
    · intro p0 hp0 hRl hId; refine (dR _ 1#4 1#1 0#2 7#3 _ _ _ sI p0 pOth).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hp0, hRl, hId, hPO, hP2, hF, quartz_simp, ↓reduceIte]
      dsimp only [QExpr.interp, QUnop.interp]
      simp only [hSaI, hp0, hRl, hId, hPO, hP2, hF, quartz_simp, ↓reduceIte]
      rw [rE.2.2.2.2.2, rE.1, rE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [hSaI, quartz_simp, ↓reduceIte]
      rw [bE.2.1, ar0.2.2.2.2.2]; rfl
  · simp only [↓reduceIte] at hDec ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p1 hp1; exact ⟨_, (dR _ 0#4 0#1 rGe rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hPO, hp1, hP2, quartz_simp]; rw [rE.1, rE.1, rE.1]
        simp only [ite_self]; rw [ar1.1 _ _ _ _ _ _ hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hPO, hp1, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]; simp only [hPO, hp1, hP2, hF, quartz_simp]
        rw [rE.1, rE.2.1, rE.1]; simp only [hSaA, ite_self, quartz_simp]
        rw [ar1.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p1 hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hPO, hp1, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]; simp only [hPO, hp1, hP2, hF, quartz_simp]
        rw [rE.1, rE.2.2.1, rE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [hSaA, quartz_simp, ↓reduceIte]
        rw [ar1.2.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p1 hAr hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hAr, hPO, hp1, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaA, hAr, hPO, hp1, hP2, hF, quartz_simp]; rw [rE.1, rE.2.2.2.1, rE.1]
        simp only [hSaA, quartz_simp]; rw [ar1.2.2.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro _ p1 hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hPO, hp1, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hPO, hp1, hP2, hF, quartz_simp]; rw [rE.1, rE.2.2.2.2.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar1.2.2.2.2.1, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p1 hp1 hRl; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hPO, hp1, hRl, hP2, hF, quartz_simp]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hPO, hp1, hRl, hP2, hF, quartz_simp]; rw [rE.1, rE.2.2.2.2.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar1.2.2.2.2.1, bE.2.2.1]; rfl), rfl⟩
    · intro p1 hp1 hRl hId; refine (dR _ 2#4 1#1 1#2 6#3 _ _ _ sI pOth p1).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hPO, hp1, hRl, hId, hP2, hF, quartz_simp, ↓reduceIte]
      dsimp only [QExpr.interp, QUnop.interp]
      simp only [hSaI, hPO, hp1, hRl, hId, hP2, hF, quartz_simp, ↓reduceIte]
      rw [rE.1, rE.2.2.2.2.2, rE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [hSaI, quartz_simp, ↓reduceIte]
      rw [bE.2.2.2, ar1.2.2.2.2.2]; rfl
set_option linter.unusedSimpArgs false in
private theorem cbWr_phases (isM1 : Bool)
    (aId aL aU wU t0id t1id ws0 ws1 ws2 ge0 ge1 ge2 sr0 sr1 sr2 wsr0 wsr1 wsr2 : BitVec 1)
    (aAddr wData : BitVec 32) (aSz : BitVec 3) (aB : AxiBurst.qtype.interp)
    (aC aQ wStrb : BitVec 4) (aP : BitVec 3)
    (hDec : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (aAddr.extractLsb' 28 4))).interp =
      (1#1, if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ))
    (cMSel t0m t1m s0Ws : AxiAperture.qtype.interp) (bGe : BitVec 2) (bMk : BitVec 3)
    (s0Bid : BitVec 1) (p0a p1a p2a : AxiAddrPayload.qtype.interp)
    (mp0 mp1 mp2 tp0 tp1 tp2 : AxiWPayload.qtype.interp)
    (pOth p2 : AxiMasterWrIn.qtype.interp) (hPO : qget(pOth.bvalid) = 0#1)
    (hP2 : qget(p2.bvalid) = 0#1) :
    let sA : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
    let sI : AxiSlaveAddrChan.qtype.interp :=
      (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
    let wPay : AxiWPayload.qtype.interp := (wData, wStrb, 1#1, ())
    let sWA : AxiWChan.qtype.interp := (wPay, wU, 1#1, ())
    let sWI : AxiWChan.qtype.interp := (wPay, wU, 0#1, ())
    let ap := if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ
    let a0 := mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5
    let a1 := mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 aId ap 1#5 t1id t1m 0#5
    let a2 := mkAddrSt 0#1 1#1 0#1 ap 0#1 0#1 1#5 aId ap 1#5 t1id t1m 0#5
    let a3 := mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 aId ap 1#5 t1id t1m 0#5
    let a4 := mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 aId ap 0#5 t1id t1m 0#5
    let apA := mkAddrPay sA aId; let apI := mkAddrPay sI aId
    let pNx (sr ge p) :=
      if (sr != 0#1) = true then mkAddrPay sA (BitVec.ofBool (ge == 0#1) &&& aId) else p
    let p0_1 := pNx sr0 ge0 p0a; let p1_1 := pNx sr1 ge1 p1a; let p2_1 := pNx sr2 ge2 p2a
    let m0_1 := if (wsr0 != 0#1) = true then wPay
                else if isM1 then (if (qget(pOth.wready) != 0#1) = true then tp0 else mp0) else mp0
    let m1_1 := if (wsr1 != 0#1) = true then wPay
                else if isM1 then mp1 else (if (qget(pOth.wready) != 0#1) = true then tp1 else mp1)
    let m2_1 := if (wsr2 != 0#1) = true then wPay
                else if (qget(p2.wready) != 0#1) = true then tp2 else mp2
    let s0_0 := mkWrS0 s0Ws 0#1 0#1 s0Bid 0#1
    let s0_1 := mkWrS0 ap 0#1 1#1 s0Bid 0#1; let s0_2 := mkWrS0 ap 0#1 0#1 s0Bid 0#1
    let wi (ws p m tp) := mkWrM 0#3 1#1 ws 0#1 0#1 0#1 0#1 p 0#1 1#1 m 0#1 1#1 tp 0#1
    let wsA := if isM1 then ws1 else ws0; let tpA := if isM1 then tp1 else tp0
    let wsO := if isM1 then ws0 else ws1; let tpO := if isM1 then tp0 else tp1
    let r2 (a b) := if isM1 then (b, a) else (a, b)
    let wOA := wi wsO apA wPay tpO; let w2A := wi ws2 apA wPay tp2
    let wOI := wi wsO apI wPay tpO; let w2I := wi ws2 apI wPay tp2
    let st0 := mkWrSt a0 0#1 (mkArb4 0#4 0#1 bGe bMk) s0_0
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 ge0 p0a 0#1 sr0 mp0 0#1 wsr0 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 ge1 p1a 0#1 sr1 mp1 0#1 wsr1 tp1 0#1)
      (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 ge2 p2a 0#1 sr2 mp2 0#1 wsr2 tp2 0#1)
    let st1 := mkWrSt a1 1#1 (mkArb4 0#4 0#1 0#2 bMk) s0_0
      (wi ws0 p0_1 m0_1 tp0) (wi ws1 p1_1 m1_1 tp1) (wi ws2 p2_1 m2_1 tp2)
    let u2 := r2 (mkWrM 0#3 1#1 wsA 0#1 1#1 1#1 0#1 apA 0#1 1#1 wPay 0#1 1#1 tpA 0#1) wOA
    let u3 := r2 (mkWrM 1#3 0#1 0#1 1#1 0#1 0#1 0#1 apA 1#1 0#1 wPay 0#1 1#1 tpA 0#1) wOA
    let u4 := r2 (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 apA 0#1 1#1 wPay 1#1 1#1 tpA 0#1) wOA
    let u5 := r2 (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 apI 0#1 1#1 wPay 0#1 1#1 tpA 0#1) wOI
    let u7 := r2 (wi 0#1 apI wPay tpA) wOI
    let st2 := mkWrSt a1 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_1 u2.1 u2.2 w2A
    let st3 := mkWrSt a2 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_1 u3.1 u3.2 w2A
    let st4 := mkWrSt a3 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_2 u4.1 u4.2 w2A
    let st5 := mkWrSt a3 0#1 (mkArb4 0#4 0#1 0#2 bMk) s0_2 u5.1 u5.2 w2I
    let st6 := mkWrSt a3 0#1 (mkArb4 (if isM1 then 2#4 else 1#4) 1#1 (if isM1 then 1#2 else 0#2)
      (if isM1 then 6#3 else 7#3)) s0_2 u5.1 u5.2 w2I
    let st7 := mkWrSt a4 0#1 (mkArb4 0#4 0#1 0#2 (if isM1 then 6#3 else 7#3)) s0_2 u7.1 u7.2 w2I
    let ps (pAct : AxiMasterWrIn.qtype.interp) :=
      if isM1 then qv3 pOth pAct p2 else qv3 pAct pOth p2
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.wready) = 0#1 → qget(pA.bvalid) = 0#1 →
      ∃ sB : AxiBChan.qtype.interp, stepCrossbarWrFn st0 0#1 sA sWA 1#1 (ps pA, ()) =
        (st1, (0#1, 0#1, sB, (mkM3d p0a p1a p2a, ()), (mkM3d mp0 mp1 mp2, z3, ()), ())) ∧
        qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 0#1 → ∃ sB : AxiBChan.qtype.interp,
      stepCrossbarWrFn st1 0#1 sA sWA 1#1 (ps pA, ()) =
        (st2, (0#1, 0#1, sB, (mkM3d p0_1 p1_1 p2_1, ()), (mkM3d m0_1 m1_1 m2_1, z3, ()), ())) ∧
        qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 0#1 → ∃ sB : AxiBChan.qtype.interp,
      stepCrossbarWrFn st2 0#1 sA sWA 1#1 (ps pA, ()) =
        (st3, (0#1, 0#1, sB, (mkM3 apA, ()), (mkM3 wPay, z3, ()), ())) ∧ qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.awready) = 1#1 → qget(pA.bvalid) = 0#1 →
      ∃ sB : AxiBChan.qtype.interp, stepCrossbarWrFn st3 0#1 sA sWA 1#1 (ps pA, ()) =
        (st4, (1#1, 1#1, sB, (if isM1 then mkM3v1 apA else mkM3v0 apA, ()),
          (mkM3 wPay, z3, ()), ())) ∧ qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.wready) = 1#1 → qget(pA.bvalid) = 0#1 →
      ∃ sB : AxiBChan.qtype.interp, stepCrossbarWrFn st4 0#1 sI sWI 1#1 (ps pA, ()) =
        (st5, (0#1, 0#1, sB, (mkM3 apA, ()),
          (if isM1 then mkM3v1 wPay else mkM3v0 wPay, z3, ()), ())) ∧ qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 0#1 → ∃ sB : AxiBChan.qtype.interp,
      stepCrossbarWrFn st5 0#1 sI sWI 1#1 (ps pA, ()) =
        (st5, (0#1, 0#1, sB, (mkM3 apI, ()), (mkM3 wPay, z3, ()), ())) ∧ qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 1#1 → ∃ sB : AxiBChan.qtype.interp,
      stepCrossbarWrFn st5 0#1 sI sWI 1#1 (ps pA, ()) =
        (st6, (0#1, 0#1, sB, (mkM3 apI, ()), (mkM3 wPay, z3, ()), ())) ∧ qget(sB.valid) = 0#1) ∧
    (∀ pA : AxiMasterWrIn.qtype.interp, qget(pA.bvalid) = 1#1 → qget(pA.bid) = aId →
      stepCrossbarWrFn st6 0#1 sI sWI 1#1 (ps pA, ()) =
        (st7, (0#1, 0#1, (aId, AxiResp.okay.toQ, 0#1, 1#1, ()), (mkM3 apI, ()),
          (mkM3 wPay, if isM1 then qv3 0#1 1#1 0#1 else qv3 1#1 0#1 0#1, ()), ()))) := by
  have hF := cb_bv_facts; have wE := wrMasterEval_cases; have bE := arb4Eval_m0_m1_cases
  have ar0 := addrRouterEval_ap_cases AxiAperture.m0.toQ
  have ar1 := addrRouterEval_ap_cases AxiAperture.m1.toQ
  intro sA sI wPay sWA sWI
  have hSaA : qget(sA.valid) = 1#1 ∧ qget(sA.addr) = aAddr ∧ qget(sA.id) = aId := ⟨rfl, rfl, rfl⟩
  have hSaI : qget(sI.valid) = 0#1 ∧ qget(sI.addr) = aAddr ∧ qget(sI.id) = aId := ⟨rfl, rfl, rfl⟩
  have hSwA : qget(sWA.valid) = 1#1 ∧ qget(sWA.payload) = wPay ∧
    qget(sWA.payload.last) = 1#1 := ⟨rfl, rfl, rfl⟩
  have hSwI : qget(sWI.valid) = 0#1 ∧ qget(sWI.payload) = wPay ∧
    qget(sWI.payload.last) = 1#1 := ⟨rfl, rfl, rfl⟩
  let dW (a wc g gv ge mk ws v m0 m1 m2 s sw p0 p1) :=
    stepCrossbarWrFn_decompose a wc g gv ge mk ws 0#1 v s0Bid 0#1 m0 m1 m2 0#1 s sw 1#1 p0 p1 p2
  cases isM1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hDec ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p0 hWr hp0; exact ⟨_, (dW _ 0#1 0#4 0#1 bGe bMk s0Ws 0#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hSwA, hWr, hp0, hPO, hP2, quartz_simp]
        rw [wE.1, wE.1, wE.1]; simp only [ite_self, quartz_simp]
        rw [ar0.1 _ _ _ _ _ _ hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0; exact ⟨_, (dW _ 1#1 0#4 0#1 0#2 bMk s0Ws 0#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hp0, hPO, hP2, quartz_simp]
        rw [wE.2.1, wE.1, wE.1]; simp only [ite_self]; rw [ar0.2.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 1#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaA, hF, hSwA, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        rw [wE.2.2.1, wE.1, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar0.2.2.1, arb4Eval_cases.1]; simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hAw hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 1#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hAw, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaA, hF, hSwA, hAw, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        rw [wrMasterEval_c3_anyW, wE.1, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar0.2.2.2.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hWr hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hWr, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hF, hSwI, hWr, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        rw [wE.2.2.2.2.1, wE.1, wE.1, ar0.2.2.2.2.1, arb4Eval_cases.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hF, hSwI, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        rw [wE.2.2.2.2.2.1, wE.1, wE.1, ar0.2.2.2.2.1, arb4Eval_cases.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hF, hSwI, hp0, hPO, hP2, quartz_simp, ↓reduceIte]
        rw [wE.2.2.2.2.2.1, wE.1, wE.1, ar0.2.2.2.2.1, bE.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0 hId
      refine (dW _ 0#1 1#4 1#1 0#2 7#3 AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hp0, hId, hPO, hP2, quartz_simp, ↓reduceIte]
      dsimp only [QExpr.interp, QUnop.interp]
      simp only [hSaI, hF, hSwI, hp0, hId, hPO, hP2, quartz_simp, ↓reduceIte]
      rw [wE.2.2.2.2.2.2, wE.1, wE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
      rw [ar0.2.2.2.2.2, bE.2.1]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl
  · simp only [↓reduceIte] at hDec ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p1 hWr hp1; exact ⟨_, (dW _ 0#1 0#4 0#1 bGe bMk s0Ws 0#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hSwA, hWr, hPO, hp1, hP2, quartz_simp]
        rw [wE.1, wE.1, wE.1]; simp only [ite_self, quartz_simp]
        rw [ar1.1 _ _ _ _ _ _ hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1; exact ⟨_, (dW _ 1#1 0#4 0#1 0#2 bMk s0Ws 0#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hPO, hp1, hP2, quartz_simp]
        rw [wE.1, wE.2.1, wE.1]; simp only [ite_self]; rw [ar1.2.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 1#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaA, hF, hSwA, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        rw [wE.1, wE.2.2.1, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar1.2.2.1, arb4Eval_cases.1]; simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hAw hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 1#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hAw, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaA, hF, hSwA, hAw, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        rw [wE.1, wrMasterEval_c3_anyW, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar1.2.2.2.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hWr hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hWr, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hF, hSwI, hWr, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        rw [wE.1, wE.2.2.2.2.1, wE.1, ar1.2.2.2.2.1, arb4Eval_cases.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hF, hSwI, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        rw [wE.1, wE.2.2.2.2.2.1, wE.1, ar1.2.2.2.2.1, arb4Eval_cases.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        dsimp only [QExpr.interp, QUnop.interp]
        simp only [hSaI, hF, hSwI, hPO, hp1, hP2, quartz_simp, ↓reduceIte]
        rw [wE.1, wE.2.2.2.2.2.1, wE.1, ar1.2.2.2.2.1, bE.2.2.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1 hId
      refine (dW _ 0#1 2#4 1#1 1#2 6#3 AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hPO, hp1, hId, hP2, quartz_simp, ↓reduceIte]
      dsimp only [QExpr.interp, QUnop.interp]
      simp only [hSaI, hF, hSwI, hPO, hp1, hId, hP2, quartz_simp, ↓reduceIte]
      rw [wE.1, wE.2.2.2.2.2.2, wE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
      rw [ar1.2.2.2.2.2, bE.2.2.2]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl
private abbrev mkExtCmd (awV : BitVec 1) (awA : BitVec 32) (wV : BitVec 1) (wD : BitVec 32)
    (wS : BitVec 4) (bR arV : BitVec 1) (arA : BitVec 32) (rR : BitVec 1) : ExtSocPeriphsCmd :=
  { awValid := awV, awAddr := awA, wValid := wV, wData := wD, wStrb := wS,
    bReady := bR, arValid := arV, arAddr := arA, rReady := rR }
private theorem extStep_m0_cases (e : ExtSocPeriphsState) :
    (e.awPending = false → e.wPending = false → e.bValid = 0#1 → e.rValid = 0#1 →
      (∀ arA rR, e.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 arA rR) = e) ∧
      (∀ arA, e.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 1#1 arA 0#1) =
        { e with rValid := 1#1, rData := e.readResp e.regs arA,
                 m0Log := MmioEvent.read arA (e.readResp e.regs arA) 32 :: e.m0Log }) ∧
      (∀ awA wD wS bR, e.step (mkExtCmd 0#1 awA 0#1 wD wS bR 0#1 0#32 0#1) = e) ∧
      (∀ awA wD wS, e.step (mkExtCmd 1#1 awA 0#1 wD wS 0#1 0#1 0#32 0#1) =
        { e with awPending := true, awAddr := awA })) ∧
    (e.awPending = false → e.wPending = false → e.bValid = 0#1 → e.rValid = 1#1 →
      (∀ arA, e.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 arA 0#1) = e) ∧
      (∀ arA, e.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 arA 1#1) =
        { e with rValid := 0#1 })) ∧
    (e.awPending = true → e.wPending = false → e.bValid = 0#1 → e.rValid = 0#1 →
      ∀ awA wD wS, e.step (mkExtCmd 0#1 awA 1#1 wD wS 0#1 0#1 0#32 0#1) =
        { e with
          regs := fun a => if a == wordAlign32 e.awAddr
                           then applyStrb32 (e.regs a) wD wS else e.regs a,
          awPending := false, wPending := false, wData := wD, wStrb := wS, bValid := 1#1,
          m0Log := m0WriteEvent e.awAddr wD wS :: e.m0Log }) ∧
    (e.awPending = false → e.wPending = false → e.bValid = 1#1 → e.rValid = 0#1 →
      ∀ awA wD wS, e.step (mkExtCmd 0#1 awA 0#1 wD wS 1#1 0#1 0#32 0#1) =
        { e with bValid := 0#1 }) := by
  rcases e with ⟨regs, rr, awp, awa, wp, wd, ws, bv, rv, rd, lg⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h1 h2 h3 h4; dsimp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4)
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
/-! ## 3. Exact Cycle-Accurate M0 (`p_axi_*`) & M1 (`CsrBridge`) Round-Trip Theorems -/
private theorem step_chain {S O1 O2 : Type} {x : S × O1} (g : S → S × O2) {s1 s2 : S} {o1 : O1}
    {o2 : O2} (h1 : x = (s1, o1)) (h2 : g s1 = (s2, o2)) : g x.1 = (s2, o2) := by rw [h1]; exact h2
private theorem qvec2_eta_l {α : Type} (v : QVec α 2) :
    v = QVec.cons (qvec2Get v ⟨0, by decide⟩) (QVec.cons (qvec2Get v ⟨1, by decide⟩) QVec.nil) :=
  match v with | .cons _ (.cons _ .nil) => rfl
private theorem qvec3_eta_l {α : Type} (v : QVec α 3) :
    v = qv3 (qvec3Get v ⟨0, by decide⟩) (qvec3Get v ⟨1, by decide⟩) (qvec3Get v ⟨2, by decide⟩) :=
  match v with | .cons _ (.cons _ (.cons _ .nil)) => rfl
private theorem rd_of_m2IdleInv {rd0 : CrossbarRdState.qtype.interp}
    (hCb : CrossbarRdM2IdleInv rd0) :
    ∃ cMSel t0id t0m t1id t1m rGe rMk dRid dRlast dLen ge0 sr0 ge1 sr1 ge2 sr2 p0a p1a p2a,
      rd0 = mkRdSt (mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5)
        (mkArb4 0#4 0#1 rGe rMk) (mkRdDec dRid dRlast 0#1 dLen)
        (mkRdM 0#3 0#1 0#1 ge0 p0a 0#1 sr0) (mkRdM 0#3 0#1 0#1 ge1 p1a 0#1 sr1)
        (mkRdM 0#3 0#1 0#1 ge2 p2a 0#1 sr2) := by
  let _t0 := qvec2Get qget(rd0.addr.track.threads) ⟨0, by decide⟩
  let _t1 := qvec2Get qget(rd0.addr.track.threads) ⟨1, by decide⟩
  let _m0 := qvec3Get qget(rd0.masters) ⟨0, by decide⟩
  let _m1 := qvec3Get qget(rd0.masters) ⟨1, by decide⟩
  let _m2 := qvec3Get qget(rd0.masters) ⟨2, by decide⟩
  refine ⟨qget(rd0.addr.ctrl.mSelect), qget(_t0.id), qget(_t0.m), qget(_t1.id), qget(_t1.m),
    qget(rd0.rArb.grantEncoded), qget(rd0.rArb.mask), qget(rd0.decerr.rid), qget(rd0.decerr.rlast),
    qget(rd0.decerr.len), qget(_m0.arb.grantEncoded), qget(_m0.ar.sReady),
    qget(_m1.arb.grantEncoded), qget(_m1.ar.sReady), qget(_m2.arb.grantEncoded),
    qget(_m2.ar.sReady), qget(_m0.ar.payload), qget(_m1.ar.payload), qget(_m2.ar.payload), ?_⟩
  rcases hCb with ⟨hcSt, hcSAr, hcMAv, hcDec, hcRc, htCnt, ht0c, ht1c, hrGr, hrGv, hdRv, hMs⟩
  change ((qget(rd0.addr.ctrl), (qget(rd0.addr.track.transCount), qget(rd0.addr.track.threads),
      ()), ()), qget(rd0.rArb), qget(rd0.decerr), qget(rd0.masters), ()) = _
  rw [qvec2_eta_l qget(rd0.addr.track.threads), qvec3_eta_l qget(rd0.masters)]
  have hM : ∀ m : CrossbarRdMasterState.qtype.interp,
      qget(m.tc) = 0#3 ∧ qget(m.arb.grant) = 0#1 ∧ qget(m.arb.grantValid) = 0#1 ∧
      qget(m.ar.mValid) = 0#1 →
      m = mkRdM 0#3 0#1 0#1 qget(m.arb.grantEncoded) qget(m.ar.payload) 0#1 qget(m.ar.sReady) :=
    fun _ ⟨h1, h2, h3, h4⟩ => Prod.ext h1
      (Prod.ext (Prod.ext h2 (Prod.ext h3 rfl)) (Prod.ext (Prod.ext rfl (Prod.ext h4 rfl)) rfl))
  refine Prod.ext (Prod.ext (Prod.ext hcSt (Prod.ext hcSAr (Prod.ext hcMAv
      (Prod.ext rfl (Prod.ext hcDec (Prod.ext hcRc rfl)))))) (Prod.ext (Prod.ext htCnt (Prod.ext ?_
      rfl)) rfl)) (Prod.ext (Prod.ext hrGr (Prod.ext hrGv rfl))
      (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext hdRv rfl))) (Prod.ext ?_ rfl)))
  · rw [show qvec2Get qget(rd0.addr.track.threads) ⟨0, by decide⟩ =
          (_, _, qget((qvec2Get qget(rd0.addr.track.threads) ⟨0, by decide⟩) .count), ()) from rfl,
        show qvec2Get qget(rd0.addr.track.threads) ⟨1, by decide⟩ =
          (_, _, qget((qvec2Get qget(rd0.addr.track.threads) ⟨1, by decide⟩) .count), ()) from rfl,
        ht0c, ht1c]; rfl
  · rw [hM _ (hMs ⟨0, by decide⟩), hM _ (hMs ⟨1, by decide⟩), hM _ (hMs ⟨2, by decide⟩)]; rfl
private noncomputable def stepAxilRdGen {S T : Type} (isM1 : Bool)
    (pOth p2 : AxiMasterRdIn.qtype.interp)
    (slaveStep : AdapterRdState.qtype.interp → S → S × BitVec 1 × AxiLiteR.qtype.interp × T)
    (sAr : AxiSlaveAddrChan.qtype.interp)
    (st : CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) :
    (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) ×
    CrossbarRdOut.qtype.interp × T :=
  let (cb, ad, sl) := st
  let ps := if isM1 then qv3 pOth (adRdToCb ad) p2 else qv3 (adRdToCb ad) pOth p2
  let cbRes := stepCrossbarRdFn cb 0#1 sAr 1#1 (ps, ())
  let slOut := slaveStep ad sl; let idx : Fin 3 := if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let adNext := stepAdRdFn 0#1 (cbAddrToAd (qvec3Get qget(cbRes.2 .mAr.ports) idx))
    (qvec3Get qget(cbRes.2 .mRready) idx) slOut.2.1 slOut.2.2.1 ad
  ((cbRes.1, adNext, slOut.1), cbRes.2, slOut.2.2.2)
private theorem stepAxilRdGen_eq {S T O : Type} (isM1 : Bool)
    (pOth p2 : AxiMasterRdIn.qtype.interp)
    (slaveStep : AdapterRdState.qtype.interp → S → S × BitVec 1 × AxiLiteR.qtype.interp × T)
    (mkO : CrossbarRdOut.qtype.interp → T → O) (sAr : AxiSlaveAddrChan.qtype.interp)
    (f : (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) →
         (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) × O)
    (hf : ∀ st, let r := stepAxilRdGen isM1 pOth p2 slaveStep sAr st; f st = (r.1, mkO r.2.1 r.2.2))
    (cb cb' : CrossbarRdState.qtype.interp) (ad ad' : AdapterRdState.qtype.interp)
    (sl sl' : S) (sr : BitVec 1) (sR : AxiRChan.qtype.interp)
    (ps : QVec AxiAddrChan.qtype.interp 3) (mr : QVec (BitVec 1) 3)
    (mArr : BitVec 1) (mR : AxiLiteR.qtype.interp) (t : T)
    (hCb : stepCrossbarRdFn cb 0#1 sAr 1#1
      (if isM1 then qv3 pOth (adRdToCb ad) p2 else qv3 (adRdToCb ad) pOth p2, ()) =
      (cb', (sr, sR, (ps, ()), mr, ())))
    (hSl : slaveStep ad sl = (sl', mArr, mR, t))
    (hAd : stepAdRdFn 0#1
      (cbAddrToAd (qvec3Get ps (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
      (qvec3Get mr (if isM1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) mArr mR ad = ad') :
    f (cb, ad, sl) = ((cb', ad', sl'), mkO (sr, sR, (ps, ()), mr, ()) t) := by
  rw [hf]; dsimp only [stepAxilRdGen]; rw [hCb, hSl]
  exact congrArg (fun x => ((cb', x, sl'), mkO (sr, sR, (ps, ()), mr, ()) t)) hAd
private theorem axilite_rd_9cycle {S T O : Type} (isM1 : Bool)
    (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
    (sAr : AxiSlaveAddrChan.qtype.interp) (pOth p2 : AxiMasterRdIn.qtype.interp)
    (slaveStep : AdapterRdState.qtype.interp → S → S × BitVec 1 × AxiLiteR.qtype.interp × T)
    (mkO : CrossbarRdOut.qtype.interp → T → O) (outOf : O → CrossbarRdOut.qtype.interp)
    (txnOf : O → T) (hOut : ∀ o t, outOf (mkO o t) = o) (hTxn : ∀ o t, txnOf (mkO o t) = t)
    (fA fI : (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) →
             (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) × O)
    (hfA : ∀ st, let r := stepAxilRdGen isM1 pOth p2 slaveStep sAr st
                 fA st = (r.1, mkO r.2.1 r.2.2))
    (hfI : ∀ st, let r := stepAxilRdGen isM1 pOth p2 slaveStep (qupd(sAr with valid := 0#1)) st
                 fI st = (r.1, mkO r.2.1 r.2.2))
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : S) (t0 t1 t2 t3 t4 t5 t6 t7 t8 : T) (rv : BitVec 32)
    (hCb : CrossbarRdM2IdleInv rd0) (hAd : AdapterRdIdleInv ad0)
    (hVal : qget(sAr.valid) = 1#1) (hLen : qget(sAr.len) = 0#8)
    (hDec : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (qget(sAr.addr).extractLsb' 28 4))).interp =
      (1#1, if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ))
    (hPO : qget(pOth.rvalid) = 0#1) (hP2 : qget(p2.rvalid) = 0#1) :
    let adR (st arR rId rD rRp rL rV arV mRr) := mkAdRd st qget(sAr.id)
      (if st == 1#1 then qget(sAr.addr) else qget(sAr.addr) + burstInc qget(sAr.size))
      (if st == 1#1 then 0#8 else 0xFF#8) qget(sAr.size) arR rId rD rRp rL rV
      qget(sAr.addr) qget(sAr.prot) arV mRr
    (∃ a r, slaveStep ad0 s0 = (s1, a, r, t0)) → (∃ a r, slaveStep ad0 s1 = (s2, a, r, t1)) →
    (∃ a r, slaveStep ad0 s2 = (s3, a, r, t2)) → (∃ a r, slaveStep ad0 s3 = (s4, a, r, t3)) →
    (∃ r, slaveStep (adR 1#1 0#1 qget(ad0.sR.rid) qget(ad0.sR.rdata) qget(ad0.sR.rresp)
      qget(ad0.sR.rlast) 0#1 1#1 0#1) s4 = (s5, 1#1, r, t4)) →
    (∃ a r, slaveStep (adR 1#1 0#1 qget(ad0.sR.rid) qget(ad0.sR.rdata) qget(ad0.sR.rresp)
      qget(ad0.sR.rlast) 0#1 0#1 0#1) s5 = (s6, a, r, t5)) →
    (∃ a, slaveStep (adR 1#1 0#1 qget(ad0.sR.rid) qget(ad0.sR.rdata) qget(ad0.sR.rresp)
      qget(ad0.sR.rlast) 0#1 0#1 1#1) s6 = (s7, a, (rv, 0#2, 1#1, ()), t6)) →
    (∃ a r, slaveStep (adR 0#1 1#1 qget(sAr.id) rv 0#2 1#1 1#1 0#1 0#1) s7 = (s8, a, r, t7)) →
    (∃ a r, slaveStep (adR 0#1 1#1 qget(sAr.id) rv 0#2 1#1 1#1 0#1 0#1) s8 = (s9, a, r, t8)) →
    ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 :
        (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) × O),
    c0 = fA (rd0, ad0, s0) → c1 = fA c0.1 → c2 = fA c1.1 → c3 = fA c2.1 →
    c4 = fI c3.1 → c5 = fI c4.1 → c6 = fI c5.1 → c7 = fI c6.1 → c8 = fI c7.1 →
    txnOf c0.2 = t0 ∧ txnOf c1.2 = t1 ∧ txnOf c2.2 = t2 ∧ txnOf c3.2 = t3 ∧ txnOf c4.2 = t4 ∧
    txnOf c5.2 = t5 ∧ txnOf c6.2 = t6 ∧ txnOf c7.2 = t7 ∧ txnOf c8.2 = t8 ∧
    qget((outOf c3.2) .sArready) = 1#1 ∧
    qget(c3.1.2.1 .mAr.valid) = 1#1 ∧ qget(c3.1.2.1 .mAr.addr) = qget(sAr.addr) ∧
    c3.1.2.2 = s4 ∧ qget(c5.1.2.1 .mRready) = 1#1 ∧ c5.1.2.2 = s6 ∧
    qget((outOf c8.2) .sR.valid) = 1#1 ∧ qget((outOf c8.2) .sR.data) = rv ∧
    qget((outOf c8.2) .sR.resp) = 0#2 ∧ qget((outOf c8.2) .sR.last) = 1#1 ∧
    qget((outOf c8.2) .sR.id) = qget(sAr.id) ∧ c8.1.2.2 = s9 ∧
    CrossbarRdM2IdleInv c8.1.1 ∧ AdapterRdIdleInv c8.1.2.1 ∧ AdapterRdMRreadyInv c8.1.2.1 := by
  intro adR hS0 hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 c0 c1 c2 c3 c4 c5 c6 c7 c8
    ec0 ec1 ec2 ec3 ec4 ec5 ec6 ec7 ec8
  obtain ⟨cMSel, t0id, t0m, t1id, t1m, rGe, rMk, dRid, dRlast, dLen,
    ge0, sr0, ge1, sr1, ge2, sr2, p0a, p1a, p2a, hRd0⟩ := rd_of_m2IdleInv hCb
  rcases ad0 with ⟨aSt, id0, addr0, b0, bSz0, arR0, ⟨rId0, rD0, rRp0, rL0, rV0, ⟨⟩⟩,
                   ⟨arA0, arP0, arV0, ⟨⟩⟩, mRr0, ⟨⟩⟩
  rcases sAr with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases hAd with ⟨haSt, harR0, hrV0, harV0, hmRr0⟩
  dsimp only [QPath.get, QPath.plug, QType.structGetAt] at haSt harR0 hrV0 harV0 hmRr0 hVal hLen
  subst haSt harR0 hrV0 harV0 hmRr0 hVal hLen
  let sA : AxiSlaveAddrChan.qtype.interp := (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 1#1, ())
  let sI : AxiSlaveAddrChan.qtype.interp := (aId, aAddr, 0#8, aSz, aB, aL, aC, aP, aQ, aU, 0#1, ())
  have hSI : qupd(sA with valid := 0#1) = sI := rfl
  have hfI' : ∀ st, let r := stepAxilRdGen isM1 pOth p2 slaveStep sI st
      fI st = (r.1, mkO r.2.1 r.2.2) := fun st => by rw [← hSI]; exact hfI st
  let aN := aAddr + burstInc aSz
  let adA := mkAdRd 0#1 id0 addr0 b0 bSz0 1#1 rId0 rD0 rRp0 rL0 0#1 arA0 arP0 0#1 0#1
  let adB := mkAdRd 1#1 aId aAddr 0#8 aSz 0#1 rId0 rD0 rRp0 rL0 0#1 aAddr aP 1#1 0#1
  let adC := mkAdRd 1#1 aId aAddr 0#8 aSz 0#1 rId0 rD0 rRp0 rL0 0#1 aAddr aP 0#1 0#1
  let adD := mkAdRd 1#1 aId aAddr 0#8 aSz 0#1 rId0 rD0 rRp0 rL0 0#1 aAddr aP 0#1 1#1
  let adE := mkAdRd 0#1 aId aN 0xFF#8 aSz 1#1 aId rv 0#2 1#1 1#1 aAddr aP 0#1 0#1
  let adF := mkAdRd 0#1 aId aN 0xFF#8 aSz 1#1 aId rv 0#2 1#1 0#1 aAddr aP 0#1 0#1
  obtain ⟨hCb0, hCb1, hCb2, hCb3, hCb4, hCb7, hCb8⟩ :=
    cbRd_phases isM1 aId aL aU t0id t1id ge0 ge1 ge2 sr0 sr1 sr2 aAddr cMSel t0m t1m hDec rGe rMk
      dRid dRlast dLen p0a p1a p2a aSz aB aC aQ aP pOth p2 hPO hP2
  obtain ⟨mA0, mR0, hs0⟩ := hS0; obtain ⟨mA1, mR1, hs1⟩ := hS1; obtain ⟨mA2, mR2, hs2⟩ := hS2
  obtain ⟨mA3, mR3, hs3⟩ := hS3; obtain ⟨mR4, hs4⟩ := hS4; obtain ⟨mA5, mR5, hs5⟩ := hS5
  obtain ⟨mA6, hs6⟩ := hS6; obtain ⟨mA7, mR7, hs7⟩ := hS7; obtain ⟨mA8, mR8, hs8⟩ := hS8
  have hAd1 := fun {sA' : AxiAdapterAddrChan.qtype.interp} {sR mA mR} (h : qget(sA'.valid) = 0#1) =>
    adapterRd_steps.1 id0 addr0 b0 bSz0 (rId0, rD0, rRp0, rL0, 0#1, ()) arA0 arP0 sA' sR mA mR h rfl
  obtain ⟨_, h0, _⟩ := hCb0 (adRdToCb adA) rfl; obtain ⟨_, h1, _⟩ := hCb1 (adRdToCb adA) rfl
  obtain ⟨_, h2, _⟩ := hCb2 (adRdToCb adA) rfl; obtain ⟨_, h3, _⟩ := hCb3 (adRdToCb adA) rfl rfl
  obtain ⟨_, h4, _⟩ := hCb4 (mkAddrPay sA aId) (adRdToCb adB) rfl
  obtain ⟨_, h5, _⟩ := hCb4 (mkAddrPay sI aId) (adRdToCb adC) rfl
  obtain ⟨_, h6, _⟩ := hCb4 (mkAddrPay sI aId) (adRdToCb adD) rfl
  obtain ⟨_, h7, _⟩ := hCb7 (adRdToCb adE) rfl rfl
  have h8 := hCb8 (adRdToCb adE) rfl rfl rfl
  let gEq := stepAxilRdGen_eq isM1 pOth p2 slaveStep mkO
  have hc0 := ec0.trans ((congrArg fA (congrArg (fun x => (x, adA, s0)) hRd0)).trans
    (gEq _ fA hfA _ _ adA adA s0 s1 _ _ _ _ mA0 mR0 t0 h0 hs0 (hAd1 (by cases isM1 <;> rfl))))
  have hc1 := ec1.trans (step_chain fA hc0
    (gEq _ fA hfA _ _ adA adA s1 s2 _ _ _ _ mA1 mR1 t1 h1 hs1 (hAd1 (by cases isM1 <;> rfl))))
  have hc2 := ec2.trans (step_chain fA hc1
    (gEq _ fA hfA _ _ adA adA s2 s3 _ _ _ _ mA2 mR2 t2 h2 hs2 (hAd1 (by cases isM1 <;> rfl))))
  have hc3 := ec3.trans (step_chain fA hc2 (gEq _ fA hfA _ _ adA adB s3 s4 _ _ _ _ mA3 mR3 t3 h3
    hs3 (by cases isM1 <;> exact adapterRd_steps.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)))
  have hc4 := ec4.trans (step_chain fI hc3 (gEq _ fI hfI' _ _ adB adC s4 s5 _ _ _ _ 1#1 mR4 t4 h4
    hs4 (adapterRd_steps.2.2.1 _ _ _ _ _ _ _ _ rfl)))
  have hc5 := ec5.trans (step_chain fI hc4 (gEq _ fI hfI' _ _ adC adD s5 s6 _ _ _ _ mA5 mR5 t5 h5
    hs5 (adapterRd_steps.2.2.2.1 _ _ _ _ _ _ _ _ _ rfl)))
  have hc6 := ec6.trans (step_chain fI hc5 (gEq _ fI hfI' _ _ adD adE s6 s7 _ _ _ _ mA6
    (rv, 0#2, 1#1, ()) t6 h6 hs6 (adapterRd_steps.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ rfl)))
  have hc7 := ec7.trans (step_chain fI hc6 (gEq _ fI hfI' _ _ adE adE s7 s8 _ _ _ _ mA7 mR7 t7 h7
    hs7 (by cases isM1 <;>
      exact adapterRd_steps.2.2.2.2.2 aId aN 0xFF#8 aSz rv 0#2 aAddr aP _ _ _ _ rfl)))
  have hc8 := ec8.trans (step_chain fI hc7 (gEq _ fI hfI' _ _ adE adF s8 s9 _ _ _ _ mA8 mR8 t8 h8
    hs8 (by cases isM1 <;>
      exact adapterRd_steps.2.2.2.2.2 aId aN 0xFF#8 aSz rv 0#2 aAddr aP _ _ _ _ rfl)))
  have hAdIdle : AdapterRdIdleInv adF := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hT : ∀ {st o t} {c : (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) × O},
      c = (st, mkO o t) → txnOf c.2 = t := fun h => (congrArg (txnOf ∘ Prod.snd) h).trans (hTxn _ _)
  have hO : ∀ {st} {o : CrossbarRdOut.qtype.interp} {t}
      {c : (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) × O},
      c = (st, mkO o t) → outOf c.2 = o := fun h => (congrArg (outOf ∘ Prod.snd) h).trans (hOut _ _)
  have h3o := hO hc3; have h3a := congrArg (fun x => (x.1.2.1 : AdapterRdState.qtype.interp)) hc3
  have h5a := congrArg (fun x => (x.1.2.1 : AdapterRdState.qtype.interp)) hc5; have h8o := hO hc8
  have h8c := congrArg (fun x => x.1.1) hc8
  have h8a := congrArg (fun x => (x.1.2.1 : AdapterRdState.qtype.interp)) hc8
  have cO := fun {β} (f : CrossbarRdOut.qtype.interp → β) {x y} (h : x = y) => congrArg f h
  have cA := fun {β} (f : AdapterRdState.qtype.interp → β) {x y} (h : x = y) => congrArg f h
  exact ⟨hT hc0, hT hc1, hT hc2, hT hc3, hT hc4, hT hc5, hT hc6, hT hc7, hT hc8,
    cO (fun _x => qget(_x.sArready)) h3o, cA (fun _x => qget(_x.mAr.valid)) h3a,
    cA (fun _x => qget(_x.mAr.addr)) h3a, congrArg (fun x => x.1.2.2) hc3,
    cA (fun _x => qget(_x.mRready)) h5a, congrArg (fun x => x.1.2.2) hc5,
    cO (fun _x => qget(_x.sR.valid)) h8o, cO (fun _x => qget(_x.sR.data)) h8o,
    cO (fun _x => qget(_x.sR.resp)) h8o, cO (fun _x => qget(_x.sR.last)) h8o,
    cO (fun _x => qget(_x.sR.id)) h8o, congrArg (fun x => x.1.2.2) hc8,
    h8c ▸ rd_m2IdleInv_mk _ _ _ _ _ _ _ _ _, h8a ▸ hAdIdle, h8a ▸ hAdIdle.to_mRreadyInv⟩
/-- **Exact 9-Cycle M0 (`p_axi_*`) AXI4-Lite Read Round-Trip (`<= std3`):** Cycle 3 accepts AR &
asserts `mAr`, Cycle 5 asserts `mRready` & returns `readResp`, Cycle 8 returns `sR`. -/
public theorem qAxiCrossbar_m0_axilite_read_roundtrip
    (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
    (ext0 : ExtSocPeriphsState) (sAr : AxiSlaveAddrChan.qtype.interp)
    (p1 p2 : AxiMasterRdIn.qtype.interp) (hCb : CrossbarRdM2IdleInv rd0)
    (hAd : AdapterRdIdleInv ad0)
    (hExt : ext0.awPending = false ∧ ext0.wPending = false ∧ ext0.bValid = 0#1 ∧ ext0.rValid = 0#1)
    (hVal : qget(sAr.valid) = 1#1) (hLen : qget(sAr.len) = 0#8) (hM0 : InM0Addr qget(sAr.addr))
    (hP1 : qget(p1.rvalid) = 0#1) (hP2 : qget(p2.rvalid) = 0#1) :
    let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
    let c0 := stepM0RdSys p1 p2 sAr (rd0, ad0, ext0); let c1 := stepM0RdSys p1 p2 sAr c0.1
    let c2 := stepM0RdSys p1 p2 sAr c1.1; let c3 := stepM0RdSys p1 p2 sAr c2.1
    let c4 := stepM0RdSys p1 p2 sI  c3.1; let c5 := stepM0RdSys p1 p2 sI  c4.1
    let c6 := stepM0RdSys p1 p2 sI  c5.1; let c7 := stepM0RdSys p1 p2 sI  c6.1
    let c8 := stepM0RdSys p1 p2 sI  c7.1; let rv := ext0.readResp ext0.regs qget(sAr.addr)
    qget(c3.2 .sArready) = 1#1 ∧ qget(c3.1.2.1 .mAr.valid) = 1#1 ∧
    qget(c3.1.2.1 .mAr.addr) = qget(sAr.addr) ∧ qget((c3.1.2.2.pAxiRsp) .arready) = 1#1 ∧
    qget(c5.1.2.1 .mRready) = 1#1 ∧ qget((c5.1.2.2.pAxiRsp) .r.valid) = 1#1 ∧
    qget((c5.1.2.2.pAxiRsp) .r.data) = rv ∧ qget(c8.2 .sR.valid) = 1#1 ∧
    qget(c8.2 .sR.data) = rv ∧ qget(c8.2 .sR.resp) = AxiResp.okay.toQ ∧
    qget(c8.2 .sR.last) = 1#1 ∧ qget(c8.2 .sR.id) = qget(sAr.id) ∧
    c8.1.2.2.regs = ext0.regs ∧ c8.1.2.2.rValid = 0#1 ∧
    c8.1.2.2.m0Log = MmioEvent.read qget(sAr.addr) rv 32 :: ext0.m0Log ∧
    CrossbarRdM2IdleInv c8.1.1 ∧ AdapterRdIdleInv c8.1.2.1 ∧ AdapterRdMRreadyInv c8.1.2.1 := by
  dsimp only; let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
  let aAddr := qget(sAr.addr); let rv := ext0.readResp ext0.regs aAddr
  generalize hk0 : stepM0RdSys p1 p2 sAr (rd0, ad0, ext0) = k0
  generalize hk1 : stepM0RdSys p1 p2 sAr k0.1 = k1; generalize hk2 : stepM0RdSys p1 p2 sAr k1.1 = k2
  generalize hk3 : stepM0RdSys p1 p2 sAr k2.1 = k3; generalize hk4 : stepM0RdSys p1 p2 sI k3.1 = k4
  generalize hk5 : stepM0RdSys p1 p2 sI k4.1 = k5; generalize hk6 : stepM0RdSys p1 p2 sI k5.1 = k6
  generalize hk7 : stepM0RdSys p1 p2 sI k6.1 = k7; generalize hk8 : stepM0RdSys p1 p2 sI k7.1 = k8
  let ext1 : ExtSocPeriphsState :=
    { ext0 with rValid := 1#1, rData := rv, m0Log := MmioEvent.read aAddr rv 32 :: ext0.m0Log }
  let ext2 : ExtSocPeriphsState := { ext1 with rValid := 0#1 }
  obtain ⟨hE0, hEAr, _, _⟩ := (extStep_m0_cases ext0).1 hExt.1 hExt.2.1 hExt.2.2.1 hExt.2.2.2
  obtain ⟨hE1Hold, hE1Clr⟩ := (extStep_m0_cases ext1).2.1 hExt.1 hExt.2.1 hExt.2.2.1 rfl
  obtain ⟨hE2Idle, _, _, _⟩ := (extStep_m0_cases ext2).1 hExt.1 hExt.2.1 hExt.2.2.1 rfl
  have hArRdy : qget((ext0.pAxiRsp) .arready) = 1#1 := by
    dsimp only [ExtSocPeriphsState.pAxiRsp, QPath.get, QType.structGetAt]; rw [hExt.2.2.2]; rfl
  let slStep := fun (ad : AdapterRdState.qtype.interp) (e : ExtSocPeriphsState) =>
    (e.step (m0RdCmd ad), qget((e.pAxiRsp) .arready), qget((e.pAxiRsp) .r), ())
  have hAd0Idle : m0RdCmd ad0 = mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 qget(ad0.mAr.addr) 0#1 := by
    dsimp only [m0RdCmd, mkExtCmd]; rw [hAd.2.2.2.1, hAd.2.2.2.2]
  have h0 : ∃ a r, slStep ad0 ext0 = (ext0, a, r, ()) :=
    ⟨_, _, by dsimp only [slStep]; rw [hAd0Idle, hE0]⟩
  have h2i : ∃ a r, (ext2.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 aAddr 0#1),
      qget((ext2.pAxiRsp) .arready), qget((ext2.pAxiRsp) .r), ()) = (ext2, a, r, ()) := by
    rw [hE2Idle]; exact ⟨_, _, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h3rdy, h3v, h3a, h3s, h5r, h5s,
      h8v, h8d, h8rp, h8l, h8id, h8s, h8cb, h8ad, h8mr⟩ :=
    axilite_rd_9cycle false rd0 ad0 sAr p1 p2 slStep
      (fun o (_ : Unit) => o) id (fun _ => ()) (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM0RdSys p1 p2 sAr) (stepM0RdSys p1 p2 sI) (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)
      ext0 ext0 ext0 ext0 ext0 ext1 ext1 ext2 ext2 ext2 () () () () () () () () () rv
      hCb hAd hVal hLen (m0_top4_dec aAddr hM0) hP1 hP2 h0 h0 h0 h0
      (by change ∃ r, (ext0.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 1#1 aAddr 0#1),
            qget((ext0.pAxiRsp) .arready), qget((ext0.pAxiRsp) .r), ()) = _
          rw [hArRdy, hEAr]; exact ⟨_, rfl⟩)
      (by change ∃ a r, (ext1.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 aAddr 0#1), _, _, ()) = _
          rw [hE1Hold]; exact ⟨_, _, rfl⟩)
      (by have hr : qget((ext1.pAxiRsp) .r) = (rv, 0#2, 1#1, ()) := rfl
          change ∃ a, (ext1.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 aAddr 1#1), _,
            qget((ext1.pAxiRsp) .r), ()) = _; rw [hr, hE1Clr]; exact ⟨_, rfl⟩)
      h2i h2i k0 k1 k2 k3 k4 k5 k6 k7 k8
      hk0.symm hk1.symm hk2.symm hk3.symm hk4.symm hk5.symm hk6.symm hk7.symm hk8.symm
  exact ⟨h3rdy, h3v, h3a,
    (congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .arready)) h3s).trans hArRdy, h5r,
    congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .r.valid)) h5s,
    congrArg (fun e : ExtSocPeriphsState => qget((e.pAxiRsp) .r.data)) h5s,
    h8v, h8d, h8rp, h8l, h8id, (congrArg ExtSocPeriphsState.regs h8s).trans rfl,
    congrArg ExtSocPeriphsState.rValid h8s, congrArg ExtSocPeriphsState.m0Log h8s, h8cb, h8ad, h8mr⟩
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
  have hM : ∀ m : CrossbarWrMasterState.qtype.interp,
      qget(m.own.transCount) = 0#3 ∧ qget(m.own.wSelectNew) = 1#1 ∧
      qget(m.own.wSelectValid) = 0#1 ∧ qget(m.arb.grant) = 0#1 ∧
      qget(m.arb.grantValid) = 0#1 ∧ qget(m.aw.mValid) = 0#1 ∧
      qget(m.w.main.valid) = 0#1 ∧ qget(m.w.temp.valid) = 0#1 →
      m = mkWrM 0#3 1#1 qget(m.own.wSelect) 0#1 0#1 0#1 qget(m.arb.grantEncoded)
        qget(m.aw.payload) 0#1 qget(m.aw.sReady) qget(m.w.main.payload) 0#1 qget(m.w.sReady)
        qget(m.w.temp.payload) 0#1 := fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    Prod.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext rfl (Prod.ext h3 rfl))))
      (Prod.ext (Prod.ext h4 (Prod.ext h5 rfl)) (Prod.ext (Prod.ext rfl (Prod.ext h6 rfl))
        (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext h7 rfl))
          (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext h8 rfl)) rfl))) rfl)))
  refine Prod.ext (Prod.ext (Prod.ext hcSt (Prod.ext hcSAr (Prod.ext hcMAv
      (Prod.ext rfl (Prod.ext hcDec (Prod.ext hcRc rfl)))))) (Prod.ext (Prod.ext htCnt (Prod.ext ?_
      rfl)) rfl)) (Prod.ext hmWc (Prod.ext (Prod.ext hbGr (Prod.ext hbGv rfl))
      (Prod.ext (Prod.ext rfl (Prod.ext hs0Wd (Prod.ext hs0Wv (Prod.ext rfl (Prod.ext hs0Bv rfl)))))
      (Prod.ext ?_ rfl))))
  · rw [show qvec2Get qget(wr0.addr.track.threads) ⟨0, by decide⟩ =
          (_, _, qget((qvec2Get qget(wr0.addr.track.threads) ⟨0, by decide⟩) .count), ()) from rfl,
        show qvec2Get qget(wr0.addr.track.threads) ⟨1, by decide⟩ =
          (_, _, qget((qvec2Get qget(wr0.addr.track.threads) ⟨1, by decide⟩) .count), ()) from rfl,
        ht0c, ht1c]; rfl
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
private theorem stepAxilWrGen_eq {S T O : Type} (isM1 : Bool)
    (pOth p2 : AxiMasterWrIn.qtype.interp)
    (slaveStep :
      AdapterWrState.qtype.interp → S → S × BitVec 1 × BitVec 1 × AxiLiteB.qtype.interp × T)
    (mkO : CrossbarWrOut.qtype.interp → T → O)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (f : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) →
         (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O)
    (hf : ∀ st, let r := stepAxilWrGen isM1 pOth p2 slaveStep sAw sW st
                f st = (r.1, mkO r.2.1 r.2.2))
    (cb cb' : CrossbarWrState.qtype.interp) (ad ad' : AdapterWrState.qtype.interp)
    (sl sl' : S) (awr wr : BitVec 1) (sB : AxiBChan.qtype.interp)
    (aps : QVec AxiAddrChan.qtype.interp 3) (wps : QVec AxiWChan.qtype.interp 3)
    (br : QVec (BitVec 1) 3) (mAwr mWr : BitVec 1) (mB : AxiLiteB.qtype.interp) (t : T)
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
    adapterWr_steps.1 id0 addr0 b0 bSz0 bA0 fX bid0 br0 awA0 awP0 wD0 wS0 sA' sW' sB mA mW mB h
  have hAdB := fun {sA' : AxiAdapterAddrChan.qtype.interp} {sW' mA mW mB fX sB}
      (h : qget(sA'.valid) = 0#1) =>
    adapterWr_steps.2.2.2.2.2.2.2 aId aN aSz fX 0#2 aAddr aP wData wStrb sA' sW' mA mW mB sB h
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
     (by cases isM1 <;> exact wr_m2IdleInv_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _),
     h0, h1, h2, h3, h4, h5c, h5d, h6e, h7f, h8g⟩
  let gEq := stepAxilWrGen_eq isM1 pOth p2 slaveStep mkO
  have hc0 := ec0.trans ((congrArg fA (congrArg (fun x => (x, adA, s0)) hWr0)).trans
    (gEq _ _ fA hfA _ _ adA adA1 s0 s1 _ _ _ _ _ _ mA0 mW0 mB0 t0 h0 hs0
      (hAd1 (by cases isM1 <;> rfl))))
  have hc1 := ec1.trans (step_chain fA hc0
    (gEq _ _ fA hfA _ _ adA1 adA1 s1 s2 _ _ _ _ _ _ mA1 mW1 mB1 t1 h1 hs1
      (hAd1 (by cases isM1 <;> rfl))))
  have hc2 := ec2.trans (step_chain fA hc1
    (gEq _ _ fA hfA _ _ adA1 adA1 s2 s3 _ _ _ _ _ _ mA2 mW2 mB2 t2 h2 hs2
      (hAd1 (by cases isM1 <;> rfl))))
  have hc3 := ec3.trans (step_chain fA hc2 (gEq _ _ fA hfA _ _ adA1 adB s3 s4 _ _ _ _ _ _
    mA3 mW3 mB3 t3 h3 hs3
    (by cases isM1 <;> exact adapterWr_steps.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
  have hc4 := ec4.trans (step_chain fI hc3 (gEq _ _ fI hfI' _ _ adB adC s4 s5 _ _ _ _ _ _
    (if isM1 then 0#1 else 1#1) mW4 mB4 t4 h4 hs4
    (by cases isM1 <;> exact adapterWr_steps.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
  have hc4_1 := congrArg (fun x => x.1.1) hc4
  have hT : ∀ {st o t} {c : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O},
      c = (st, mkO o t) → txnOf c.2 = t := fun h => (congrArg (txnOf ∘ Prod.snd) h).trans (hTxn _ _)
  have hO : ∀ {st} {o : CrossbarWrOut.qtype.interp} {t}
      {c : (CrossbarWrState.qtype.interp × AdapterWrState.qtype.interp × S) × O},
      c = (st, mkO o t) → outOf c.2 = o := fun h => (congrArg (outOf ∘ Prod.snd) h).trans (hOut _ _)
  have hMid : txnOf c5.2 = t5 ∧ (isM1 = true → txnOf cm.2 = t5b) ∧
      cm.1 = ((c4.1).1, adE, s6) := by
    cases isM1
    · dsimp only [Bool.false_eq_true, ↓reduceIte] at hS5 hfA hfI' ecm
      obtain ⟨mA5, mB5, hs5⟩ := hS5
      have hc5 := ec5.trans (step_chain fI hc4
        (stepAxilWrGen_eq false pOth p2 slaveStep mkO _ _ fI hfI' _ _ adC adE s5 s6 _ _ _ _ _ _
          mA5 1#1 mB5 t5 h5c hs5 (adapterWr_steps.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
      exact ⟨hT hc5, (fun h => by cases h), by rw [ecm, hc5, hc4_1]; rfl⟩
    · dsimp only [↓reduceIte] at hS5 hfA hfI' ecm
      obtain ⟨mB5, hs5⟩ := hS5; obtain ⟨mA5b, mW5b, mB5b, hs5b⟩ := hS5b rfl
      have hc5 := ec5.trans (step_chain fI hc4
        (stepAxilWrGen_eq true pOth p2 slaveStep mkO _ _ fI hfI' _ _ adC adD0 s5 s5b _ _ _ _ _ _
          1#1 1#1 mB5 t5 h5c hs5 (adapterWr_steps.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _)))
      have hcm := ecm.trans (step_chain fI hc5
        (stepAxilWrGen_eq true pOth p2 slaveStep mkO _ _ fI hfI' _ _ adD0 adE s5b s6 _ _ _ _ _ _
          mA5b mW5b mB5b t5b h5d hs5b
          (adapterWr_steps.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
      exact ⟨hT hc5, (fun _ => hT hcm), by rw [hcm, hc4_1]⟩
  have hCm1 := hMid.2.2.trans (congrArg (fun x => (x, adE, s6)) hc4_1)
  have hcb0 := ecb0.trans ((congrArg fI hCm1).trans
    (stepAxilWrGen_eq isM1 pOth p2 slaveStep mkO _ _ fI hfI' _ _ adE adF s6 s7 _ _ _ _ _ _ mA6 mW6
      (0#2, 1#1, ()) t6 h6e hs6 (adapterWr_steps.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
  have hcb1 := ecb1.trans (step_chain fI hcb0
    (stepAxilWrGen_eq isM1 pOth p2 slaveStep mkO _ _ fI hfI' _ _ adF adG s7 s8 _ _ _ _ _ _
      mA7 mW7 mB7 t7 h7f hs7 (by cases isM1 <;> exact hAdB rfl)))
  have hcb2 := ecb2.trans (step_chain fI hcb1
    (stepAxilWrGen_eq isM1 pOth p2 slaveStep mkO _ _ fI hfI' _ _ adG adH s8 s9 _ _ _ _ _ _
      mA8 mW8 mB8 t8 h8g hs8 (by cases isM1 <;> exact hAdB rfl)))
  have hAdIdle : AdapterWrIdleInv adH := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h3o := hO hc3; have h3a := congrArg (fun x => (x.1.2.1 : AdapterWrState.qtype.interp)) hc3
  have h4a := congrArg (fun x => (x.1.2.1 : AdapterWrState.qtype.interp)) hc4
  have hma := congrArg (fun x => (x.2.1 : AdapterWrState.qtype.interp)) hCm1
  have hbo := hO hcb2; have hbc := congrArg (fun x => x.1.1) hcb2
  have hba := congrArg (fun x => (x.1.2.1 : AdapterWrState.qtype.interp)) hcb2
  have hCbIdle : CrossbarWrM2IdleInv cb2.1.1 := hbc ▸ hSt7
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
    congrArg (fun x => x.1.2.2) hcb2, hCbIdle,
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
  let slStep := fun (ad : AdapterWrState.qtype.interp) (e : ExtSocPeriphsState) =>
    (e.step (m0WrCmd ad), qget((e.pAxiRsp) .awready), qget((e.pAxiRsp) .wready),
     qget((e.pAxiRsp) .b), ())
  have hIdleAd : ∀ (ad : AdapterWrState.qtype.interp), qget(ad.mAw.valid) = 0#1 →
      qget(ad.mW.valid) = 0#1 → ∃ a w b, slStep ad ext0 = (ext0, a, w, b, ()) := fun ad h1 h2 =>
    ⟨_, _, _, by
      have hCmd : m0WrCmd ad = mkExtCmd 0#1 qget(ad.mAw.addr) 0#1 qget(ad.mW.data) qget(ad.mW.strb)
          qget(ad.mBready) 0#1 0#32 0#1 := by dsimp only [m0WrCmd, mkExtCmd]; rw [h1, h2]
      dsimp only [slStep]; rw [hCmd, hE0Idle]⟩
  have hId3 : ∀ (ad : AdapterWrState.qtype.interp), qget(ad.mAw) = qget(ad0.mAw) →
      qget(ad.mW) = qget(ad0.mW) → qget(ad.mBready) = 0#1 →
      ∃ a w b, slStep ad ext0 = (ext0, a, w, b, ()) := fun ad hA hW _ =>
    hIdleAd ad ((congrArg (fun x : AxiLiteAddr.qtype.interp => qget(x.valid)) hA).trans
      hAd.2.2.2.2.1) ((congrArg (fun x : AxiLiteW.qtype.interp => qget(x.valid)) hW).trans
      hAd.2.2.2.2.2.1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h3aw, h3w, h3v, h3a, h3s,
      h4v, h4d, h4st, h4s, h5b, h5s, h8v, h8rp, h8id, h8s, h8cb, h8ad, h8ar⟩ :=
    axilite_wr_engine false wr0 ad0 sAw sW p1 p2 slStep
      (fun o (_ : Unit) => o) id (fun _ => ()) (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM0WrSys p1 p2 sAw sW) (stepM0WrSys p1 p2 sAwI sWI)
      (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)
      ext0 ext0 ext0 ext0 ext0 ext1 ext1 ext2 ext3 ext3 ext3 () () () () () () () () () ()
      hCb hAd hAwV hLen hWV hWL (m0_top4_dec aAddr hM0) hP1 hP2
      (hIdleAd ad0 hAd.2.2.2.2.1 hAd.2.2.2.2.2.1) hId3 hId3 hId3
      (by change ∃ w b, (ext0.step (mkExtCmd 1#1 aAddr 0#1 qget(ad0.mW.data)
            qget(ad0.mW.strb) 0#1 0#1 0#32 0#1), qget((ext0.pAxiRsp) .awready), _, _, ()) =
            (ext1, 1#1, w, b, ()); rw [hAwRdy0, hE0Aw]; exact ⟨_, _, rfl⟩)
      (by intro _; change ∃ a b, (ext1.step (mkExtCmd 0#1 aAddr 1#1 wData wStrb 0#1 0#1 0#32 0#1),
            _, qget((ext1.pAxiRsp) .wready), _, ()) = (ext2, a, 1#1, b, _)
          rw [hWRdy1, hE1W]; exact ⟨_, _, rfl⟩)
      (fun h => by cases h)
      (by have hb : qget((ext2.pAxiRsp) .b) = (0#2, 1#1, ()) := rfl
          change ∃ a w, (ext2.step (mkExtCmd 0#1 aAddr 0#1 wData wStrb 1#1 0#1 0#32 0#1),
            _, _, qget((ext2.pAxiRsp) .b), ()) = (ext3, a, w, (0#2, 1#1, ()), ())
          rw [hb, hE2B]; exact ⟨_, _, rfl⟩)
      (fun _ => by
        intro _
        have h3 : ∃ a w b, (ext3.step (mkExtCmd 0#1 aAddr 0#1 wData wStrb 0#1 0#1 0#32 0#1),
            qget((ext3.pAxiRsp) .awready), qget((ext3.pAxiRsp) .wready), qget((ext3.pAxiRsp) .b),
            ()) = (ext3, a, w, b, ()) := by rw [hE3Idle]; exact ⟨_, _, _, rfl⟩
        exact ⟨fun _ => h3, fun _ => h3⟩)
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
  have hBrIdleStep : ∀ (br : CsrBridgeState) (arA : BitVec 30), CsrBridgeIdleInv br →
      let o := stepCsrBr br (mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 arA 0#4 0#32) datR
      CsrBridgeIdleInv o.next ∧ o.txn.we = 0#1 := by
    intro ⟨st, lr, a0, a1, c0', c1'⟩ arA ⟨h1, h2, h3⟩; subst h1 h2 h3
    obtain ⟨hn1, hn2, hn3, _, _, _, _, _, hwe⟩ :=
      csrBridge_m1_steps.1 lr a0 a1 0#1 0#30 arA 0#4 0#32 datR
    exact ⟨⟨hn1, hn2, hn3⟩, hwe⟩
  let bIdle0 := mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 (qget(ad0.mAr.addr).extractLsb' 2 30) 0#4 0#32
  let bIdleA := mkCsrBus 0#1 0#1 0#1 0#1 0#1 0#30 a30 0#4 0#32
  let o0 := stepCsrBr br0 bIdle0 datR; let o1 := stepCsrBr o0.next bIdle0 datR
  let o2 := stepCsrBr o1.next bIdle0 datR; let o3 := stepCsrBr o2.next bIdle0 datR
  obtain ⟨hBr1, hWe0⟩ := hBrIdleStep br0 _ hBr; obtain ⟨hBr2, hWe1⟩ := hBrIdleStep o0.next _ hBr1
  obtain ⟨hBr3, hWe2⟩ := hBrIdleStep o1.next _ hBr2
  obtain ⟨hBr4, hWe3⟩ := hBrIdleStep o2.next _ hBr3
  have hAd0Bus : mkCsrBus 0#1 0#1 0#1 qget(ad0.mAr.valid) qget(ad0.mRready) 0#30
      (qget(ad0.mAr.addr).extractLsb' 2 30) 0#4 0#32 = bIdle0 := by
    dsimp only [bIdle0, mkCsrBus]; rw [hAd.2.2.2.1, hAd.2.2.2.2]
  have hBr4Mk : o3.next = mkBrSt .idle o3.next.lastWasRead o3.next.awSel o3.next.arSel 0#8 0#8 := by
    rcases hO : o3.next with ⟨st, lr, a0, a1, wc, rc⟩
    rw [hO] at hBr4; rcases hBr4 with ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3; subst h1 h2 h3; rfl
  let lr4 := o3.next.lastWasRead
  let o4 := stepCsrBr o3.next (mkCsrBus 0#1 0#1 0#1 1#1 0#1 0#30 a30 0#4 0#32) datR
  obtain ⟨hB4N, hB4Ar, _, hWe4, _⟩ : o4.next = mkBrSt .readRsp lr4 0#1 1#1 0#8 1#8 ∧
      o4.rsp.arReady = 1#1 ∧ o4.rsp.rValid = 0#1 ∧ o4.txn.we = 0#1 ∧
      o4.txn.adr = a30.extractLsb' 0 16 := by
    dsimp only [o4]; rw [hBr4Mk]; exact csrBridge_m1_steps.2.1 lr4 _ _ a30 datR hTag
  let s5 := mkBrSt .readRsp lr4 0#1 1#1 0#8 1#8; let o5 := stepCsrBr s5 bIdleA datR
  obtain ⟨hB5N, hWe5, _⟩ := (csrBridge_m1_steps.2.2.1 lr4 0#1 a30 datR 0#1).1 rfl
  let s6 := mkBrSt .readRsp 1#1 0#1 1#1 0#8 1#8
  let o6 := stepCsrBr s6 (mkCsrBus 0#1 0#1 0#1 0#1 1#1 0#30 a30 0#4 0#32) datR
  obtain ⟨hB6N, hB6Rv, hB6Rr, hB6Rd, hWe6, hRe6, hAdr6⟩ :=
    (csrBridge_m1_steps.2.2.1 1#1 0#1 a30 datR 1#1).2 rfl
  let brE := mkBrSt .idle 1#1 0#1 1#1 0#8 0#8
  let o7 := stepCsrBr brE bIdleA datR; let o8 := stepCsrBr o7.next bIdleA datR
  obtain ⟨hBr8, hWe7⟩ := hBrIdleStep brE _ ⟨rfl, rfl, rfl⟩
  obtain ⟨hBr9, hWe8⟩ := hBrIdleStep o7.next _ hBr8
  have hIdR : ∀ b, ∃ a r, slStep ad0 b = ((stepCsrBr b bIdle0 datR).next, a, r,
      (stepCsrBr b bIdle0 datR).txn) := fun _ => ⟨_, _, by dsimp only [slStep]; rw [hAd0Bus]⟩
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, h3rdy, _, _, _, _, _,
      h8v, h8d, h8rp, h8l, h8id, h8s, h8cb, h8ad, h8mr⟩ :=
    axilite_rd_9cycle true rd0 ad0 sAr p0 p2 slStep
      Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM1RdSys p0 p2 sAr datR) (stepM1RdSys p0 p2 sI datR)
      (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)
      br0 o0.next o1.next o2.next o3.next s5 s6 brE o7.next o8.next
      o0.txn o1.txn o2.txn o3.txn o4.txn o5.txn o6.txn o7.txn o8.txn datR
      hCb hAd hVal hLen (m1_top4_dec aAddr hM1) hP0 hP2
      (hIdR _) (hIdR _) (hIdR _) (hIdR _)
      ⟨_, by dsimp only [slStep]; change (o4.next, o4.rsp.arReady, _, o4.txn) = _
             rw [hB4N, hB4Ar]; rfl⟩
      ⟨_, _, by dsimp only [slStep]; change (o5.next, _, _, o5.txn) = _; rw [hB5N]; rfl⟩
      ⟨_, by dsimp only [slStep]
             change (o6.next, _, (o6.rsp.rData, o6.rsp.rResp, o6.rsp.rValid, ()), o6.txn) = _
             rw [hB6N, hB6Rd, hB6Rr, hB6Rv]⟩
      ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ k0 k1 k2 k3 k4 k5 k6 k7 k8
      hk0.symm hk1.symm hk2.symm hk3.symm hk4.symm hk5.symm hk6.symm hk7.symm hk8.symm
  exact ⟨h3rdy, (congrArg CsrTxn.we ht6).trans hWe6, (congrArg CsrTxn.re ht6).trans hRe6,
    (congrArg CsrTxn.adr ht6).trans (hAdr6.trans (m1_extract_csrAdr aAddr)),
    ⟨(congrArg CsrTxn.we ht0).trans hWe0, (congrArg CsrTxn.we ht1).trans hWe1,
     (congrArg CsrTxn.we ht2).trans hWe2, (congrArg CsrTxn.we ht3).trans hWe3,
     (congrArg CsrTxn.we ht4).trans hWe4, (congrArg CsrTxn.we ht5).trans hWe5,
     (congrArg CsrTxn.we ht7).trans hWe7, (congrArg CsrTxn.we ht8).trans hWe8⟩,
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
  have hBrIdleStep : ∀ (br : CsrBridgeState) (awV : BitVec 1) (awA : BitVec 30) (wS : BitVec 4)
      (wD : BitVec 32), CsrBridgeIdleInv br →
      let o := stepCsrBr br (mkCsrBus awV 0#1 0#1 0#1 0#1 awA 0#30 wS wD) 0#32
      CsrBridgeIdleInv o.next ∧ o.rsp.awReady = 0#1 ∧ o.txn.we = 0#1 := by
    intro ⟨st, lr, a0, a1, c0', c1'⟩ awV awA wS wD ⟨h1, h2, h3⟩; subst h1 h2 h3
    obtain ⟨hn1, hn2, hn3, hawR, _, _, _, _, hwe⟩ :=
      csrBridge_m1_steps.1 lr a0 a1 awV awA 0#30 wS wD 0#32
    exact ⟨⟨hn1, hn2, hn3⟩, hawR, hwe⟩
  let bIdle0 := mkCsrBus 0#1 0#1 0#1 0#1 0#1 (qget(ad0.mAw.addr).extractLsb' 2 30) 0#30
    qget(ad0.mW.strb) qget(ad0.mW.data)
  let bIdleA := mkCsrBus 0#1 0#1 0#1 0#1 0#1 a30 0#30 wStrb wData
  let o0 := stepCsrBr br0 bIdle0 0#32; let o1 := stepCsrBr o0.next bIdle0 0#32
  let o2 := stepCsrBr o1.next bIdle0 0#32; let o3 := stepCsrBr o2.next bIdle0 0#32
  let o4 := stepCsrBr o3.next
    (mkCsrBus 1#1 0#1 0#1 0#1 0#1 a30 0#30 qget(ad0.mW.strb) qget(ad0.mW.data)) 0#32
  obtain ⟨hBr1, _, hWe0⟩ := hBrIdleStep br0 _ _ _ _ hBr
  obtain ⟨hBr2, _, hWe1⟩ := hBrIdleStep o0.next _ _ _ _ hBr1
  obtain ⟨hBr3, _, hWe2⟩ := hBrIdleStep o1.next _ _ _ _ hBr2
  obtain ⟨hBr4, _, hWe3⟩ := hBrIdleStep o2.next _ _ _ _ hBr3
  obtain ⟨hBr5, hAwR4, hWe4⟩ := hBrIdleStep o3.next _ _ _ _ hBr4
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
  have hBr5Mk : o4.next = mkBrSt .idle o4.next.lastWasRead o4.next.awSel o4.next.arSel 0#8 0#8 := by
    rcases hO : o4.next with ⟨st, lr, a0, a1, wc, rc⟩
    rw [hO] at hBr5; rcases hBr5 with ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3; subst h1 h2 h3; rfl
  let lr5 := o4.next.lastWasRead
  let o5 := stepCsrBr o4.next (mkCsrBus 1#1 1#1 0#1 0#1 0#1 a30 0#30 wStrb wData) 0#32
  obtain ⟨hB5N, hB5AwR, hB5WR, _, hTxn5⟩ : o5.next = mkBrSt .writeRsp lr5 1#1 0#1 1#8 0#8 ∧
      o5.rsp.awReady = 1#1 ∧ o5.rsp.wReady = 1#1 ∧ o5.rsp.bValid = 0#1 ∧
      o5.txn = { we := 1#1, re := 0#1, adr := a30.extractLsb' 0 16, wdata := wData } := by
    dsimp only [o5]; rw [hBr5Mk]
    exact csrBridge_m1_steps.2.2.2.1 lr5 _ _ a30 wStrb wData 0#32 hTag hStrb
  let s5b := mkBrSt .writeRsp lr5 1#1 0#1 1#8 0#8; let o5b := stepCsrBr s5b bIdleA 0#32
  obtain ⟨hB5bN, hWe6⟩ := (csrBridge_m1_steps.2.2.2.2 lr5 0#1 a30 wStrb wData 0#32 0#1).1 rfl
  let s6 := mkBrSt .writeRsp 0#1 1#1 0#1 1#8 0#8
  let o6 := stepCsrBr s6 (mkCsrBus 0#1 0#1 1#1 0#1 0#1 a30 0#30 wStrb wData) 0#32
  obtain ⟨hB6N, hB6Bv, hB6Br, hTxn7⟩ :=
    (csrBridge_m1_steps.2.2.2.2 0#1 0#1 a30 wStrb wData 0#32 1#1).2 rfl
  have hWe7 : o6.txn.we = 0#1 := congrArg CsrTxn.we hTxn7
  let brE := mkBrSt .idle 0#1 1#1 0#1 0#8 0#8
  let o7 := stepCsrBr brE bIdleA 0#32; let o8 := stepCsrBr o7.next bIdleA 0#32
  obtain ⟨hBr9, _, hWe8⟩ := hBrIdleStep brE _ _ _ _ ⟨rfl, rfl, rfl⟩
  obtain ⟨hBr10, _, hWe9⟩ := hBrIdleStep o7.next _ _ _ _ hBr9
  have hIdS : ∀ (b : CsrBridgeState) (ad : AdapterWrState.qtype.interp),
      qget(ad.mAw) = qget(ad0.mAw) → qget(ad.mW) = qget(ad0.mW) → qget(ad.mBready) = 0#1 →
      ∃ a w bR, slStep ad b =
        ((stepCsrBr b bIdle0 0#32).next, a, w, bR, (stepCsrBr b bIdle0 0#32).txn) :=
    fun _ ad hA hW hB => ⟨_, _, _, by dsimp only [slStep]; rw [hBusOf ad hA hW hB]⟩
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, htm, ht7, ht8, ht9, h3aw, h3w, _, _, _, _, _, _, _, _, _,
      h9v, h9rp, h9id, h9s, h9cb, h9ad, h9ar⟩ :=
    axilite_wr_engine true wr0 ad0 sAw sW p0 p2 slStep
      Prod.mk Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (stepM1WrSys p0 p2 sAw sW) (stepM1WrSys p0 p2 sAwI sWI)
      (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _, _⟩ => rfl)
      br0 o0.next o1.next o2.next o3.next o4.next s5b s6 brE o7.next o8.next
      o0.txn o1.txn o2.txn o3.txn o4.txn o5.txn o5b.txn o6.txn o7.txn o8.txn
      hCb hAd hAwV hLen hWV hWL (m1_top4_dec aAddr hM1) hP0 hP2
      (hIdS _ ad0 rfl rfl hAd.2.2.2.2.2.2) (hIdS _) (hIdS _) (hIdS _)
      ⟨_, _, by dsimp only [slStep]; change (o4.next, o4.rsp.awReady, _, _, o4.txn) = _
                rw [hAwR4]; rfl⟩
      (by dsimp only [↓reduceIte]; exact ⟨_, by
        dsimp only [slStep]; change (o5.next, o5.rsp.awReady, o5.rsp.wReady, _, o5.txn) = _
        rw [hB5N, hB5AwR, hB5WR]; rfl⟩)
      (fun _ => ⟨_, _, _, by dsimp only [slStep]; change (o5b.next, _, _, _, o5b.txn) = _
                             rw [hB5bN]; rfl⟩)
      ⟨_, _, by dsimp only [slStep]
                change (o6.next, _, _, (o6.rsp.bResp, o6.rsp.bValid, ()), o6.txn) = _
                rw [hB6N, hB6Br, hB6Bv]⟩
      (fun _ => ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩)
      k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
      hk0.symm hk1.symm hk2.symm hk3.symm hk4.symm hk5.symm hk6.symm hk7.symm hk8.symm hk9.symm
  exact ⟨h3aw, h3w, ht5.trans (hTxn5.trans (by rw [m1_extract_csrAdr aAddr])),
    ⟨(congrArg CsrTxn.we ht0).trans hWe0, (congrArg CsrTxn.we ht1).trans hWe1,
     (congrArg CsrTxn.we ht2).trans hWe2, (congrArg CsrTxn.we ht3).trans hWe3,
     (congrArg CsrTxn.we ht4).trans hWe4, (congrArg CsrTxn.we (htm rfl)).trans hWe6,
     (congrArg CsrTxn.we ht7).trans hWe7, (congrArg CsrTxn.we ht8).trans hWe8,
     (congrArg CsrTxn.we ht9).trans hWe9⟩,
    h9v, h9rp, h9id, h9cb, h9ad, h9ar, h9s ▸ hBr10, h9s ▸ hBr10.to_hwInv⟩
/-! ## 4. Live `qCsrSubsys` M1 Bank-Update Theorems (`CoreUser`, `IrqArray13`, `Timer0`) -/
public noncomputable def m1WriteCsrBus (pa wdata : BitVec 32) : CsrBusCore :=
  { awValid := 1#1, wValid := 1#1, bReady := 0#1, arValid := 0#1, rReady := 0#1
  , awAddr := pa.extractLsb' 2 30, arAddr := 0#30, wStrb := 0xF#4, wData := wdata }
private noncomputable def m1BAckCsrBus : CsrBusCore :=
  { awValid := 0#1, wValid := 0#1, bReady := 1#1, arValid := 0#1, rReady := 0#1
  , awAddr := 0#30, arAddr := 0#30, wStrb := 0#4, wData := 0#32 }
public noncomputable def m1IdleCsrBus : CsrBusCore :=
  { awValid := 0#1, wValid := 0#1, bReady := 0#1, arValid := 0#1, rReady := 0#1
  , awAddr := 0#30, arAddr := 0#30, wStrb := 0#4, wData := 0#32 }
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
private theorem stepOneIrqBankInArr_getD_ne (f : IrqBFn) (e : IrqArrayEntry) (tkAon : BitVec 1)
    (txn : CsrTxn.qtype.interp) (raw : BitVec 16) (arr : QVec IrqBankState.interp 20)
    (hne : 13 ≠ (BitVec.ofNat 5 e.idx).toNat) :
    QVec.getD IrqBankState.default (step1Irq f e tkAon txn raw arr) 13 =
      QVec.getD IrqBankState.default arr 13 := by
  rw [stepOneIrqBankInArr_interp]; erw [qvec_getD_modify_ne _ _ 13 _ _ hne]
private theorem stepOneIrqBankInArr_getD_13 (f : IrqBFn) (e : IrqArrayEntry) (tkAon : BitVec 1)
    (txn : CsrTxn.qtype.interp) (raw : BitVec 16) (arr : QVec IrqBankState.interp 20)
    (heq : (BitVec.ofNat 5 e.idx).toNat = 13) :
    (QVec.getD IrqBankState.default (step1Irq f e tkAon txn raw arr) 13).1 =
      (f (QVec.getD IrqBankState.default arr 13,
        (0#1, BitVec.ofNat 6 e.bankId, BitVec.ofNat 16 e.zeroMask.toNat, txn, raw, ()))).1.1 := by
  rw [stepOneIrqBankInArr_interp, heq]; erw [qvec_getD_modify_eq _ _ 13 (by decide)]
private theorem stepIrqBankGroup4_get13_ne (f : IrqBFn) (e0 e1 e2 e3 : IrqArrayEntry)
    (tkAon : BitVec 1) (txn : CsrTxn.qtype.interp) (q0 q1 q2 q3 : BitVec 16)
    (arr : QVec IrqBankState.interp 20)
    (h0 : 13 ≠ (BitVec.ofNat 5 e0.idx).toNat) (h1 : 13 ≠ (BitVec.ofNat 5 e1.idx).toNat)
    (h2 : 13 ≠ (BitVec.ofNat 5 e2.idx).toNat) (h3 : 13 ≠ (BitVec.ofNat 5 e3.idx).toNat) :
    QVec.getD IrqBankState.default (step4Irq f e0 e1 e2 e3 tkAon txn q0 q1 q2 q3 arr) 13 =
      QVec.getD IrqBankState.default arr 13 := by
  dsimp only [step4Irq, stepIrqBankGroup4, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get]
  rw [stepOneIrqBankInArr_getD_ne f e3 tkAon txn q3 _ h3,
      stepOneIrqBankInArr_getD_ne f e2 tkAon txn q2 _ h2,
      stepOneIrqBankInArr_getD_ne f e1 tkAon txn q1 _ h1,
      stepOneIrqBankInArr_getD_ne f e0 tkAon txn q0 _ h0]
private theorem stepIrqBankGroup4_get13_e1 (f : IrqBFn) (e0 e1 e2 e3 : IrqArrayEntry)
    (tkAon : BitVec 1) (txn : CsrTxn.qtype.interp) (q0 q1 q2 q3 : BitVec 16)
    (arr : QVec IrqBankState.interp 20)
    (h0 : 13 ≠ (BitVec.ofNat 5 e0.idx).toNat) (h1 : (BitVec.ofNat 5 e1.idx).toNat = 13)
    (h2 : 13 ≠ (BitVec.ofNat 5 e2.idx).toNat) (h3 : 13 ≠ (BitVec.ofNat 5 e3.idx).toNat) :
    (QVec.getD IrqBankState.default (step4Irq f e0 e1 e2 e3 tkAon txn q0 q1 q2 q3 arr) 13).1 =
      (f (QVec.getD IrqBankState.default arr 13,
        (0#1, BitVec.ofNat 6 e1.bankId, BitVec.ofNat 16 e1.zeroMask.toNat, txn, q1, ()))).1.1 := by
  dsimp only [step4Irq, stepIrqBankGroup4, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get]
  rw [stepOneIrqBankInArr_getD_ne f e3 tkAon txn q3 _ h3,
      stepOneIrqBankInArr_getD_ne f e2 tkAon txn q2 _ h2,
      stepOneIrqBankInArr_getD_13 f e1 tkAon txn q1 _ h1,
      stepOneIrqBankInArr_getD_ne f e0 tkAon txn q0 _ h0]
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
  rw [stepIrqBankGroup4_get13_ne bankFn irqArrayTable[16] irqArrayTable[17] irqArrayTable[18]
        irqArrayTable[19] tkAon txn _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
      stepIrqBankGroup4_get13_e1 bankFn irqArrayTable[12] irqArrayTable[13] irqArrayTable[14]
        irqArrayTable[15] tkAon txn _ _ _ _ _ (by decide) rfl (by decide) (by decide),
      stepIrqBankGroup4_get13_ne bankFn irqArrayTable[8] irqArrayTable[9] irqArrayTable[10]
        irqArrayTable[11] tkAon txn _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
      stepIrqBankGroup4_get13_ne bankFn irqArrayTable[4] irqArrayTable[5] irqArrayTable[6]
        irqArrayTable[7] tkAon txn _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
      stepIrqBankGroup4_get13_ne bankFn irqArrayTable[0] irqArrayTable[1] irqArrayTable[2]
        irqArrayTable[3] tkAon txn _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  dsimp only [QPath.get, QBinop.interp, QExpr.interp, QType.default]; rfl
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
  obtain ⟨d1, _, _, h1Br, _, h1Cu, _, _, _, h1Tm, _⟩ := qCsrSubsys_step_decompose st in1
  obtain ⟨d1', _, h1Irq⟩ := qCsrSubsys_step_irqBanks_decompose st in1
  have hBr1Out : ∀ d : BitVec 32,
      let bo := (csrBridgeFn QType.interp QType.interpFn).interp
        (0#1, st.1, (m1WriteCsrBus pa wdata).toQ, d, ())
      qget(bo.next) = br1S.toQ ∧ qget(bo.txn) = CsrTxn.toQ
        { we := 1#1, re := 0#1, adr := pa.extractLsb' 2 16, wdata := wdata } := fun d => by
    rw [hBrEq]; have h0 := csrBridge_m1_steps.2.2.2.1 bLr bAs0 bAs1 (pa.extractLsb' 2 30) 0xF#4
      wdata d hTag hStrb
    have hrt : (csrBridgeFn QType.interp QType.interpFn).interp
        (0#1, br0S.toQ, (m1WriteCsrBus pa wdata).toQ, d, ()) =
        CsrBridgeStepOut.toQ (stepCsrBr br0S (m1WriteCsrBus pa wdata) d) :=
      (CsrBridgeStepOut.toQ_ofQ _).symm
    dsimp only; rw [hrt, CsrBridgeStepOut.toQ]; dsimp only [QPath.get, QType.structGetAt, br0S]
    exact ⟨congrArg CsrBridgeState.toQ h0.1, m1_extract_csrAdr pa ▸ congrArg CsrTxn.toQ h0.2.2.2.2⟩
  let st1 := (qCsrSubsys.stepFn st in1).1; have hTk : ((1#1 : BitVec 1) != 0#1) = true := by decide
  have h1BrSt : st1.1 = br1S.toQ := by
    rw [show st1.1 = _ from h1Br, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, ite_eq_left hTk]
    exact (hBr1Out d1).1
  obtain ⟨d2, _, _, h2Br, _, h2Cu, _, _, _, h2Tm, _⟩ := qCsrSubsys_step_decompose st1 in2
  obtain ⟨d2', _, h2Irq⟩ := qCsrSubsys_step_irqBanks_decompose st1 in2
  have hBr2Out : ∀ d : BitVec 32,
      let bo := (csrBridgeFn QType.interp QType.interpFn).interp
        (0#1, st1.1, m1BAckCsrBus.toQ, d, ())
      qget(bo.next) = (mkBrSt .idle 0#1 1#1 0#1 0#8 0#8).toQ ∧
      qget(bo.txn) = CsrTxn.toQ { we := 0#1, re := 0#1, adr := 0#16, wdata := 0#32 } := fun d => by
    rw [h1BrSt]; have h0 := (csrBridge_m1_steps.2.2.2.2 bLr 0#1 0#30 0#4 0#32 d 1#1).2 rfl
    have hrt : (csrBridgeFn QType.interp QType.interpFn).interp
        (0#1, br1S.toQ, m1BAckCsrBus.toQ, d, ()) =
        CsrBridgeStepOut.toQ (stepCsrBr br1S m1BAckCsrBus d) := (CsrBridgeStepOut.toQ_ofQ _).symm
    dsimp only; rw [hrt, CsrBridgeStepOut.toQ]; dsimp only [QPath.get, QType.structGetAt, br1S]
    exact ⟨congrArg CsrBridgeState.toQ h0.1, congrArg CsrTxn.toQ h0.2.2.2⟩
  dsimp only [stepCsrSubsysM1Wr, QPath.upd, QPath.get, QPath.plug, QType.structUpdAt,
    QType.structGetAt]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change CsrBridgeIdleInv (CsrBridgeState.ofQ (qCsrSubsys.stepFn st1 in2).1.1)
    rw [h2Br, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, (hBr2Out d2).1, ite_eq_left hTk]
    exact ⟨rfl, rfl, rfl⟩
  · change (qCsrSubsys.stepFn st in1).1.2.2.2.2.2.2.1 = _
    rw [h1Cu, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, hIn1P.2.2.2.2.1, (hBr1Out d1).2, ite_eq_left hTk]
  · change (qCsrSubsys.stepFn st1 in2).1.2.2.2.2.2.2.1 = _
    rw [h2Cu, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, hIn2P.2.2.2.2.1, (hBr2Out d2).2,
      ite_eq_left hTk]
  · change (qCsrSubsys.stepFn st in1).1.2.2.2.2.1 = _
    rw [h1Tm, hIn1P.2.2.1, hIn1P.1, hIn1P.2.2.2.1, (hBr1Out d1).2, ite_eq_left hTk]
  · change (qCsrSubsys.stepFn st1 in2).1.2.2.2.2.1 = _
    rw [h2Tm, hIn2P.2.2.1, hIn2P.1, hIn2P.2.2.2.1, (hBr2Out d2).2, ite_eq_left hTk]
  · change (QVec.getD IrqBankState.default (qCsrSubsys.stepFn st in1).1.2.1 13).1 = _
    rw [h1Irq, hIn1P.1, hIn1P.2.1, hIn1P.2.2.2.1, hIn1P.2.2.2.2.2, (hBr1Out d1').2]
    exact irqClusterFn_bank13_eq tkAon _ irqBs _
  · change (QVec.getD IrqBankState.default (qCsrSubsys.stepFn st1 in2).1.2.1 13).1 = _
    rw [h2Irq, hIn2P.1, hIn2P.2.1, hIn2P.2.2.2.1, hIn2P.2.2.2.2.2, (hBr2Out d2').2]
    exact irqClusterFn_bank13_eq tkAon _ irqBs _
private theorem cu_addr_facts :
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserControl) = 0x0800#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserMapLo) = 0x0802#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserMapHi) = 0x0803#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCoreUser offCoreUserUserValue) = 0x0804#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem qCoreUser_csr_steps (st : CoreUserState.qtype.interp) (side : CoreUserSideIn) :
    let s := CoreUserState.ofQ st
    let go (t : CsrTxn) := CoreUserState.ofQ (qCoreUser.stepFn st (0#1, t.toQ, side.toQ, ())).1
    let wr (a d) := (go { we := 1#1, re := 0#1, adr := a, wdata := d }).csr
    (∀ re adr wd, let st' := go { we := 0#1, re := re, adr := adr, wdata := wd }
      st'.csr = s.csr ∧ (side.protect = 0#1 → s.csr.control = 1#2 →
        s.csr.mapLo = boot0CoreUserMapLo → s.csr.mapHi = boot0CoreUserMapHi →
        s.csr.userValue = boot0CoreUserUserVal →
        st'.cam = { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
                    fallbackUser := boot0CoreUserFallback } ∧
        st'.pipe.enable1 = 1#1 ∧ st'.pipe.invertPriv1 = 0#1)) ∧
    (∀ wd, (wr 0x0802#16 wd).mapLo = wd ∧ (wr 0x0802#16 wd).mapHi = s.csr.mapHi ∧
      (wr 0x0802#16 wd).userValue = s.csr.userValue ∧ (wr 0x0802#16 wd).control = s.csr.control) ∧
    (∀ wd, (wr 0x0803#16 wd).mapLo = s.csr.mapLo ∧ (wr 0x0803#16 wd).mapHi = wd ∧
      (wr 0x0803#16 wd).userValue = s.csr.userValue ∧ (wr 0x0803#16 wd).control = s.csr.control) ∧
    (∀ wd, (wr 0x0804#16 wd).mapLo = s.csr.mapLo ∧ (wr 0x0804#16 wd).mapHi = s.csr.mapHi ∧
      (wr 0x0804#16 wd).userValue = wd.extractLsb' 0 18 ∧
      (wr 0x0804#16 wd).control = s.csr.control) ∧
    (∀ wd, (wr 0x0800#16 wd).mapLo = s.csr.mapLo ∧ (wr 0x0800#16 wd).mapHi = s.csr.mapHi ∧
      (wr 0x0800#16 wd).userValue = s.csr.userValue ∧
      (wr 0x0800#16 wd).control = wd.extractLsb' 0 2) := by
  rw [← CoreUserState.toQ_ofQ st]; generalize CoreUserState.ofQ st = s
  simp only [CoreUserState.ofQ_toQ]
  rcases s with ⟨⟨c, ml, mh, uv, pr⟩, ⟨lt, us, fb⟩, ⟨e1, i1, cv, vm, cr, mr⟩, rb⟩
  rcases side with ⟨sp, asid, priv, du, dm⟩; have hA := cu_addr_facts
  refine ⟨fun _ _ _ => ⟨?_, fun hp hc hml hmh huv => ?_⟩,
          fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  rotate_left 1; dsimp only at hp hc hml hmh huv; subst hp hc hml hmh huv; rotate_left 5
  all_goals
    dsimp only [QSeqModule.stepFn, qCoreUser, mkSeq, stepCoreUser, csrStorage, csrStorageInit,
      csrHit, qLoBits, protNext, qMapArray, qMapArrayGo, arrayIdxWidth, boot0CoreUserMapLo,
      boot0CoreUserMapHi, boot0CoreUserUserVal, boot0CoreUserLut, boot0CoreUserUsers,
      boot0CoreUserFallback, CoreUserState.qtype, CoreUserCsrState.qtype, CoreUserCamState.qtype,
      CoreUserPipeState.qtype, CoreUserIn.qtype, CoreUserSideIn.qtype, CoreUserOut.qtype,
      CoreUserState.toQ, CoreUserState.ofQ, CoreUserCsrState.toQ, CoreUserCsrState.ofQ,
      CoreUserCamState.toQ, CoreUserCamState.ofQ, CoreUserPipeState.toQ, CoreUserPipeState.ofQ,
      CsrTxn.toQ, CoreUserSideIn.toQ, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QVec.getD, QVec.modify]
  · simp only [quartz_simp, hA.2.2.2.2, ↓reduceIte]
  · match lt, us with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))))),
      .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))))) =>
      exact ⟨rfl, rfl, rfl⟩
  · simp only [hA, quartz_simp, beq_self_eq_true, BitVec.extractLsb'_eq_self,
      show (0x0802#16 == 0x0800#16) = false by decide, show (0x0802#16 == 0x0803#16) = false
        by decide, show (0x0802#16 == 0x0804#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, BitVec.extractLsb'_eq_self,
      show (0x0803#16 == 0x0800#16) = false by decide, show (0x0803#16 == 0x0802#16) = false
        by decide, show (0x0803#16 == 0x0804#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true,
      show (0x0804#16 == 0x0800#16) = false by decide, show (0x0804#16 == 0x0802#16) = false
        by decide, show (0x0804#16 == 0x0803#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true,
      show (0x0800#16 == 0x0802#16) = false by decide, show (0x0800#16 == 0x0803#16) = false
        by decide, show (0x0800#16 == 0x0804#16) = false by decide, ↓reduceIte, and_self]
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
  intro st1 st2 st3 st4 st5 cu; let side := CoreUserSideIn.ofQ qget(baseIn.coreUserSide)
  have hSideRt : side.toQ = qget(baseIn.coreUserSide) := CoreUserSideIn.toQ_ofQ _
  have qCu0 := fun x => ((qCoreUser_csr_steps x side).1 0#1 0#16 0#32).1
  have m1W := csrSubsys_m1Wr_steps baseIn
  obtain ⟨hBr1, h1a, h1b, _, _, _, _⟩ := m1W st0 _ boot0CoreUserMapLo hRst hAclk hBr hInM1.1
  obtain ⟨hBr2, h2a, h2b, _, _, _, _⟩ := m1W st1 _ boot0CoreUserMapHi hRst hAclk hBr1 hInM1.2.1
  obtain ⟨hBr3, h3a, h3b, _, _, _, _⟩ :=
    m1W st2 _ (BitVec.setWidth 32 boot0CoreUserUserVal) hRst hAclk hBr2 hInM1.2.2.1
  obtain ⟨hBr4, h4a, h4b, _, _, _, _⟩ := m1W st3 _ 1#32 hRst hAclk hBr3 hInM1.2.2.2
  have sCu := fun x => qCoreUser_csr_steps x side
  have hCu1 : (CoreUserState.ofQ st1.2.2.2.2.2.2.1).csr.mapLo = boot0CoreUserMapLo := by
    dsimp only [st1]; rw [h1b, h1a, hAdr.1, ← hSideRt, qCu0 _]; exact ((sCu _).2.1 _).1
  have hCu2 : (CoreUserState.ofQ st2.2.2.2.2.2.2.1).csr.mapLo = boot0CoreUserMapLo ∧
      (CoreUserState.ofQ st2.2.2.2.2.2.2.1).csr.mapHi = boot0CoreUserMapHi := by
    dsimp only [st2]; rw [h2b, h2a, hAdr.2.1, ← hSideRt, qCu0 _]
    exact ⟨((sCu _).2.2.1 _).1.trans hCu1, ((sCu _).2.2.1 _).2.1⟩
  have hCu3 : (CoreUserState.ofQ st3.2.2.2.2.2.2.1).csr.mapLo = boot0CoreUserMapLo ∧
      (CoreUserState.ofQ st3.2.2.2.2.2.2.1).csr.mapHi = boot0CoreUserMapHi ∧
      (CoreUserState.ofQ st3.2.2.2.2.2.2.1).csr.userValue = boot0CoreUserUserVal := by
    have ha := (sCu st2.2.2.2.2.2.2.1).2.2.2.1 (BitVec.setWidth 32 boot0CoreUserUserVal)
    dsimp only [st3]; rw [h3b, h3a, hAdr.2.2.1, ← hSideRt, qCu0 _]
    exact ⟨ha.1.trans hCu2.1, ha.2.1.trans hCu2.2, ha.2.2.1.trans (by decide)⟩
  have hCu4 : let c4 := CoreUserState.ofQ st4.2.2.2.2.2.2.1
      c4.csr.control = 1#2 ∧ c4.csr.mapLo = boot0CoreUserMapLo ∧
      c4.csr.mapHi = boot0CoreUserMapHi ∧ c4.csr.userValue = boot0CoreUserUserVal ∧
      c4.cam = { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
                 fallbackUser := boot0CoreUserFallback } ∧
      c4.pipe.enable1 = 1#1 ∧ c4.pipe.invertPriv1 = 0#1 := by
    dsimp only [st4]; rw [h4b, h4a, hAdr.2.2.2, ← hSideRt]
    let m4 := (qCoreUser.stepFn st3.2.2.2.2.2.2.1
      (0#1, CsrTxn.toQ { we := 1#1, re := 0#1, adr := 0x0800#16, wdata := 1#32 }, side.toQ, ())).1
    have ha := (qCoreUser_csr_steps st3.2.2.2.2.2.2.1 side).2.2.2.2 1#32
    have hb := (qCoreUser_csr_steps m4 side).1 0#1 0#16 0#32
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
    have hEq : st4.1 = (CsrBridgeState.ofQ st4.1).toQ := (CsrBridgeState.toQ_ofQ _).symm
    rcases hB : CsrBridgeState.ofQ st4.1 with ⟨s, l, a0, a1, c0, c1⟩
    rw [hB] at hBr4 hEq; rcases hBr4 with ⟨e1, e2, e3⟩; subst e1 e2 e3
    let br4S := mkBrSt .idle l a0 a1 0#8 0#8
    have hO := csrBridge_m1_steps.1 l a0 a1 0#1 0#30 0#30 0#4 0#32 d5
    have hrt : bo5 = CsrBridgeStepOut.toQ (stepCsrBr br4S m1IdleCsrBus d5) := by
      dsimp only [bo5, br4S]; rw [hEq]; exact (CsrBridgeStepOut.toQ_ofQ _).symm
    rw [h5Br, h5Aclk, h5Rst, h5Bus]; simp only [hTk, ↓reduceIte]
    change CsrBridgeIdleInv (CsrBridgeState.ofQ qget(bo5.next)) ∧ _
    rw [hrt]; dsimp only [CsrBridgeStepOut.toQ, QPath.get, QType.structGetAt, br4S, m1IdleCsrBus]
    rw [CsrBridgeState.ofQ_toQ, CsrTxn.ofQ_toQ]
    exact ⟨⟨hO.1, hO.2.1, hO.2.2.1⟩, hO.2.2.2.2.2.2.2.2⟩
  have hSt5Eq : st5 = (qCsrSubsys.stepFn st4 in5).1 := by dsimp only [st5]; rw [← hIn5Eq]
  have hCu5Eq : cu = CoreUserState.ofQ (qCoreUser.stepFn st4.2.2.2.2.2.2.1
      (0#1, (CsrTxn.ofQ qget(bo5.txn)).toQ, side.toQ, ())).1 := by
    dsimp only [cu]; rw [hSt5Eq, h5Cu, h5Aclk, h5Rst, h5Bus, h5Side, CsrTxn.toQ_ofQ, hSideRt]
    simp only [hTk, ↓reduceIte]; rfl
  let txn5 := CsrTxn.ofQ qget(bo5.txn)
  have hVex := qCoreUser_boot0_yields_0x18 (CoreUserState.ofQ st4.2.2.2.2.2.2.1) txn5 side
    hCu4.1 hCu4.2.1 hCu4.2.2.1 hCu4.2.2.2.1 (by rw [hCu4.2.2.2.2.1]) (by rw [hCu4.2.2.2.2.1])
    (by rw [hCu4.2.2.2.2.1]) hCu4.2.2.2.2.2.1 hCu4.2.2.2.2.2.2 hAsid hPriv
  have hCu5Eq' : cu = CoreUserState.ofQ (qCoreUser.stepFn (CoreUserState.ofQ st4.2.2.2.2.2.2.1).toQ
      (0#1, txn5.toQ, side.toQ, ())).1 := by rw [hCu5Eq, CoreUserState.toQ_ofQ]
  have hCsrHold : cu.csr = (CoreUserState.ofQ st4.2.2.2.2.2.2.1).csr := by
    rw [hCu5Eq]
    change (CoreUserState.ofQ (qCoreUser.stepFn _ (0#1, txn5.toQ, side.toQ, ())).1).csr = _
    rcases hT : txn5 with ⟨w, r, a, d⟩
    have hw : w = 0#1 := by have h := hBr5.2; change txn5.we = 0#1 at h; rw [hT] at h; exact h
    subst hw; exact ((qCoreUser_csr_steps _ side).1 r a d).1
  rw [hSt5Eq]; exact ⟨hCsrHold.symm ▸ hCu4.1, hCsrHold.symm ▸ hCu4.2.1,
    hCsrHold.symm ▸ hCu4.2.2.1, hCsrHold.symm ▸ hCu4.2.2.2.1,
    hCu5Eq'.symm ▸ hVex.2.2.2.1, hCu5Eq'.symm ▸ hVex.2.2.2.2.1, hCu5Eq'.symm ▸ hVex.2.2.2.2.2.1,
    hCu5Eq'.symm ▸ hVex.2.2.2.2.2.2.1, hCu5Eq'.symm ▸ hVex.2.2.2.2.2.2.2,
    hCu5Eq'.symm ▸ hVex.2.1, hCu5Eq'.symm ▸ hVex.2.2.1, hBr5.1, hBr5.1.to_hwInv⟩
private theorem irq13_addr_facts :
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (1#10 : BitVec 10)) : BitVec 16) = 0x2401#16 ∧
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (2#10 : BitVec 10)) : BitVec 16) = 0x2402#16 ∧
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (4#10 : BitVec 10)) : BitVec 16) = 0x2404#16 ∧
    (BitVec.cast (by omega) ((9#6 : BitVec 6) ++ (5#10 : BitVec 10)) : BitVec 16) = 0x2405#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem irqBank13_csr_steps (cur : IrqBankState.interp) (raw : BitVec 16) :
    let go (t : CsrTxn) := ((irqBankStepFn QType.interp QType.interpFn).interp
      (cur, (0#1, 9#6, 0#16, t.toQ, raw, ()))).1.1
    (∀ adr wd, let r := go { we := 0#1, re := 0#1, adr := adr, wdata := wd }
      r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧ r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    (∀ wd, let r := go { we := 1#1, re := 0#1, adr := 0x2401#16, wdata := wd }
      r.1.2.1 = wd.extractLsb' 0 16 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧
      r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    (∀ wd, let r := go { we := 1#1, re := 0#1, adr := 0x2402#16, wdata := wd }
      r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = wd.extractLsb' 0 16 ∧ r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    (∀ wd, let r := go { we := 1#1, re := 0#1, adr := 0x2404#16, wdata := wd }
      r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧
      r.1.2.2.2.1 = (wd.extractLsb' 0 16, 1#1, ()) ∧ r.1.2.2.2.2.1 = cur.1.1.2.2.2.2.1) ∧
    (∀ wd, let r := go { we := 1#1, re := 0#1, adr := 0x2405#16, wdata := wd }
      r.1.2.1 = cur.1.1.2.1 ∧ r.1.2.2.1 = cur.1.1.2.2.1 ∧ r.1.2.2.2.2.1 = wd.extractLsb' 0 16) := by
  rcases cur with ⟨⟨⟨⟨sS, sR, ⟨⟩⟩, ed, po, ⟨pS, pR, ⟨⟩⟩, en, ⟨⟩⟩, rb, ⟨⟩⟩, aon, ⟨⟩⟩
  have hA := irq13_addr_facts
  refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    dsimp only [irqBankStepFn, stepIrqBankAclk, stepEventMgrCsrDyn, stepCsrPulseRegDyn,
      csrStorageDyn, csrHitDyn, qLoBits, CsrTxn.toQ, IrqBankState, IrqBankStateRec.qtype,
      IrqBankAclkState, IrqBankAclkStateRec.qtype, EventMgrCsrState, CsrPulseReg,
      IrqBankStepIn.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
      QType.defaultStruct]
  · simp only [quartz_simp, hA.2.2.2.2, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, show (0x2401#16 == 0x2402#16)
      = false by decide, show (0x2401#16 == 0x2405#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, show (0x2402#16 == 0x2401#16)
      = false by decide, show (0x2402#16 == 0x2405#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, show (0x2404#16 == 0x2401#16)
      = false by decide, show (0x2404#16 == 0x2402#16) = false by decide,
      show (0x2404#16 == 0x2405#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, show (0x2405#16 == 0x2401#16)
      = false by decide, show (0x2405#16 == 0x2402#16) = false by decide, ↓reduceIte, and_self]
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
  intro st1 st2 st3w st3 st4 b3w b4; let raw := QVec.getD 0#16 qget(baseIn.irqBanks) 13
  have sI := fun c => irqBank13_csr_steps c raw
  have m1W := csrSubsys_m1Wr_steps baseIn; have qI := fun c => (sI c).1 0#16 0#32
  obtain ⟨hBr1, _, _, _, _, h1a, h1b⟩ := m1W st0 _ 0xFFFF_FFFF#32 hRst hAclk hBr hInM1.1
  obtain ⟨hBr2, _, _, _, _, h2a, h2b⟩ := m1W st1 _ 0xFFFF_FFFF#32 hRst hAclk hBr1 hInM1.2.1
  obtain ⟨hBr3, _, _, _, _, h3a, h3b⟩ := m1W st2 _ 0xFFFF_FFFF#32 hRst hAclk hBr2 hInM1.2.2.1
  obtain ⟨hBr4, _, _, _, _, h4a, h4b⟩ := m1W st3 _ 0xFFFF_FFFF#32 hRst hAclk hBr3 hInM1.2.2.2
  have h1 : (QVec.getD IrqBankState.default st1.2.1 13).1.1.2.1 = 0xFFFF#16 := by
    dsimp only [st1]; rw [h1b, (qI _).1, h1a, hAdr.1]; exact ((sI _).2.1 _).1.trans (by decide)
  have h2 : (QVec.getD IrqBankState.default st2.2.1 13).1.1.2.1 = 0xFFFF#16 ∧
      (QVec.getD IrqBankState.default st2.2.1 13).1.1.2.2.1 = 0xFFFF#16 := by
    dsimp only [st2]; rw [h2b, (qI _).1, (qI _).2.1, h2a, hAdr.2.1]
    exact ⟨((sI _).2.2.1 _).1.trans h1, ((sI _).2.2.1 _).2.1.trans (by decide)⟩
  have h3w : b3w.1.1.2.2.2.1 = (0xFFFF#16, 1#1, ()) := by
    dsimp only [b3w, st3w]; rw [h3a, hAdr.2.2.1]; exact ((sI _).2.2.2.1 _).2.2.1
  have h3 : (QVec.getD IrqBankState.default st3.2.1 13).1.1.2.1 = 0xFFFF#16 ∧
      (QVec.getD IrqBankState.default st3.2.1 13).1.1.2.2.1 = 0xFFFF#16 := by
    dsimp only [st3]; rw [h3b, (qI _).1, (qI _).2.1, h3a, hAdr.2.2.1]
    exact ⟨((sI _).2.2.2.1 _).1.trans h2.1, ((sI _).2.2.2.1 _).2.1.trans h2.2⟩
  have h4 : b4.1.1.2.1 = 0xFFFF#16 ∧ b4.1.1.2.2.1 = 0xFFFF#16 ∧ b4.1.1.2.2.2.2.1 = 0xFFFF#16 := by
    have hb := (sI (QVec.getD IrqBankState.default st3.2.1 13)).2.2.2.2 0xFFFF_FFFF#32
    dsimp only [b4, st4]; rw [h4b, (qI _).1, (qI _).2.1, (qI _).2.2, h4a, hAdr.2.2.2]
    exact ⟨hb.1.trans h3.1, hb.2.1.trans h3.2, hb.2.2.trans (by decide)⟩
  exact ⟨h3w, h4.1, h4.2.1, h4.2.2, hBr4, hBr4.to_hwInv⟩
private theorem tm_addr_facts :
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerLoad) = 0x7000#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerReload) = 0x7001#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerEn) = 0x7002#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerEvPending) = 0x7006#16 ∧
    BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerEvEnable) = 0x7007#16 ∧
    ((0#1 : BitVec 1) = 1#1 ↔ False) := by decide
private theorem qCramsocTimer_csr_steps (st : CramsocTimerState.qtype.interp) :
    let s := CramsocTimerState.ofQ st
    let go (t : CsrTxn) := (CramsocTimerState.ofQ (qCramsocTimer.stepFn st (0#1, t.toQ, ())).1).csr
    let wr (a d) := go { we := 1#1, re := 0#1, adr := a, wdata := d }
    (∀ adr wd, let c := go { we := 0#1, re := 0#1, adr := adr, wdata := wd }
      c.load = s.csr.load ∧ c.reload = s.csr.reload ∧ c.en = s.csr.en ∧ c.enable = s.csr.enable) ∧
    (∀ wd, (wr 0x7007#16 wd).enable = wd.extractLsb' 0 1) ∧
    (∀ wd, (wr 0x7006#16 wd).pendingR = wd.extractLsb' 0 1 ∧ (wr 0x7006#16 wd).pendingRe = 1#1 ∧
      (wr 0x7006#16 wd).enable = s.csr.enable) ∧
    (∀ wd, (wr 0x7002#16 wd).load = s.csr.load ∧ (wr 0x7002#16 wd).reload = s.csr.reload ∧
      (wr 0x7002#16 wd).en = wd.extractLsb' 0 1 ∧ (wr 0x7002#16 wd).enable = s.csr.enable) ∧
    (∀ wd, (wr 0x7000#16 wd).load = wd ∧ (wr 0x7000#16 wd).reload = s.csr.reload ∧
      (wr 0x7000#16 wd).en = s.csr.en ∧ (wr 0x7000#16 wd).enable = s.csr.enable) ∧
    (∀ wd, (wr 0x7001#16 wd).load = s.csr.load ∧ (wr 0x7001#16 wd).reload = wd ∧
      (wr 0x7001#16 wd).en = s.csr.en ∧ (wr 0x7001#16 wd).enable = s.csr.enable) := by
  rw [← CramsocTimerState.toQ_ofQ st]; generalize CramsocTimerState.ofQ st = s
  simp only [CramsocTimerState.ofQ_toQ]
  rcases s with ⟨⟨ld, rl, en, us, ur, pr, pd, ev⟩, core, rb⟩; have hA := tm_addr_facts
  refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    dsimp only [QSeqModule.stepFn, qCramsocTimer, mkSeq, stepCramsocTimer, stepCsrPulseReg,
      csrStorage, csrStorageInit, csrHit, qLoBits, CramsocTimerState.qtype,
      CramsocTimerCsrState.qtype, CramsocTimerCoreState.qtype, CramsocTimerIn.qtype,
      CramsocTimerOut.qtype, CramsocTimerState.toQ, CramsocTimerState.ofQ,
      CramsocTimerCsrState.toQ, CramsocTimerCsrState.ofQ, CsrTxn.toQ, QFns.interp, QEExpr.interp,
      QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QPath.plug,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  · simp only [quartz_simp, hA.2.2.2.2.2, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, ↓reduceIte]
  · simp only [hA, quartz_simp, beq_self_eq_true,
      show (0x7006#16 == 0x7007#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, show (0x7002#16 == 0x7000#16)
      = false by decide, show (0x7002#16 == 0x7001#16) = false by decide,
      show (0x7002#16 == 0x7007#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, BitVec.extractLsb'_eq_self,
      show (0x7000#16 == 0x7001#16) = false by decide, show (0x7000#16 == 0x7002#16) = false
        by decide, show (0x7000#16 == 0x7007#16) = false by decide, ↓reduceIte, and_self]
  · simp only [hA, quartz_simp, beq_self_eq_true, BitVec.extractLsb'_eq_self,
      show (0x7001#16 == 0x7000#16) = false by decide, show (0x7001#16 == 0x7002#16) = false
        by decide, show (0x7001#16 == 0x7007#16) = false by decide, ↓reduceIte, and_self]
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
  intro st1 st2w st2 st3 st4 st5 st6 t2w t6; have m1W := csrSubsys_m1Wr_steps baseIn
  have qT := fun s => (qCramsocTimer_csr_steps s).1 0#16 0#32; have sT := qCramsocTimer_csr_steps
  obtain ⟨hBr1, _, _, h1a, h1b, _, _⟩ := m1W st0 _ 0#32 hRst hAclk hBr hInM1.1
  obtain ⟨hBr2, _, _, h2a, h2b, _, _⟩ := m1W st1 _ 1#32 hRst hAclk hBr1 hInM1.2.1
  obtain ⟨hBr3, _, _, h3a, h3b, _, _⟩ := m1W st2 _ 0#32 hRst hAclk hBr2 hInM1.2.2.1
  obtain ⟨hBr4, _, _, h4a, h4b, _, _⟩ := m1W st3 _ 0#32 hRst hAclk hBr3 hInM1.2.2.2.1
  obtain ⟨hBr5, _, _, h5a, h5b, _, _⟩ := m1W st4 _ BOOT0_TIMER0_RELOAD hRst hAclk hBr4 hInM1.2.2.2.2
  obtain ⟨hBr6, _, _, h6a, h6b, _, _⟩ := m1W st5 _ 1#32 hRst hAclk hBr5 hInM1.2.2.1
  have h1 : (CramsocTimerState.ofQ st1.2.2.2.2.1).csr.enable = 0#1 := by
    dsimp only [st1]; rw [h1b, (qT _).2.2.2, h1a, hAdr.1]; exact ((sT _).2.1 0#32).trans (by decide)
  have h2w : t2w.csr.pendingR = 1#1 ∧ t2w.csr.pendingRe = 1#1 := by
    dsimp only [t2w, st2w]; rw [h2a, hAdr.2.1]
    exact ⟨((sT _).2.2.1 1#32).1.trans (by decide), ((sT _).2.2.1 1#32).2.1⟩
  have h2 : (CramsocTimerState.ofQ st2.2.2.2.2.1).csr.enable = 0#1 := by
    dsimp only [st2]; rw [h2b, (qT _).2.2.2, h2a, hAdr.2.1]; exact ((sT _).2.2.1 1#32).2.2.trans h1
  have h3 : (CramsocTimerState.ofQ st3.2.2.2.2.1).csr.enable = 0#1 := by
    dsimp only [st3]; rw [h3b, (qT _).2.2.2, h3a, hAdr.2.2.1]
    exact ((sT _).2.2.2.1 0#32).2.2.2.trans h2
  have h4 : (CramsocTimerState.ofQ st4.2.2.2.2.1).csr.load = 0#32 ∧
      (CramsocTimerState.ofQ st4.2.2.2.2.1).csr.enable = 0#1 := by
    dsimp only [st4]; rw [h4b, (qT _).1, (qT _).2.2.2, h4a, hAdr.2.2.2.1]
    exact ⟨((sT _).2.2.2.2.1 0#32).1, ((sT _).2.2.2.2.1 0#32).2.2.2.trans h3⟩
  have h5 : (CramsocTimerState.ofQ st5.2.2.2.2.1).csr.load = 0#32 ∧
      (CramsocTimerState.ofQ st5.2.2.2.2.1).csr.reload = BOOT0_TIMER0_RELOAD ∧
      (CramsocTimerState.ofQ st5.2.2.2.2.1).csr.enable = 0#1 := by
    have hb := (sT st4.2.2.2.2.1).2.2.2.2.2 BOOT0_TIMER0_RELOAD; dsimp only [st5]
    rw [h5b, (qT _).1, (qT _).2.1, (qT _).2.2.2, h5a, hAdr.2.2.2.2]
    exact ⟨hb.1.trans h4.1, hb.2.1, hb.2.2.2.trans h4.2⟩
  have h6 : t6.csr.load = 0#32 ∧ t6.csr.reload = BOOT0_TIMER0_RELOAD ∧
      t6.csr.en = 1#1 ∧ t6.csr.enable = 0#1 := by
    have hb := (sT st5.2.2.2.2.1).2.2.2.1 1#32; dsimp only [t6, st6]
    rw [h6b, (qT _).1, (qT _).2.1, (qT _).2.2.1, (qT _).2.2.2, h6a, hAdr.2.2.1]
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
