/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Boot0QuartzInit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation
/-! # Baochip-1x M0 / M1 MMIO Fabric Base Helpers & M0 Read Round-Trip (`<= std3`) -/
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
@[expose] public def CsrBridgeIdleInv (br : CsrBridgeState) : Prop :=
  br.axiliteState = .idle ∧ br.awReqCnt = 0#8 ∧ br.arReqCnt = 0#8
public theorem AdapterRdIdleInv.to_mRreadyInv {rd : AdapterRdState.qtype.interp}
    (h : AdapterRdIdleInv rd) : AdapterRdMRreadyInv rd := by
  intro h1; rw [h.2.2.2.2] at h1; exact absurd h1 (by decide)
public theorem AdapterWrIdleInv.to_isArch {wr : AdapterWrState.qtype.interp}
    (h : AdapterWrIdleInv wr) : AdapterWrStateIsArch wr := by
  unfold AdapterWrStateIsArch; rw [h.1]; trivial
public theorem CsrBridgeIdleInv.to_hwInv {br : CsrBridgeState} (h : CsrBridgeIdleInv br) :
    CsrBridgeHwInv br :=
  ⟨(by rw [h.1]; trivial), (by rw [h.1]; exact h.2.1), (by rw [h.1]; exact h.2.2),
   fun hc => (by rw [h.1] at hc; cases hc), fun hc => (by rw [h.1] at hc; cases hc)⟩
@[expose]
public noncomputable def stepAdRdFn (rst : BitVec 1) (sAr : AxiAdapterAddrChan.qtype.interp)
    (sRready mArready : BitVec 1) (mR : AxiLiteR.qtype.interp)
    (rd : AdapterRdState.qtype.interp) : AdapterRdState.qtype.interp :=
  (stepAdapterRd (var := QType.interp) (fn := QType.interpFn)
    (.var rst) (.var sAr) (.var sRready) (.var mArready) (.var mR) (.var rd)).interp
@[expose]
public noncomputable def stepAdWrFn (rst : BitVec 1) (sAw : AxiAdapterAddrChan.qtype.interp)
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
@[expose]
public noncomputable def stepCsrBr (st : CsrBridgeState) (bus : CsrBusCore) (datR : BitVec 32) :
    CsrBridgeStepOut :=
  CsrBridgeStepOut.ofQ ((csrBridgeFn QType.interp QType.interpFn).interp
    (CsrBridgeStepIn.toQ { rst := 0#1, st := st, bus := bus, datR := datR }))
private noncomputable def m0RdCmd (rd : AdapterRdState.qtype.interp) : ExtSocPeriphsCmd :=
  { awValid := 0#1, awAddr := 0#32, wValid := 0#1, wData := 0#32, wStrb := 0#4, bReady := 0#1
  , arValid := qget(rd.mAr.valid), arAddr := qget(rd.mAr.addr), rReady := qget(rd.mRready) }
@[expose] public noncomputable def m0WrCmd (wr : AdapterWrState.qtype.interp) : ExtSocPeriphsCmd :=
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
/-! ## 2. Low-Level Crossbar, Adapter & `CsrBridge` Evaluation Lemmas -/
public abbrev mkAdRd (st id : BitVec 1) (addr : BitVec 32) (b : BitVec 8) (sz : BitVec 3)
    (arR rId : BitVec 1) (rD : BitVec 32) (rRp : BitVec 2) (rL rV : BitVec 1)
    (arA : BitVec 32) (arP : BitVec 3) (arV mRr : BitVec 1) : AdapterRdState.qtype.interp :=
  (st, id, addr, b, sz, arR, (rId, rD, rRp, rL, rV, ()), (arA, arP, arV, ()), mRr, ())
public abbrev mkAdWr (st : BitVec 2) (id : BitVec 1) (addr : BitVec 32) (b : BitVec 8)
    (sz : BitVec 3) (bA fX awR wR bid : BitVec 1) (br : BitVec 2) (bV : BitVec 1)
    (awA : BitVec 32) (awP : BitVec 3) (awV : BitVec 1) (wD : BitVec 32) (wS : BitVec 4)
    (wV mBr : BitVec 1) : AdapterWrState.qtype.interp :=
  (st, id, addr, b, sz, bA, fX, (awR, wR, bid, br, bV, ()), (awA, awP, awV, ()),
   (wD, wS, wV, ()), mBr, ())
public abbrev mkBrSt (s : CsrBridgeFsm) (lr a0 a1 : BitVec 1) (wc rc : BitVec 8) :
    CsrBridgeState :=
  { axiliteState := s, lastWasRead := lr, awSel := a0, arSel := a1, awReqCnt := wc, arReqCnt := rc }
public abbrev mkCsrBus (awV wV bR arV rR : BitVec 1) (awA arA : BitVec 30)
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
private theorem addrRouterEval_ap_cases (ap : AxiAperture.qtype.interp)
    {sAid top4 sAv mAr exH mRc sCp sCl st sa ma mSel tc t0id t0m t0c t1i t1m} :
    let r := addrRouterEval 0#1 sAid top4 sAv mAr exH mRc sCp sCl
      (mkAddrSt st sa ma mSel 0#1 0#1 tc t0id t0m t0c t1i t1m 0#5)
    ((sAv, sCl, st, sa, ma, tc, t0c) = (1#1, 0#1, 0#1, 0#1, 0#1, 0#5, 0#5) →
      (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
        (.var top4)).interp = (1#1, ap) →
      r = (mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 1#1)) ∧
    ((mAr, sCl, st, sa, ma, mSel, tc, t0id, t0m, t0c) =
      (0#1, 0#1, 1#1, 0#1, 1#1, ap, 1#5, sAid, ap, 1#5) →
      r = (mkAddrSt 1#1 0#1 1#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    ((mAr, exH, sCl, st, sa, ma, mSel, tc, t0id, t0m, t0c) =
      (1#1, 0#1, 0#1, 1#1, 0#1, 1#1, ap, 1#5, sAid, ap, 1#5) →
      r = (mkAddrSt 0#1 1#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    ((sCl, st, sa, ma, mSel, tc, t0id, t0m, t0c) =
      (0#1, 0#1, 1#1, 0#1, ap, 1#5, sAid, ap, 1#5) →
      r = (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    ((sAv, sCl, st, sa, ma, mSel, tc, t0id, t0m, t0c) =
      (0#1, 0#1, 0#1, 0#1, 0#1, ap, 1#5, sAid, ap, 1#5) →
      r = (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 1#5 sAid ap 1#5 t1i t1m 0#5, 0#1)) ∧
    ((sAv, sCp, sCl, st, sa, ma, mSel, tc, t0id, t0m, t0c) =
      (0#1, sAid, 1#1, 0#1, 0#1, 0#1, ap, 1#5, sAid, ap, 1#5) →
      r = (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 sAid ap 0#5 t1i t1m 0#5, 0#1)) := by
  dsimp only; let F := fun sAv mAr exH mRc sCp sCl st sa ma mSel tc t0id t0m t0c =>
    addrRouterEval 0#1 sAid top4 sAv mAr exH mRc sCp sCl
      (mkAddrSt st sa ma mSel 0#1 0#1 tc t0id t0m t0c t1i t1m 0#5)
  rw [show addrRouterEval 0#1 sAid top4 sAv mAr exH mRc sCp sCl
    (mkAddrSt st sa ma mSel 0#1 0#1 tc t0id t0m t0c t1i t1m 0#5) =
    F sAv mAr exH mRc sCp sCl st sa ma mSel tc t0id t0m t0c from rfl]
  generalize hR : F = fn
  dsimp only [F, addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
    CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
    AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct] at hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h; simp only [Prod.mk.injEq] at h
  intro hDec; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]
  rw [show (AddrMap.decodeCrossbarAperture (var := QType.interp)
    (fn := QType.interpFn) (.var top4)).interp = (1#1, ap) from hDec]
  simp only [show (0#1 : BitVec 1).toNat = 0 from rfl, show (1#1 : BitVec 1).toNat = 1 from rfl,
    show (0#5 : BitVec 5).extractLsb' 4 1 = 0#1 by decide,
    show (0#5 : BitVec 5) + 1#5 = 1#5 by decide, QVec.getD, QVec.modify, QVec.replicate,
    QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]; rfl
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]
  rcases bv1_cases t0id with rfl | rfl <;>
    simp only [show (0#1 : BitVec 1).toNat = 0 from rfl, show (1#1 : BitVec 1).toNat = 1 from rfl,
      show (1#5 : BitVec 5) - 1#5 = 0#5 by decide, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
  all_goals
    simp only [show (0#1 : BitVec 1).toNat = 0 from rfl, show (1#1 : BitVec 1).toNat = 1 from rfl,
      QVec.getD, QVec.modify, QVec.replicate, QType.structGetAt, quartz_simp, beq_self_eq_true,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl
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
public abbrev burstInc (sz : BitVec 3) : BitVec 32 :=
  (qBurstStepBytes (var := QType.interp) (fn := QType.interpFn) (.var sz)).interp
private theorem adapterRd_steps {st id addr b bSz arR rId rD rRp rL rV arA arP arV mRr}
    {sAr : AxiAdapterAddrChan.qtype.interp} {sRr mArr} {mR : AxiLiteR.qtype.interp} :
    let res := stepAdRdFn 0#1 sAr sRr mArr mR
      (mkAdRd st id addr b bSz arR rId rD rRp rL rV arA arP arV mRr)
    ((st, arR, rV, arV, mRr) = (0#1, 1#1, 0#1, 0#1, 0#1) → qget(sAr.valid) = 0#1 →
      res = mkAdRd 0#1 id addr b bSz 1#1 rId rD rRp rL 0#1 arA arP 0#1 0#1) ∧
    ((st, arR, rV, arV, mRr, qget(sAr.len), qget(sAr.valid)) =
      (0#1, 1#1, 0#1, 0#1, 0#1, 0#8, 1#1) →
      res = mkAdRd 1#1 qget(sAr.id) qget(sAr.addr) 0#8 qget(sAr.size) 0#1 rId rD rRp rL 0#1
        qget(sAr.addr) qget(sAr.prot) 1#1 0#1) ∧
    ((st, b, arR, rV, arV, mRr, mArr) = (1#1, 0#8, 0#1, 0#1, 1#1, 0#1, 1#1) →
      res = mkAdRd 1#1 id addr 0#8 bSz 0#1 rId rD rRp rL 0#1 arA arP 0#1 0#1) ∧
    ((st, b, arR, rV, arV, mRr) = (1#1, 0#8, 0#1, 0#1, 0#1, 0#1) →
      res = mkAdRd 1#1 id addr 0#8 bSz 0#1 rId rD rRp rL 0#1 arA arP 0#1 1#1) ∧
    ((st, b, arR, rV, arV, mRr, qget(mR.valid)) = (1#1, 0#8, 0#1, 0#1, 0#1, 1#1, 1#1) →
      res = mkAdRd 0#1 id (addr + burstInc bSz) 0xFF#8 bSz 1#1 id qget(mR.data) qget(mR.resp)
        1#1 1#1 arA arP 0#1 0#1) ∧
    ((st, arR, rId, rL, rV, arV, mRr) = (0#1, 1#1, id, 1#1, 1#1, 0#1, 0#1) → qget(sAr.valid) = 0#1 →
      res = mkAdRd 0#1 id addr b bSz 1#1 id rD rRp 1#1 (BitVec.ofBool (sRr == 0#1))
        arA arP 0#1 0#1) := by
  rcases sAr with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aV, ⟨⟩⟩
  rcases mR with ⟨rData, rResp, rVal, ⟨⟩⟩; dsimp only [QPath.get, QType.structGetAt]
  let F := fun st b arR rId rL rV arV mRr aLen aV mArr rVal =>
    stepAdRdFn 0#1 (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aV, ()) sRr mArr
      (rData, rResp, rVal, ()) (mkAdRd st id addr b bSz arR rId rD rRp rL rV arA arP arV mRr)
  rw [show stepAdRdFn 0#1 (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aV, ()) sRr mArr
    (rData, rResp, rVal, ()) (mkAdRd st id addr b bSz arR rId rD rRp rL rV arA arP arV mRr) =
    F st b arR rId rL rV arV mRr aLen aV mArr rVal from rfl]
  generalize hR : F = fn
  dsimp only [F, stepAdRdFn, stepAdapterRd, qResetIf, burstInc, mkAdRd, AdapterRdState.qtype,
    AxiRNoUserChan.qtype, AxiLiteAddr.qtype, AxiAdapterAddrChan.qtype, AxiLiteR.qtype,
    AdapterRdFsm.toQ, AdapterRdFsm.idle, AdapterRdFsm.burst, QExpr.btrue, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct] at hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h; simp only [Prod.mk.injEq] at h
  intro hA; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; subst hA; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  intro hA; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; subst hA; rw [← hR]
  rcases bv1_cases sRr with rfl | rfl <;>
    simp only [quartz_simp, beq_self_eq_true, show ((0#1 : BitVec 1) = 1#1) ↔ False by decide,
      ↓reduceIte] <;> rfl
  all_goals
    simp only [quartz_simp, beq_self_eq_true, show ((0#1 : BitVec 1) = 1#1) ↔ False by decide,
      ↓reduceIte]; rfl
public theorem adapterWr_steps {st id addr b bSz bA fX awR wR bid br bV awA awP awV wD wS wV mBr}
    {sAw : AxiAdapterAddrChan.qtype.interp} {sW : AxiAdapterWChan.qtype.interp} {sBr mAwr mWr}
    {mB : AxiLiteB.qtype.interp} :
    let res := stepAdWrFn 0#1 sAw sW sBr mAwr mWr mB
      (mkAdWr st id addr b bSz bA fX awR wR bid br bV awA awP awV wD wS wV mBr)
    ((st, awR, wR, bV, awV, wV, mBr) = (0#2, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1) →
      qget(sAw.valid) = 0#1 →
      res = mkAdWr 0#2 id addr b bSz bA 1#1 1#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 0#1) ∧
    ((st, awR, wR, bV, awV, wV, mBr, qget(sAw.len), qget(sAw.valid)) =
      (0#2, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#8, 1#1) →
      res = mkAdWr 1#2 qget(sAw.id) qget(sAw.addr) 0#8 qget(sAw.size) 1#1 1#1 0#1 1#1 bid br 0#1
        qget(sAw.addr) qget(sAw.prot) 1#1 wD wS 0#1 0#1) ∧
    ((st, b, bA, fX, awR, wR, bV, awV, wV, mBr, qget(sW.valid)) =
      (1#2, 0#8, 1#1, 1#1, 0#1, 1#1, 0#1, 1#1, 0#1, 0#1, 1#1) →
      res = mkAdWr 3#2 id (addr + burstInc bSz) 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 awA awP
        (BitVec.ofBool (mAwr == 0#1)) qget(sW.data) qget(sW.strb) 1#1 0#1) ∧
    ((st, b, bA, fX, awR, wR, bV, awV, wV, mBr, mWr) =
      (3#2, 0xFF#8, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 1#1) →
      res = mkAdWr 3#2 id addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 1#1) ∧
    ((st, b, bA, fX, awR, wR, bV, awV, wV, mBr, mAwr, mWr) =
      (3#2, 0xFF#8, 0#1, 1#1, 0#1, 0#1, 0#1, 1#1, 1#1, 0#1, 1#1, 1#1) →
      res = mkAdWr 3#2 id addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 0#1) ∧
    ((st, b, bA, fX, awR, wR, bV, awV, wV, mBr) =
      (3#2, 0xFF#8, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1) →
      res = mkAdWr 3#2 id addr 0xFF#8 bSz 0#1 1#1 0#1 0#1 bid br 0#1 awA awP 0#1 wD wS 0#1 1#1) ∧
    ((st, b, bA, fX, awR, wR, bV, awV, wV, mBr, qget(mB.valid)) =
      (3#2, 0xFF#8, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 1#1) →
      res = mkAdWr 0#2 id addr 0xFF#8 bSz 0#1 0#1 1#1 0#1 id qget(mB.resp) 1#1 awA awP 0#1 wD wS
        0#1 0#1) ∧
    ((st, b, bA, awR, wR, bid, bV, awV, wV, mBr) =
      (0#2, 0xFF#8, 0#1, 1#1, 0#1, id, 1#1, 0#1, 0#1, 0#1) → qget(sAw.valid) = 0#1 →
      res = mkAdWr 0#2 id addr 0xFF#8 bSz 0#1 1#1 1#1 0#1 id br (BitVec.ofBool (sBr == 0#1))
        awA awP 0#1 wD wS 0#1 0#1) := by
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aV, ⟨⟩⟩
  rcases sW with ⟨swD, swS, swL, swV, ⟨⟩⟩; rcases mB with ⟨mbR, mbV, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt]
  let F := fun st b bA fX awR wR bid bV awV wV mBr aLen aV swV mAwr mWr mbV =>
    stepAdWrFn 0#1 (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aV, ())
      (swD, swS, swL, swV, ()) sBr mAwr mWr (mbR, mbV, ())
      (mkAdWr st id addr b bSz bA fX awR wR bid br bV awA awP awV wD wS wV mBr)
  rw [show stepAdWrFn 0#1 (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aV, ())
    (swD, swS, swL, swV, ()) sBr mAwr mWr (mbR, mbV, ())
    (mkAdWr st id addr b bSz bA fX awR wR bid br bV awA awP awV wD wS wV mBr) =
    F st b bA fX awR wR bid bV awV wV mBr aLen aV swV mAwr mWr mbV from rfl]
  generalize hR : F = fn
  dsimp only [F, stepAdWrFn, stepAdapterWr, qResetIf, burstInc, mkAdWr, AdapterWrState.qtype,
    AxiWrSlaveOut.qtype, AxiLiteAddr.qtype, AxiLiteW.qtype, AxiAdapterAddrChan.qtype,
    AxiAdapterWChan.qtype, AxiLiteB.qtype, AdapterWrFsm.toQ, AdapterWrFsm.idle,
    AdapterWrFsm.data, AdapterWrFsm.resp, AdapterWrFsm.reserved2, AxiResp.toQ, AxiResp.okay,
    QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct] at hR
  have hSimp : ((0#1 : BitVec 1) = 1#1 ↔ False) ∧ (0#2 == 1#2) = false ∧ (0#2 == 3#2) = false ∧
    (1#2 == 0#2) = false ∧ (1#2 == 3#2) = false ∧ (3#2 == 0#2) = false ∧
    (3#2 == 1#2) = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h; simp only [Prod.mk.injEq] at h
  intro hA; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; subst hA; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]
  rcases bv1_cases mAwr with rfl | rfl <;>
    simp only [quartz_simp, beq_self_eq_true, hSimp, ↓reduceIte] <;> rfl
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]; rotate_left
  intro hA; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; subst hA; rw [← hR]
  rcases bv1_cases sBr with rfl | rfl <;>
    simp only [quartz_simp, beq_self_eq_true, hSimp, ↓reduceIte] <;> rfl
  all_goals simp only [quartz_simp, beq_self_eq_true, hSimp, ↓reduceIte]; rfl
public theorem csrBridge_m1_steps {s lr as0 as1 wc rc awV wV bR arV rR awA arA wS wD datR} :
    let o := stepCsrBr (mkBrSt s lr as0 as1 wc rc) (mkCsrBus awV wV bR arV rR awA arA wS wD) datR
    ((s, wc, rc, wV, bR, arV, rR) = (.idle, 0#8, 0#8, 0#1, 0#1, 0#1, 0#1) →
      o.next.axiliteState = .idle ∧ o.next.awReqCnt = 0#8 ∧ o.next.arReqCnt = 0#8 ∧
      o.rsp.awReady = 0#1 ∧ o.rsp.wReady = 0#1 ∧ o.rsp.bValid = 0#1 ∧
      o.rsp.arReady = 0#1 ∧ o.rsp.rValid = 0#1 ∧ o.txn.we = 0#1) ∧
    ((s, wc, rc, awV, wV, bR, arV, rR, awA, wS, wD) =
      (.idle, 0#8, 0#8, 0#1, 0#1, 0#1, 1#1, 0#1, 0#30, 0#4, 0#32) →
      arA.extractLsb' 16 14 = csrBaseTag →
      o.next = mkBrSt .readRsp lr 0#1 1#1 0#8 1#8 ∧ o.rsp.arReady = 1#1 ∧ o.rsp.rValid = 0#1 ∧
      o.txn.we = 0#1 ∧ o.txn.adr = arA.extractLsb' 0 16) ∧
    ((s, as1, wc, rc, awV, wV, bR, arV, awA, wS, wD) =
      (.readRsp, 1#1, 0#8, 1#8, 0#1, 0#1, 0#1, 0#1, 0#30, 0#4, 0#32) →
      (rR = 0#1 → o.next = mkBrSt .readRsp 1#1 0#1 1#1 0#8 1#8 ∧ o.txn.we = 0#1 ∧
        o.txn.adr = arA.extractLsb' 0 16) ∧
      (rR = 1#1 → o.next = mkBrSt .idle 1#1 0#1 1#1 0#8 0#8 ∧ o.rsp.rValid = 1#1 ∧
        o.rsp.rResp = 0#2 ∧ o.rsp.rData = datR ∧ o.txn.we = 0#1 ∧ o.txn.re = 1#1 ∧
        o.txn.adr = arA.extractLsb' 0 16)) ∧
    ((s, wc, rc, awV, wV, bR, arV, rR, arA) =
      (.idle, 0#8, 0#8, 1#1, 1#1, 0#1, 0#1, 0#1, 0#30) →
      awA.extractLsb' 16 14 = csrBaseTag → wS ≠ 0#4 →
      o.next = mkBrSt .writeRsp lr 1#1 0#1 1#8 0#8 ∧ o.rsp.awReady = 1#1 ∧ o.rsp.wReady = 1#1 ∧
      o.rsp.bValid = 0#1 ∧
      o.txn = { we := 1#1, re := 0#1, adr := awA.extractLsb' 0 16, wdata := wD }) ∧
    ((s, as0, wc, rc, awV, wV, arV, rR, arA) =
      (.writeRsp, 1#1, 1#8, 0#8, 0#1, 0#1, 0#1, 0#1, 0#30) →
      (bR = 0#1 → o.next = mkBrSt .writeRsp 0#1 1#1 0#1 1#8 0#8 ∧ o.txn.we = 0#1) ∧
      (bR = 1#1 → o.next = mkBrSt .idle 0#1 1#1 0#1 0#8 0#8 ∧ o.rsp.bValid = 1#1 ∧
        o.rsp.bResp = 0#2 ∧ o.txn = { we := 0#1, re := 0#1, adr := 0#16, wdata := wD })) := by
  dsimp only; let F := fun s as0 as1 wc rc awV wV bR arV rR awA arA wS wD =>
    stepCsrBr (mkBrSt s lr as0 as1 wc rc) (mkCsrBus awV wV bR arV rR awA arA wS wD) datR
  rw [show stepCsrBr (mkBrSt s lr as0 as1 wc rc) (mkCsrBus awV wV bR arV rR awA arA wS wD) datR =
    F s as0 as1 wc rc awV wV bR arV rR awA arA wS wD from rfl]
  generalize hR : F = fn
  dsimp only [F, stepCsrBr, csrBridgeFn, stepCsrBridgeCore, stepSatUpDown8, mkBrSt, mkCsrBus,
    CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype,
    CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype,
    CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ, CsrBridgeState.toQ, CsrBridgeState.ofQ,
    CsrBusCore.toQ, CsrTxn.ofQ, CsrAxilRsp.ofQ, CsrBridgeFsm.toQ, CsrBridgeFsm.ofQ,
    CsrBridgeFsm.idle, CsrBridgeFsm.readRsp, CsrBridgeFsm.writeRsp,
    QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct] at hR
  have hF : ((0#1 : BitVec 1) = 1#1 ↔ False) ∧ (0#2 == 1#2) = false ∧ (0#2 == 2#2) = false ∧
    (1#2 == 0#2) = false ∧ (1#2 == 2#2) = false ∧ (2#2 == 0#2) = false ∧ (2#2 == 1#2) = false ∧
    (1#8 == 0#8) = false ∧ (!((0#8 : BitVec 8) == 255#8)) = true ∧ (0#8 + 1#8) = 1#8 ∧
    (1#8 - 1#8) = 0#8 ∧ (BitVec.extractLsb' 16 14 (0#30 : BitVec 30) == csrBaseTag) = false := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h; simp only [Prod.mk.injEq] at h
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hR]
    rcases bv1_cases lr with rfl | rfl <;> rcases bv1_cases awV with rfl | rfl <;>
      simp only [quartz_simp, beq_self_eq_true, hF, ↓reduceIte, and_self]
  · intro hTag; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← hR]; simp only [hTag, quartz_simp, beq_self_eq_true, hF, Bool.false_eq_true,
      ↓reduceIte, and_self]
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨fun hr => ?_, fun hr => ?_⟩ <;>
      (subst hr; rw [← hR]; simp only [quartz_simp, beq_self_eq_true, hF, Bool.false_eq_true,
        ↓reduceIte, and_self])
  · intro hTag hStrb; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hNe : (!(wS == 0#4)) = true := by simp [hStrb]
    rw [← hR]; simp only [hTag, hNe, quartz_simp, beq_self_eq_true, hF, Bool.false_eq_true,
      ↓reduceIte, and_self]
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨fun hb => ?_, fun hb => ?_⟩ <;>
      (subst hb; rw [← hR]; simp only [quartz_simp, beq_self_eq_true, hF, Bool.false_eq_true,
        ↓reduceIte, and_self])
private theorem mkAddrSt_projs_l (st sa ma : BitVec 1) (ms : AxiAperture.qtype.interp)
    (dec rc : BitVec 1) (tc : BitVec 5) (t0id : BitVec 1) (t0m : AxiAperture.qtype.interp)
    (t0c : BitVec 5) (t1id : BitVec 1) (t1m : AxiAperture.qtype.interp) (t1c : BitVec 5) :
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mAvalid) = ma ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.sAready) = sa ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mSelect) = ms ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mRcValid) = rc ∧
    qget((mkAddrSt st sa ma ms dec rc tc t0id t0m t0c t1id t1m t1c) .ctrl.mDecerr) = dec :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
public theorem m0_top4_dec (aAddr : BitVec 32) (hM0 : InM0Addr aAddr) :
    (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (aAddr.extractLsb' 28 4))).interp = (1#1, AxiAperture.m0.toQ) := by
  rcases m0Aperture_extract_top4 aAddr hM0 with h | h <;> rw [h] <;> rfl
public theorem m1_top4_dec (aAddr : BitVec 32) (hM1 : InM1CsrAddr aAddr) :
    (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var (aAddr.extractLsb' 28 4))).interp = (1#1, AxiAperture.m1.toQ) := by
  rw [(m1CsrAperture_extract aAddr hM1).1]; rfl
public theorem m1_extract_csrAdr (pa : BitVec 32) :
    (pa.extractLsb' 2 30).extractLsb' 0 16 = pa.extractLsb' 2 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, show i < 30 by omega, Nat.zero_add,
    Bool.true_and]
private theorem cb_bv_facts :
    pack4Bits 0#1 0#1 0#1 0#1 = 0#4 ∧ pack4Bits 0#1 0#1 0#1 1#1 = 1#4 ∧
    pack4Bits 0#1 0#1 1#1 0#1 = 2#4 ∧ (0#2 == 0#2) = true ∧ (0#2 == 1#2) = false ∧
    (0#2 == 2#2) = false ∧ (0#2 == 3#2) = false ∧ (1#2 == 0#2) = false ∧ (1#2 == 1#2) = true ∧
    (1#2 == 2#2) = false ∧ (1#2 == 3#2) = false ∧
    (@BEq.beq (BitVec 2) _ AxiAperture.m0.toQ 0#2) = true ∧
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
    (0#2).extractLsb' 0 1 = 0#1 ∧ (0#2).extractLsb' 1 1 = 0#1 ∧ (1#2).extractLsb' 0 1 = 1#1 ∧
    (1#2).extractLsb' 1 1 = 0#1 ∧ (0#4).extractLsb' 0 1 = 0#1 ∧ (0#4).extractLsb' 1 1 = 0#1 ∧
    (1#4).extractLsb' 0 1 = 1#1 ∧ (1#4).extractLsb' 1 1 = 0#1 ∧ (1#4).extractLsb' 2 1 = 0#1 ∧
    (1#4).extractLsb' 3 1 = 0#1 ∧ (2#4).extractLsb' 0 1 = 0#1 ∧ (2#4).extractLsb' 1 1 = 1#1 ∧
    (2#4).extractLsb' 2 1 = 0#1 ∧ (2#4).extractLsb' 3 1 = 0#1 ∧ ((0#1 : BitVec 1) = 1#1 ↔ False) ∧
    (QUnop.slice 1 1).interp 0#2 = 0#1 ∧ (QUnop.slice 0 1).interp 0#2 = 0#1 ∧
    (QUnop.slice 1 1).interp 1#2 = 0#1 ∧ (QUnop.slice 0 1).interp 1#2 = 1#1 := by decide
public abbrev mkM3d {α : Type} (x y z : α) :=
  qv3 (x, 0#1, 0#1, ()) (y, 0#1, 0#1, ()) (z, 0#1, 0#1, ())
public abbrev mkM3 {α : Type} (x : α) := mkM3d x x x
public abbrev mkM3v0 {α : Type} (x : α) :=
  qv3 (x, 0#1, 1#1, ()) (x, 0#1, 0#1, ()) (x, 0#1, 0#1, ())
public abbrev mkM3v1 {α : Type} (x : α) :=
  qv3 (x, 0#1, 0#1, ()) (x, 0#1, 1#1, ()) (x, 0#1, 0#1, ())
public abbrev z3 : QVec (BitVec 1) 3 := qv3 0#1 0#1 0#1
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
  let ar0 := fun {a b c d e f g h i j k l m n o p q r} =>
    @addrRouterEval_ap_cases AxiAperture.m0.toQ a b c d e f g h i j k l m n o p q r
  let ar1 := fun {a b c d e f g h i j k l m n o p q r} =>
    @addrRouterEval_ap_cases AxiAperture.m1.toQ a b c d e f g h i j k l m n o p q r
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
        simp only [ite_self]; rw [ar0.1 rfl hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hp0, hPO, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.2.1, rE.1, rE.1]; simp only [hSaA, ite_self, quartz_simp]
        rw [ar0.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p0 hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hp0, hPO, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.2.2.1, rE.1, rE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [hSaA, quartz_simp, ↓reduceIte]
        rw [ar0.2.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p0 hAr hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hAr, hp0, hPO, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.2.2.2.1, rE.1, rE.1]
        simp only [hSaA, quartz_simp]; rw [ar0.2.2.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro _ p0 hp0; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hp0, hPO, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.2.2.2.2.1, rE.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar0.2.2.2.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p0 hp0 hRl; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hp0, hRl, hPO, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.2.2.2.2.1, rE.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar0.2.2.2.2.1 rfl, bE.1]; rfl), rfl⟩
    · intro p0 hp0 hRl hId; refine (dR _ 1#4 1#1 0#2 7#3 _ _ _ sI p0 pOth).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hp0, hRl, hId, hPO, hP2, hF, quartz_simp, ↓reduceIte,
        QExpr.interp, QUnop.interp]; rw [rE.2.2.2.2.2, rE.1, rE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [hSaI, quartz_simp, ↓reduceIte]
      rw [bE.2.1, ar0.2.2.2.2.2 rfl]; rfl
  · simp only [↓reduceIte] at hDec ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p1 hp1; exact ⟨_, (dR _ 0#4 0#1 rGe rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hPO, hp1, hP2, quartz_simp]; rw [rE.1, rE.1, rE.1]
        simp only [ite_self]; rw [ar1.1 rfl hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hPO, hp1, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.1, rE.2.1, rE.1]; simp only [hSaA, ite_self, quartz_simp]
        rw [ar1.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p1 hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hPO, hp1, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.1, rE.2.2.1, rE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [hSaA, quartz_simp, ↓reduceIte]
        rw [ar1.2.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p1 hAr hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hAr, hPO, hp1, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.1, rE.2.2.2.1, rE.1]
        simp only [hSaA, quartz_simp]; rw [ar1.2.2.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro _ p1 hp1; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hPO, hp1, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.1, rE.2.2.2.2.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar1.2.2.2.2.1 rfl, arb4Eval_cases.1]; rfl), rfl⟩
    · intro p1 hp1 hRl; exact ⟨_, (dR _ 0#4 0#1 0#2 rMk _ _ _ sI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hPO, hp1, hRl, hP2, hF, quartz_simp, QExpr.interp,
          QUnop.interp]; rw [rE.1, rE.2.2.2.2.1, rE.1]
        simp only [hSaI, quartz_simp]; rw [ar1.2.2.2.2.1 rfl, bE.2.2.1]; rfl), rfl⟩
    · intro p1 hp1 hRl hId; refine (dR _ 2#4 1#1 1#2 6#3 _ _ _ sI pOth p1).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hPO, hp1, hRl, hId, hP2, hF, quartz_simp, ↓reduceIte,
        QExpr.interp, QUnop.interp]; rw [rE.1, rE.2.2.2.2.2, rE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [hSaI, quartz_simp, ↓reduceIte]
      rw [bE.2.2.2, ar1.2.2.2.2.2 rfl]; rfl
set_option linter.unusedSimpArgs false in
public theorem cbWr_phases (isM1 : Bool)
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
  let ar0 := fun {a b c d e f g h i j k l m n o p q r} =>
    @addrRouterEval_ap_cases AxiAperture.m0.toQ a b c d e f g h i j k l m n o p q r
  let ar1 := fun {a b c d e f g h i j k l m n o p q r} =>
    @addrRouterEval_ap_cases AxiAperture.m1.toQ a b c d e f g h i j k l m n o p q r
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
        rw [ar0.1 rfl hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0; exact ⟨_, (dW _ 1#1 0#4 0#1 0#2 bMk s0Ws 0#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hp0, hPO, hP2, quartz_simp]
        rw [wE.2.1, wE.1, wE.1]; simp only [ite_self]; rw [ar0.2.1 rfl, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 1#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hp0, hPO, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.2.2.1, wE.1, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar0.2.2.1 rfl, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hAw hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 1#1 _ _ _ sA sWA p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hAw, hp0, hPO, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wrMasterEval_c3_anyW, wE.1, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar0.2.2.2.1 rfl, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hWr hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hWr, hp0, hPO, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.2.2.2.2.1, wE.1, wE.1, ar0.2.2.2.2.1 rfl,
          arb4Eval_cases.1]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hp0, hPO, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.2.2.2.2.2.1, wE.1, wE.1, ar0.2.2.2.2.1 rfl,
          arb4Eval_cases.1]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hp0, hPO, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.2.2.2.2.2.1, wE.1, wE.1, ar0.2.2.2.2.1 rfl, bE.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p0 hp0 hId
      refine (dW _ 0#1 1#4 1#1 0#2 7#3 AxiAperture.m0.toQ 0#1 _ _ _ sI sWI p0 pOth).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hp0, hId, hPO, hP2, quartz_simp, ↓reduceIte,
        QExpr.interp, QUnop.interp]; rw [wE.2.2.2.2.2.2, wE.1, wE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
      rw [ar0.2.2.2.2.2 rfl, bE.2.1]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl
  · simp only [↓reduceIte] at hDec ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p1 hWr hp1; exact ⟨_, (dW _ 0#1 0#4 0#1 bGe bMk s0Ws 0#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hSwA, hWr, hPO, hp1, hP2, quartz_simp]
        rw [wE.1, wE.1, wE.1]; simp only [ite_self, quartz_simp]
        rw [ar1.1 rfl hDec, hF.1, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1; exact ⟨_, (dW _ 1#1 0#4 0#1 0#2 bMk s0Ws 0#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hPO, hp1, hP2, quartz_simp]
        rw [wE.1, wE.2.1, wE.1]; simp only [ite_self]; rw [ar1.2.1 rfl, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 1#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hPO, hp1, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.1, wE.2.2.1, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar1.2.2.1 rfl, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hAw hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 1#1 _ _ _ sA sWA pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaA, hF, hSwA, hAw, hPO, hp1, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.1, wrMasterEval_c3_anyW, wE.1]
        dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
          QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
        rw [ar1.2.2.2.1 rfl, arb4Eval_cases.1]
        simp only [hSaA, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hWr hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hWr, hPO, hp1, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.1, wE.2.2.2.2.1, wE.1, ar1.2.2.2.2.1 rfl,
          arb4Eval_cases.1]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hPO, hp1, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.1, wE.2.2.2.2.2.1, wE.1, ar1.2.2.2.2.1 rfl,
          arb4Eval_cases.1]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1
      exact ⟨_, (dW _ 0#1 0#4 0#1 0#2 bMk AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans (by
        simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hPO, hp1, hP2, quartz_simp, ↓reduceIte,
          QExpr.interp, QUnop.interp]; rw [wE.1, wE.2.2.2.2.2.1, wE.1, ar1.2.2.2.2.1 rfl, bE.2.2.1]
        simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl), rfl⟩
    · intro p1 hp1 hId
      refine (dW _ 0#1 2#4 1#1 1#2 6#3 AxiAperture.m1.toQ 0#1 _ _ _ sI sWI pOth p1).trans ?_
      simp only [mkAddrSt_projs_l, hSaI, hF, hSwI, hPO, hp1, hId, hP2, quartz_simp, ↓reduceIte,
        QExpr.interp, QUnop.interp]; rw [wE.1, wE.2.2.2.2.2.2, wE.1]
      dsimp only [qMux3, qMux4, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]; simp only [quartz_simp, ↓reduceIte]
      rw [ar1.2.2.2.2.2 rfl, bE.2.2.2]; simp only [hSaI, hF, quartz_simp, ↓reduceIte]; rfl
public abbrev mkExtCmd (awV : BitVec 1) (awA : BitVec 32) (wV : BitVec 1) (wD : BitVec 32)
    (wS : BitVec 4) (bR arV : BitVec 1) (arA : BitVec 32) (rR : BitVec 1) : ExtSocPeriphsCmd :=
  { awValid := awV, awAddr := awA, wValid := wV, wData := wD, wStrb := wS,
    bReady := bR, arValid := arV, arAddr := arA, rReady := rR }
public theorem extStep_m0_cases (e : ExtSocPeriphsState) :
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
      (∀ arA, e.step (mkExtCmd 0#1 0#32 0#1 0#32 0#4 0#1 0#1 arA 1#1) = { e with rValid := 0#1 })) ∧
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
    (intro h1 h2 h3 h4; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4)
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
/-! ## 3. Exact Cycle-Accurate M0 (`p_axi_*`) & M1 (`CsrBridge`) Round-Trip Theorems -/
public theorem step_chain {S O1 O2 : Type} {x : S × O1} (g : S → S × O2) {s1 s2 : S} {o1 : O1}
    {o2 : O2} (h1 : x = (s1, o1)) (h2 : g s1 = (s2, o2)) : g x.1 = (s2, o2) := by rw [h1]; exact h2
public theorem qvec2_eta_l {α : Type} (v : QVec α 2) :
    v = QVec.cons (qvec2Get v ⟨0, by decide⟩) (QVec.cons (qvec2Get v ⟨1, by decide⟩) QVec.nil) :=
  match v with | .cons _ (.cons _ .nil) => rfl
public theorem qvec3_eta_l {α : Type} (v : QVec α 3) :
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
  have hM : ∀ m : CrossbarRdMasterState.qtype.interp, qget(m.tc) = 0#3 ∧ qget(m.arb.grant) = 0#1 ∧
      qget(m.arb.grantValid) = 0#1 ∧ qget(m.ar.mValid) = 0#1 →
      m = mkRdM 0#3 0#1 0#1 qget(m.arb.grantEncoded) qget(m.ar.payload) 0#1 qget(m.ar.sReady) :=
    fun _ ⟨h1, h2, h3, h4⟩ => Prod.ext h1
      (Prod.ext (Prod.ext h2 (Prod.ext h3 rfl)) (Prod.ext (Prod.ext rfl (Prod.ext h4 rfl)) rfl))
  refine Prod.ext (Prod.ext (Prod.ext hcSt (Prod.ext hcSAr (Prod.ext hcMAv (Prod.ext rfl
    (Prod.ext hcDec (Prod.ext hcRc rfl)))))) (Prod.ext (Prod.ext htCnt (Prod.ext ?_ rfl)) rfl))
    (Prod.ext (Prod.ext hrGr (Prod.ext hrGv rfl))
      (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext hdRv rfl))) (Prod.ext ?_ rfl)))
  · have hTh (t : AxiThreadSlot.qtype.interp) (h : qget(t.count) = 0#5) :
        t = (qget(t.id), qget(t.m), 0#5, ()) := Prod.ext rfl (Prod.ext rfl (Prod.ext h rfl))
    rw [hTh _ ht0c, hTh _ ht1c]; rfl
  · rw [hM _ (hMs ⟨0, by decide⟩), hM _ (hMs ⟨1, by decide⟩), hM _ (hMs ⟨2, by decide⟩)]; rfl
@[expose] public noncomputable def stepAxilRdGen {S T : Type} (isM1 : Bool)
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
private theorem stepAxilRdGen_eq {S T O : Type} {isM1 : Bool}
    {pOth p2 : AxiMasterRdIn.qtype.interp}
    {slaveStep : AdapterRdState.qtype.interp → S → S × BitVec 1 × AxiLiteR.qtype.interp × T}
    {mkO : CrossbarRdOut.qtype.interp → T → O} {sAr : AxiSlaveAddrChan.qtype.interp}
    {f : (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) →
         (CrossbarRdState.qtype.interp × AdapterRdState.qtype.interp × S) × O}
    (hf : ∀ st, let r := stepAxilRdGen isM1 pOth p2 slaveStep sAr st; f st = (r.1, mkO r.2.1 r.2.2))
    {cb cb' ad ad' sl sl' sr sR ps mr mArr mR t}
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
public theorem qvec3Get_mkM3d_valid {p0 p1 p2 : AxiAddrPayload.qtype.interp} (b : Bool)
    {h1 : 1 < 3} {h0 : 0 < 3} :
    qget((cbAddrToAd (qvec3Get (mkM3d p0 p1 p2) (if b then ⟨1, h1⟩ else ⟨0, h0⟩))) .valid) =
      0#1 := by cases b <;> rfl
private theorem stepAdRd_m3v {p : AxiAddrPayload.qtype.interp} {b : Bool} {h1 : 1 < 3} {h0 : 0 < 3}
    {mr mA mR ad} :
    stepAdRdFn 0#1 (cbAddrToAd (qvec3Get (if b then mkM3v1 p else mkM3v0 p)
      (if b then ⟨1, h1⟩ else ⟨0, h0⟩))) mr mA mR ad =
    stepAdRdFn 0#1 (cbAddrToAd (p, 0#1, 1#1, ())) mr mA mR ad := by cases b <;> rfl
public theorem stepAdWr_m3vA {p : AxiAddrPayload.qtype.interp} {b : Bool} {h1 : 1 < 3} {h0 : 0 < 3}
    {sW sBr mAwr mWr mB ad} :
    stepAdWrFn 0#1 (cbAddrToAd (qvec3Get (if b then mkM3v1 p else mkM3v0 p)
      (if b then ⟨1, h1⟩ else ⟨0, h0⟩))) sW sBr mAwr mWr mB ad =
    stepAdWrFn 0#1 (cbAddrToAd (p, 0#1, 1#1, ())) sW sBr mAwr mWr mB ad := by cases b <;> rfl
public theorem stepAdWr_m3vW {p : AxiWPayload.qtype.interp} {b : Bool} {h1 : 1 < 3} {h0 : 0 < 3}
    {sAw sBr mAwr mWr mB ad} :
    stepAdWrFn 0#1 sAw (cbWToAd (qvec3Get (if b then mkM3v1 p else mkM3v0 p)
      (if b then ⟨1, h1⟩ else ⟨0, h0⟩))) sBr mAwr mWr mB ad =
    stepAdWrFn 0#1 sAw (cbWToAd (p, 0#1, 1#1, ())) sBr mAwr mWr mB ad := by cases b <;> rfl
public theorem qvec3Get_z3_eq (b : Bool) {h1 : 1 < 3} {h0 : 0 < 3} :
    qvec3Get z3 (if b then ⟨1, h1⟩ else ⟨0, h0⟩) = 0#1 := by cases b <;> rfl
public theorem qvec3Get_sel1_eq (b : Bool) {h1 : 1 < 3} {h0 : 0 < 3} :
    qvec3Get (if b then qv3 0#1 1#1 0#1 else qv3 1#1 0#1 0#1) (if b then ⟨1, h1⟩ else ⟨0, h0⟩) =
      1#1 := by cases b <;> rfl
public theorem ofBool_if_isM1 (b : Bool) :
    BitVec.ofBool ((if b then 0#1 else 1#1) == 0#1) = if b then 1#1 else 0#1 := by cases b <;> rfl
public theorem wr_m2IdleInv_if (isM1 : Bool) (t1m : AxiAperture.qtype.interp)
    (aId t1id s0Bid ws0 ws1 ws2 : BitVec 1) (payI : AxiAddrPayload.qtype.interp)
    (wPay tp0 tp1 tp2 : AxiWPayload.qtype.interp) :
    let ap := if isM1 then AxiAperture.m1.toQ else AxiAperture.m0.toQ
    let wi (ws p m tp) := mkWrM 0#3 1#1 ws 0#1 0#1 0#1 0#1 p 0#1 1#1 m 0#1 1#1 tp 0#1
    let wsO := if isM1 then ws0 else ws1; let tpA := if isM1 then tp1 else tp0
    let tpO := if isM1 then tp0 else tp1
    let u := if isM1 then (wi wsO payI wPay tpO, wi 0#1 payI wPay tpA)
      else (wi 0#1 payI wPay tpA, wi wsO payI wPay tpO)
    CrossbarWrM2IdleInv (mkWrSt (mkAddrSt 0#1 0#1 0#1 ap 0#1 0#1 0#5 aId ap 0#5 t1id t1m 0#5)
      0#1 (mkArb4 0#4 0#1 0#2 (if isM1 then 6#3 else 7#3)) (mkWrS0 ap 0#1 0#1 s0Bid 0#1)
      u.1 u.2 (wi ws2 payI wPay tp2)) := by
  cases isM1 <;> exact wr_m2IdleInv_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _
public theorem axilite_rd_9cycle {S T O : Type} (isM1 : Bool)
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
      fI st = (r.1, mkO r.2.1 r.2.2) := fun st => hSI ▸ hfI st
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
    @adapterRd_steps 0#1 id0 addr0 b0 bSz0 1#1 rId0 rD0 rRp0 rL0 0#1 arA0 arP0 0#1 0#1
      sA' sR mA mR |>.1 rfl h
  obtain ⟨_, h0, _⟩ := hCb0 (adRdToCb adA) rfl; obtain ⟨_, h1, _⟩ := hCb1 (adRdToCb adA) rfl
  obtain ⟨_, h2, _⟩ := hCb2 (adRdToCb adA) rfl; obtain ⟨_, h3, _⟩ := hCb3 (adRdToCb adA) rfl rfl
  obtain ⟨_, h4, _⟩ := hCb4 (mkAddrPay sA aId) (adRdToCb adB) rfl
  obtain ⟨_, h5, _⟩ := hCb4 (mkAddrPay sI aId) (adRdToCb adC) rfl
  obtain ⟨_, h6, _⟩ := hCb4 (mkAddrPay sI aId) (adRdToCb adD) rfl
  obtain ⟨_, h7, _⟩ := hCb7 (adRdToCb adE) rfl rfl; have h8 := hCb8 (adRdToCb adE) rfl rfl rfl
  let gA := @stepAxilRdGen_eq _ _ _ isM1 pOth p2 slaveStep mkO sA fA hfA
  let gI := @stepAxilRdGen_eq _ _ _ isM1 pOth p2 slaveStep mkO sI fI hfI'
  have hc0 := ec0.trans ((congrArg fA (congrArg (fun x => (x, adA, s0)) hRd0)).trans
    (gA h0 hs0 (hAd1 (qvec3Get_mkM3d_valid isM1))))
  have hc1 := ec1.trans (step_chain fA hc0 (gA h1 hs1 (hAd1 (qvec3Get_mkM3d_valid isM1))))
  have hc2 := ec2.trans (step_chain fA hc1 (gA h2 hs2 (hAd1 (qvec3Get_mkM3d_valid isM1))))
  have hc3 := ec3.trans (step_chain fA hc2
    (gA h3 hs3 (stepAdRd_m3v.trans (adapterRd_steps.2.1 rfl))))
  have hc4 := ec4.trans (step_chain fI hc3 (gI h4 hs4 (adapterRd_steps.2.2.1 rfl)))
  have hc5 := ec5.trans (step_chain fI hc4 (gI h5 hs5 (adapterRd_steps.2.2.2.1 rfl)))
  have hc6 := ec6.trans (step_chain fI hc5 (gI h6 hs6 (adapterRd_steps.2.2.2.2.1 rfl)))
  have hc7 := ec7.trans (step_chain fI hc6 (gI (ad' := adE) h7 hs7
    (by rw [qvec3Get_z3_eq isM1]; exact adapterRd_steps.2.2.2.2.2 rfl (qvec3Get_mkM3d_valid isM1))))
  have hc8 := ec8.trans (step_chain fI hc7 (gI (ad' := adF) h8 hs8
    (by rw [qvec3Get_sel1_eq isM1]
        exact adapterRd_steps.2.2.2.2.2 rfl (qvec3Get_mkM3d_valid isM1))))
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
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
