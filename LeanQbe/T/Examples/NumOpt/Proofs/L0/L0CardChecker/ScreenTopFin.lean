/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopCommon
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ScreenTopFin`: Finalize & Fix0 Loop WP for `l0c1_screen_top` (`<=
std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopFin

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private def scrFixSh (probPtr stPtr tloS thiS : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHiS clgS mmaxS mcntS : List (BitVec 64)) (cnOkS : List (BitVec 8))
    (RprobSh RsaRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 40#64) tloS ⋆ cell64 (stPtr + 48#64) thiS ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 80#64) st0.pColNormHi ⋆
    cell64 (stPtr + 88#64) st0.pColNormOk ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
    cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
    array (t := i8) st0.pColNormOk cnOkS ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
    array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆ RsbSh)

private theorem scr_fix_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr topPtr fixPtr muB nFixBV tloS thiS _dLo gap1 :
      BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {mS : Mem 64} {_θ : RVec P.n}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (_hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hclenEq : clenW.toNat =
      certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hcurEnd : (st0.curPos + 2#64 + nFixBV + ps.n).toNat = st0.curPos.toNat + 2 + nFixBV.toNat +
      P.n)
    (hposFit : st0.curPos.toNat + 2 + nFixBV.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixBV.toNat ≤ P.p) (_htolNN : 0 ≤ tol)
    (_hmuNN : 0 ≤ f64ValRat muB) (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt = 0#64)
    (hPtSelf : L0C1PtEq st0 st0) (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride =
      topPtr)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (_hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hPoolFull : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).len =
      st0.poolM.toNat)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hcnHiL : cnHiS.length = P.p) (hcnOkL : cnOkS.length = bwenAlign8 P.p)
    (htopL : topInit.length = bwenAlign8 P.p) (hclgSL : clgS.length = l0c1TileB * P.p)
    (hmmaxSL : mmaxS.length = l0c1TileB * 64) (hmcntSL : mcntS.length = l0c1TileB * 64)
    (hcjSL : cjS.length = P.p) (hCnS : ColNormCacheOk P pb cnHiS cnOkS)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hElimPrem :
      let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs
        sb0.stackMmWs (st0.sp.toNat - 1)
      let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
      let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
        (compWs.getD k.val 0#64).toNat else 0
      let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
      ∀ (S : Fin P.p → Bool),
        (∀ j : Fin P.p, S j = true → ndTop.raw j = 0#8 ∧
          f64ValRat (cjS.getD j.val 0#64) + f64ValRat gap1 < lam0 j + f64ValRat muB) →
        ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          L0C1NodeConsistent ndTop β →
          (∃ j : Fin P.p, S j = true ∧ β j ≠ 0) →
          pool.pHi (st0.poolM.toNat - 1) - unifiedL0Obj P lam0 β ≤ tol)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mS)
    (hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8)) (clg mmax mcnt cj :
      List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj })
    (hPackAll : ∀ (errC tlo thi curP : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' :
      List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi curP ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } ⋆
                       R) m')
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
            st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat) []) →
      Q (ok, ()) m') :
    wp Γ Q X (scrFixLoopSub lam0Ptr stPtr ps.n ps.p muB nFixBV (st0.curPos +
      2#64) fixPtr topPtr gap1) mS := by
  unfold scrFixLoopSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  let restStack := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let fixWs := (certWs.drop (st0.curPos.toNat + 2)).take nFixBV.toNat
  have hFixSp := array64_cert_slice (base := certWPtr) (ws := certWs) (offBV := st0.curPos + 2#64)
    (nBV := nFixBV) rfl (by rw [hcur2]; omega) hclen58
  rw [hfixPtr'] at hFixSp
  have hFixL : fixWs.length = nFixBV.toNat := by dsimp only [fixWs]; rw [← hcur2]; exact hFixSp.1
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hUnpackFix : ∀ (errC curP : BitVec 64) (topR : List (BitVec 8)) (m' : Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
        cell64 (stPtr + 264#64) curP ⋆
        array (t := i8) topPtr topR ⋆ array64 st0.pCjBuf cjS ⋆
        scrFixSh probPtr stPtr tloS thiS ps pb st0 sb0 cnHiS clgS mmaxS mcntS cnOkS RprobSh RsaRest
          RsbSh ⋆ R) m' →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tloS thiS curP ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
        array (t := i8) st0.pColNormOk cnOkS ⋆
        array (t := i8) topPtr topR ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
        array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) m' := by
    intro errC curP topR m' hm'
    unfold scrFixSh Shield at hm'; unfold scrStCells; framecalc using hm'
  have hmSFix : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆
      array (t := i8) topPtr topInit ⋆ array64 st0.pCjBuf cjS ⋆
      scrFixSh probPtr stPtr tloS thiS ps pb st0 sb0 cnHiS clgS mmaxS mcntS cnOkS RprobSh RsaRest
        RsbSh ⋆ R) mS := by
    unfold scrFixSh Shield; framecalc using hmS
  clear hmS
  refine wp_loop_inv (ts := [i64])
    (fun (rBV, ()) mR =>
      ∃ topR : List (BitVec 8),
        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
          cell64 (stPtr + 264#64) st0.curPos ⋆
          array (t := i8) topPtr topR ⋆ array64 st0.pCjBuf cjS ⋆
          scrFixSh probPtr stPtr tloS thiS ps pb st0 sb0 cnHiS clgS mmaxS mcntS cnOkS RprobSh
            RsaRest RsbSh ⋆ R) mR ∧
        topR.length = bwenAlign8 P.p ∧ rBV.toNat ≤ nFixBV.toNat ∧
        ∀ k : Fin P.p, topR.getD k.val 0#8 ≠ ndTop.raw k →
          topR.getD k.val 0#8 = 1#8 ∧ ndTop.raw k = 0#8 ∧
          f64ValRat (cjS.getD k.val 0#64) + f64ValRat gap1 < lam0 k + f64ValRat muB)
    (fun (rBV, ()) _ => nFixBV.toNat - rBV.toNat)
    (fun Jr hJr => by
      sym => fsteps; tactic =>
        exact ⟨topInit, hmSFix, htopL, by omega, fun k hne => absurd (hTopEq k) hne⟩)
    (fun Jr (rBV, ()) mR ⟨topR, hmR, htopRL, hrLe, hScrSo⟩ ihr => ?_)
  by_cases hrDone : nFixBV.toNat ≤ rBV.toNat
  · -- Exit screening loop (`r == n_fix`): update `cur_pos`, return `true`!
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
      st0.stride)
      hSaL htopRL (by rw [hspm1]; omega) hStrEq hProdStack
    let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
      topR ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)
    let stFin : BwenL0C1StateStruct :=
      { st0 with cert := { st0.cert with tmp_lo := tloS, tmp_hi := thiS },
                 curPos := st0.curPos + 2#64 + nFixBV + ps.n }
    let sbFin : L0C1Bufs :=
      { sb0 with colNormHiWs := cnHiS, colNormOkBs := cnOkS, stackAssignBs := saFin,
                 tileClGWs := clgS, tileMpMaxWs := mmaxS, tileMpCntWs := mcntS, cjWs := cjS }
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i mPost hmPost
        refine hQ true stFin sbFin mPost hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl
          (hMkWf cnHiS cnOkS saFin clgS mmaxS mcntS cjS hcnHiL hcnOkL hRej.1 hclgSL hmmaxSL hmcntSL
            hcjSL)
          (hPackAll st0.cert.err_code tloS thiS (st0.curPos + 2#64 + nFixBV + ps.n)
            cnHiS cnOkS saFin clgS mmaxS mcntS cjS mPost (by
              have hmFull := hUnpackFix st0.cert.err_code (st0.curPos + 2#64 + nFixBV +
                ps.n) topR mPost
                (by simpa only [sep_assoc] using hmPost)
              have hSaS : (array (t := i8) topPtr topR ⋆ RsaRest) =
                  array (t := i8) st0.pStackAssign saFin := by
                rw [hRsaRest]; unfold Shield; dsimp only [saFin]
                rw [← htopPtr', ← hspm1, ← hRej.2.2]
              clear hmR hmPost; rw [← hSaS]; framecalc using hmFull))
          fun _ => ⟨by dsimp only [stFin]; rw [hcurEnd]; omega,
            by dsimp only [stFin]; rw [hcurEnd]; omega, hCnS, ?_⟩
        have hStFin : decodeL0C1Stack P.p stFin.stride.toNat saFin sb0.stackMmWs stFin.sp.toNat =
            decodeL0C1Node P.p (bwenAlign8 P.p) saFin sb0.stackMmWs (st0.sp.toNat -
              1) :: restStack := by
          dsimp only [stFin]; rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]
          simp only [decodeL0C1Stack]; congr 1
          refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun _ _ => rfl)
          rw [hRej.2.1 r (by omega) j.val (by unfold bwenAlign8; omega), hspm1];
          simp [show r ≠ st0.sp.toNat - 1 by omega]
        rw [hStFin]
        let S : Fin P.p → Bool := fun k => decide (topR.getD k.val 0#8 ≠ ndTop.raw k)
        have hElim := hElimPrem S (fun j hj =>
          let h := hScrSo j (of_decide_eq_true hj); ⟨h.2.1, h.2.2⟩)
        refine l0c1_poolInv_screen_fix0 (S := S) hInv0 hPoolFull (by omega)
          (fun k hk => (hScrSo k (of_decide_eq_true hk)).2.1) rfl (fun k => ?_) hElim
        dsimp only [decodeL0C1Node, S]; rw [hRej.2.1 (st0.sp.toNat -
          1) (by omega) k.val (by unfold bwenAlign8; omega), hspm1]
        simp only [↓reduceIte]
        by_cases hne : topR.getD k.val 0#8 ≠ ndTop.raw k
        · rw [ite_eq_left (decide_eq_true hne)]; exact (hScrSo k hne).1
        · have heq := Classical.not_not.mp hne
          rw [ite_eq_right (by rw [decide_eq_false hne]; decide)]; exact heq
  ·
    -- Body of screening loop (`r < n_fix`): verify `idx < p`, `topR[idx] == 0`, `cj[idx] + gap1 <
    -- lam0[idx] + mu`!
    have hrLt : rBV.toNat < nFixBV.toNat := by omega
    have hr1 := bv64_add1_toNat rBV (by omega)
    have hRoR := certRo_lift (m := mR)
      (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆
        array (t := i8) topPtr topR ⋆ array64 st0.pCjBuf cjS ⋆
        scrFixSh probPtr stPtr tloS thiS ps pb st0 sb0 cnHiS clgS mmaxS mcntS cnOkS RprobSh RsaRest
          RsbSh)
      (by framecalc using hmR) hRo
    obtain ⟨⟨RlR, hRlR⟩, _, ⟨RwR, hRwR⟩⟩ := hRoR
    rw [hFixSp.2] at hRwR
    sym =>
      fsteps_nogrp; fstep; ftactic =>
        have hJeR1 : J () mR := by
          apply hJ () mR; sym => fsteps_nogrp; tactic =>
            exact hErrRow 8#64 tloS thiS cnHiS cnOkS topR clgS mmaxS mcntS cjS _
              hcnHiL hcnOkL htopRL hclgSL hmmaxSL hmcntSL hcjSL (hUnpackFix _ _ _ _ (by framecalc))
        clear hJ
        sym =>
          fsteps_nogrp
          fcall hAddHi; rename_i sumHi hSumHi
          fsteps_nogrp
          fcall hAddLo; rename_i thrLo hThrLo
          fsteps_nogrp; fstep; ftactic =>
            have hJeR2 : J () mR := by
              apply hJ () mR; sym => fsteps_nogrp; tactic =>
                exact hErrRow 8#64 tloS thiS cnHiS cnOkS topR clgS mmaxS mcntS cjS _
                  hcnHiL hcnOkL htopRL hclgSL hmmaxSL hmcntSL hcjSL
                    (hUnpackFix _ _ _ _ (by framecalc))
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic => rw [hr1]; omega
              · tactic =>
                  let idxBV := fixWs.getD rBV.toNat 0#64
                  have hidxEq : fixWs[rBV.toNat]'(by omega) = idxBV :=
                    getElem_eq_getD fixWs 0#64 (by omega) rfl
                  have hidxLt : idxBV.toNat < P.p := by
                    have hmod : (st0.curPos.toNat + 2) % 2 ^ 64 = st0.curPos.toNat + 2 :=
                      Nat.mod_eq_of_lt (by omega)
                    have hltMod : (List.take nFixBV.toNat (List.drop ((st0.curPos.toNat +
                      2) % 2 ^ 64) certWs))[rBV.toNat]'(by simp [hmod]; omega) =
                        fixWs[rBV.toNat]'(by omega) := by
                      dsimp only [fixWs]; congr 1; rw [hmod]
                    have h : (fixWs[rBV.toNat]'(by omega)).toNat < ps.p.toNat := by
                      rw [← hltMod]; omega
                    rwa [hidxEq, hPp] at h
                  let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
                  have htopIdx0 : topR.getD idxBV.toNat 0#8 = 0#8 := by
                    rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                    have h1 : BitVec.setWidth 32
                        (topR[(fixWs[rBV.toNat]'(by omega)).toNat]'(by
                          rw [hidxEq]; omega)) = 0 := by assumption
                    have h2 := bv8_eq_of_setWidth32_eq (b := 0#8) h1
                    have hidxNat : (fixWs[rBV.toNat]'(by omega)).toNat = idxBV.toNat :=
                      congrArg BitVec.toNat hidxEq
                    simp only [hidxNat] at h2; exact h2
                  have hndIdx0 : ndTop.raw idxF = 0#8 := by
                    by_cases hsame : topR.getD idxBV.toNat 0#8 = ndTop.raw idxF
                    · exact hsame.symm.trans htopIdx0
                    · exact (hScrSo idxF hsame).2.1
                  have hSumF : f64IsFinite sumHi = true :=
                    (f64IsFinite_iff_expMask sumHi).mpr (by assumption)
                  have hThrF : f64IsFinite thrLo = true :=
                    (f64IsFinite_iff_expMask thrLo).mpr (by assumption)
                  have hSumLt : f64ValRat sumHi < f64ValRat thrLo :=
                    (fcmpLeaf_eq_rat_lt hSumF hThrF).mp (by assumption)
                  have hSumGe := (hSumHi hSumF).2.2
                  have hThrLe := (hThrLo hThrF).2.2
                  rw [getElem_eq_getD cjS 0#64 (by rw [hidxEq]; omega) (by rw [hidxEq])] at hSumGe
                  rw [getElem_eq_getD lam0Ws 0#64 (by rw [hidxEq]; omega) (by rw [hidxEq]),
                    ] at hThrLe
                  refine ⟨topR.set idxBV.toNat 1#8, by rw [← hidxEq]; framecalc, by simp [htopRL],
                    by rw [hr1]; omega, fun k hne => ?_⟩
                  rw [list_set_getD_eq _ _ _ _ _ (by omega)] at hne ⊢
                  by_cases hki : k.val = idxBV.toNat
                  · have hkf : k = idxF := Fin.ext hki; subst hkf
                    have hki' : idxF.val = idxBV.toNat := rfl
                    simp only [hki', ↓reduceIte]; exact ⟨trivial, hndIdx0, by grind⟩
                  · simp only [hki, ↓reduceIte] at hne ⊢; exact hScrSo k hne

private theorem scr_fin_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr topPtr fixPtr muB nFixBV dualFit tloS thiS k1
      fixLam0 _conjHi conj3 bonus3 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {mS : Mem 64} {θ : RVec P.n}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (_hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hclenEq : clenW.toNat =
      certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hposFit : st0.curPos.toNat + 2 + nFixBV.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixBV.toNat ≤ P.p) (htolNN : 0 ≤ tol)
    (hmuNN : 0 ≤ f64ValRat muB)
    (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt = 0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hPtSelf : L0C1PtEq st0 st0) (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride =
      topPtr)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hdfLe : f64ValRat dualFit ≤ dot P.y θ - (1 / 2 : Rat) * normSq θ)
    (hcnHiL : cnHiS.length = P.p) (hcnOkL : cnOkS.length = bwenAlign8 P.p) (htopL : topInit.length =
      bwenAlign8 P.p)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (hcjSL : cjS.length = P.p)
    (hCnS : ColNormCacheOk P pb cnHiS cnOkS)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hk1LeK : k1.toNat ≤ st0.cardK.toNat)
    (hScanS : ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      θ (f64ValRat muB) P.p k1 fixLam0 _conjHi clgS mmaxS mcntS cjS)
    (hMpFinal : ∀ g : Fin 64,
      bit64Test (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).mm g.val = true →
      ∀ j : Fin P.p,
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw j = BitVec.ofNat 8 (3 + g.val) →
        f64ValRat (cjS.getD j.val 0#64) - f64ValRat (lam0Ws.getD j.val 0#64) ≤
          f64ValRat (mmaxS.getD g.val 0#64))
    (hBn3 : f64IsFinite bonus3 = true → f64ValRat bonus3 ≤
      finSum (fun g : Fin 64 =>
        if bit64Test (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
          (st0.sp.toNat - 1)).mm g.val then
          max 0 (f64ValRat muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0))
    (hCh3 : f64IsFinite conj3 = true →
      ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
      (if l0c1HasCompDist st0.flags then
        finSum (fun k : Fin P.p =>
          if (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k = 2#8 then
            f64ValRat (cjS.getD k.val 0#64) else 0) +
        finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clgS.getD c.val 0#64))
      else
        finSum (fun k : Fin P.p =>
          if (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k = 1#8 then 0
          else if (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat
            - 1)).raw k = 2#8 then
            f64ValRat (cjS.getD k.val 0#64)
          else max 0 (f64ValRat (cjS.getD k.val 0#64) - f64ValRat (lam0Ws.getD k.val 0#64) -
            f64ValRat muB))) +
      (if l0c1HasCompDist st0.flags then
        finSum (fun g : Fin 64 =>
          if bit64Test (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
            (st0.sp.toNat - 1)).mm g.val then
            max 0 (f64ValRat (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0) else 0) ≤
      f64ValRat conj3)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mS)
    (hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8)) (clg mmax mcnt cj :
      List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj })
    (hPackAll : ∀ (errC tlo thi curP : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' :
      List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi curP ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } ⋆
                       R) m')
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
            st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat) []) →
      Q (ok, ()) m') :
    wp Γ Q X (scrFinTailSub lam0Ptr stPtr ps.n ps.p muB nFixBV (st0.curPos + 2#64) fixPtr topPtr
      dualFit fixLam0 conj3 bonus3) mS := by
  unfold scrFinTailSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  obtain ⟨hk1Full, hCFull, hFlFull, hModeFull, _⟩ := hScanS
  have hk1Eq : k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8) := by
    rw [hk1Full]; congr 1; funext k; rw [decide_eq_true k.isLt]; rfl
  have hMm1Lt : (st0.poolM - 1#64).toNat < sb0.poolPHiWs.length := by
    rw [hsbWf.1, BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hMm1Eq : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  unfold scrStCells at hmS hErrRow
  sym =>
    fsteps_nogrp
    fcall hAddLo; rename_i fbSum hFbSum
    fsteps_nogrp
    fcall hAddLo; rename_i lhsLo hLhsLo
    fsteps_nogrp
    fcall hSubLo; rename_i dLo hDLo
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGapHi
    fsteps_nogrp; fstep; ftactic =>
      have hJeD : J () mS := by
        apply hJ () mS; sym => fsteps_nogrp; tactic =>
          exact hErrRow 5#64 tloS thiS cnHiS cnOkS topInit clgS mmaxS mcntS cjS _
            hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp; ftactic =>
          have hdLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask dLo).mpr (by assumption)
          have hGapF : f64IsFinite gapHi = true :=
            (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
          obtain ⟨hLhsF, hCh3F, hdLoLe⟩ := hDLo hdLoF
          obtain ⟨_, hFbF, hLhsLe⟩ := hLhsLo hLhsF
          obtain ⟨hFlF, hBn3F, hFbLe⟩ := hFbSum hFbF
          obtain ⟨_, _, hGapGe⟩ := hGapHi hGapF
          have hGapGe' : pool.pHi (st0.poolM.toNat - 1) - f64ValRat dLo ≤ f64ValRat gapHi := by
            rw [getElem_eq_getD sb0.poolPHiWs 0#64 (by rw [hsbWf.1]; omega) rfl] at hGapGe
            unfold pool decodePool TopMPool.pHi
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range (show st0.poolM.toNat - 1 < st0.poolLen.toNat by
                rw [hplenEq]; omega), Option.map_some, Option.getD_some, decodePoolEntry]
            exact hGapGe
          refine wp_join_same_eb (ts := [f64])
            (fun (gap1, ()) => f64IsFinite gap1 = true ∧
              pool.pHi (st0.poolM.toNat - 1) - f64ValRat dLo ≤ f64ValRat gap1)
            (fun Jg1 hJg1 => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hlt : f64ValRat gapHi < 0 :=
                      (fcmpLeaf_lt_zero_iff hGapF).mp (by assumption)
                    exact ⟨f64IsFinite_zero, (by
                      change _ ≤ f64ValRat 0#64; rw [f64ValRat_zero]; grind)⟩
                · tactic => exact ⟨hGapF, hGapGe'⟩)
            (fun _ (gap1, ()) ⟨hGap1F, hGap1Ge⟩ => ?_)
          have hPoolFull : pool.len = st0.poolM.toNat := by
            dsimp only [pool, decodePool, TopMPool.len]
            simp only [List.length_map, List.length_range]
            exact congrArg BitVec.toNat hplenEq
          have hcurEnd : (st0.curPos + 2#64 + nFixBV + ps.n).toNat = st0.curPos.toNat + 2 +
            nFixBV.toNat + P.n := by
            rw [BitVec.toNat_add, BitVec.toNat_add, hcur2, hPn,
              Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]
          have hElimPrem : ∀ (S : Fin P.p → Bool),
              (∀ j : Fin P.p, S j = true → ndTop.raw j = 0#8 ∧
                f64ValRat (cjS.getD j.val 0#64) + f64ValRat gap1 < lam0 j + f64ValRat muB) →
              ∀ β : RVec P.p, L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β
                →
                L0C1NodeConsistent ndTop β →
                (∃ j : Fin P.p, S j = true ∧ β j ≠ 0) →
                pool.pHi (st0.poolM.toNat - 1) - unifiedL0Obj P lam0 β ≤ tol := fun S hS =>
            scr_finalize_sound (pool := pool) (nd := ndTop) (θ := θ) (S := S)
              hValid (hInv0.2.1 ndTop (List.mem_cons_self ..)) hPoolFull (by omega) htolNN hmuNN
              (by rw [← hk1Eq]; exact hk1LeK)
              (fun j hne => (hCFull j j.isLt hne).2)
              hdfLe (by have h := hFlFull hFlF; rwa [rangeSum_full] at h)
              hMpFinal
              (fun hcd c hc => by
                rw [ite_eq_left hcd] at hModeFull
                exact ⟨(hModeFull.2 c hc).2.1, fun j hcj hr0 =>
                  (hModeFull.2 c hc).2.2 j j.isLt hcj hr0⟩)
              (hBn3 hBn3F)
              (by
                have h := hCh3 hCh3F; rw [← hk1Eq]
                by_cases hcd : l0c1HasCompDist st0.flags = true
                · simp only [hcd, ↓reduceIte] at h ⊢; rw [Rat.add_assoc] at h; exact h
                · simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at h ⊢; exact h)
              (Rat.le_trans hdLoLe (rat_sub_le_sub_right (Rat.le_trans hLhsLe
                ((Rat.add_le_add_left).mpr hFbLe))))
              hGap1Ge hS
          exact scr_fix_loop_wp (_θ := θ) (_dLo :=
            dLo) hAddLo hAddHi hRo hPn hPp hpM hlam0L hclenEq hclen58
            hStrEq hSaL hspPos hspLe hspm1 hProdStack hcur2 hcurEnd hposFit hnFixLe htolNN
            hmuNN hM1 htc0 hPtSelf htopPtr' hfixPtr' hRsaRest hValid hPoolFull hInv0
            hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL hCnS hTopEq hElimPrem
            hmS hMkWf hPackAll hErrRow hQ

private theorem scr_fin_mp_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {muB chG bnG mg : BitVec 64} {compDB : Bool} {J : Cont [f64, f64]} {m : Mem 64}
    {bnBound chBound : Rat}
    (hmuF : f64IsFinite muB = true) (hmgF : f64IsFinite mg = true)
    (hBnG : f64IsFinite bnG = true → f64ValRat bnG ≤ bnBound)
    (hChG : f64IsFinite chG = true → chBound ≤ f64ValRat chG)
    (hJStep : ∀ ch' bn',
      (f64IsFinite bn' = true → f64ValRat bn' ≤ bnBound + max 0 (f64ValRat muB - f64ValRat mg)) →
      (f64IsFinite ch' = true → chBound + (if compDB then max 0 (f64ValRat mg -
        f64ValRat muB) else 0) ≤ f64ValRat ch') →
      J (ch', bn', ()) m) :
    wp Γ Q X (scrFinMpBodySub muB compDB chG bnG (J, ()) mg) m := by
  unfold scrFinMpBodySub
  refine wp_join_same_eb (ts := [f64, f64])
    (fun (ch', bn', ()) =>
      (f64IsFinite bn' = true → f64ValRat bn' ≤ bnBound + max 0 (f64ValRat muB - f64ValRat mg)) ∧
      (f64IsFinite ch' = true → chBound + (if compDB then max 0 (f64ValRat mg -
        f64ValRat muB) else 0) ≤ f64ValRat ch'))
    (fun Jo hJo => by
      sym =>
        fsteps_nogrp
        · -- `mg < mu`
          fcall hSubLo; rename_i bg hBg
          ftactic =>
            have hmgLt : f64ValRat mg < f64ValRat muB :=
              (fcmpLeaf_eq_rat_lt hmgF hmuF).mp (by assumption)
            have hmax0 : max (0 : Rat) (f64ValRat mg - f64ValRat muB) = 0 :=
              rat_max_zero_eq_zero (by grind)
            refine wp_join_same_eb (ts := [f64])
              (fun (bn', ()) =>
                f64IsFinite bn' = true → f64ValRat bn' ≤ bnBound + max 0 (f64ValRat muB -
                  f64ValRat mg))
              (fun Jb hJb => by
                sym =>
                  fsteps_nogrp
                  · fcall hAddLo; rename_i bnN hBnN; fsteps_nogrp; tactic =>
                      intro hN; obtain ⟨hBF, hbgF, hAdd⟩ := hBnN hN
                      have hbgLe := (hBg hbgF).2.2; have hp := hBnG hBF; grind
                  · tactic =>
                      intro hBF; have hp := hBnG hBF; grind)
              (fun _ (bn', ()) hBn' => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨hBn', fun hCF => by
                    have hp := hChG hCF; rw [hmax0];
                    cases compDB <;> simp [Rat.add_zero] <;> exact hp⟩)
        · -- `!(mg < mu)`
          ftactic =>
            have hmgGe : f64ValRat muB ≤ f64ValRat mg := by
              refine Classical.byContradiction fun h => ?_
              have hlt := (fcmpLeaf_eq_rat_lt hmgF hmuF).mpr (by grind)
              have hf : fcmpLeaf .lt .d mg muB = false := by assumption
              rw [hlt] at hf; cases hf
            have hmax0 : max (0 : Rat) (f64ValRat muB - f64ValRat mg) = 0 :=
              rat_max_zero_eq_zero (by grind)
            refine wp_join_same_eb (ts := [f64])
              (fun (ch', ()) =>
                f64IsFinite ch' = true → chBound + (if compDB then max 0 (f64ValRat mg -
                  f64ValRat muB) else 0) ≤ f64ValRat ch')
              (fun Jc hJc => by
                sym =>
                  fsteps_nogrp
                  · -- `compDB = true && mg > mu`
                    fcall hSubHiPos; rename_i eg hEg1 hEg2
                    ftactic =>
                      have hcdT : compDB = true := by assumption
                      have hmgGt : f64ValRat muB < f64ValRat mg :=
                        (fcmpLeaf_eq_rat_gt hmgF hmuF).mp (by assumption)
                      refine wp_join_same_eb (ts := [f64])
                        (fun (ch', ()) =>
                          f64IsFinite ch' = true → chBound + (if compDB then max 0 (f64ValRat mg -
                            f64ValRat muB) else 0) ≤ f64ValRat ch')
                        (fun Je hJe => by
                          sym =>
                            fsteps_nogrp
                            · fcall hAddHi; rename_i chN hChN; fsteps_nogrp; tactic =>
                                intro hN; obtain ⟨hCF, hegF, hAdd⟩ := hChN hN
                                have hegGe := (hEg1 hegF).2.2; have hp := hChG hCF
                                rw [hcdT]; simp only [↓reduceIte]; grind)
                        (fun _ (ch', ()) hCh' => by sym => fsteps_nogrp; tactic => exact hCh')
                  · -- `compDB = true && !(mg > mu)`
                    tactic =>
                      intro hCF; have hp := hChG hCF
                      have hmgLe : f64ValRat mg ≤ f64ValRat muB := by
                        refine Classical.byContradiction fun h => ?_
                        have hgt := (fcmpLeaf_eq_rat_gt hmgF hmuF).mpr (by grind)
                        have hf : fcmpLeaf .gt .d mg muB = false := by assumption
                        rw [hgt] at hf; cases hf
                      have hmaxE : max (0 : Rat) (f64ValRat mg - f64ValRat muB) = 0 :=
                        rat_max_zero_eq_zero (by grind)
                      rw [hmaxE]; cases compDB <;> simp [Rat.add_zero] <;> exact hp
                  · -- `compDB = false`
                    tactic =>
                      intro hCF; have hp := hChG hCF
                      have hcdF : compDB = false := by assumption
                      rw [hcdF]; simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero]; exact hp)
              (fun _ (ch', ()) hCh' => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨fun hBF => by rw [hmax0, Rat.add_zero]; exact hBnG hBF, hCh'⟩))
    (fun _ (ch', bn', ()) ⟨hBn', hCh'⟩ => hJStep ch' bn' hBn' hCh')

private theorem scr_fin_mp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr topPtr fixPtr muB nFixBV dualFit tloS thiS k1
      fixLam0 _conjHi conj2 : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {mS : Mem 64} {θ : RVec P.n}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hclenEq : clenW.toNat =
      certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hposFit : st0.curPos.toNat + 2 + nFixBV.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixBV.toNat ≤ P.p) (htolNN : 0 ≤ tol)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt = 0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hPtSelf : L0C1PtEq st0 st0) (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride =
      topPtr)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hdfLe : f64ValRat dualFit ≤ dot P.y θ - (1 / 2 : Rat) * normSq θ)
    (hcnHiL : cnHiS.length = P.p) (hcnOkL : cnOkS.length = bwenAlign8 P.p) (htopL : topInit.length =
      bwenAlign8 P.p)
    (hclgSL : clgS.length = l0c1TileB * P.p) (hmmaxSL : mmaxS.length = l0c1TileB * 64)
    (hmcntSL : mcntS.length = l0c1TileB * 64) (hcjSL : cjS.length = P.p)
    (hCnS : ColNormCacheOk P pb cnHiS cnOkS)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hk1LeK : k1.toNat ≤ st0.cardK.toNat)
    (hScanS : ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      θ (f64ValRat muB) P.p k1 fixLam0 _conjHi clgS mmaxS mcntS cjS)
    (hConj2 : f64IsFinite conj2 = true →
      ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
      (if l0c1HasCompDist st0.flags then
        finSum (fun k : Fin P.p =>
          if (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k = 2#8 then
            f64ValRat (cjS.getD k.val 0#64) else 0) +
        finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clgS.getD c.val 0#64))
      else
        finSum (fun k : Fin P.p =>
          if (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k = 1#8 then 0
          else if (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat
            - 1)).raw k = 2#8 then
            f64ValRat (cjS.getD k.val 0#64)
          else max 0 (f64ValRat (cjS.getD k.val 0#64) - f64ValRat (lam0Ws.getD k.val 0#64) -
            f64ValRat muB))) ≤
      f64ValRat conj2)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mS)
    (hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8)) (clg mmax mcnt cj :
      List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj })
    (hPackAll : ∀ (errC tlo thi curP : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' :
      List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi curP ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } ⋆
                       R) m')
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
            st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat) []) →
      Q (ok, ()) m') :
    wp Γ Q X (scrFinMpSub lam0Ptr stPtr ps.n ps.p muB nFixBV (st0.curPos + 2#64) fixPtr topPtr
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      dualFit compDB fixLam0 conj2) mS := by
  unfold scrFinMpSub
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec := has_f64SubHi_of_pos hSubHiPos
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  obtain ⟨hk1Full, hCFull, hFlFull, hModeFull, hMpFull⟩ := hScanS
  have hk1Eq : k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8) := by
    rw [hk1Full]; congr 1; funext k; rw [decide_eq_true k.isLt]; rfl
  let baseConj : Rat :=
    ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
    if l0c1HasCompDist st0.flags then
      finSum (fun k : Fin P.p => if ndTop.raw k = 2#8 then f64ValRat (cjS.getD k.val 0#64) else 0) +
      finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clgS.getD c.val 0#64))
    else
      finSum (fun k : Fin P.p =>
        if ndTop.raw k = 1#8 then 0
        else if ndTop.raw k = 2#8 then f64ValRat (cjS.getD k.val 0#64)
        else max 0 (f64ValRat (cjS.getD k.val 0#64) - lam0 k - f64ValRat muB))
  -- Join `(conj3, bonus3)` after `if (mm != 0) { loop g < 64 }`!
  refine wp_join_same_eb (ts := [f64, f64])
    (fun (conj3, bonus3, ()) =>
      (∀ g : Fin 64, bit64Test ndTop.mm g.val = true →
        ∀ j : Fin P.p, ndTop.raw j = BitVec.ofNat 8 (3 + g.val) →
          f64ValRat (cjS.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmaxS.getD g.val 0#64)) ∧
      (f64IsFinite bonus3 = true → f64ValRat bonus3 ≤
        finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then
          max 0 (f64ValRat muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0)) ∧
      (f64IsFinite conj3 = true → baseConj + (if l0c1HasCompDist st0.flags then
        finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then
          max 0 (f64ValRat (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0) else 0) ≤
        f64ValRat conj3))
    (fun Jm hJm => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hmmNe : ndTop.mm ≠ 0#64 := by assumption
            have hmp' := hMpFull hmmNe
            have hmMpS : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
                scrFinMpSh probPtr stPtr topPtr ps pb st0 sb0 tloS thiS cnHiS clgS cjS cnOkS topInit
                  RprobSh RsaRest RsbSh R) mS :=
              scr_mp_pack ▸ hmS
            have hErrMp : ∀ (errC : BitVec 64) (m' : Mem 64),
                (cell64 (stPtr + 32#64) errC ⋆
                  cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                  array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
                  scrFinMpSh probPtr stPtr topPtr ps pb st0 sb0 tloS thiS cnHiS clgS cjS cnOkS
                    topInit RprobSh RsaRest RsbSh R) m' →
                Q (false, ()) m' := fun errC m' hm' =>
              hErrRow errC tloS thiS cnHiS cnOkS topInit clgS mmaxS mcntS cjS m'
                hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL (scr_mp_pack.symm ▸ hm')
            clear hmS
            refine wp_loop_inv_same (ts := [f64, f64, i64])
              (fun (chG, bnG, gBV, ()) => gBV.toNat ≤ 64 ∧
                (∀ g : Fin 64, g.val < gBV.toNat → bit64Test ndTop.mm g.val = true →
                  ∀ j : Fin P.p, ndTop.raw j = BitVec.ofNat 8 (3 + g.val) →
                    f64ValRat (cjS.getD j.val 0#64) - lam0 j ≤ f64ValRat (mmaxS.getD g.val 0#64)) ∧
                (f64IsFinite bnG = true → f64ValRat bnG ≤
                  finSum (fun g : Fin 64 => if g.val < gBV.toNat then
                    (if bit64Test ndTop.mm g.val then max 0 (f64ValRat muB -
                      f64ValRat (mmaxS.getD g.val 0#64)) else 0) else 0)) ∧
                (f64IsFinite chG = true → baseConj + (if l0c1HasCompDist st0.flags then
                  finSum (fun g : Fin 64 => if g.val < gBV.toNat then
                    (if bit64Test ndTop.mm g.val then max 0 (f64ValRat (mmaxS.getD g.val 0#64) -
                      f64ValRat muB) else 0) else 0) else 0) ≤
                  f64ValRat chG))
              (fun (_, _, gBV, ()) => 64 - gBV.toNat)
              (fun Jg hJg => by
                sym => fsteps_nogrp; tactic =>
                  refine ⟨fun _ h => by omega,
                    (fun _ => by
                      rw [h0BV, finSum_lt_zero']; change f64ValRat 0#64 ≤ 0
                      rw [f64ValRat_zero]; exact Rat.le_refl),
                    (fun hF => by
                      rw [h0BV, finSum_lt_zero']
                      split <;> (rw [Rat.add_zero]; exact hConj2 hF))⟩)
              (fun Jg (chG, bnG, gBV, ()) ⟨hgLe, hMpSo, hBnG, hChG⟩ ihg => ?_)
            by_cases hgDone : 64 ≤ gBV.toNat
            · sym => fsteps; tactic =>
                have hgEq : gBV.toNat = 64 := by omega
                refine ⟨fun g hbt => hMpSo g (by omega) hbt,
                  fun hF => by have h := hBnG hF; rwa [hgEq, finSum_lt_full'] at h,
                  fun hF => by have h := hChG hF; rwa [hgEq, finSum_lt_full'] at h⟩
            · have hgLt : gBV.toNat < 64 := by omega
              have hg1 := bv64_add1_toNat gBV (by omega)
              let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
              have hmcnt64 : 64 ≤ mcntS.length := by rw [hmcntSL]; unfold l0c1TileB; omega
              have hmmax64 : 64 ≤ mmaxS.length := by rw [hmmaxSL]; unfold l0c1TileB; omega
              sym =>
                fsteps_nogrp; fstep; ftactic =>
                  have hJStep : (∀ (ch' bn' : BitVec 64),
                      (∀ g : Fin 64, g.val < gBV.toNat + 1 → bit64Test ndTop.mm g.val = true →
                        ∀ j : Fin P.p, ndTop.raw j = BitVec.ofNat 8 (3 + g.val) →
                          f64ValRat (cjS.getD j.val 0#64) - lam0 j ≤
                            f64ValRat (mmaxS.getD g.val 0#64)) →
                      (f64IsFinite bn' = true → f64ValRat bn' ≤
                        finSum (fun g : Fin 64 => if g.val < gBV.toNat + 1 then
                          (if bit64Test ndTop.mm g.val then max 0 (f64ValRat muB -
                            f64ValRat (mmaxS.getD g.val 0#64)) else 0) else 0)) →
                      (f64IsFinite ch' = true → baseConj + (if l0c1HasCompDist st0.flags then
                        finSum (fun g : Fin 64 => if g.val < gBV.toNat + 1 then
                          (if bit64Test ndTop.mm g.val then max 0 (f64ValRat (mmaxS.getD g.val 0#64)
                            - f64ValRat muB) else 0) else 0) else 0) ≤
                        f64ValRat ch') →
                      J (ch', bn', ()) mS) ∧ True := ⟨by
                    intro ch' bn' h1 h2 h3
                    apply hJ (ch', bn', ()) mS
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hg1]; omega
                      · tactic =>
                          refine ⟨by rw [hg1]; omega, fun g hg =>
                            h1 g (by rw [hg1] at hg; exact hg),
                            fun hF => by rw [hg1]; exact h2 hF, fun hF =>
                              by rw [hg1]; exact h3 hF⟩, trivial⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hErrMp 8#64 _ (by exact sep_cast (by assumption) (by ac_rfl))
                    · ftactic =>
                        have hbtT : bit64Test ndTop.mm gF.val = true := by
                          rw [bit64Test_eq_true]
                          exact bit_test_ne_zero_iff.mp (by assumption)
                        have hcntPos : 0 < (mcntS.getD gF.val 0#64).toNat := by
                          dsimp only [gF]
                          rw [← getElem_eq_getD mcntS 0#64 (by unfold l0c1TileB at *; omega) rfl]
                          have hne : mcntS[gBV.toNat]'(by unfold l0c1TileB at *; omega) ≠ 0#64 := by
                            assumption
                          have : (mcntS[gBV.toNat]'(by unfold l0c1TileB at *; omega)).toNat ≠ 0 :=
                            fun hz => hne (BitVec.eq_of_toNat_eq hz)
                          omega
                        have hmgF : f64IsFinite (mmaxS.getD gF.val 0#64) = true :=
                          ((hmp' gF).2 hcntPos).1
                        have hmgEq : mmaxS[gBV.toNat]'(by unfold l0c1TileB at *; omega) =
                          mmaxS.getD gF.val 0#64 :=
                          getElem_eq_getD mmaxS 0#64 (by unfold l0c1TileB at *; omega) rfl
                        have hStepMp : ∀ g : Fin 64,
                          g.val < gBV.toNat + 1 → bit64Test ndTop.mm g.val = true →
                            ∀ j : Fin P.p, ndTop.raw j = BitVec.ofNat 8 (3 + g.val) →
                              f64ValRat (cjS.getD j.val 0#64) - lam0 j ≤
                                f64ValRat (mmaxS.getD g.val 0#64) := by
                          intro g hg hbt
                          by_cases hgg : g.val = gBV.toNat
                          · have hgf : g = gF := Fin.ext hgg; subst hgf; exact fun j =>
                              ((hmp' gF).2 hcntPos).2 j j.isLt
                          · exact hMpSo g (by omega) hbt
                        rw [hmgEq]
                        refine scr_fin_mp_body_wp hAddLo hAddHi hSubLo hSubHiPos hmuF hmgF hBnG hChG
                          ?_
                        intro ch' bn' hBn' hCh'
                        refine hJStep.1 ch' bn' hStepMp
                          (fun hF => by
                            have h := hBn' hF; rw [finSum_fin64_step' hgLt];
                            simp only [gF, hbtT, ↓reduceIte]; exact h)
                          (fun hF => by
                            have h := hCh' hF; rw [hCompDEq] at h
                            by_cases hcd : l0c1HasCompDist st0.flags = true
                            · simp only [hcd, ↓reduceIte] at h ⊢
                              rw [finSum_fin64_step' hgLt]; simp only [gF, hbtT, ↓reduceIte]
                              rw [Rat.add_assoc] at h; exact h
                            · simp only [hcd, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at h ⊢;
                              exact h)
                    · tactic => exact hErrMp 5#64 _ (by exact sep_cast (by assumption) (by ac_rfl))
                    · tactic =>
                        have hbtF : bit64Test ndTop.mm gF.val = false :=
                          Bool.eq_false_iff.mpr fun h => by
                            rw [bit64Test_eq_true] at h
                            have h0 : ((ndTop.mm >>> gBV.toNat) &&& 1#64) = 0#64 := by assumption
                            rw [h0] at h; cases h
                        exact hJStep.1 chG bnG
                          (fun g hg hbt => by
                            by_cases hgg : g.val = gBV.toNat
                            · have hgf : g = gF := Fin.ext hgg; subst hgf; rw [hbtF] at hbt;
                              cases hbt
                            · exact hMpSo g (by omega) hbt)
                          (fun hBF => by have hp := hBnG hBF; rw [finSum_fin64_step' hgLt]; simp
                            [gF, hbtF, Rat.add_zero]; exact hp)
                          (fun hCF => by
                            have hp := hChG hCF
                            by_cases hcd : l0c1HasCompDist st0.flags = true
                            · rw [ite_eq_left hcd] at hp ⊢; rw [finSum_fin64_step' hgLt];
                              simp [gF, hbtF, Rat.add_zero]; exact hp
                            · rw [ite_eq_right hcd] at hp ⊢; exact hp)
        · tactic =>
            have hmm0 : ndTop.mm = 0#64 := by assumption
            have hbtAllF : ∀ g : Fin 64, bit64Test ndTop.mm g.val = false := fun g =>
              Bool.eq_false_iff.mpr fun h => by rw [bit64Test_eq_true, hmm0] at h; simp at h
            have hz1 : finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then max 0 (f64ValRat
              muB - f64ValRat (mmaxS.getD g.val 0#64)) else 0) = 0 := by
              have h : (fun g : Fin 64 => if bit64Test ndTop.mm g.val then max 0 (f64ValRat muB -
                f64ValRat (mmaxS.getD g.val 0#64)) else 0) = fun _ => 0 :=
                funext fun g => by simp [hbtAllF g]
              rw [h]; exact finSum_zero
            have hz2 : finSum (fun g : Fin 64 => if bit64Test ndTop.mm g.val then max 0 (f64ValRat
              (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0) = 0 := by
              have h : (fun g : Fin 64 => if bit64Test ndTop.mm g.val then max 0 (f64ValRat
                (mmaxS.getD g.val 0#64) - f64ValRat muB) else 0) = fun _ => 0 :=
                funext fun g => by simp [hbtAllF g]
              rw [h]; exact finSum_zero
            refine ⟨fun g hbt => (by rw [hbtAllF g] at hbt; cases hbt),
              fun _ => (by
                rw [hz1]; change f64ValRat 0#64 ≤
                0; rw [f64ValRat_zero]; exact Rat.le_refl),
              fun hF => (by rw [hz2]; split <;> (rw [Rat.add_zero]; exact hConj2 hF))⟩)
    (fun _ (conj3, bonus3, ()) ⟨hMpFinal, hBn3, hCh3⟩ => ?_)
  exact scr_fin_tail_wp hAddLo hAddHi hSubLo hSubHi hRo hPn hPp hpM hp16k hlam0L hclenEq hclen58
    hStrEq hSaL hsbWf hspPos hspLe hspm1 hProdStack hcur2 hposFit hnFixLe htolNN hmuNN
    hM1 htc0 hplenEq hPtSelf htopPtr' hfixPtr' hRsaRest hValid hInv0 hdfLe
    hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL hCnS hTopEq hk1LeK
    ⟨hk1Full, hCFull, hFlFull, hModeFull, hMpFull⟩ hMpFinal hBn3 hCh3
    hmS hMkWf hPackAll hErrRow hQ

public theorem scr_fin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr topPtr fixPtr muB nFixBV dualFit tloS thiS k1
      fixLam0 conjHi : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {mS : Mem 64} {θ : RVec P.n}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hclenEq : clenW.toNat =
      certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hposFit : st0.curPos.toNat + 2 + nFixBV.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixBV.toNat ≤ P.p) (htolNN : 0 ≤ tol)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt =
      0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hPtSelf : L0C1PtEq st0 st0) (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride =
      topPtr)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (_hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hdfLe : f64ValRat dualFit ≤ dot P.y θ - (1 / 2 : Rat) * normSq θ)
    (hcnHiL : cnHiS.length = P.p) (hcnOkL : cnOkS.length = bwenAlign8 P.p)
    (htopL : topInit.length = bwenAlign8 P.p) (hclgSL : clgS.length = l0c1TileB * P.p)
    (hmmaxSL : mmaxS.length = l0c1TileB * 64) (hmcntSL : mcntS.length = l0c1TileB * 64)
    (hcjSL : cjS.length = P.p) (hCnS : ColNormCacheOk P pb cnHiS cnOkS)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hScanS : ScreenScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)) θ (f64ValRat muB)
      P.p k1 fixLam0 conjHi clgS mmaxS mcntS cjS)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) mS)
    (hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8)) (clg mmax mcnt cj :
      List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj })
    (hPackAll : ∀ (errC tlo thi curP : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' :
      List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi curP ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } ⋆
                       R) m')
    (hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) topPtr top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
            st0.poolM.toNat
          (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb0.stackMmWs st'.sp.toNat) []) →
      Q (ok, ()) m') :
    wp Γ Q X (scrFinSub lam0Ptr stPtr ps.n ps.p st0.cardK muB nFixBV (st0.curPos +
      2#64) fixPtr topPtr
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      dualFit compDB k1 fixLam0 conjHi) mS := by
  unfold scrFinSub
  have hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec := has_f64SubHi_of_pos hSubHiPos
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  rcases hScanS with ⟨hk1Full, hCFull, hFlFull, hModeFull, hMpFull⟩
  have hk1Eq : k1.toNat = finCount (fun k : Fin P.p => ndTop.raw k == 2#8) := by
    rw [hk1Full]; congr 1; funext k; rw [decide_eq_true k.isLt]; rfl
  unfold scrStCells at hmS hErrRow
  sym =>
    fsteps_nogrp
    · tactic =>
        refine hErrRow 8#64 tloS thiS cnHiS cnOkS topInit clgS mmaxS mcntS cjS _
          hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL ?_
        framecalc
    · ftactic =>
        have hk1LeK : k1.toNat ≤ st0.cardK.toNat := by omega
        -- Join `conj1` after `if (K > k1 && mu > 0.0) conj_hi += (K - k1) * mu`!
        refine wp_join_same_eb (ts := [f64])
          (fun (conj1, ()) => f64IsFinite conj1 = true →
            ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
              (if l0c1HasCompDist st0.flags then
                finSum (fun k : Fin P.p => if ndTop.raw k =
                  2#8 then f64ValRat (cjS.getD k.val 0#64) else 0)
              else
                finSum (fun k : Fin P.p =>
                  if ndTop.raw k = 1#8 then 0
                  else if ndTop.raw k = 2#8 then f64ValRat (cjS.getD k.val 0#64)
                  else max 0 (f64ValRat (cjS.getD k.val 0#64) - lam0 k - f64ValRat muB))) ≤
              f64ValRat conj1)
          (fun Jk hJk => by
            sym =>
              fsteps
              · fcall hMulHi; rename_i rmu hRmu
                fcall hAddHi; rename_i chN hChN
                fsteps; tactic =>
                  intro hN; obtain ⟨hCF, hRmuF, hAdd⟩ := hChN hN
                  obtain ⟨_, _, hMul⟩ := hRmu hRmuF
                  have hflt := uitofp64_exact_lt_2_53 (st0.cardK.toNat -
                    k1.toNat) (by unfold l0c1MaxP at hpM; omega)
                  change f64ValRat (f64OfInt ((st0.cardK.toNat - k1.toNat : Nat) : Int)) *
                    f64ValRat muB ≤ f64ValRat rmu at hMul
                  rw [hflt.2] at hMul
                  by_cases hcd : l0c1HasCompDist st0.flags = true
                  · rw [ite_eq_left hcd] at hModeFull ⊢
                    have hp := hModeFull.1 hCF; rw [rangeSum_full] at hp; grind
                  · rw [ite_eq_right hcd] at hModeFull ⊢
                    have hp := hModeFull hCF; rw [rangeSum_full] at hp; grind
              all_goals tactic =>
                intro hCF
                have hprod0 : ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB = 0 := by
                  first
                  | (have h0 : st0.cardK.toNat - k1.toNat = 0 := (by omega)
                     rw [h0]; simp [Rat.zero_mul])
                  | (have hmu0 : f64ValRat muB = 0 := by
                       refine Classical.byContradiction fun hnz => ?_
                       have hgt := (fcmpLeaf_gt_zero_iff hmuF).mpr (by grind)
                       have hf : fcmpLeaf .gt .d muB 0#64 = false := by
                         first | assumption | (change fcmpLeaf .gt .d muB 0 = false; assumption)
                       rw [hgt] at hf; cases hf
                     simp [hmu0, Rat.mul_zero])
                rw [hprod0, Rat.zero_add]
                by_cases hcd : l0c1HasCompDist st0.flags = true
                · rw [ite_eq_left hcd] at hModeFull ⊢
                  have hp := hModeFull.1 hCF; rwa [rangeSum_full] at hp
                · rw [ite_eq_right hcd] at hModeFull ⊢
                  have hp := hModeFull hCF; rwa [rangeSum_full] at hp)
          (fun _ (conj1, ()) hConj1 => ?_)
        -- Join `conj2` after `if (comp_d) { sum tile_cl_g }`!
        let baseConj : Rat :=
          ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
          if l0c1HasCompDist st0.flags then
            finSum (fun k : Fin P.p => if ndTop.raw k =
              2#8 then f64ValRat (cjS.getD k.val 0#64) else 0) +
            finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clgS.getD c.val 0#64))
          else
            finSum (fun k : Fin P.p =>
              if ndTop.raw k = 1#8 then 0
              else if ndTop.raw k = 2#8 then f64ValRat (cjS.getD k.val 0#64)
              else max 0 (f64ValRat (cjS.getD k.val 0#64) - lam0 k - f64ValRat muB))
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_same_eb (ts := [f64])
            (fun (conj2, ()) => f64IsFinite conj2 = true → baseConj ≤ f64ValRat conj2)
            (fun Jc hJc => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hcdT : l0c1HasCompDist st0.flags = true := by
                    rw [← hCompDEq]; assumption
                  have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdT] at hVcd
                  have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
                  rw [ite_eq_left hcdT] at hModeFull
                  have hmClgS : (cell64 (stPtr + 144#64) st0.pTileClG ⋆
                      cell64 (stPtr + 216#64) st0.nComps ⋆
                      array64 st0.pTileClG clgS ⋆
                      scrFinClgSh probPtr stPtr topPtr ps pb st0 sb0 tloS thiS cnHiS mmaxS mcntS cjS
                        cnOkS topInit RprobSh RsaRest RsbSh R) mS := by
                    unfold scrFinClgSh Shield; exact sep_cast hmS (by ac_rfl)
                  clear hmS
                  refine wp_loop_inv_same (ts := [f64, i64])
                    (fun (chC, cBV, ()) => cBV.toNat ≤ st0.nComps.toNat ∧
                      (f64IsFinite chC = true →
                        ((st0.cardK.toNat - k1.toNat : Nat) : Rat) * f64ValRat muB +
                          finSum (fun k : Fin P.p =>
                            if ndTop.raw k = 2#8 then f64ValRat (cjS.getD k.val 0#64) else 0) +
                          finSum (fun c : Fin st0.nComps.toNat =>
                            if c.val < cBV.toNat then f64ValRat (clgS.getD c.val 0#64) else 0) ≤
                          f64ValRat chC))
                    (fun (_, cBV, ()) => st0.nComps.toNat - cBV.toNat)
                    (fun Jcl hJcl => by
                      sym => fsteps; tactic =>
                        refine ⟨by omega, fun hF => ?_⟩
                        rw [h0BV, finSum_lt_zero', Rat.add_zero]
                        have h := hConj1 hF; rw [ite_eq_left hcdT] at h; exact h)
                    (fun Jcl (chC, cBV, ()) ⟨hcLe, hchC⟩ ihcl => ?_)
                  by_cases hcDone : st0.nComps.toNat ≤ cBV.toNat
                  · sym => fsteps; tactic =>
                      intro hF; have h := hchC hF
                      rw [show cBV.toNat = st0.nComps.toNat by omega, finSum_lt_full'] at h
                      dsimp only [baseConj]; rw [ite_eq_left hcdT]; grind
                  · have hcLt : cBV.toNat < st0.nComps.toNat := by omega
                    have hc1 := bv64_add1_toNat cBV (by unfold l0c1MaxP at hpM; omega)
                    have hcgF := (hModeFull.2 cBV.toNat hcLt).1
                    have hcg0 := (hModeFull.2 cBV.toNat hcLt).2.1
                    have hstepSum :
                        finSum (fun c : Fin st0.nComps.toNat =>
                          if c.val < cBV.toNat + 1 then f64ValRat (clgS.getD c.val 0#64) else 0) =
                          finSum (fun c : Fin st0.nComps.toNat =>
                            if c.val < cBV.toNat then f64ValRat (clgS.getD c.val 0#64) else 0) +
                            f64ValRat (clgS.getD cBV.toNat 0#64) := by
                      let cF : Fin st0.nComps.toNat := ⟨cBV.toNat, hcLt⟩
                      rw [show f64ValRat (clgS.getD cBV.toNat 0#64) =
                          finSum (fun c : Fin st0.nComps.toNat =>
                            if c = cF then f64ValRat (clgS.getD cF.val 0#64) else 0) from
                          (finSum_ite_eq cF _).symm, ← finSum_add]
                      refine finSum_congr fun c => ?_
                      by_cases hcc : c.val = cBV.toNat
                      · have hcf : c = cF := Fin.ext hcc; subst hcf
                        have hcV : cF.val = cBV.toNat := rfl
                        simp only [hcV, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte];
                        exact (Rat.zero_add _).symm
                      · have hne : c ≠ cF := fun h => hcc (congrArg Fin.val h)
                        have hiff : (c.val < cBV.toNat + 1) ↔ (c.val < cBV.toNat) := by omega
                        simp [hne, hiff]; exact (Rat.add_zero _).symm
                    have hclgLen : P.p ≤ clgS.length := by rw [hclgSL]; unfold l0c1TileB; omega
                    sym =>
                      fsteps
                      · fcall hAddHi; rename_i chN hChN; fsteps_nogrp
                        · tactic => rw [hc1]; omega
                        · tactic =>
                            refine ⟨by rw [hc1]; omega, fun hN => by
                              obtain ⟨hCF, _, hAdd⟩ := hChN hN
                              rw [getElem_eq_getD clgS 0#64 (by unfold l0c1TileB at *; omega) rfl]
                                at hAdd
                              have hp := hchC hCF; rw [hc1, hstepSum]; grind⟩
                      · tactic => rw [hc1]; omega
                      · tactic =>
                          have hcgLe0 : f64ValRat (clgS.getD cBV.toNat 0#64) ≤ 0 := by
                            refine Classical.byContradiction fun h => ?_
                            have hgt := (fcmpLeaf_gt_zero_iff hcgF).mpr (by grind)
                            have hf : fcmpLeaf .gt .d (clgS[cBV.toNat]'(by
                              unfold l0c1TileB at *;
                              omega)) 0#64 = false := by assumption
                            rw [getElem_eq_getD clgS 0#64
                              (by unfold l0c1TileB at *; omega) rfl] at hf
                            rw [hgt] at hf; cases hf
                          exact ⟨by rw [hc1]; omega, fun hCF =>
                            by have hp := hchC hCF; rw [hc1, hstepSum]; grind⟩
                · tactic =>
                    have hcdF : l0c1HasCompDist st0.flags = false := by
                      rw [← hCompDEq]; assumption
                    intro hF; have h := hConj1 hF; dsimp only [baseConj]
                    rw [ite_eq_right (by rw [hcdF]; decide)] at h ⊢; exact h)
            (fun _ (conj2, ()) hConj2 => ?_)
          sym =>
            fsteps_nogrp
            ftactic =>
              exact scr_fin_mp_wp hAddLo hAddHi hSubLo hSubHiPos hRo hPn hPp hpM hp16k hlam0L
                hclenEq hclen58
                hStrEq hSaL hsbWf hspPos hspLe hspm1 hProdStack hcur2 hposFit hnFixLe htolNN hmuF
                  hmuNN
                hM1 htc0 hplenEq hCompDEq hPtSelf htopPtr' hfixPtr' hRsaRest hValid hInv0 hdfLe
                hcnHiL hcnOkL htopL hclgSL hmmaxSL hmcntSL hcjSL hCnS hTopEq hk1LeK
                ⟨hk1Full, hCFull, hFlFull, hModeFull, hMpFull⟩ hConj2 hmS hMkWf hPackAll hErrRow hQ


end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopFin
