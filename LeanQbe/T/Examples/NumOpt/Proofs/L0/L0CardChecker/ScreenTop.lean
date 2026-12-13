/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopCommon
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopFin
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopCol
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ScreenTop`: WP Proof for `l0c1_screen_top` (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTop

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopFin
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCol
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem scr_init_loops_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr topPtr fixPtr thPtr muB nFixB dualFit ctHi tauHi
      ttLo ttHi : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs thWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {topInit : List (BitVec 8)}
    {R RprobSh RsbSh RsaRest : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hposFit : st0.curPos.toNat + 2 + nFixB.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixB.toNat ≤ P.p) (htolNN : 0 ≤ tol)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt =
      0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hPtSelf : L0C1PtEq st0 st0) (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride =
      topPtr)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hThSlice' : thWs.length = P.n ∧
      array64 certWPtr certWs = (array64 thPtr thWs ⋆
        array64 certWPtr (certWs.take (st0.curPos.toNat + 2 + nFixB.toNat)) ⋆
        array64 (certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2 + nFixB.toNat + P.n)))
          (certWs.drop (st0.curPos.toNat + 2 + nFixB.toNat + P.n))))
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hdfBd : f64ValRat dualFit ≤ dot P.y (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) -
      (1 / 2 : Rat) * normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)))
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hctLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (htopL : topInit.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code ttLo ttHi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) m2)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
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
    wp Γ Q X (scrInitLoopsSub probPtr lam0Ptr compPtr stPtr ps.n ps.p st0.cardK muB nFixB
      (st0.curPos + 2#64) fixPtr thPtr topPtr
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      dualFit ctHi compDB) m2 := by
  unfold scrInitLoopsSub
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hClgL : sb0.tileClGWs.length = l0c1TileB * P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
  have hMmaxL : sb0.tileMpMaxWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMcntL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCjL : sb0.cjWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine wp_join_group (ts := [])
    (fun () m3 =>
      ∃ clg3 : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          scrStCells stPtr st0 st0.cert.err_code ttLo ttHi st0.curPos ⋆
          array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
          array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
          array (t := i8) topPtr topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg3 ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) m3 ∧
        clg3.length = l0c1TileB * P.p ∧
        (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat, clg3.getD c 0#64 = 0#64))
    (fun _ () m3 ⟨clg3, hm3, hclg3L, hcl3Ok⟩ => ?_)
    (fun Jc hJc => by
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hcdT : l0c1HasCompDist st0.flags = true := by rw [← hCompDEq]; assumption
          have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdT] at hVcd
          have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
          have hm2Clg : (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
              array64 st0.pTileClG sb0.tileClGWs ⋆
              scrInitClgSh probPtr stPtr topPtr ttLo ttHi ps pb st0 sb0 topInit RprobSh RsaRest
                RsbSh R) m2 :=
            scr_init_clg_pack ▸ hm2
          clear hm2
          refine wp_loop_inv (ts := [i64])
            (fun (cBV, ()) mC =>
              ∃ clgC : List (BitVec 64),
                (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
                  array64 st0.pTileClG clgC ⋆
                  scrInitClgSh probPtr stPtr topPtr ttLo ttHi ps pb st0 sb0 topInit RprobSh RsaRest
                    RsbSh R) mC ∧
                clgC.length = l0c1TileB * P.p ∧ cBV.toNat ≤ st0.nComps.toNat ∧
                ∀ c < cBV.toNat, clgC.getD c 0#64 = 0#64)
            (fun (cBV, ()) _ => st0.nComps.toNat - cBV.toNat)
            (fun Jcl hJcl => by sym => fsteps; tactic =>
              exact ⟨sb0.tileClGWs, hm2Clg, hClgL, by omega, fun _ h => by omega⟩)
            (fun Jcl (cBV, ()) mC ⟨clgC, hmC, hclgCL, hcLe, hclSo⟩ ihcl => ?_)
          by_cases hcDone : st0.nComps.toNat ≤ cBV.toNat
          · sym => fsteps; tactic => exact ⟨clgC, scr_init_clg_pack.symm ▸ hmC, hclgCL,
              fun _ c hc => hclSo c (by omega)⟩
          · have hcLt : cBV.toNat < st0.nComps.toNat := by omega
            have hcLen : cBV.toNat < clgC.length := by rw [hclgCL]; unfold l0c1TileB; omega
            have hc1 := bv64_add1_toNat cBV (by unfold l0c1MaxP at hpM; omega)
            sym =>
              fsteps_nogrp
              · tactic => rw [hc1]; omega
              · tactic =>
                  refine ⟨clgC.set cBV.toNat 0#64, by framecalc, by simp [hclgCL],
                    by rw [hc1]; omega, fun c hc => ?_⟩
                  rw [hc1] at hc; rw [list_set_getD_eq _ _ _ _ _ (by unfold l0c1TileB at *; omega)]
                  by_cases hcc : c = cBV.toNat
                  · simp [hcc]
                  · simp [hcc]; exact hclSo c (by omega)
        · tactic =>
            have hcdF : l0c1HasCompDist st0.flags = false := by rw [← hCompDEq]; assumption
            exact ⟨sb0.tileClGWs, hm2, hClgL, fun h => by rw [hcdF] at h; cases h⟩)
  -- Join after `if (mm != 0) { init tile_mp_max, tile_mp_cnt }`!
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (ts := [])
      (fun () m4 =>
        ∃ mmax4 mcnt4 : List (BitVec 64),
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
            scrStCells stPtr st0 st0.cert.err_code ttLo ttHi st0.curPos ⋆
            array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
            array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
            array (t := i8) topPtr topInit ⋆ RsaRest ⋆
            array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg3 ⋆
            array64 st0.pTileMpMax mmax4 ⋆ array64 st0.pTileMpCnt mcnt4 ⋆
            array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) m4 ∧
          mmax4.length = l0c1TileB * 64 ∧ mcnt4.length = l0c1TileB * 64 ∧
          (ndTop.mm ≠ 0#64 → ∀ g : Fin 64, (mcnt4.getD g.val 0#64).toNat = 0))
      (fun _ () m4 ⟨mmax4, mcnt4, hm4, hmmax4L, hmcnt4L, hmp4Ok⟩ => ?_)
      (fun Jm hJm => by
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hm3Mp : (cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
              cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
                scrInitMpSh probPtr stPtr topPtr ttLo ttHi ps pb st0 sb0 clg3 topInit RprobSh
                  RsaRest RsbSh R) m3 :=
              scr_init_mp_pack ▸ hm3
            clear hm3
            refine wp_loop_inv (ts := [i64])
              (fun (gBV, ()) mG =>
                ∃ mmaxG mcntG : List (BitVec 64),
                  (cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                    array64 st0.pTileMpMax mmaxG ⋆ array64 st0.pTileMpCnt mcntG ⋆
                    scrInitMpSh probPtr stPtr topPtr ttLo ttHi ps pb st0 sb0 clg3 topInit RprobSh
                      RsaRest RsbSh R) mG ∧
                  mmaxG.length = l0c1TileB * 64 ∧ mcntG.length = l0c1TileB * 64 ∧ gBV.toNat ≤ 64 ∧
                  ∀ g : Fin 64, g.val < gBV.toNat → (mcntG.getD g.val 0#64).toNat = 0)
              (fun (gBV, ()) _ => 64 - gBV.toNat)
              (fun Jg hJg => by sym => fsteps; tactic => exact ⟨sb0.tileMpMaxWs, sb0.tileMpCntWs,
                hm3Mp, hMmaxL, hMcntL, by omega, fun _ h => by omega⟩)
              (fun Jg (gBV, ()) mG ⟨mmaxG, mcntG, hmG, hmmaxGL, hmcntGL, hgLe, hmpSo⟩ ihg => ?_)
            by_cases hgDone : 64 ≤ gBV.toNat
            · sym => fsteps; tactic => exact ⟨mmaxG, mcntG, scr_init_mp_pack.symm ▸ hmG, hmmaxGL,
                hmcntGL, fun _ g => hmpSo g (by omega)⟩
            · have hgLt : gBV.toNat < 64 := by omega
              have hgLen1 : gBV.toNat < mmaxG.length := by rw [hmmaxGL]; unfold l0c1TileB; omega
              have hgLen2 : gBV.toNat < mcntG.length := by rw [hmcntGL]; unfold l0c1TileB; omega
              have hg1 := bv64_add1_toNat gBV (by omega)
              sym =>
                fsteps_nogrp
                · tactic => rw [hg1]; omega
                · tactic =>
                    refine ⟨mmaxG.set gBV.toNat ivNInfBits, mcntG.set gBV.toNat 0#64,
                      by dsimp only [ivNInfBits]; framecalc,
                      by simp [hmmaxGL], by simp [hmcntGL], by rw [hg1]; omega, fun g hg => ?_⟩
                    rw [hg1] at hg; rw [list_set_getD_eq _ _ _ _ _ (by
                      unfold l0c1TileB at *;
                      omega)]
                    by_cases hgg : g.val = gBV.toNat
                    · simp [hgg]
                    · simp [hgg]; exact hmpSo g (by omega)
          · tactic =>
              have hmm0 : ndTop.mm = 0#64 := by assumption
              exact ⟨sb0.tileMpMaxWs, sb0.tileMpCntWs, hm3, hMmaxL, hMcntL, fun h => absurd hmm0 h⟩)
    sym =>
      fsteps_nogrp
      ftactic =>
        fsplit_wp (scr_col_loop_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi hSqrtHi hNorm hDotNorm
          hConj
          hRo hVal hPn hPp hn1 hnM hpM hp16k hlam0L hcompL hclenEq hclen58 hStrEq hSaL hsbWf
          hspPos hspLe hspm1 hProdStack hcur2 hposFit hnFixLe htolNN hmuF hmuNN hKLe hM1 htc0
            hplenEq
          hCompDEq hPtSelf htopPtr' hfixPtr' hThSlice' hRsaRest hValid hCs hCn0 hPoolFin hInv0 hdfBd
            htau0
          htauNorm hctLe htopL hclg3L hmmax4L hmcnt4L hCjL hcl3Ok hmp4Ok hTopEq hm4
          hPackProb hMkWf hPackAll hErrRow hQ)

private theorem scr_after_guards_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr fixPtr thPtr topPtr muB nFixB : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {R RprobSh RsbSh : Mem 64 → Prop} {mem : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hposFit : st0.curPos.toNat + 2 + nFixB.toNat + P.n ≤ certWs.length)
    (hnFixLe : nFixB.toNat ≤ P.p) (htolNN : 0 ≤ tol)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (htc0 : st0.tileCnt =
      0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hPtSelf : L0C1PtEq st0 st0)
    (hfixPtr' : certWPtr + (st0.curPos + 2#64) * 8#64 = fixPtr)
    (hthPtr' : certWPtr + (st0.curPos + 2#64 + nFixB) * 8#64 = thPtr)
    (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = topPtr)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) [])
    (hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) mem)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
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
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' → Q (false, ()) m')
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
    wp Γ Q X (scrAfterGuardsSub probPtr lam0Ptr compPtr stPtr ps.n ps.p st0.cardK muB nFixB
      (st0.curPos + 2#64) fixPtr thPtr topPtr
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).mm
      ps.pY (stPtr + 40#64) (stPtr + 48#64)) mem := by
  unfold scrAfterGuardsSub
  subst htopPtr'; subst hthPtr'
  let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
    1)
  have hClgL : sb0.tileClGWs.length = l0c1TileB * P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
  have hMmaxL : sb0.tileMpMaxWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMcntL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCjL : sb0.cjWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let thOff : BitVec 64 := st0.curPos + 2#64 + nFixB
  have hthOffEq : thOff.toNat = st0.curPos.toNat + 2 + nFixB.toNat := by
    dsimp only [thOff]; rw [BitVec.toNat_add, hcur2]
    exact Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)
  have hThSp := array64_cert_slice (base := certWPtr) (ws := certWs) (offBV := thOff) (nBV := ps.n)
    hPn (by rw [hthOffEq]; omega) hclen58
  let thWs := (certWs.drop thOff.toNat).take P.n
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have hTopSp := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdStack
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL (by omega)
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmRow : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) mem := by
    rw [hTopSp, hspm1] at hmU; dsimp only [topInit, RsaRest]; unfold Shield;
    exact sep_cast hmU (by ac_rfl)
  have hErrRow : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk top' :
    List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → top'.length = bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' → Q (false, ()) m' := by
    intro errC tlo thi cnHi cnOk top' clg mmax mcnt cj m' h1 h2 h3 h4 h5 h6 h7 hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
      st0.stride)
      hSaL h3 (by rw [hspm1]; omega) hStrEq hProdStack
    refine hErrRet errC tlo thi cnHi cnOk _ clg mmax mcnt cj m' h1 h2 hRej.1 h4 h5 h6 h7 ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'; rw [← hRej.2.2]
    exact sep_cast hm' (by ac_rfl)
  let RdotMid : Mem 64 → Prop := scrDotMidSh probPtr stPtr ps pb st0 sb0 topInit RprobSh RsaRest
    RsbSh
  let Rdot : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ RdotMid ⋆ R
  have hRdotTh : ∀ mR, Rdot mR → ∃ Rt, (array64 (certWPtr + thOff * 8#64) thWs ⋆ Rt) mR := by
    intro mR hmR; dsimp only [Rdot] at hmR
    have h1 := certRo_lift (P := array64 ps.pY pb.yWs ⋆
      RdotMid) (by exact sep_cast hmR (by ac_rfl)) hRo
    obtain ⟨Rw', hRw'⟩ := h1.2.2; rw [hThSp.2] at hRw'; dsimp only [thWs]
    exact ⟨_, by framecalc using hRw'⟩
  apply head_wp_call (vs := (ps.pY, certWPtr + thOff * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64,
    ())) rfl
  refine hDot (ps.pY, certWPtr + thOff * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mem _ X
    ⟨pb.yWs, thWs, st0.cert.tmp_lo, st0.cert.tmp_hi, Rdot,
      by dsimp only [Rdot, RdotMid]; exact sep_cast (scr_dot_mid_pack ▸ hmRow) (by ac_rfl),
      fun mR hmR => ⟨⟨RdotMid ⋆ R, by dsimp only [Rdot] at hmR; exact sep_cast hmR (by ac_rfl)⟩,
        hRdotTh mR hmR⟩,
      by rw [hVal.hyL, hPn], by rw [hThSp.1, hPn], by unfold bwenMaxDim at hnM; omega,
      fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩
  cases ok1
  · have hm1' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code ytLo ytHi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) m1 :=
      scr_dot_mid_pack.symm ▸ (by dsimp only [Rdot, RdotMid] at hm1; exact sep_cast hm1 (by ac_rfl))
    clear hm1
    unfold scrStCells at hm1' hErrRow
    sym => fsteps; tactic =>
      exact hErrRow 5#64 ytLo ytHi sb0.colNormHiWs sb0.colNormOkBs topInit
        sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs _ hsbWf.2.2.2.1 hsbWf.2.2.2.2.1
        htopL hClgL hMmaxL hMcntL hCjL (by framecalc)
  obtain ⟨_, _, _, hytLe, _⟩ := hok1 rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm1Unp : ((cell64 (stPtr + 40#64) ytLo ⋆ cell64 (stPtr + 48#64) ytHi ⋆
          (array64 ps.pY pb.yWs ⋆ RdotMid)) ⋆ R) m1 := by
            dsimp only [Rdot] at hm1; exact sep_cast hm1 (by ac_rfl)
      rcases sep_iff.mp hm1Unp with ⟨m1A, m1B, hm1Eq, hdisj1, h1A, h1B⟩
      obtain ⟨Rw1, hRw1⟩ := (hRo m1B h1B).2.2
      rcases sep_iff.mp (by rw [hThSp.2] at hRw1; framecalc using hRw1 :
          (array64 (certWPtr + thOff * 8#64) thWs ⋆
            _) m1B) with ⟨mTh, mThR, hm1BEq, hdisjTh, hThM, _⟩
      let Rnorm : Mem 64 → Prop := (array64 ps.pY pb.yWs ⋆ RdotMid) ⋆ (fun m => m = mThR)
      have hm1Norm : (cell64 (stPtr + 40#64) ytLo ⋆ cell64 (stPtr + 48#64) ytHi ⋆
          array64 (certWPtr + thOff * 8#64) thWs ⋆ Rnorm) m1 := by
        have h2 : (array64 (certWPtr + thOff * 8#64) thWs ⋆ fun m => m = mThR) m1B :=
          sep_iff.mpr ⟨mTh, mThR, hm1BEq, hdisjTh, hThM, rfl⟩
        have h3 := sep_iff.mpr ⟨m1A, m1B, hm1Eq, hdisj1, h1A, h2⟩; dsimp only [Rnorm];
        exact sep_cast h3 (by ac_rfl)
      apply head_wp_call (vs := (certWPtr + thOff * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64,
        ())) rfl
      refine hNorm (certWPtr + thOff * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m1 _ X
        ⟨thWs, ytLo, ytHi, Rnorm, hm1Norm, by rw [hThSp.1, hPn], by unfold bwenMaxDim at hnM; omega,
          fun ok2 ttLo ttHi m2 hm2Raw hok2 => ?_⟩
      have hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          scrStCells stPtr st0 st0.cert.err_code ttLo ttHi st0.curPos ⋆
          array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
          array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) m2 := by
        have hsp : ((cell64 (stPtr + 40#64) ttLo ⋆ cell64 (stPtr + 48#64) ttHi ⋆
            (array64 ps.pY pb.yWs ⋆ RdotMid)) ⋆
            (array64 (certWPtr + thOff * 8#64) thWs ⋆ fun m => m = mThR)) m2 :=
          by dsimp only [Rnorm] at hm2Raw; exact sep_cast hm2Raw (by ac_rfl)
        rcases sep_iff.mp hsp with ⟨m2A, m2B, rfl, hdisj2, h2A, h2B⟩
        rcases sep_iff.mp h2B with ⟨mTh', mThR', rfl, _, hThM', rfl⟩
        have hmThEq : mTh' = mTh := array64_det hThM' hThM
        rw [hmThEq, hm1BEq] at hdisj2 ⊢
        have hTot := sep_iff.mpr ⟨m2A, m1B, rfl, hdisj2, h2A, h1B⟩
        exact scr_dot_mid_pack.symm ▸ (by
          dsimp only [RdotMid] at hTot; exact sep_cast hTot (by
          ac_rfl))
      clear hm2Raw hm1Norm hm1Unp hm1
      cases ok2
      · sym => fsteps; tactic =>
          exact hErrRow 5#64 ttLo ttHi sb0.colNormHiWs sb0.colNormOkBs topInit
            sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs _ hsbWf.2.2.2.1 hsbWf.2.2.2.2.1
            htopL hClgL hMmaxL hMcntL hCjL (by exact sep_cast (by assumption) (by ac_rfl))
      obtain ⟨_, _, _, _, _, httGe⟩ := hok2 rfl
      have hDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) = dot P.y θ := by
        unfold dot
        have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
            finSum (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64) *
              f64ValRat (thWs.getD i.val 0#64)) =
            finSum (fun i : Fin P.n => P.y i * θ i) := by
          intro n' hnE; subst hnE; refine finSum_congr fun i => by rw [(hVal.hyFin i).2]
        exact hfn ps.n.toNat hPn
      have hNormEq : normSq (fun i : Fin ps.n.toNat =>
        f64ValRat (thWs.getD i.val 0#64)) = normSq θ := by
        unfold normSq
        have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
            finSum (fun i : Fin n' => ratSq (f64ValRat (thWs.getD i.val 0#64))) =
            finSum (fun i : Fin P.n => ratSq (θ i)) := by
          intro n' hnE; subst hnE; rfl
        exact hfn ps.n.toNat hPn
      rw [hDotEq] at hytLe; rw [hNormEq] at httGe
      sym =>
        fsteps_nogrp
        fcall hMulHi; rename_i halfTt hHalfTt
        fsteps_nogrp
        fcall hSubLo; rename_i dualFit hDualFit
        fsteps_nogrp
        fcall hSqrtHi; rename_i tauHi hTauHi
        fsteps_nogrp
        fcall hMulHi; rename_i ctHi hCtHi
        fsteps_nogrp; fstep; ftactic =>
          have hJe3 : J () m2 := by
            apply hJ () m2; sym => fsteps_nogrp; tactic =>
              exact hErrRow 5#64 ttLo ttHi sb0.colNormHiWs sb0.colNormOkBs topInit
                sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs _ hsbWf.2.2.2.1
                  hsbWf.2.2.2.2.1
                htopL hClgL hMmaxL hMcntL hCjL (by exact sep_cast (by assumption) (by ac_rfl))
          clear hJ
          sym => fsteps_nogrp; ftactic =>
            have hdfF : f64IsFinite dualFit = true :=
              (f64IsFinite_iff_expMask dualFit).mpr (by assumption)
            have hctF : f64IsFinite ctHi = true :=
              (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
            obtain ⟨_, hHalfF, hDualLe⟩ := hDualFit hdfF
            obtain ⟨_, _, hHalfGe⟩ := hHalfTt hHalfF
            have h05 : f64ValRat 0x3FE0000000000000#64 = (1 / 2 : Rat) := f64ValRat_half
            change f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi ≤ f64ValRat halfTt at hHalfGe
            rw [h05] at hHalfGe
            have hdfBd : f64ValRat dualFit ≤ dot P.y θ - (1 / 2) * normSq θ := by grind
            obtain ⟨_, htauF, hctLe⟩ := hCtHi hctF
            obtain ⟨_, _, htau0, htauSq⟩ := hTauHi htauF
            have htauNorm : normSq θ ≤ ratSq (f64ValRat tauHi) := Rat.le_trans httGe htauSq
            have hTopEq : ∀ k : Fin P.p, topInit.getD k.val 0#8 = ndTop.raw k := fun k => by
              dsimp only [topInit]; exact i8_row_take_getD (by unfold bwenAlign8; omega)
            have hCompDEq : (st0.flags &&& 2#64 != 0#64) = l0c1HasCompDist st0.flags := rfl
            have hThSlice' : thWs.length = P.n ∧
                array64 certWPtr certWs = (array64 (certWPtr + thOff * 8#64) thWs ⋆
                  array64 certWPtr (certWs.take (st0.curPos.toNat + 2 + nFixB.toNat)) ⋆
                  array64 (certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2 + nFixB.toNat +
                    P.n)))
                    (certWs.drop (st0.curPos.toNat + 2 + nFixB.toNat + P.n))) := by
              refine ⟨hThSp.1, ?_⟩; rw [hThSp.2]; dsimp only [thWs, thOff]; rw [hthOffEq]; ac_rfl
            exact scr_init_loops_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi hSqrtHi hNorm hDotNorm
              hConj
              hRo hVal hPn hPp hn1 hnM hpM hp16k hlam0L hcompL hclenEq hclen58 hStrEq hSaL hsbWf
              hspPos hspLe hspm1 hProdStack hcur2 hposFit hnFixLe htolNN hmuF hmuNN hKLe hM1 htc0
                hplenEq
              hCompDEq hPtSelf rfl hfixPtr' hThSlice' rfl hValid hCs hCn0 hPoolFin hInv0 hdfBd htau0
              htauNorm hctLe htopL hTopEq hm2 hPackProb hMkWf hPackAll hErrRow hQ

private theorem scr_guard2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr muB nFixB : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat}
    {R RprobSh RsbSh : Mem 64 → Prop} {mem : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hpos2Le : st0.curPos.toNat + 2 ≤ certWs.length)
    (htolNN : 0 ≤ tol) (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat)
    (htc0 : st0.tileCnt = 0#64) (hplenEq : st0.poolLen = st0.poolM)
    (hPtSelf : L0C1PtEq st0 st0)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [])
    (hmG : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
      cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
      cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      scrGuardSh stPtr ps pb st0 sb0 RprobSh RsbSh ⋆ R) mem)
    (hErrG : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
        cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
        cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        scrGuardSh stPtr ps pb st0 sb0 RprobSh RsbSh ⋆ R) m' → Q (false, ()) m')
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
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
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' → Q (false, ()) m')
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
    wp Γ Q X (scrGuard2Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.n ps.p st0.cardK
      muB nFixB (st0.curPos + 2#64)) mem := by
  unfold scrGuard2Sub
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hspM1Lt : st0.sp.toNat - 1 < sb0.stackMmWs.length := by rw [hsbWf.2.2.2.2.2.2.1]; omega
  sym => fstep; ftactic =>
    have hJe2 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic => exact hErrG 8#64 _ (by framecalc)
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          scrStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
          array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
          array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
            array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) mem := scr_guard_pack.symm ▸ hmG
      clear hmG hErrG
      have hmuF : f64IsFinite muB = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
      have hmuNN : 0 ≤ f64ValRat muB := (fcmpLeaf_ge_zero_iff hmuF).mp (by assumption)
      have hnFixLe : nFixB.toNat ≤ P.p := by omega
      have hposFit : st0.curPos.toNat + 2 + nFixB.toNat + P.n ≤ certWs.length := by
        have hc : (st0.curPos.toNat + 2 + nFixB.toNat + ps.n.toNat) % 2 ^ 64 ≤ clenW.toNat := by
          assumption
        rw [hPn, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold bwenMaxDim l0c1MaxP at *; omega)] at hc
        omega
      let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs
        sb0.stackMmWs (st0.sp.toNat - 1)
      let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
        sb0.stackMmWs (st0.sp.toNat - 1)
      have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
        st0.sp.toNat =
          ndTop :: restStack := by
        rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
      rw [hStackDecomp] at hInv0
      have hmmGet : sb0.stackMmWs[st0.sp.toNat - 1]'(by rw [hsbWf.2.2.2.2.2.2.1]; omega) =
        ndTop.mm :=
        getElem_eq_getD sb0.stackMmWs 0#64 (by rw [hsbWf.2.2.2.2.2.2.1]; omega) rfl
      have hThPtrEq : certWPtr + (st0.curPos + 2#64 + nFixB) * 8#64 =
          certWPtr + (st0.curPos + 2#64) * 8#64 + nFixB * 8#64 := by
        rw [BitVec.add_mul, BitVec.add_assoc]
      rw [hmmGet]
      exact scr_after_guards_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi hSqrtHi hDot hNorm hDotNorm
        hConj
        hRo hVal hPn hPp hn1 hnM hpM hp16k hlam0L hcompL hclenEq hclen58 hStrEq hSaL hsbWf
        hspPos hspLe hspm1 hProdStack hcur2 hposFit hnFixLe htolNN hmuF hmuNN hKLe hM1 htc0 hplenEq
        hPtSelf rfl hThPtrEq rfl hValid hCs hCn0 hPoolFin hInv0 hmU hPackProb hMkWf hPackAll hErrRet
          hQ

public section

theorem l0c1_screen_top_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHiPos : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec) :
    ∀ xs m Q X, l0c1ScreenTopSpec xs m Q X →
      Func.wp Γ l0c1_screen_top_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, tol, R, hm, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hKLe, hM1, _hMM, _hplenLe, hspLe, hmdLe,
     htc0, htolNN, hCs, hCn0, hPoolFin, ⟨hValid, _hlam0Fin, hInv0⟩, hQ⟩
  unfold Func.wp l0c1_screen_top_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hn1 := hVal.hn1; have hnM := hVal.hnM;
  have hpM := hVal.hpM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
    have := Nat.mul_le_mul h2 h1; omega
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hClgL : sb0.tileClGWs.length = l0c1TileB * P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
  have hMmaxL : sb0.tileMpMaxWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMcntL : sb0.tileMpCntWs.length = l0c1TileB * 64 := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCjL : sb0.cjWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh) m0 ↔
      L0C1ProbMem probPtr ps pb m0 := by
    intro m0; unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords
    dsimp only [RprobSh]; unfold Shield; constructor <;> (intro h; exact sep_cast h (by ac_rfl))
  have hPackAll : ∀ (errC tlo thi curP : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' :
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
                       R) m' :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hm' => scr_pack_all ▸ hm'
  have hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8)) (clg mmax mcnt cj :
    List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } :=
    fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 =>
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, h3, hsbWf.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.1, h4, h5, h6, h7, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk sa' : List (BitVec 8))
      (clg mmax mcnt cj : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p →
        sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      cj.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
        RsbSh ⋆ R) m' →
      Q (false, ()) m' := fun errC tlo thi cnHi cnOk sa' clg mmax mcnt cj m' h1 h2 h3 h4 h5 h6 h7
        hm' =>
    hQ false
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                 tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj }
      m' hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl (hMkWf _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7)
      (hPackAll errC tlo thi st0.curPos cnHi cnOk sa' clg mmax mcnt cj m' hm') (fun h => nomatch h)
  have hRoM := certRo_lift (m := mem) (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)
    (by exact sep_cast hm (by ac_rfl)) hRo
  obtain ⟨_, _, ⟨Rw0, hRw0⟩⟩ := hRoM
  have hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) mem := scr_pack_all.symm ▸ hm
  have hmG : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
      cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
      cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      scrGuardSh stPtr ps pb st0 sb0 RprobSh RsbSh ⋆ R) mem := scr_guard_pack ▸ hmU0
  have hErrG : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
        cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
        cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        scrGuardSh stPtr ps pb st0 sb0 RprobSh RsbSh ⋆
          R) m' → Q (false, ()) m' := fun errC m' hm' =>
    hErrRet errC st0.cert.tmp_lo st0.cert.tmp_hi sb0.colNormHiWs sb0.colNormOkBs
      sb0.stackAssignBs sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs m'
      hsbWf.2.2.2.1 hsbWf.2.2.2.2.1 hSaL hClgL hMmaxL hMcntL hCjL (scr_guard_pack.symm ▸ hm')
  clear hm hmU0
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe1 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic => exact hErrG 8#64 _ (by framecalc)
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      have hspPos : 0 < st0.sp.toNat := by
        have hne : st0.sp ≠ 0#64 := by assumption
        have : st0.sp.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
      have hplenEq : st0.poolLen = st0.poolM := by assumption
      have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hpos2Le : st0.curPos.toNat + 2 ≤ certWs.length := by omega
      exact scr_guard2_wp hAddLo hAddHi hSubLo hSubHiPos hMulHi hSqrtHi hDot hNorm hDotNorm hConj
        hRo hVal hPn hPp hn1 hnM hpM hp16k hlam0L hcompL hclenEq hclen58 hStrEq hSaL hsbWf
        hspPos hspLe hProdStack hcur2 hpos2Le htolNN hKLe hM1 htc0 hplenEq hPtSelf
        hValid hCs hCn0 hPoolFin hInv0 hmG hErrG hPackProb hMkWf hPackAll hErrRet
        (fun ok st' sb' m' hpt hpl hsp htc hlc hmd hp1 hp2 hmm hwf hm' hok =>
          hQ ok st' sb' m' hpt hpl hsp htc hlc hmd hp1 hp2 hmm hwf hm' (fun h => by
            dsimp only; rw [hp1, hp2, hpl, hmm]; exact hok h))

end

#assert_std3 l0c1_screen_top_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTop
