/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0DepthPsd
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdEvalHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdEval`: DepthPSD Eval & Prune WP Proofs (`<= std3`)

Verifies the evaluation, screening-preparation, and prune-finish half of
`bwen_l0_card_depth_psd.h`:
1. `l0c1_coord_conj_hi_rho_wp`: lifted 1D outward-rounded conjugate with `rho_eff ≥ 0`
   (closing `R1 P1-5` via `l0c1_half_conj_hi` + `l0c1_coord_conj_hi_rho_sound`).
2. `l0c1_psd_fill_cj_wp`: header check, sorted-subset `{top != FIXED0} ⊆ psd->cols` scan,
   exact `2^48` dyadic simplex weights, `T`-cut `eta` norm + `L * eta` `iv_dot_norm_f64` +
   `l0c1_coord_conj_hi_rho` loop, establishing `CachedDualBound` on `st->cj_buf` and
   `st->tile_f64[L0C1_TF_SCR_FIT]` via `l0_depth_psd_mc_cached_dual_bound`.
3. `l0c1_psd_finish_prune_wp`: `gap <= tol` check, `min_D_lo` update, `leaves_checked++`,
   `sp--`, and `l0c1_psd_pop_scope`, preserving `L0C1PoolInv` and `EvalPsdActiveInv`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdEval

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdEvalHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

fc_unfold finStCells
fc_unfold fillStCells

/-! ## 1. Internal Unpadded `EvalPsdBufs` Representation & `EvalPsdActiveInv` -/

/-- Unpadded 8-array view for internal `DepthPsdEval` sub-proofs (`colsPadBs` framed in `R`). -/
private structure EvalPsdBufs where
  colsWs : List (BitVec 32)
  (lWs lNormHiWs rhoEffWs rowErrWs xtyLoWs xtyHiWs etaBufWs : List (BitVec 64))

private def EvalPsdBufsWf (mCap : Nat) (b : EvalPsdBufs) : Prop :=
  b.colsWs.length = mCap ∧ b.lWs.length = mCap * mCap ∧ b.lNormHiWs.length = mCap ∧
  b.rhoEffWs.length = mCap ∧ b.rowErrWs.length = mCap ∧ b.xtyLoWs.length = mCap ∧
  b.xtyHiWs.length = mCap ∧ b.etaBufWs.length = mCap

private def EvalPsdMem (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) (b : EvalPsdBufs) :
    Mem 64 → Prop :=
  BwenL0C1PsdStateMem psdPtr psd ⋆ array (t := i32) psd.pCols b.colsWs ⋆
  array64 psd.pL b.lWs ⋆ array64 psd.pLNormHi b.lNormHiWs ⋆
  array64 psd.pRhoEff b.rhoEffWs ⋆ array64 psd.pRowErr b.rowErrWs ⋆
  array64 psd.pXtyLo b.xtyLoWs ⋆ array64 psd.pXtyHi b.xtyHiWs ⋆ array64 psd.pEtaBuf b.etaBufWs

private def EvalPsdPtEq (psd psd0 : BwenL0C1PsdStateStruct) : Prop :=
  psd.pCols = psd0.pCols ∧ psd.pL = psd0.pL ∧ psd.pLNormHi = psd0.pLNormHi ∧
  psd.pRhoEff = psd0.pRhoEff ∧ psd.pRowErr = psd0.pRowErr ∧
  psd.pXtyLo = psd0.pXtyLo ∧ psd.pXtyHi = psd0.pXtyHi ∧
  psd.pEtaBuf = psd0.pEtaBuf ∧ psd.mCap = psd0.mCap ∧ psd.pad0 = psd0.pad0

private def EvalPsdActiveInv (P : UnifiedProb) (psd : BwenL0C1PsdStateStruct) (pbPsd : EvalPsdBufs)
    (sp : Nat) : Prop :=
  EvalPsdBufsWf psd.mCap.toNat pbPsd ∧
  psd.mCap.toNat ≤ l0c1MaxPsdM ∧
  (psd.y2Ok ≠ 0#64 →
    f64IsFinite psd.y2Lo = true ∧ f64ValRat psd.y2Lo ≤ normSq P.y) ∧
  (psd.active ≠ 0#64 →
    1 ≤ psd.ownerSp.toNat ∧ psd.ownerSp.toNat ≤ sp ∧
    2 ≤ psd.m.toNat ∧ psd.m.toNat ≤ psd.mCap.toNat ∧
    psd.m.toNat ≤ P.n ∧ psd.m.toNat ≤ P.p ∧
    psd.y2Ok ≠ 0#64 ∧
    ∃ (cols : Fin psd.m.toNat → Fin P.p),
      (∀ a : Fin psd.m.toNat, (cols a).val = (pbPsd.colsWs.getD a.val 0#32).toNat) ∧
      SortedCols cols ∧
      let m := psd.m.toNat
      let Lmat : Fin m → Fin m → Rat := fun a b =>
        f64ValRat (pbPsd.lWs.getD (a.val * m + b.val) 0#64)
      (∀ a b : Fin m, f64IsFinite (pbPsd.lWs.getD (a.val * m + b.val) 0#64) = true) ∧
      IsLowerTri Lmat ∧
      (∀ a : Fin m,
        f64IsFinite (pbPsd.lNormHiWs.getD a.val 0#64) = true ∧
        0 ≤ f64ValRat (pbPsd.lNormHiWs.getD a.val 0#64) ∧
        normSq (fun k : Fin m => Lmat a k) ≤ ratSq (f64ValRat (pbPsd.lNormHiWs.getD a.val 0#64)) ∧
        f64IsFinite (pbPsd.xtyLoWs.getD a.val 0#64) = true ∧
        f64IsFinite (pbPsd.xtyHiWs.getD a.val 0#64) = true ∧
        f64ValRat (pbPsd.xtyLoWs.getD a.val 0#64) ≤ subXty cols P.X P.y a ∧
        subXty cols P.X P.y a ≤ f64ValRat (pbPsd.xtyHiWs.getD a.val 0#64) ∧
        f64IsFinite (pbPsd.rhoEffWs.getD a.val 0#64) = true ∧
        0 ≤ f64ValRat (pbPsd.rhoEffWs.getD a.val 0#64)) ∧
      ∃ (B_diag : RVec m) (e : Fin m → Fin m → Rat),
        (∀ a b : Fin m,
          (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT Lmat a b).abs ≤
            e a b) ∧
        (∀ a b : Fin m, e a b = e b a) ∧
        (∀ a : Fin m,
          f64ValRat (pbPsd.rhoEffWs.getD a.val 0#64) ≤ P.rho (cols a) + B_diag a - rowErr e a))

/-! ## 2. Internal Unpadded Contracts for `eval_psd_fill_cj_wp` & `eval_psd_finish_prune_wp` -/

private def evalPsdFillCjSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, certWPtr, clenW, tag, stPtr, psdPtr, ()) m Q _ =>
    ∃ (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
      (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs) (R : Mem 64 → Prop),
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆
        (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd0 pbPsd0) ⋆ R) m ∧
      (∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR) ∧
      ValidatedL0C1Prob ps pb P ∧
      clenW.toNat = certWs.length ∧ certWs.length < 2 ^ 58 ∧
      st0.curPos.toNat ≤ clenW.toNat ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧
      st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      (psdPtr ≠ 0#64 → EvalPsdActiveInv P psd0 pbPsd0 st0.sp.toNat) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
        (psd' : BwenL0C1PsdStateStruct) (pbPsd' : EvalPsdBufs) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
        st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked →
        st'.minDLo = st0.minDLo →
        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
        sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
        sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
        sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
        sb'.tileU64Ws = sb0.tileU64Ws → sb'.tileClGWs = sb0.tileClGWs →
        sb'.tileMpMaxWs = sb0.tileMpMaxWs → sb'.tileMpCntWs = sb0.tileMpCntWs →
        sb'.tmpBetaWs = sb0.tmpBetaWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
        EvalPsdPtEq psd' psd0 →
        psd'.active = psd0.active → psd'.ownerSp = psd0.ownerSp →
        psd'.m = psd0.m → psd'.y2Ok = psd0.y2Ok → psd'.y2Lo = psd0.y2Lo →
        pbPsd'.colsWs = pbPsd0.colsWs → pbPsd'.lWs = pbPsd0.lWs →
        pbPsd'.lNormHiWs = pbPsd0.lNormHiWs → pbPsd'.rhoEffWs = pbPsd0.rhoEffWs →
        pbPsd'.rowErrWs = pbPsd0.rowErrWs → pbPsd'.xtyLoWs = pbPsd0.xtyLoWs →
        pbPsd'.xtyHiWs = pbPsd0.xtyHiWs →
        (psdPtr ≠ 0#64 → EvalPsdActiveInv P psd' pbPsd' st0.sp.toNat) →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
          (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd' pbPsd') ⋆ R) m' →
        (ok = true →
          psdPtr ≠ 0#64 ∧ l0c1HasNodePsd st0.flags = true ∧
          1 ≤ st0.sp.toNat ∧ st0.poolLen = st0.poolM ∧
          psd0.active ≠ 0#64 ∧ psd0.ownerSp.toNat ≤ st0.sp.toNat ∧
          let isMc := tag == l0c1OpPsdMcPrune
          let isScr := tag == l0c1OpPsdScreen
          let hasW := isMc || isScr
          let hdrW := if isScr then 3 else if isMc then 2 else 1
          let tCnt := if hasW then (certWs.getD (st0.curPos.toNat + 1) 0#64).toNat else 1
          let nFix := if isScr then (certWs.getD (st0.curPos.toNat + 2) 0#64).toNat else 0
          let wCnt := if hasW then tCnt else 0
          1 ≤ tCnt ∧ tCnt ≤ l0c1TileB ∧
          psd'.fixOff.toNat = st0.curPos.toNat + hdrW + wCnt ∧
          psd'.nFix.toNat = nFix ∧
          psd'.nextPos.toNat = st0.curPos.toNat + hdrW + wCnt + nFix + tCnt * psd0.m.toNat ∧
          st0.curPos.toNat < psd'.nextPos.toNat ∧ psd'.nextPos.toNat ≤ clenW.toNat ∧
          (tag = l0c1OpPsdScreen →
            1 ≤ psd'.nFix.toNat ∧ psd'.nFix.toNat ≤ 2 * P.p ∧
            psd'.fixOff.toNat + psd'.nFix.toNat ≤ clenW.toNat) ∧
          f64IsFinite (sb'.tileF64Ws.getD 0 0#64) = true ∧
          f64IsFinite (sb'.tileF64Ws.getD 2 0#64) = true ∧
          0 ≤ f64ValRat (sb'.tileF64Ws.getD 2 0#64) ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
        Q (ok, ()) m'

private def evalPsdFinishPruneSpec : Spec [f64, i64, i64] [.bool] :=
  fun (tolBit, stPtr, psdPtr, ()) m Q _ =>
    ∃ (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
      (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
      (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
      (extra : RVec P.p → Prop) (R : Mem 64 → Prop),
      (L0C1StateMem stPtr st0 sb0 ⋆
        (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd0 pbPsd0) ⋆ R) m ∧
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0 ∧
      st0.stride.toNat = bwenAlign8 P.p ∧ st0.cardK.toNat ≤ P.p ∧
      1 ≤ st0.poolM.toNat ∧ st0.poolM.toNat ≤ l0c1MaxM ∧ st0.poolLen = st0.poolM ∧
      1 ≤ st0.sp.toNat ∧ st0.sp.toNat ≤ st0.maxDepth.toNat ∧ st0.maxDepth.toNat ≤ P.p + 2 ∧
      st0.tileCnt = 0#64 ∧ st0.leavesChecked.toNat + 1 < 2 ^ 60 ∧
      f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
      f64IsFinite (sb0.tileF64Ws.getD 2 0#64) = true ∧
      0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64) ∧
      L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId ∧
      (let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
       let stack := decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         st0.sp.toNat
       let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
         (st0.sp.toNat - 1)
       L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
         st0.poolM.toNat pool (f64ValRat tolBit) stack [] extra ∧
       CachedDualBound P lam0 ndTop (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs ∧
       EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
         compId ndTop sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64)
         st0.cert.D_lo sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs
         sb0.cjWs sb0.tmpBetaWs) ∧
      (psdPtr ≠ 0#64 → EvalPsdActiveInv P psd0 pbPsd0 st0.sp.toNat) ∧
      ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (psd' : BwenL0C1PsdStateStruct) (m' : Mem 64),
        L0C1PtEq st' st0 →
        st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 → st'.curPos = st0.curPos →
        EvalPsdPtEq psd' psd0 →
        psd'.ownerSp = psd0.ownerSp → psd'.m = psd0.m →
        psd'.y2Ok = psd0.y2Ok → psd'.y2Lo = psd0.y2Lo →
        psd'.fixOff = psd0.fixOff → psd'.nFix = psd0.nFix → psd'.nextPos = psd0.nextPos →
        (L0C1StateMem stPtr st' sb0 ⋆
          (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd' pbPsd0) ⋆ R) m' →
        (ok = false →
          st'.sp = st0.sp ∧ st'.leavesChecked = st0.leavesChecked ∧ st'.minDLo = st0.minDLo ∧
          psd' = psd0) →
        (ok = true →
          f64ValRat (sb0.tileF64Ws.getD 1 0#64) ≤ f64ValRat tolBit ∧
          st'.sp.toNat = st0.sp.toNat - 1 ∧
          st'.leavesChecked.toNat = st0.leavesChecked.toNat + 1 ∧
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st'.poolLen.toNat)
            (f64ValRat tolBit)
            (decodeL0C1Stack P.p st'.stride.toNat sb0.stackAssignBs sb0.stackMmWs st'.sp.toNat)
            [] extra ∧
          (psdPtr ≠ 0#64 →
            (st'.sp.toNat < psd0.ownerSp.toNat → psd'.active = 0#64) ∧
            EvalPsdActiveInv P psd' pbPsd0 st'.sp.toNat)) →
        Q (ok, ()) m'

/-! ## 3. Local `BwenL0C1PsdStateStruct` Framing & Invariant Helpers -/

private theorem evalPsdPtEq_refl (psd : BwenL0C1PsdStateStruct) : EvalPsdPtEq psd psd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem psdActiveInv_clear_active {P : UnifiedProb} {psd : BwenL0C1PsdStateStruct}
    {pbPsd : EvalPsdBufs} {sp sp' : Nat} (h : EvalPsdActiveInv P psd pbPsd sp) :
    EvalPsdActiveInv P { psd with active := 0#64 } pbPsd sp' :=
  ⟨h.1, h.2.1, h.2.2.1, fun hne => absurd rfl hne⟩

private theorem psdActiveInv_mono_sp {P : UnifiedProb} {psd : BwenL0C1PsdStateStruct}
    {pbPsd : EvalPsdBufs} {sp sp' : Nat} (h : EvalPsdActiveInv P psd pbPsd sp)
    (hsp : psd.active ≠ 0#64 → psd.ownerSp.toNat ≤ sp') :
    EvalPsdActiveInv P psd pbPsd sp' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hact => ?_⟩
  obtain ⟨ho1, _, hm2, hmCap, hmn, hmp, hy2, hex⟩ := h.2.2.2 hact
  exact ⟨ho1, hsp hact, hm2, hmCap, hmn, hmp, hy2, hex⟩

private theorem psdActiveInv_upd_eta_offs {P : UnifiedProb} {psd : BwenL0C1PsdStateStruct}
    {pbPsd : EvalPsdBufs} {sp : Nat} {fixO nF nextP : BitVec 64} {eta' : List (BitVec 64)}
    (h : EvalPsdActiveInv P psd pbPsd sp) (hetaL : eta'.length = psd.mCap.toNat) :
    EvalPsdActiveInv P { psd with fixOff := fixO, nFix := nF, nextPos := nextP }
      { pbPsd with etaBufWs := eta' } sp :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1,
    hetaL⟩, h.2.1, h.2.2.1, h.2.2.2⟩

private def finPsdShield (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  Shield (array64 psdPtr [psd.pCols, psd.pL, psd.pLNormHi, psd.pRhoEff, psd.pRowErr,
      psd.pXtyLo, psd.pXtyHi, psd.pEtaBuf, psd.mCap] ⋆
    array64 (psdPtr + 88#64) [psd.m, psd.y2Ok, psd.y2Lo, psd.fixOff, psd.nFix,
      psd.nextPos, psd.pad0])

private abbrev finPsdCells (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (act' : BitVec 64) : Mem 64 → Prop :=
  cell64 (psdPtr + 72#64) act' ⋆ cell64 (psdPtr + 80#64) psd.ownerSp ⋆ finPsdShield psdPtr psd

fc_unfold finPsdCells

private theorem psdMem_split_fin (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) :
    BwenL0C1PsdStateMem psdPtr psd = finPsdCells psdPtr psd psd.active := by
  unfold BwenL0C1PsdStateMem BwenL0C1PsdStateStruct.toWords finPsdCells finPsdShield Shield
  let a0 := [psd.pCols, psd.pL, psd.pLNormHi, psd.pRhoEff, psd.pRowErr,
    psd.pXtyLo, psd.pXtyHi, psd.pEtaBuf, psd.mCap]
  let a2 := [psd.m, psd.y2Ok, psd.y2Lo, psd.fixOff, psd.nFix, psd.nextPos, psd.pad0]
  change array64 psdPtr (a0 ++ psd.active :: psd.ownerSp :: a2) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 72#64 from rfl,
    array64_cons_off psdPtr 72#64 80#64 _ _ rfl,
    array64_cons_off psdPtr 80#64 88#64 _ _ rfl]
  sep_perm!

private theorem psdMem_join_fin (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (act' : BitVec 64) :
    finPsdCells psdPtr psd act' = BwenL0C1PsdStateMem psdPtr { psd with active := act' } :=
  (psdMem_split_fin psdPtr { psd with active := act' }).symm

private def fillPsdShield (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  Shield (cell64 (psdPtr + 32#64) psd.pRowErr ⋆ cell64 (psdPtr + 64#64) psd.mCap ⋆
    cell64 (psdPtr + 96#64) psd.y2Ok ⋆ cell64 (psdPtr + 136#64) psd.pad0)

private abbrev fillPsdCells (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (fixO nF nextP : BitVec 64) : Mem 64 → Prop :=
  cell64 psdPtr psd.pCols ⋆ cell64 (psdPtr + 8#64) psd.pL ⋆
  cell64 (psdPtr + 16#64) psd.pLNormHi ⋆ cell64 (psdPtr + 24#64) psd.pRhoEff ⋆
  cell64 (psdPtr + 40#64) psd.pXtyLo ⋆ cell64 (psdPtr + 48#64) psd.pXtyHi ⋆
  cell64 (psdPtr + 56#64) psd.pEtaBuf ⋆ cell64 (psdPtr + 72#64) psd.active ⋆
  cell64 (psdPtr + 80#64) psd.ownerSp ⋆ cell64 (psdPtr + 88#64) psd.m ⋆
  cell64 (psdPtr + 104#64) psd.y2Lo ⋆ cell64 (psdPtr + 112#64) fixO ⋆
  cell64 (psdPtr + 120#64) nF ⋆ cell64 (psdPtr + 128#64) nextP ⋆
  fillPsdShield psdPtr psd

fc_unfold fillPsdCells

private theorem psdMem_split_fill (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) :
    BwenL0C1PsdStateMem psdPtr psd = fillPsdCells psdPtr psd psd.fixOff psd.nFix psd.nextPos := by
  unfold BwenL0C1PsdStateMem BwenL0C1PsdStateStruct.toWords fillPsdCells fillPsdShield Shield
  change array64 psdPtr ([psd.pCols] ++ psd.pL :: psd.pLNormHi :: psd.pRhoEff :: psd.pRowErr ::
    psd.pXtyLo :: psd.pXtyHi :: psd.pEtaBuf :: psd.mCap :: psd.active :: psd.ownerSp :: psd.m ::
    psd.y2Ok :: psd.y2Lo :: psd.fixOff :: psd.nFix :: psd.nextPos :: [psd.pad0]) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * [psd.pCols].length) = 8#64 from rfl,
    array64_one psdPtr,
    array64_cons_off psdPtr 8#64 16#64 _ _ rfl,
    array64_cons_off psdPtr 16#64 24#64 _ _ rfl,
    array64_cons_off psdPtr 24#64 32#64 _ _ rfl,
    array64_cons_off psdPtr 32#64 40#64 _ _ rfl,
    array64_cons_off psdPtr 40#64 48#64 _ _ rfl,
    array64_cons_off psdPtr 48#64 56#64 _ _ rfl,
    array64_cons_off psdPtr 56#64 64#64 _ _ rfl,
    array64_cons_off psdPtr 64#64 72#64 _ _ rfl,
    array64_cons_off psdPtr 72#64 80#64 _ _ rfl,
    array64_cons_off psdPtr 80#64 88#64 _ _ rfl,
    array64_cons_off psdPtr 88#64 96#64 _ _ rfl,
    array64_cons_off psdPtr 96#64 104#64 _ _ rfl,
    array64_cons_off psdPtr 104#64 112#64 _ _ rfl,
    array64_cons_off psdPtr 112#64 120#64 _ _ rfl,
    array64_cons_off psdPtr 120#64 128#64 _ _ rfl,
    array64_cons_off psdPtr 128#64 136#64 _ _ rfl,
    array64_one (psdPtr + 136#64)]
  sep_perm!

private theorem psdMem_join_fill (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (fixO nF nextP : BitVec 64) :
    fillPsdCells psdPtr psd fixO nF nextP =
      BwenL0C1PsdStateMem psdPtr { psd with fixOff := fixO, nFix := nF, nextPos := nextP } :=
  (psdMem_split_fill psdPtr { psd with fixOff := fixO, nFix := nF, nextPos := nextP }).symm

private theorem lift_cert_slice {P R : Mem 64 → Prop} {certWPtr : BitVec 64}
    {certWs : List (BitVec 64)} {off len : Nat} {m : Mem 64}
    (hm : (P ⋆ R) m) (hRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hfit : off + len ≤ certWs.length) :
    ∃ R', (array64 (certWPtr + BitVec.ofNat 64 (8 * off))
      ((certWs.drop off).take len) ⋆ R') m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨Rw, hRw⟩ := hRo m2 h2
  obtain ⟨R', hR'⟩ := array64_slice_ro hRw hfit
  exact ⟨P ⋆ R', by
    have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hR'⟩; fperm h⟩

private abbrev psdFillCore (probPtr stPtr psdPtr topPtr errC tlo thi fixO nF nextP : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (tf cj eta : List (BitVec 64)) (topRow : List (BitVec 8))
    (RsbSh RpsdRowErr : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem probPtr ps pb) ⋆
  fillStCells stPtr st0 errC tlo thi ⋆
  array (t := i8) topPtr topRow ⋆
  array64 st0.pTileF64 tf ⋆ array64 st0.pCjBuf cj ⋆ RsbSh ⋆
  fillPsdCells psdPtr psd0 fixO nF nextP ⋆
  array (t := i32) psd0.pCols pbPsd0.colsWs ⋆
  array64 psd0.pL pbPsd0.lWs ⋆ array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆
  array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆
  array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆ array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆
  array64 psd0.pEtaBuf eta ⋆ RpsdRowErr

private abbrev psdFillMem (probPtr stPtr psdPtr topPtr errC tlo thi fixO nF nextP : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (tf cj eta : List (BitVec 64)) (topRow : List (BitVec 8))
    (RsbSh RpsdRowErr R : Mem 64 → Prop) : Mem 64 → Prop :=
  psdFillCore probPtr stPtr psdPtr topPtr errC tlo thi fixO nF nextP
    ps pb st0 psd0 pbPsd0 tf cj eta topRow RsbSh RpsdRowErr ⋆ R

private theorem psd_fill_mk_sb_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {tf cj : List (BitVec 64)} (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : tf.length = 128) (h2 : cj.length = p) :
    L0C1BufsWf n p M maxD { sb0 with tileF64Ws := tf, cjWs := cj } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
    hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
    h1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 4. Theorem 1: `l0c1_coord_conj_hi_rho_wp` -/

public section

theorem l0c1_coord_conj_hi_rho_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "l0c1_half_conj_hi" bwenHalfConjHiSpec) :
    ∀ xs m Q X, l0c1CoordConjHiRhoSpec xs m Q X →
      Func.wp Γ l0c1_coord_conj_hi_rho_body xs m Q X := by
  rintro ⟨probPtr, j, rhoEff, vLo, vHi, ⟨⟩⟩ mem Q X ⟨ps, pb, P, R, hj, hm, hVal, hQ⟩
  unfold Func.wp l0c1_coord_conj_hi_rho_body
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  have hPp := hVal.hp; have hLpL := hVal.hlpL; have hLnL := hVal.hlnL
  have hLoL := hVal.hloL; have hHiL := hVal.hhiL
  have ⟨hlpF, hlpV, _⟩ := hVal.hlpFin jF
  have ⟨hlnF, hlnV, _⟩ := hVal.hlnFin jF
  have hloDec := hVal.hloDec jF
  have hhiDec := hVal.hhiDec jF
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  have hQnan : Q (ivQNaNBits, ()) mem :=
    hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pRho pb.rhoWs ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; fperm hm
  clear hRshDef hm
  have hPpMax : P.p ≤ l0c1MaxP := hVal.hpM
  have hj58 : j.toNat < 2 ^ 58 := by unfold l0c1MaxP at hPpMax; omega
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hvloF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvhiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          have hrhoF : f64IsFinite rhoEff = true :=
            (f64IsFinite_iff_expMask rhoEff).mpr (by assumption)
          have hrhoNN : 0 ≤ f64ValRat rhoEff :=
            (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
          clear hmU
          have hlpEq : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
          have hlnEq : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
          have hloEq : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.loWs 0#64 (by omega) rfl
          have hhiEq : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
          let lj : BitVec 64 := pb.loWs.getD j.toNat 0#64
          let hjW : BitVec 64 := pb.hiWs.getD j.toNat 0#64
          have hNoPos : fcmpLeaf .ge .d hjW 0#64 = false →
              ∀ z : Rat, 0 ≤ z → hiSat (P.hi jF) z → False := by
            intro hgeF z hz hhiS
            rcases decodeHiBound_cases hhiDec with ⟨hfin, hopt⟩ | ⟨hpi, _⟩
            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS; dsimp only [hjW, jF] at hgeF hfin hhiS
              have hlt : f64ValRat (pb.hiWs.getD j.toNat 0#64) < 0 := by
                by_cases h0 : 0 ≤ f64ValRat (pb.hiWs.getD j.toNat 0#64)
                · have := (fcmpLeaf_ge_zero_iff hfin).mpr h0; rw [hgeF] at this; cases this
                · grind
              grind
            · dsimp only [hjW, jF] at hgeF hpi; rw [hpi, fcmpLeaf_ge_zero_pinf] at hgeF; cases hgeF
          have hNoNeg : fcmpLeaf .le .d lj 0#64 = false →
              ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → False := by
            intro hleF y hy hloS
            rcases decodeLoBound_cases hloDec with ⟨hfin, hopt⟩ | ⟨hni, _⟩
            · rw [hopt] at hloS; dsimp only [loSat] at hloS; dsimp only [lj, jF] at hleF hfin hloS
              have hgt : 0 < f64ValRat (pb.loWs.getD j.toNat 0#64) := by
                by_cases h0 : f64ValRat (pb.loWs.getD j.toNat 0#64) ≤ 0
                · have := (fcmpLeaf_le_zero_iff hfin).mpr h0; rw [hleF] at this; cases this
                · grind
              grind
            · dsimp only [lj, jF] at hleF hni; rw [hni, fcmpLeaf_le_zero_ninf] at hleF; cases hleF
          have hJpos : ∀ psiPos : BitVec 64,
              (fcmpLeaf .ge .d hjW 0#64 = true →
                f64IsFinite psiPos = true ∧
                ∀ z : Rat, 0 ≤ z → loSat (P.lo jF) z → hiSat (P.hi jF) z →
                  (f64ValRat vHi - P.lamPos jF) * z - (f64ValRat rhoEff / 2) * ratSq z ≤
                    f64ValRat psiPos) →
              J (psiPos, ()) mem := by
            intro psiPos hPosBd
            apply hJ (psiPos, ()) mem
            sym =>
              fstep
              ftactic =>
                have hJneg : ∀ psiNeg : BitVec 64,
                    (fcmpLeaf .le .d lj 0#64 = true →
                      f64IsFinite psiNeg = true ∧
                      ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → hiSat (P.hi jF) (-y) →
                        (-f64ValRat vLo - P.lamNeg jF) * y - (f64ValRat rhoEff / 2) * ratSq y ≤
                          f64ValRat psiNeg) →
                    J (psiNeg, ()) mem := by
                  intro psiNeg hNegBd
                  apply hJ (psiNeg, ()) mem
                  sym =>
                    fsteps
                    · tactic => exact hQnan
                    · tactic => exact hQnan
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hgtT : fcmpLeaf .gt .d psiPos psiNeg = true := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleN : f64ValRat psiNeg ≤ f64ValRat psiPos :=
                          Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp hgtT)
                        exact hQ psiPos fun _ =>
                          ⟨hvloF, hvhiF, hrhoF, hrhoNN, fun rhoTrue v z hρMono hvl hvh hloS hhiS =>
                            l0c1_coord_conj_hi_rho_sound P jF hρMono hpB
                              (fun y' hy' hlo' hhi' =>
                                Rat.le_trans (hnB y' hy' hlo' hhi') hleN) hvl hvh hloS hhiS⟩
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hgtF : fcmpLeaf .gt .d psiPos psiNeg = false := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg := by
                          by_cases hle' : f64ValRat psiPos ≤ f64ValRat psiNeg
                          · exact hle'
                          · exfalso; have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr (by grind)
                            rw [hgtF] at h1; cases h1
                        exact hQ psiNeg fun _ =>
                          ⟨hvloF, hvhiF, hrhoF, hrhoNN, fun rhoTrue v z hρMono hvl hvh hloS hhiS =>
                            l0c1_coord_conj_hi_rho_sound P jF hρMono
                              (fun z' hz' hlo' hhi' =>
                                Rat.le_trans (hpB z' hz' hlo' hhi') hleP) hnB hvl hvh hloS hhiS⟩
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleF
                        obtain ⟨_, hpB⟩ := hPosBd hgeT
                        exact hQ psiPos fun _ =>
                          ⟨hvloF, hvhiF, hrhoF, hrhoNN, fun rhoTrue v z hρMono hvl hvh hloS hhiS =>
                            l0c1_coord_conj_hi_rho_sound P jF hρMono hpB
                              (fun y' hy' hlo' _ => False.elim (hNoNeg hleF y' hy' hlo'))
                              hvl hvh hloS hhiS⟩
                    · tactic =>
                        have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeF
                        exact hQ psiNeg fun _ =>
                          ⟨hvloF, hvhiF, hrhoF, hrhoNN, fun rhoTrue v z hρMono hvl hvh hloS hhiS =>
                            l0c1_coord_conj_hi_rho_sound P jF hρMono
                              (fun z' hz' _ hhi' => False.elim (hNoPos hgeF z' hz' hhi'))
                              (fun y' hy' hlo' hhi' => by
                                by_cases hn : fcmpLeaf .le .d lj 0#64 = true
                                · exact (hNegBd hn).2 y' hy' hlo' hhi'
                                · exact False.elim
                                    (hNoNeg (Bool.eq_false_iff.mpr hn) y' hy' hlo'))
                              hvl hvh hloS hhiS⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · fstep
                    ftactic =>
                      have hJaneg : ∀ aNeg : BitVec 64,
                          (∀ y : Rat, 0 ≤ y → hiSat (P.hi jF) (-y) → f64ValRat aNeg ≤ y) →
                          J (aNeg, ()) mem := by
                        intro aNeg haNegBd
                        apply hJ (aNeg, ()) mem
                        sym =>
                          fsteps_nogrp
                          fcall hSubHi; rename_i barCn hBarCn
                          fsteps_nogrp
                          fcall hHalf; rename_i psiNeg hPsiNeg
                          fsteps_nogrp
                          · tactic =>
                              intro _
                              have hpsiF : f64IsFinite psiNeg = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiNeg hpsiF
                              obtain ⟨_, _, hsubLe⟩ := hBarCn hbarF
                              refine ⟨hpsiF, fun y hy hloS hhiS => ?_⟩
                              have hbEq : bOpt = (P.lo jF).map (fun l => -l) := by
                                rw [hloEq] at hbDec
                                have h1 := decodeHiBound_neg_lo hloDec
                                rw [h1] at hbDec; exact Option.some.inj hbDec.symm
                              have hhiNeg : hiSat bOpt y := by
                                rw [hbEq]
                                cases hopt : P.lo jF with
                                | none => trivial
                                | some l =>
                                  rw [hopt] at hloS
                                  dsimp only [loSat, hiSat, Option.map_some] at hloS ⊢; grind
                              have hcLe : -f64ValRat vLo - P.lamNeg jF ≤ f64ValRat barCn := by
                                rw [hlnEq, hlnV, f64ValRat_neg] at hsubLe; grind
                              exact hBound (-f64ValRat vLo - P.lamNeg jF) y hcLe
                                (haNegBd y hy hhiS) hhiNeg
                          · tactic => exact hPinf
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hltT : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'(by omega)) 0 = true :=
                              by assumption
                            intro y hy hhiS
                            rcases decodeHiBound_cases hhiDec with ⟨_, hopt⟩ | ⟨hpi, _⟩
                            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS
                              rw [hhiEq, f64ValRat_neg]; dsimp only [jF] at hhiS; grind
                            · dsimp only [jF] at hpi
                              rw [hhiEq, hpi, fcmpLeaf_lt_zero_pinf'] at hltT; cases hltT
                        · tactic => intro y hy _; rw [f64ValRat_zero']; exact hy
                  · tactic =>
                      have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                        by assumption
                      intro hleT; rw [hloEq] at hleF; dsimp only [lj] at hleT
                      rw [hleF] at hleT; cases hleT
          clear hJ
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hJapos : ∀ aPos : BitVec 64,
                    (∀ z : Rat, 0 ≤ z → loSat (P.lo jF) z → f64ValRat aPos ≤ z) →
                    J (aPos, ()) mem := by
                  intro aPos haPosBd
                  apply hJ (aPos, ()) mem
                  sym =>
                    fcall hSubHi; rename_i barCp hBarCp
                    fsteps_nogrp
                    fcall hHalf; rename_i psiPos hPsiPos
                    fsteps_nogrp
                    · tactic =>
                        intro _
                        have hpsiF : f64IsFinite psiPos = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiPos hpsiF
                        obtain ⟨_, _, hsubLe⟩ := hBarCp hbarF
                        refine ⟨hpsiF, fun z hz hloS hhiS => ?_⟩
                        have hbEq : bOpt = P.hi jF := by
                          rw [hhiEq, hhiDec] at hbDec; exact Option.some.inj hbDec.symm
                        have hcLe : f64ValRat vHi - P.lamPos jF ≤ f64ValRat barCp := by
                          rw [hlpEq, hlpV] at hsubLe; grind
                        exact hBound (f64ValRat vHi - P.lamPos jF) z hcLe
                          (haPosBd z hz hloS) (hbEq ▸ hhiS)
                    · tactic => exact hPinf
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgtT : fcmpLeaf .gt .d (pb.loWs[j.toNat]'(by omega)) 0 = true :=
                        by assumption
                      intro z hz hloS
                      rcases decodeLoBound_cases hloDec with ⟨_, hopt⟩ | ⟨hni, _⟩
                      · rw [hopt] at hloS; dsimp only [loSat] at hloS; rw [hloEq]; exact hloS
                      · dsimp only [jF] at hni
                        rw [hloEq, hni, fcmpLeaf_gt_zero_ninf'] at hgtT; cases hgtT
                  · tactic => intro z hz _; rw [f64ValRat_zero']; exact hz
            · tactic =>
                have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false :=
                  by assumption
                intro hgeT; rw [hhiEq] at hgeF; dsimp only [hjW] at hgeT
                rw [hgeF] at hgeT; cases hgeT

end

/-! ## 5. Theorem 2: `l0c1_psd_fill_cj_wp` (Modular Sub-Proofs + Entry) -/

/-- Bundled arithmetic & callee environment hypotheses for `l0c1_psd_fill_cj` sub-proofs. -/
private structure PsdFillEnv (Γ : Env) : Prop where
  hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec
  hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec
  hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec
  hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec
  hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec
  hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec
  hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec
  hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec
  hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec
  hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec
  hConjRho : Γ.Has "l0c1_coord_conj_hi_rho" psdCoordConjRhoSpec

/-- Static PSD/problem/certificate facts shared across all 5 `l0c1_psd_fill_cj` sub-proofs. -/
private structure PsdCoreFacts (certWPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
    (certWs : List (BitVec 64)) (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (cols : Fin psd0.m.toNat → Fin P.p) (B_diag : RVec psd0.m.toNat)
    (e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat) (R : Mem 64 → Prop) : Prop where
  hRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR
  hVal : ValidatedL0C1Prob ps pb P
  hBufWf : EvalPsdBufsWf psd0.mCap.toNat pbPsd0
  hmCap512 : psd0.mCap.toNat ≤ l0c1MaxPsdM
  hmLeCap : psd0.m.toNat ≤ psd0.mCap.toNat
  hy2Le : f64ValRat psd0.y2Lo ≤ normSq P.y
  hColVal : ∀ a : Fin psd0.m.toNat, (cols a).val = (pbPsd0.colsWs.getD a.val 0#32).toNat
  hSort : SortedCols cols
  hTri : IsLowerTri (fun i j : Fin psd0.m.toNat =>
    f64ValRat (pbPsd0.lWs.getD (i.val * psd0.m.toNat + j.val) 0#64))
  hPsdRows : PsdRowProps P cols pbPsd0.lWs pbPsd0.lNormHiWs pbPsd0.rhoEffWs
    pbPsd0.xtyLoWs pbPsd0.xtyHiWs
  he : ∀ a b : Fin psd0.m.toNat,
    (subGram cols P.X a b - (if a = b then B_diag a else 0) -
      matMulT (fun i j =>
        f64ValRat (pbPsd0.lWs.getD (i.val * psd0.m.toNat + j.val) 0#64)) a b).abs ≤
      e a b
  heSym : ∀ a b : Fin psd0.m.toNat, e a b = e b a
  hrhoEff : ∀ a : Fin psd0.m.toNat,
    f64ValRat (pbPsd0.rhoEffWs.getD a.val 0#64) ≤ P.rho (cols a) + B_diag a - rowErr e a

/-- Outer header/state facts & shielded-memory equalities shared by `psd_fill_hdr_wp`/`check_wp`. -/
private structure PsdHdrFacts (probPtr clenW psdPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (RprobSh RsbAll RpsdRowErr RpsdArrs : Mem 64 → Prop) : Prop where
  hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0
  hStrEq : st0.stride.toNat = bwenAlign8 P.p
  hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat
  hmdLe : st0.maxDepth.toNat ≤ P.p + 2
  hPsd0 : psdPtr ≠ 0#64
  hHasPsd : l0c1HasNodePsd st0.flags = true
  hsp1 : 1 ≤ st0.sp.toNat
  hplEq : st0.poolLen = st0.poolM
  hActNe0 : psd0.active ≠ 0#64
  hOwnerLe : psd0.ownerSp.toNat ≤ st0.sp.toNat
  hPsdInv : EvalPsdActiveInv P psd0 pbPsd0 st0.sp.toNat
  hclenEq : clenW.toNat = certWs.length
  hclen58 : certWs.length < 2 ^ 58
  hProbEq : L0C1ProbMem probPtr ps pb =
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh)
  hRsbAll : RsbAll =
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  hRpsdRowErr : RpsdRowErr = Shield (array64 psd0.pRowErr pbPsd0.rowErrWs)
  hRpsdArrs : RpsdArrs =
    Shield (array (t := i32) psd0.pCols pbPsd0.colsWs ⋆ array64 psd0.pL pbPsd0.lWs ⋆
      array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆ array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆
      array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆ array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆
      array64 psd0.pEtaBuf pbPsd0.etaBufWs ⋆ RpsdRowErr)

/-- Postcondition continuation of `evalPsdFillCjSpec` (shared without duplication). -/
private abbrev PsdFillCont (probPtr clenW tag stPtr psdPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
    (psd' : BwenL0C1PsdStateStruct) (pbPsd' : EvalPsdBufs) (m' : Mem 64),
    L0C1PtEq st' st0 →
    st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
    st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
    sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
    sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
    sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
    sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
    sb'.tileU64Ws = sb0.tileU64Ws → sb'.tileClGWs = sb0.tileClGWs →
    sb'.tileMpMaxWs = sb0.tileMpMaxWs → sb'.tileMpCntWs = sb0.tileMpCntWs →
    sb'.tmpBetaWs = sb0.tmpBetaWs →
    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
    EvalPsdPtEq psd' psd0 →
    psd'.active = psd0.active → psd'.ownerSp = psd0.ownerSp →
    psd'.m = psd0.m → psd'.y2Ok = psd0.y2Ok → psd'.y2Lo = psd0.y2Lo →
    pbPsd'.colsWs = pbPsd0.colsWs → pbPsd'.lWs = pbPsd0.lWs →
    pbPsd'.lNormHiWs = pbPsd0.lNormHiWs → pbPsd'.rhoEffWs = pbPsd0.rhoEffWs →
    pbPsd'.rowErrWs = pbPsd0.rowErrWs → pbPsd'.xtyLoWs = pbPsd0.xtyLoWs →
    pbPsd'.xtyHiWs = pbPsd0.xtyHiWs →
    (psdPtr ≠ 0#64 → EvalPsdActiveInv P psd' pbPsd' st0.sp.toNat) →
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
      (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd' pbPsd') ⋆ R) m' →
    (ok = true →
      psdPtr ≠ 0#64 ∧ l0c1HasNodePsd st0.flags = true ∧
      1 ≤ st0.sp.toNat ∧ st0.poolLen = st0.poolM ∧
      psd0.active ≠ 0#64 ∧ psd0.ownerSp.toNat ≤ st0.sp.toNat ∧
      let isMc := tag == l0c1OpPsdMcPrune
      let isScr := tag == l0c1OpPsdScreen
      let hasW := isMc || isScr
      let hdrW := if isScr then 3 else if isMc then 2 else 1
      let tCnt := if hasW then (certWs.getD (st0.curPos.toNat + 1) 0#64).toNat else 1
      let nFix := if isScr then (certWs.getD (st0.curPos.toNat + 2) 0#64).toNat else 0
      let wCnt := if hasW then tCnt else 0
      1 ≤ tCnt ∧ tCnt ≤ l0c1TileB ∧
      psd'.fixOff.toNat = st0.curPos.toNat + hdrW + wCnt ∧
      psd'.nFix.toNat = nFix ∧
      psd'.nextPos.toNat = st0.curPos.toNat + hdrW + wCnt + nFix + tCnt * psd0.m.toNat ∧
      st0.curPos.toNat < psd'.nextPos.toNat ∧ psd'.nextPos.toNat ≤ clenW.toNat ∧
      (tag = l0c1OpPsdScreen →
        1 ≤ psd'.nFix.toNat ∧ psd'.nFix.toNat ≤ 2 * P.p ∧
        psd'.fixOff.toNat + psd'.nFix.toNat ≤ clenW.toNat) ∧
      f64IsFinite (sb'.tileF64Ws.getD 0 0#64) = true ∧
      f64IsFinite (sb'.tileF64Ws.getD 2 0#64) = true ∧
      0 ≤ f64ValRat (sb'.tileF64Ws.getD 2 0#64) ∧
      CachedDualBound P lam0
        (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
    Q (ok, ()) m'

/-- Error/success continuations for the `scan`/`after_scan`/`tloop` sub-proofs. -/
private abbrev PsdScanErrCont (probPtr stPtr psdPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
    (st0 : BwenL0C1StateStruct) (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (tf0 : List (BitVec 64)) (topRow : List (BitVec 8))
    (RsbSh RpsdRowErr R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (errC tlo thi : BitVec 64) (cj' eta' : List (BitVec 64)) (m' : Mem 64),
    cj'.length = P.p → eta'.length = psd0.mCap.toNat →
    psdFillMem probPtr stPtr psdPtr topPtr errC tlo thi psd0.fixOff psd0.nFix psd0.nextPos
      ps pb st0 psd0 pbPsd0 tf0 cj' eta' topRow RsbSh RpsdRowErr R m' →
    Q (false, ()) m'

private abbrev PsdScanOkCont (probPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (st0 : BwenL0C1StateStruct) (psd0 : BwenL0C1PsdStateStruct) (pbPsd0 : EvalPsdBufs)
    (topRow : List (BitVec 8)) (ndTop : L0C1Node P.p)
    (RsbSh RpsdRowErr R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (tlo' thi' : BitVec 64) (tf' cj' eta' : List (BitVec 64)) (m' : Mem 64),
    tf'.length = 128 → cj'.length = P.p → eta'.length = psd0.mCap.toNat →
    tf'.getD 2 0#64 = muB →
    CachedDualBound P lam0 ndTop (tf'.getD 0 0#64) cj' →
    psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code tlo' thi'
      (pos1BV + wCntBV) nFixBV (pos1BV + wCntBV + nFixBV + tBV * psd0.m)
      ps pb st0 psd0 pbPsd0 tf' cj' eta' topRow RsbSh RpsdRowErr R m' →
    Q (true, ()) m'

/-- Outer `while (t < T)` cut-aggregation loop & final store of `l0c1_psd_fill_cj`. -/
private theorem psd_fill_tloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV wIntsPtr etaWPtr
     mCoeff mEta : BitVec 64} {hasW : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {certWs : List (BitVec 64)} {st0 : BwenL0C1StateStruct} {psd0 : BwenL0C1PsdStateStruct}
    {pbPsd0 : EvalPsdBufs} {cols : Fin psd0.m.toNat → Fin P.p}
    {B_diag : RVec psd0.m.toNat} {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    {tf0 cj0 : List (BitVec 64)} {topRow : List (BitVec 8)} {ndTop : L0C1Node P.p}
    {RsbSh RpsdRowErr R : Mem 64 → Prop} {m0 : Mem 64}
    (env : PsdFillEnv Γ)
    (cf : PsdCoreFacts certWPtr ps pb P certWs psd0 pbPsd0 cols B_diag e R)
    (hCs : CsConstsOk psd0.m.toNat mCoeff mEta)
    (hT1 : 1 ≤ tBV.toNat) (hT16 : tBV.toNat ≤ l0c1TileB)
    (hNoWT : hasW = false → tBV.toNat = 1)
    (hWCnt : wCntBV.toNat = if hasW then tBV.toNat else 0)
    (hEndFit :
      pos1BV.toNat + wCntBV.toNat + nFixBV.toNat + tBV.toNat * psd0.m.toNat ≤ certWs.length)
    (hClen58 : certWs.length < 2 ^ 58)
    (hWPtr : hasW = true → wIntsPtr = certWPtr + BitVec.ofNat 64 (8 * pos1BV.toNat))
    (hEtaPtr :
      etaWPtr = certWPtr + BitVec.ofNat 64 (8 * (pos1BV.toNat + wCntBV.toNat + nFixBV.toNat)))
    (htfL : tf0.length = 128) (hcj0L : cj0.length = P.p)
    (hcj0Zero : ∀ k < P.p, cj0.getD k 0#64 = 0#64)
    (hCov : SubspaceCoversRaw cols ndTop.raw)
    (htopL : topRow.length = bwenAlign8 P.p)
    (hTopRaw : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k)
    (hm0 : psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
      psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cj0 pbPsd0.etaBufWs topRow
      RsbSh RpsdRowErr R m0)
    (hErrRet : PsdScanErrCont probPtr stPtr psdPtr topPtr ps pb P st0 psd0 pbPsd0 tf0 topRow
      RsbSh RpsdRowErr R Q)
    (hOkRet : PsdScanOkCont probPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV ps pb P lam0
      st0 psd0 pbPsd0 topRow ndTop RsbSh RpsdRowErr R Q) :
    wp Γ Q X (psdFillTLoopSub probPtr stPtr psdPtr psd0.m muB tBV nFixBV pos1BV hasW wCntBV
      topPtr wIntsPtr etaWPtr mCoeff mEta 0x3CF0000000000000#64) m0 := by
  rcases env with ⟨hAddLo, hAddHi, hSubLo, hSubHi, hMulLo, hMulHi, _, hSqrtHi, hNorm,
    hDotNorm, hConjRho⟩
  rcases cf with ⟨hRo, hVal, hBufWf, hmCap512, hmLeCap, hy2Le, hColVal, hSort, hTri,
    hPsdRows, he, heSym, hrhoEff⟩
  unfold psdFillTLoopSub
  let m := psd0.m.toNat
  let T := tBV.toNat
  let etaOff := pos1BV.toNat + wCntBV.toNat + nFixBV.toNat
  let Lmat : Fin m → Fin m → Rat := fun i j => f64ValRat (pbPsd0.lWs.getD (i.val * m + j.val) 0#64)
  let rhoEff : RVec m := fun a => f64ValRat (pbPsd0.rhoEffWs.getD a.val 0#64)
  let ms : Fin T → Nat := fun s =>
    if hasW then (certWs.getD (pos1BV.toNat + s.val) 0#64).toNat else 2 ^ 48
  let η : Fin T → RVec m := fun s k => f64ValRat (certWs.getD (etaOff + s.val * m + k.val) 0#64)
  have hm512 : m ≤ 512 := Nat.le_trans hmLeCap hmCap512
  have hNoWms : hasW = false → T = 1 ∧ (∀ s : Fin T, ms s = 2 ^ 48) := fun hf =>
    ⟨hNoWT hf, fun s => by dsimp only [ms]; simp [hf]⟩
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  refine wp_loop_inv (ts := [f64, i64, i64])
    (fun (barFit, mSumBV, tIter, ()) mT =>
      ∃ (tloT thiT : BitVec 64) (cjT etaT : List (BitVec 64)),
        psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code tloT thiT
          psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cjT etaT topRow
          RsbSh RpsdRowErr R mT ∧
        etaT.length = psd0.mCap.toNat ∧
        PsdTLoopInv P cols Lmat rhoEff ndTop.raw hasW ms η tIter.toNat mSumBV.toNat barFit cjT)
    (fun (_, _, tIter, ()) _ => T - tIter.toNat)
    (fun Jt hJt => by
      sym => fsteps; tactic =>
        exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, cj0, pbPsd0.etaBufWs, hm0,
          hBufWf.2.2.2.2.2.2.2,
          psdTLoopInv_init P cols Lmat rhoEff ndTop.raw hasW ms η hcj0L hcj0Zero hNoWms⟩)
    (fun Jt (barFit, mSumBV, tIter, ()) mT ⟨tloT, thiT, cjT, etaT, hmT, hetaTL, hTInv⟩ ihT => ?_)
  by_cases htDone : T ≤ tIter.toNat
  · -- Exit `while (t < T)` (`t == T`): verify `m_sum == 2^48`, store outputs, build dual bound!
    have htEq : tIter.toNat = T := Nat.le_antisymm hTInv.1 htDone
    have hcjTL : cjT.length = P.p := hTInv.2.1
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group_eb (ts := [])
          (fun () mE => mE = mT ∧ (hasW = true → mSumBV.toNat = 2 ^ 48))
          (fun Je hJe => ?_)
          (fun _ () mE ⟨hmEEq, hWEnd⟩ => ?_)
        · cases hasW
          · sym => fsteps_nogrp; tactic => exact ⟨rfl, fun h => nomatch h⟩
          · sym =>
              fsteps_nogrp
              · tactic => exact hErrRet 8#64 tloT thiT cjT etaT _ hcjTL hetaTL (by fperm)
              · tactic =>
                  have heq : mSumBV = (1#64 <<< 48#64) := by assumption
                  exact ⟨rfl, fun _ => by rw [heq]; decide⟩
        · subst hmEEq
          sym =>
            fsteps_nogrp
            tactic =>
              let tf' := (tf0.set 0 barFit).set 2 muB
              have htf0Pos : 0 < tf0.length := htfL ▸ (by decide)
              have htf2Pos : 2 < (tf0.set 0 barFit).length := by simp [htfL]
              have htf'L : tf'.length = 128 := by simp [tf', htfL]
              have htf'0 : tf'.getD 0 0#64 = barFit := by
                dsimp only [tf']
                rw [list_set_getD_eq _ _ _ _ _ htf2Pos, ite_eq_right (by decide),
                  list_set_getD_eq _ _ _ _ _ htf0Pos, ite_eq_left rfl]
              have htf'2 : tf'.getD 2 0#64 = muB := by
                dsimp only [tf']; rw [list_set_getD_eq _ _ _ _ _ htf2Pos, ite_eq_left rfl]
              have hCb : CachedDualBound P lam0 ndTop (tf'.getD 0 0#64) cjT := by
                rw [htf'0]
                exact psdTLoopInv_to_cachedDualBound hSort hCov he heSym hrhoEff
                  (fun a => (hPsdRows a).2.2.2.2.2.2.2.2) hWEnd (htEq ▸ hTInv)
              exact hOkRet tloT thiT tf' cjT etaT _ htf'L hcjTL hetaTL htf'2 hCb
                (by dsimp only [tf']; subst_vars; fperm!)
  · -- Body of `while (t < T)` (`t < T`)
    have htLt : tIter.toNat < T := Nat.lt_of_not_ge htDone
    have ht1 := bv64_add1_toNat tIter (by unfold l0c1TileB at hT16; omega)
    have ht1' : (tIter + 1#64).toNat = tIter.toNat + 1 := ht1
    have hcjTL : cjT.length = P.p := hTInv.2.1
    have hcjTFin : ∀ j : Fin P.p, f64IsFinite (cjT.getD j.val 0#64) = true := hTInv.2.2.2.1
    have hbarLe : f64ValRat barFit ≤
        rangeSum 0 tIter.toNat (fun s : Fin T => dyadic48Weight (ms s) * psdDualFit P.y (η s)) :=
      hTInv.2.2.2.2.2.2.1
    obtain ⟨cPrev, hcPrev, hPrevSum⟩ := hTInv.2.2.2.2.2.2.2
    have hWClause := hTInv.2.2.2.2.1
    -- Step 1: Weight check (`if (has_w) ...`) joining at `Js_1 (mSum', wt)`
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group_eb (ts := [i64, f64])
          (fun (mSum', wt, ()) mW =>
            mW = mT ∧
            f64ValRat wt = dyadic48Weight (ms ⟨tIter.toNat, htLt⟩) ∧
            0 ≤ f64ValRat wt ∧
            (hasW = true →
              mSum'.toNat ≤ 2 ^ 48 ∧ mSum'.toNat = mSumBV.toNat + ms ⟨tIter.toNat, htLt⟩ ∧
              0 < ms ⟨tIter.toNat, htLt⟩))
          (fun Jw hJw => ?_)
          (fun _ (mSum', wt, ()) mW ⟨hmWEq, hwtVal, hwtNN, hWStep'⟩ => ?_)
        · -- `if (has_w)` branches
          cases hasW
          · sym => fsteps_nogrp; tactic =>
              have hms48 : ms ⟨tIter.toNat, htLt⟩ = 2 ^ 48 := by dsimp only [ms]; simp
              have hOne : f64ValRat (4607182418800017408 : BitVec 64) = 1 := f64ValRat_one
              refine ⟨rfl, ?_, ?_, fun h => nomatch h⟩
              · rw [hms48, dyadic48Weight_one]; exact hOne
              · rw [hOne]; decide
          · have hWPtr' := hWPtr rfl
            have hWfit : pos1BV.toNat + T ≤ certWs.length := by
              have hwE : wCntBV.toNat = T := by rw [hWCnt]; rfl
              omega
            let wSlice := (certWs.drop pos1BV.toNat).take T
            have hwSliceL : wSlice.length = T := by
              dsimp only [wSlice]; rw [List.length_take, List.length_drop]
              exact Nat.min_eq_left (Nat.le_sub_of_add_le' hWfit)
            obtain ⟨Rw', hmWRead⟩ := lift_cert_slice hmT hRo hWfit
            rw [← hWPtr'] at hmWRead
            change (array64 wIntsPtr wSlice ⋆ Rw') mT at hmWRead
            obtain ⟨RwSh, hRwShDef⟩ : ∃ RwSh : Mem 64 → Prop, RwSh =
              (Shield (L0C1ProbMem probPtr ps pb) ⋆
                cell64 (stPtr + 40#64) tloT ⋆ cell64 (stPtr + 48#64) thiT ⋆
                cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
                cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
                cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                cell64 (stPtr + 264#64) st0.curPos ⋆ fillStShield stPtr st0 ⋆
                array (t := i8) topPtr topRow ⋆ array64 st0.pTileF64 tf0 ⋆
                array64 st0.pCjBuf cjT ⋆ RsbSh ⋆
                fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆
                array (t := i32) psd0.pCols pbPsd0.colsWs ⋆ array64 psd0.pL pbPsd0.lWs ⋆
                array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆ array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆
                array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆ array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆
                array64 psd0.pEtaBuf etaT ⋆ RpsdRowErr ⋆ R) := ⟨_, rfl⟩
            have hmWT : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆ RwSh) mT := by
              rw [hRwShDef]; fperm hmT
            have hFailW : ∀ m', (cell64 (stPtr + 32#64) 8#64 ⋆ RwSh) m' → Q (false, ()) m' := by
              intro m' hm'; apply hErrRet 8#64 tloT thiT cjT etaT m' hcjTL hetaTL
              rw [hRwShDef] at hm'; fperm hm'
            clear hRwShDef hmT
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJbadW : J () mT := by
                  apply hJ () mT; sym => fsteps_nogrp; tactic =>
                    exact hFailW _ (by framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hmtEq : wSlice[tIter.toNat]'(hwSliceL ▸ htLt) =
                        certWs.getD (pos1BV.toNat + tIter.toNat) 0#64 := by
                      rw [getElem_eq_getD wSlice 0#64 (hwSliceL ▸ htLt) rfl]
                      dsimp only [wSlice]
                      rw [list_getD_take_lt _ _ _ _ htLt, list_getD_drop_eq]
                    have hmsEq :
                        ms ⟨tIter.toNat, htLt⟩ = (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat := by
                      dsimp only [ms]; simp only [↓reduceIte, hmtEq]
                    have hmtNe0 : (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)) ≠ 0#64 := by assumption
                    have hmtPos : 1 ≤ (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat := by
                      have hne : (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat ≠ 0 :=
                        fun hz => hmtNe0 (BitVec.eq_of_toNat_eq hz)
                      omega
                    have h1s48 : ((1 : BitVec 64) <<< (48 : BitVec 64)).toNat = 2 ^ 48 := by decide
                    have hmtLe48 :
                        (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat ≤ 2 ^ 48 := by omega
                    have hmSumLe48 : mSumBV.toNat ≤ 2 ^ 48 := (hWClause rfl).1
                    have hsubToNat : (((1 : BitVec 64) <<< (48 : BitVec 64)) - mSumBV).toNat =
                        2 ^ 48 - mSumBV.toNat := by
                      rw [BitVec.toNat_sub_of_le
                        (BitVec.le_def.mpr (by rw [h1s48]; exact hmSumLe48)), h1s48]
                    have hSumLe :
                        mSumBV.toNat + (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat ≤ 2 ^ 48 := by
                      omega
                    have hSumAdd : (mSumBV + wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat =
                        mSumBV.toNat + (wSlice[tIter.toNat]'(hwSliceL ▸ htLt)).toNat :=
                      bv64_add_toNat_of_lt (by omega)
                    have hwtEx := psd_wt_exact hmtPos hmtLe48 (by assumption)
                    refine ⟨rfl, by rw [hmsEq]; exact hwtEx.2.1, hwtEx.2.2, fun _ =>
                      ⟨by rw [hSumAdd]; exact hSumLe, by rw [hSumAdd, hmsEq], by rw [hmsEq]; omega⟩⟩
        · -- Step 2: Copy `eta_buf[0..m)` from `src_e = eta_w + t * m`, then `psd_fill_after_eta_wp`
          subst hmWEq
          have hSrcFit : etaOff + tIter.toNat * m + m ≤ certWs.length := by
            have h1 : tIter.toNat * m + m = (tIter.toNat + 1) * m := (Nat.succ_mul _ _).symm
            have h2 : (tIter.toNat + 1) * m ≤ T * m := Nat.mul_le_mul_right m htLt
            dsimp only [etaOff, T, m] at *; omega
          have hSrcPtr : etaWPtr + tIter * psd0.m * 8#64 =
              certWPtr + BitVec.ofNat 64 (8 * (etaOff + tIter.toNat * m)) := by
            rw [hEtaPtr, BitVec.add_assoc]; congr 1
            have htmLt : tIter.toNat * m < 2 ^ 58 := by
              have hTle16 : T ≤ 16 := hT16
              have := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_lt_of_le htLt hTle16)) hm512; omega
            have h1 := psd_ptr_mul_eq (base := 0#64) (rBV := tIter) (cBV := psd0.m) rfl rfl htmLt
            simp only [BitVec.zero_add] at h1
            rw [h1]; apply BitVec.eq_of_toNat_eq
            have hlt1 : 8 * etaOff < 2 ^ 64 := n_mul8_lt64 (by omega)
            have hlt2 : 8 * (tIter.toNat * m) < 2 ^ 64 := n_mul8_lt64 htmLt
            have hlt3 : 8 * (etaOff + tIter.toNat * m) < 2 ^ 64 := n_mul8_lt64 (by omega)
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, ← Nat.mul_add, Nat.mod_eq_of_lt hlt3]
          let srcSlice := (certWs.drop (etaOff + tIter.toNat * m)).take m
          have hsrcL : srcSlice.length = m := by
            dsimp only [srcSlice]; rw [List.length_take, List.length_drop]
            exact Nat.min_eq_left (Nat.le_sub_of_add_le' hSrcFit)
          obtain ⟨RcopySh, hRcopyDef⟩ : ∃ RcopySh : Mem 64 → Prop, RcopySh =
            Shield (Shield (L0C1ProbMem probPtr ps pb) ⋆
              cell64 (stPtr + 40#64) tloT ⋆ cell64 (stPtr + 48#64) thiT ⋆
              cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
              cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
              cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
              cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
              cell64 (stPtr + 264#64) st0.curPos ⋆ fillStShield stPtr st0 ⋆
              array (t := i8) topPtr topRow ⋆ array64 st0.pTileF64 tf0 ⋆
              array64 st0.pCjBuf cjT ⋆ RsbSh ⋆
              cell64 psdPtr psd0.pCols ⋆ cell64 (psdPtr + 8#64) psd0.pL ⋆
              cell64 (psdPtr + 16#64) psd0.pLNormHi ⋆ cell64 (psdPtr + 24#64) psd0.pRhoEff ⋆
              cell64 (psdPtr + 40#64) psd0.pXtyLo ⋆ cell64 (psdPtr + 48#64) psd0.pXtyHi ⋆
              cell64 (psdPtr + 72#64) psd0.active ⋆ cell64 (psdPtr + 80#64) psd0.ownerSp ⋆
              cell64 (psdPtr + 88#64) psd0.m ⋆ cell64 (psdPtr + 104#64) psd0.y2Lo ⋆
              cell64 (psdPtr + 112#64) psd0.fixOff ⋆ cell64 (psdPtr + 120#64) psd0.nFix ⋆
              cell64 (psdPtr + 128#64) psd0.nextPos ⋆ fillPsdShield psdPtr psd0 ⋆
              array (t := i32) psd0.pCols pbPsd0.colsWs ⋆ array64 psd0.pL pbPsd0.lWs ⋆
              array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆ array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆
              array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆
              array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆ RpsdRowErr) :=
            ⟨_, rfl⟩
          have hPackCopy : ∀ (errC : BitVec 64) (etaK : List (BitVec 64)) (mX : Mem 64),
              ((cell64 (stPtr + 32#64) errC ⋆ cell64 (psdPtr + 56#64) psd0.pEtaBuf ⋆
                array64 psd0.pEtaBuf etaK ⋆ RcopySh) ⋆ R) mX ↔
              psdFillMem probPtr stPtr psdPtr topPtr errC tloT thiT
                psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cjT etaK topRow
                RsbSh RpsdRowErr R mX := by
            intro errC etaK mX
            have hUn : RcopySh = (Shield (L0C1ProbMem probPtr ps pb) ⋆
              cell64 (stPtr + 40#64) tloT ⋆ cell64 (stPtr + 48#64) thiT ⋆
              cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
              cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
              cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
              cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
              cell64 (stPtr + 264#64) st0.curPos ⋆ fillStShield stPtr st0 ⋆
              array (t := i8) topPtr topRow ⋆ array64 st0.pTileF64 tf0 ⋆
              array64 st0.pCjBuf cjT ⋆ RsbSh ⋆
              cell64 psdPtr psd0.pCols ⋆ cell64 (psdPtr + 8#64) psd0.pL ⋆
              cell64 (psdPtr + 16#64) psd0.pLNormHi ⋆ cell64 (psdPtr + 24#64) psd0.pRhoEff ⋆
              cell64 (psdPtr + 40#64) psd0.pXtyLo ⋆ cell64 (psdPtr + 48#64) psd0.pXtyHi ⋆
              cell64 (psdPtr + 72#64) psd0.active ⋆ cell64 (psdPtr + 80#64) psd0.ownerSp ⋆
              cell64 (psdPtr + 88#64) psd0.m ⋆ cell64 (psdPtr + 104#64) psd0.y2Lo ⋆
              cell64 (psdPtr + 112#64) psd0.fixOff ⋆ cell64 (psdPtr + 120#64) psd0.nFix ⋆
              cell64 (psdPtr + 128#64) psd0.nextPos ⋆ fillPsdShield psdPtr psd0 ⋆
              array (t := i32) psd0.pCols pbPsd0.colsWs ⋆ array64 psd0.pL pbPsd0.lWs ⋆
              array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆ array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆
              array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆
              array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆ RpsdRowErr) :=
              hRcopyDef
            constructor
            · intro h; rw [hUn] at h; dsimp only [psdFillMem, psdFillCore] at h ⊢; fperm h
            · intro h; rw [hUn]; dsimp only [psdFillMem, psdFillCore] at h ⊢; fperm h
          clear hRcopyDef
          have hmWCopy := (hPackCopy st0.cert.err_code etaT mW).mpr hmT
          clear hmT
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Inner `while (k < m)` `eta_buf` copy loop (only 5 sep atoms!)
              refine wp_loop_inv (ts := [i64])
                (fun (kBV, ()) mK =>
                  ∃ etaK : List (BitVec 64),
                    ((cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                      cell64 (psdPtr + 56#64) psd0.pEtaBuf ⋆
                      array64 psd0.pEtaBuf etaK ⋆ RcopySh) ⋆ R) mK ∧
                    etaK.length = psd0.mCap.toNat ∧ kBV.toNat ≤ m ∧
                    ∀ i < kBV.toNat,
                      etaK.getD i 0#64 = certWs.getD (etaOff + tIter.toNat * m + i) 0#64)
                (fun (kBV, ()) _ => m - kBV.toNat)
                (fun Jk hJk => by
                  sym => fsteps_nogrp; tactic =>
                    exact ⟨etaT, hmWCopy,
                      hetaTL, Nat.zero_le m, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
                (fun Jk (kBV, ()) mK ⟨etaK, hmK0, hetaKL, hkLe, hkInv⟩ ihK => ?_)
              by_cases hkDone : m ≤ kBV.toNat
              · -- Exit `eta_buf` copy (`k == m`): delegate to `psd_fill_after_eta_wp`!
                have hmK := (hPackCopy st0.cert.err_code etaK mK).mp hmK0
                have hkEq : kBV.toNat = m := Nat.le_antisymm hkLe hkDone
                have hetaMatch : ∀ k : Fin m, f64ValRat (etaK.getD k.val 0#64) =
                    η ⟨tIter.toNat, htLt⟩ k := fun k => by
                  dsimp only [η]; rw [hkInv k.val (by rw [hkEq]; exact k.isLt)]
                let RrestE : Mem 64 → Prop :=
                  Shield (cell64 (stPtr + 96#64) st0.pStackAssign ⋆
                    cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
                    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
                    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
                    fillStShield stPtr st0 ⋆ array64 st0.pTileF64 tf0 ⋆ RsbSh ⋆
                    cell64 (psdPtr + 72#64) psd0.active ⋆ cell64 (psdPtr + 80#64) psd0.ownerSp ⋆
                    cell64 (psdPtr + 88#64) psd0.m ⋆ cell64 (psdPtr + 112#64) psd0.fixOff ⋆
                    cell64 (psdPtr + 120#64) psd0.nFix ⋆ cell64 (psdPtr + 128#64) psd0.nextPos ⋆
                    fillPsdShield psdPtr psd0 ⋆ RpsdRowErr ⋆ R)
                have hPackE : ∀ (errC tlo thi : BitVec 64) (cj' : List (BitVec 64)) (m' : Mem 64),
                    (psdALoopMem probPtr stPtr psdPtr topPtr errC tlo thi st0.pCjBuf
                      psd0.pCols psd0.pL psd0.pLNormHi psd0.pRhoEff psd0.pXtyLo psd0.pXtyHi
                      psd0.pEtaBuf ps pb pbPsd0.colsWs pbPsd0.lWs pbPsd0.lNormHiWs pbPsd0.rhoEffWs
                      pbPsd0.xtyLoWs pbPsd0.xtyHiWs cj' etaK topRow
                      (cell64 (psdPtr + 104#64) psd0.y2Lo ⋆ RrestE)) m' ↔
                    psdFillMem probPtr stPtr psdPtr topPtr errC tlo thi
                      psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cj' etaK topRow
                      RsbSh RpsdRowErr R m' := by
                  intro errC tlo thi cj' m'
                  have hRdef : RrestE = (cell64 (stPtr + 96#64) st0.pStackAssign ⋆
                    cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
                    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
                    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
                    fillStShield stPtr st0 ⋆ array64 st0.pTileF64 tf0 ⋆ RsbSh ⋆
                    cell64 (psdPtr + 72#64) psd0.active ⋆ cell64 (psdPtr + 80#64) psd0.ownerSp ⋆
                    cell64 (psdPtr + 88#64) psd0.m ⋆ cell64 (psdPtr + 112#64) psd0.fixOff ⋆
                    cell64 (psdPtr + 120#64) psd0.nFix ⋆ cell64 (psdPtr + 128#64) psd0.nextPos ⋆
                    fillPsdShield psdPtr psd0 ⋆ RpsdRowErr ⋆ R) := rfl
                  constructor
                  · intro h; rw [hRdef] at h
                    dsimp only [psdALoopMem, psdFillMem, psdFillCore] at h ⊢; fperm h
                  · intro h; rw [hRdef]
                    dsimp only [psdALoopMem, psdFillMem, psdFillCore] at h ⊢; fperm h
                have hkGeM : psd0.m.toNat ≤ kBV.toNat := hkDone
                sym =>
                  fstep; fstep
                  tactic =>
                    exact psd_fill_after_eta_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
                      hSqrtHi hNorm hDotNorm hConjRho hVal hBufWf.1 hBufWf.2.1 hBufWf.2.2.1
                      hBufWf.2.2.2.1 hBufWf.2.2.2.2.2.1 hBufWf.2.2.2.2.2.2.1 hetaKL hmCap512
                      hmLeCap hy2Le hColVal hSort hTri hPsdRows hCs htLt hT16 hNoWms hwtVal
                      hwtNN hbarLe hetaMatch htopL hTopRaw hcjTL hcjTFin hPrevSum
                      ((hPackE st0.cert.err_code tloT thiT cjT mK).mpr hmK)
                      (fun errC tlo thi cj' m' hL hm' =>
                        hErrRet errC tlo thi cj' etaK m' hL hetaKL
                          ((hPackE errC tlo thi cj' m').mp hm'))
                      (fun tlo' thi' barFit' cj' m' hm' hbar'F hbar'Le hADone =>
                        ihT (barFit', mSum', tIter + 1#64, ()) m'
                          (by dsimp only; rw [ht1']; exact n_sub_succ_lt htLt)
                          ⟨tlo', thi', cj', etaK,
                            (hPackE st0.cert.err_code tlo' thi' cj' m').mp hm', hetaKL,
                            by rw [ht1']
                               exact psdTLoopInv_step hNoWms
                                 (fun hwt =>
                                   let ⟨h1, h2, h3⟩ := hWStep' hwt
                                   let ⟨_, hpref, hposP⟩ := hWClause hwt
                                   ⟨h1, h2, h3, hpref, hposP⟩)
                                 hbar'F hbar'Le hcPrev hADone⟩)
              · -- Body of `while (k < m)`: load `src_e[k]`, check finite, store `psd->eta_buf[k]`!
                have hkLt : kBV.toNat < m := Nat.lt_of_not_ge hkDone
                have hkLtM : kBV.toNat < psd0.m.toNat := hkLt
                have hkLtCap : kBV.toNat < psd0.mCap.toNat := Nat.lt_of_lt_of_le hkLt hmLeCap
                have hk1 := bv64_add1_toNat kBV (by omega)
                obtain ⟨Rs', hmSrc⟩ := lift_cert_slice hmK0 hRo hSrcFit
                rw [← hSrcPtr] at hmSrc
                change (array64 (etaWPtr + tIter * psd0.m * 8#64) srcSlice ⋆ Rs') mK at hmSrc
                have hFailCopy : ∀ m',
                    ((cell64 (stPtr + 32#64) 5#64 ⋆ cell64 (psdPtr + 56#64) psd0.pEtaBuf ⋆
                      array64 psd0.pEtaBuf etaK ⋆ RcopySh) ⋆ R) m' →
                    Q (false, ()) m' := fun m' hm' =>
                  hErrRet 5#64 tloT thiT cjT etaK m' hcjTL hetaKL ((hPackCopy 5#64 etaK m').mp hm')
                clear hPackCopy
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hk1]; exact n_sub_succ_lt hkLt
                  · tactic =>
                      have hEkEq : srcSlice[kBV.toNat]'(hsrcL ▸ hkLt) =
                          certWs.getD (etaOff + tIter.toNat * m + kBV.toNat) 0#64 := by
                        rw [getElem_eq_getD srcSlice 0#64 (hsrcL ▸ hkLt) rfl]
                        dsimp only [srcSlice]
                        rw [list_getD_take_lt _ _ _ _ hkLt, list_getD_drop_eq]
                      refine ⟨etaK.set kBV.toNat (srcSlice[kBV.toNat]'(hsrcL ▸ hkLt)),
                        by rename_i pk hpk _ _; rw [← hpk]; fperm!,
                        List.length_set.trans hetaKL,
                        by rw [hk1]; exact hkLt, fun i hi => ?_⟩
                      rw [hk1] at hi
                      rw [list_set_getD_eq _ _ _ _ _ (hetaKL ▸ hkLtCap)]
                      by_cases hik : i = kBV.toNat
                      · subst hik; simp only [↓reduceIte]; exact hEkEq
                      · simp only [hik, ↓reduceIte]; exact hkInv i (n_lt_succ_ne hi hik)
                  · tactic => exact hFailCopy _ (by fperm)

/-- Post-scan setup of `l0c1_psd_fill_cj`: checks `ai == m`, computes `w_ints`, `eta_w`,
`m_coeff`, `m_eta` (`CsConstsOk`), and delegates to `psd_fill_tloop_wp`. -/
private theorem psd_fill_after_scan_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV aiBV : BitVec 64}
    {hasW : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {certWs : List (BitVec 64)} {st0 : BwenL0C1StateStruct} {psd0 : BwenL0C1PsdStateStruct}
    {pbPsd0 : EvalPsdBufs} {cols : Fin psd0.m.toNat → Fin P.p}
    {B_diag : RVec psd0.m.toNat} {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    {tf0 cj0 : List (BitVec 64)} {topRow : List (BitVec 8)} {ndTop : L0C1Node P.p}
    {RsbSh RpsdRowErr R : Mem 64 → Prop} {m0 : Mem 64}
    (env : PsdFillEnv Γ)
    (cf : PsdCoreFacts certWPtr ps pb P certWs psd0 pbPsd0 cols B_diag e R)
    (hT1 : 1 ≤ tBV.toNat) (hT16 : tBV.toNat ≤ l0c1TileB)
    (hNoWT : hasW = false → tBV.toNat = 1)
    (hWCnt : wCntBV.toNat = if hasW then tBV.toNat else 0)
    (hEndFit :
      pos1BV.toNat + wCntBV.toNat + nFixBV.toNat + tBV.toNat * psd0.m.toNat ≤ certWs.length)
    (hClen58 : certWs.length < 2 ^ 58)
    (htfL : tf0.length = 128) (hcj0L : cj0.length = P.p)
    (hcj0Zero : ∀ k < P.p, cj0.getD k 0#64 = 0#64)
    (hCov : SubspaceCoversRaw cols ndTop.raw)
    (htopL : topRow.length = bwenAlign8 P.p)
    (hTopRaw : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k)
    (hm0 : psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
      psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cj0 pbPsd0.etaBufWs topRow
      RsbSh RpsdRowErr R m0)
    (hErrRet : PsdScanErrCont probPtr stPtr psdPtr topPtr ps pb P st0 psd0 pbPsd0 tf0 topRow
      RsbSh RpsdRowErr R Q)
    (hOkRet : PsdScanOkCont probPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV ps pb P lam0
      st0 psd0 pbPsd0 topRow ndTop RsbSh RpsdRowErr R Q) :
    wp Γ Q X (psdFillAfterScanSub probPtr certWPtr stPtr psdPtr psd0.m muB tBV nFixBV pos1BV
      hasW wCntBV topPtr aiBV) m0 := by
  have hSubLo := env.hSubLo; have hMulHi := env.hMulHi; have hDivHi := env.hDivHi
  have hBufWf := cf.hBufWf; have hmCap512 := cf.hmCap512; have hmLeCap := cf.hmLeCap
  unfold psdFillAfterScanSub
  have hm512 : psd0.m.toNat ≤ 512 := Nat.le_trans hmLeCap hmCap512
  have heta0L : pbPsd0.etaBufWs.length = psd0.mCap.toNat := hBufWf.2.2.2.2.2.2.2
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hErrRet 8#64 st0.cert.tmp_lo st0.cert.tmp_hi cj0 pbPsd0.etaBufWs _
          hcj0L heta0L (by fperm)
    · ftactic =>
        refine wp_join_group_eb (ts := [i64])
          (fun (wIntsPtr, ()) mW =>
            mW = m0 ∧
            (hasW = true → wIntsPtr = certWPtr + BitVec.ofNat 64 (8 * pos1BV.toNat)))
          (fun Jw hJw => ?_)
          (fun _ (wIntsPtr, ()) mW ⟨hmWEq, hWPtr⟩ => ?_)
        · cases hasW
          · sym => fsteps_nogrp; tactic => exact ⟨rfl, fun h => nomatch h⟩
          · sym => fsteps_nogrp; tactic =>
              exact ⟨rfl, fun _ => psd_ptr_eq rfl (by omega)⟩
        · subst hmWEq
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i mNu hMNu
            fsteps_nogrp
            fcall hSubLo; rename_i mDen hMDen
            fstep
            ftactic =>
              have hJnf1 : J () mW := by
                apply hJ () mW; sym => fsteps_nogrp; tactic =>
                  exact hErrRet 5#64 st0.cert.tmp_lo st0.cert.tmp_hi cj0 pbPsd0.etaBufWs _
                    hcj0L heta0L (by fperm)
              clear hJ
              sym =>
                fsteps_nogrp
                fcall hDivHi; rename_i mCoeff hMCoeff
                fsteps_nogrp
                fcall hMulHi; rename_i mEtaNum hMEtaNum
                fcall hDivHi; rename_i mEta hMEta
                fstep
                ftactic =>
                  have hJnf2 : J () mW := by
                    apply hJ () mW; sym => fsteps_nogrp; tactic =>
                      exact hErrRet 5#64 st0.cert.tmp_lo st0.cert.tmp_hi cj0 pbPsd0.etaBufWs _
                        hcj0L heta0L (by fperm)
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hDenF : f64IsFinite mDen = true :=
                        (f64IsFinite_iff_expMask mDen).mpr (by assumption)
                      have hDenPos : 0 < f64ValRat mDen :=
                        (fcmpLeaf_gt_zero_iff hDenF).mp (by assumption)
                      have hCoeffF : f64IsFinite mCoeff = true :=
                        (f64IsFinite_iff_expMask mCoeff).mpr (by assumption)
                      have hEtaF : f64IsFinite mEta = true :=
                        (f64IsFinite_iff_expMask mEta).mpr (by assumption)
                      have ⟨hCs, _⟩ := psd_cs_consts_ok hm512 hMNu hMDen hDenF hDenPos hMCoeff
                        hMEtaNum hMEta hCoeffF hEtaF
                      have hEtaPtr :
                          certWPtr + pos1BV * 8#64 + wCntBV * 8#64 + nFixBV * 8#64 =
                            certWPtr + BitVec.ofNat 64
                              (8 * (pos1BV.toNat + wCntBV.toNat + nFixBV.toNat)) := by
                        have h12 : pos1BV.toNat + wCntBV.toNat < 2 ^ 58 := by omega
                        have h123 : pos1BV.toNat + wCntBV.toNat + nFixBV.toNat < 2 ^ 58 := by omega
                        rw [psd_ptr_add_eq rfl rfl h12, BitVec.add_assoc]; congr 1
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                        have h8 : 8 % 2 ^ 64 = 8 := rfl
                        rw [h8, Nat.mul_comm nFixBV.toNat 8,
                          Nat.mod_eq_of_lt (n_mul8_lt64 h12),
                          Nat.mod_eq_of_lt (n_mul8_lt64 (by omega)),
                          ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 h123)]
                      fsplit_wp (psd_fill_tloop_wp env cf hCs hT1 hT16 hNoWT hWCnt
                        hEndFit hClen58 hWPtr hEtaPtr htfL hcj0L hcj0Zero hCov htopL hTopRaw
                        hm0 hErrRet hOkRet)

/-- Sorted-subset scan loop `while (jj < p)` of `l0c1_psd_fill_cj`. -/
private theorem psd_fill_scan_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV : BitVec 64}
    {hasW : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {certWs : List (BitVec 64)} {st0 : BwenL0C1StateStruct} {psd0 : BwenL0C1PsdStateStruct}
    {pbPsd0 : EvalPsdBufs} {cols : Fin psd0.m.toNat → Fin P.p}
    {B_diag : RVec psd0.m.toNat} {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    {tf0 cj0 : List (BitVec 64)} {topRow : List (BitVec 8)} {ndTop : L0C1Node P.p}
    {RsbSh RpsdRowErr R : Mem 64 → Prop} {m0 : Mem 64}
    (env : PsdFillEnv Γ)
    (cf : PsdCoreFacts certWPtr ps pb P certWs psd0 pbPsd0 cols B_diag e R)
    (hT1 : 1 ≤ tBV.toNat) (hT16 : tBV.toNat ≤ l0c1TileB)
    (hNoWT : hasW = false → tBV.toNat = 1)
    (hWCnt : wCntBV.toNat = if hasW then tBV.toNat else 0)
    (hEndFit :
      pos1BV.toNat + wCntBV.toNat + nFixBV.toNat + tBV.toNat * psd0.m.toNat ≤ certWs.length)
    (hClen58 : certWs.length < 2 ^ 58)
    (htfL : tf0.length = 128) (hcj0L : cj0.length = P.p)
    (htopL : topRow.length = bwenAlign8 P.p)
    (hTopRaw : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k)
    (hm0 : psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
      psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cj0 pbPsd0.etaBufWs topRow
      RsbSh RpsdRowErr R m0)
    (hErrRet : PsdScanErrCont probPtr stPtr psdPtr topPtr ps pb P st0 psd0 pbPsd0 tf0 topRow
      RsbSh RpsdRowErr R Q)
    (hOkRet : PsdScanOkCont probPtr stPtr psdPtr topPtr muB tBV nFixBV pos1BV wCntBV ps pb P lam0
      st0 psd0 pbPsd0 topRow ndTop RsbSh RpsdRowErr R Q) :
    wp Γ Q X (psdFillScanSub probPtr certWPtr stPtr psdPtr ps.p psd0.m muB tBV nFixBV pos1BV
      hasW wCntBV topPtr) m0 := by
  have hVal := cf.hVal; have hBufWf := cf.hBufWf; have hmCap512 := cf.hmCap512
  have hmLeCap := cf.hmLeCap; have hColVal := cf.hColVal; have hSort := cf.hSort
  unfold psdFillScanSub
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hm512 : psd0.m.toNat ≤ 512 := Nat.le_trans hmLeCap hmCap512
  have heta0L : pbPsd0.etaBufWs.length = psd0.mCap.toNat := hBufWf.2.2.2.2.2.2.2
  have hcolsL : pbPsd0.colsWs.length = psd0.mCap.toNat := hBufWf.1
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  refine wp_loop_inv (ts := [i64, i64])
    (fun (aiBV, jjBV, ()) mJ =>
      ∃ cjJ : List (BitVec 64),
        psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
          psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0 tf0 cjJ pbPsd0.etaBufWs topRow
          RsbSh RpsdRowErr R mJ ∧
        PsdSubScanInv cols ndTop.raw jjBV.toNat aiBV.toNat cjJ)
    (fun (_, jjBV, ()) _ => P.p - jjBV.toNat)
    (fun Js hJs => by
      sym => fsteps; tactic => exact ⟨cj0, hm0, psdSubScanInv_init cols ndTop.raw hcj0L⟩)
    (fun Js (aiBV, jjBV, ()) mJ ⟨cjJ, hmJ, hScan⟩ ihJ => ?_)
  by_cases hjjDone : P.p ≤ jjBV.toNat
  · have hjjEq : jjBV.toNat = P.p := Nat.le_antisymm hScan.1 hjjDone
    obtain ⟨hcjJL, hcjZero, hCov⟩ := psdSubScanInv_done (hjjEq ▸ hScan)
    sym =>
      fstep; fstep
      ftactic =>
        fsplit_wp (psd_fill_after_scan_wp env cf hT1 hT16 hNoWT hWCnt hEndFit hClen58 htfL hcjJL
          hcjZero hCov htopL hTopRaw hmJ hErrRet hOkRet)
  · have hjjLt : jjBV.toNat < P.p := Nat.lt_of_not_ge hjjDone
    have hjj1 := bv64_add1_toNat jjBV (by unfold l0c1MaxP at hpM; omega)
    have hcjJL : cjJ.length = P.p := hScan.2.2.1
    have hjjTop : jjBV.toNat < topRow.length := htopL ▸ Nat.lt_of_lt_of_le hjjLt hStrGeP
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group_eb (ts := [i64])
          (fun (aiNext, ()) mN =>
            mN = mJ ∧
            PsdSubScanInv cols ndTop.raw (jjBV.toNat + 1) aiNext.toNat (cjJ.set jjBV.toNat 0#64))
          (fun Jn hJn => ?_)
          (fun _ (aiNext, ()) mN ⟨hmNEq, hScanNext⟩ => ?_)
        · -- `if (ai < m && cols[ai] == jj)` vs `else if (top[jj] != FIXED0)`
          sym =>
            fstep
            ftactic =>
              have hJelse : (∀ h : aiBV.toNat < psd0.m.toNat,
                    (cols ⟨aiBV.toNat, h⟩).val ≠ jjBV.toNat) → J () mJ := by
                intro hnot
                apply hJ () mJ
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      exact hErrRet 8#64 st0.cert.tmp_lo st0.cert.tmp_hi cjJ pbPsd0.etaBufWs _
                        hcjJL heta0L (by fperm)
                  · tactic =>
                      have hf0 : ndTop.raw ⟨jjBV.toNat, hjjLt⟩ = 1#8 := by
                        rw [← hTopRaw ⟨jjBV.toNat, hjjLt⟩, ← getElem_eq_getD topRow 0#8 hjjTop rfl]
                        exact bv8_eq_of_setWidth32_eq (b := 1#8) (by assumption)
                      exact ⟨rfl, psdSubScanInv_step_fixed0 hSort hjjLt hnot hf0 hScan⟩
              clear hJ
              sym =>
                fsteps_nogrp
                · tactic =>
                    have haiLt : aiBV.toNat < psd0.m.toNat := by omega
                    have hai1 := bv64_add1_toNat aiBV (by omega)
                    have heqBV : BitVec.setWidth 64
                        (pbPsd0.colsWs[aiBV.toNat]'(hcolsL ▸ Nat.lt_of_lt_of_le haiLt hmLeCap)) =
                        jjBV := by assumption
                    have heqNat : (cols ⟨aiBV.toNat, haiLt⟩).val = jjBV.toNat := by
                      have := congrArg BitVec.toNat heqBV
                      rw [FC.bv32_setWidth64_toNat,
                        getElem_eq_getD pbPsd0.colsWs 0#32 _ rfl,
                        ← hColVal ⟨aiBV.toNat, haiLt⟩] at this
                      exact this
                    exact ⟨rfl, by
                      rw [hai1]; exact psdSubScanInv_step_match hSort hjjLt haiLt heqNat hScan⟩
                · tactic =>
                    have haiLt : aiBV.toNat < psd0.m.toNat := by omega
                    have hneBV : BitVec.setWidth 64
                        (pbPsd0.colsWs[aiBV.toNat]'(hcolsL ▸ Nat.lt_of_lt_of_le haiLt hmLeCap)) ≠
                        jjBV := by assumption
                    exact fun _ heq => hneBV (BitVec.eq_of_toNat_eq (by
                      rw [FC.bv32_setWidth64_toNat, getElem_eq_getD pbPsd0.colsWs 0#32 _ rfl,
                        ← hColVal ⟨aiBV.toNat, haiLt⟩, heq]))
                · tactic =>
                    exact fun haiLt => absurd haiLt (by omega)
        · subst hmNEq
          sym =>
            fsteps_nogrp
            · tactic => rw [hjj1]; exact n_sub_succ_lt hjjLt
            · tactic =>
                exact ⟨cjJ.set jjBV.toNat 0#64, by subst_vars; fperm!,
                  by rw [hjj1]; exact hScanNext⟩

private c0_subexpr! psdFillHdrSub from l0c1_psd_fill_cj_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]
private c0_subexpr! psdFillCheckSub from psdFillHdrSub at
  [body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0]

/-- Header bounds check + `topRow` split of `l0c1_psd_fill_cj`, delegating to `psd_fill_scan_wp`. -/
private theorem psd_fill_check_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr clenW tag stPtr psdPtr muB tBV nFixBV pos1BV wCntBV : BitVec 64}
    {isScr hasW : Bool} {hdrNat : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {certWs : List (BitVec 64)} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {pbPsd0 : EvalPsdBufs}
    {cols : Fin psd0.m.toNat → Fin P.p}
    {B_diag : RVec psd0.m.toNat} {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    {RprobSh RsbAll RpsdRowErr RpsdArrs R : Mem 64 → Prop} {mem : Mem 64}
    (env : PsdFillEnv Γ)
    (cf : PsdCoreFacts certWPtr ps pb P certWs psd0 pbPsd0 cols B_diag e R)
    (hf : PsdHdrFacts probPtr clenW psdPtr ps pb P certWs st0 sb0 psd0 pbPsd0
      RprobSh RsbAll RpsdRowErr RpsdArrs)
    (hIsScrEq : isScr = (tag == 21#64))
    (hHasWEq : hasW = ((tag == 20#64) || (tag == 21#64)))
    (hHdrDef : hdrNat = if isScr then 3 else if (tag == 20#64) then 2 else 1)
    (hPos1Eq : pos1BV.toNat = st0.curPos.toNat + hdrNat)
    (hPos1Le : pos1BV.toNat ≤ certWs.length)
    (htBVEq : tBV = if hasW then certWs.getD (st0.curPos.toNat + 1) 0#64 else 1#64)
    (hnFixEq : nFixBV = if isScr then certWs.getD (st0.curPos.toNat + 2) 0#64 else 0#64)
    (hWCnt : wCntBV.toNat = if hasW then tBV.toNat else 0)
    (hmU2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        fillStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
        fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) mem)
    (hFail2 : ∀ (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        fillStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
        fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) m' →
      Q (false, ()) m')
    (hQ : PsdFillCont probPtr clenW tag stPtr psdPtr ps pb P lam0 certWs st0 sb0 psd0 pbPsd0 R Q) :
    wp Γ Q X (psdFillCheckSub probPtr certWPtr clenW stPtr psdPtr ps.p isScr psd0.m muB tBV
      nFixBV pos1BV hasW wCntBV) mem := by
  have hVal := cf.hVal; have hBufWf := cf.hBufWf; have hmCap512 := cf.hmCap512
  have hmLeCap := cf.hmLeCap
  rcases hf with ⟨hsbWf, hStrEq, hspLe, hmdLe, hPsd0, hHasPsd, hsp1, hplEq, hActNe0, hOwnerLe,
    hPsdInv, hclenEq, hclen58, hProbEq, hRsbAll, hRpsdRowErr, hRpsdArrs⟩
  unfold psdFillCheckSub
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hPsdPtSelf : EvalPsdPtEq psd0 psd0 := evalPsdPtEq_refl psd0
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hm512 : psd0.m.toNat ≤ 512 := Nat.le_trans hmLeCap hmCap512
  sym =>
    fstep
    ftactic =>
      have hJbad2 : J () mem := by
        apply hJ () mem; sym => fsteps_nogrp; tactic => exact hFail2 _ (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hmuF : f64IsFinite muB = true := (f64IsFinite_iff_expMask muB).mpr (by assumption)
          have hmuNN : 0 ≤ f64ValRat muB := (fcmpLeaf_ge_zero_iff hmuF).mp (by assumption)
          have hTne0 : tBV ≠ 0#64 := by assumption
          have hT1 : 1 ≤ tBV.toNat := by
            have : tBV.toNat ≠ 0 := fun h => hTne0 (BitVec.eq_of_toNat_eq h); omega
          have h16BV : (16 : BitVec 64).toNat = 16 := rfl
          have hT16 : tBV.toNat ≤ l0c1TileB := by unfold l0c1TileB; omega
          have hNoWT : hasW = false → tBV.toNat = 1 := fun hf => by rw [htBVEq, hf]; rfl
          refine wp_join_group_eb (ts := [])
            (fun () m5 => m5 = mem ∧
              (isScr = true → 1 ≤ nFixBV.toNat ∧ nFixBV.toNat ≤ 2 * P.p))
            (fun J5 hJ5 => ?_)
            (fun _ () m5 ⟨hm5Eq, hScrNFix⟩ => ?_)
          · cases isScr
            · sym => fsteps_nogrp; tactic => exact ⟨rfl, fun h => nomatch h⟩
            · sym =>
                fsteps_nogrp
                tactic =>
                  have hnNe0 : nFixBV ≠ 0#64 := by assumption
                  have hn1 : 1 ≤ nFixBV.toNat := by
                    have : nFixBV.toNat ≠ 0 := fun h => hnNe0 (BitVec.eq_of_toNat_eq h); omega
                  have h2BV : (2 : BitVec 64).toNat = 2 := rfl
                  have h2p : ((2 : BitVec 64) * ps.p).toNat = 2 * P.p := by
                    rw [bv64_mul_toNat_of_lt
                      (by unfold l0c1MaxP at hpM; rw [hPp, h2BV]; omega), hPp, h2BV]
                  exact ⟨rfl, fun _ => ⟨hn1, by omega⟩⟩
          · subst hm5Eq
            have hnFixLe : nFixBV.toNat ≤ 2 * P.p := by
              cases isScr
              · rw [hnFixEq]; simp
              · exact (hScrNFix rfl).2
            have hTmBound : tBV.toNat * psd0.m.toNat ≤ 16 * 512 :=
              Nat.mul_le_mul (show tBV.toNat ≤ 16 from hT16) hm512
            have hTm : (tBV * psd0.m).toNat = tBV.toNat * psd0.m.toNat :=
              bv64_mul_toNat_of_lt (by omega)
            have hwLe16 : wCntBV.toNat ≤ 16 := by
              rw [hWCnt]; split <;> (unfold l0c1TileB at hT16; omega)
            have h1 := bv64_add_toNat_of_lt (a := pos1BV) (b := wCntBV) (by omega)
            have h2 := bv64_add_toNat_of_lt (a := pos1BV + wCntBV) (b := nFixBV)
              (by rw [h1]; unfold l0c1MaxP at hpM; omega)
            have h3 := bv64_add_toNat_of_lt (a := pos1BV + wCntBV + nFixBV) (b := tBV * psd0.m)
              (by rw [h2, h1, hTm]; unfold l0c1MaxP at hpM; omega)
            have hEndAdd : (pos1BV + wCntBV + nFixBV + tBV * psd0.m).toNat =
                pos1BV.toNat + wCntBV.toNat + nFixBV.toNat + tBV.toNat * psd0.m.toNat := by
              rw [h3, h2, h1, hTm]
            sym =>
              fsteps_nogrp
              ftactic =>
                have hEndFit : pos1BV.toNat + wCntBV.toNat + nFixBV.toNat +
                    tBV.toNat * psd0.m.toNat ≤ certWs.length := by
                  rw [← hclenEq]; omega
                have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
                have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
                  have h1' : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
                  have h2' : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
                  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1' h2') (by decide)
                have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le
                    (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ _ from hsp1))]
                  rfl
                have hspSubLt : (st0.sp - 1#64).toNat < st0.maxDepth.toNat :=
                  hspm1 ▸ Nat.lt_of_lt_of_le (n_sub1_lt hsp1) hspLe
                have hSaSplit := array_i8_row_split (base := st0.pStackAssign)
                  (bs := sb0.stackAssignBs) (rBV := st0.sp - 1#64) (sBV := st0.stride)
                  hsbWf.2.2.2.2.2.1 hspSubLt hStrEq hProdStack
                let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
                let topRow := (sb0.stackAssignBs.drop
                  ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
                have htopL : topRow.length = bwenAlign8 P.p :=
                  i8_row_take_len hsbWf.2.2.2.2.2.1 hspSubLt
                let ndTop := decodeL0C1Node P.p st0.stride.toNat
                  sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
                have hTopRaw : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k := by
                  intro k; dsimp only [topRow, ndTop, decodeL0C1Node]
                  rw [i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGeP), hspm1, hStrEq]
                let RsbSh : Mem 64 → Prop :=
                  Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆
                    array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
                    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
                    (array (t := i8) st0.pStackAssign
                      (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
                     array (t := i8) (st0.pStackAssign +
                        BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
                      (sb0.stackAssignBs.drop
                        ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))) ⋆
                    array64 st0.pStackMm sb0.stackMmWs ⋆
                    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
                    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                    array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
                have hPackAll : ∀ (errC tlo thi fixO nF nextP : BitVec 64)
                    (tf' cj' eta' : List (BitVec 64)) (m' : Mem 64),
                    psdFillMem probPtr stPtr psdPtr topPtr errC tlo thi fixO nF nextP
                      ps pb st0 psd0 pbPsd0 tf' cj' eta' topRow RsbSh RpsdRowErr R m' →
                    (L0C1ProbMem probPtr ps pb ⋆
                      L0C1StateMem stPtr
                        { st0 with
                          cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
                        { sb0 with tileF64Ws := tf', cjWs := cj' } ⋆
                      (if psdPtr = 0#64 then emp else
                        EvalPsdMem psdPtr
                          { psd0 with fixOff := fixO, nFix := nF, nextPos := nextP }
                          { pbPsd0 with etaBufWs := eta' }) ⋆ R) m' := by
                  intro errC tlo thi fixO nF nextP tf' cj' eta' m' hm'
                  rw [ite_eq_right hPsd0]
                  unfold L0C1StateMem EvalPsdMem
                  rw [← l0c1StMem_join_fill, ← psdMem_join_fill, hSaSplit]
                  dsimp only [psdFillMem, psdFillCore, RsbSh, topPtr, topRow] at hm'
                  rw [hRpsdRowErr] at hm'; unfold Shield at hm'; fperm hm'
                have hmScan : psdFillMem probPtr stPtr psdPtr topPtr
                    st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
                    psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0
                    sb0.tileF64Ws sb0.cjWs pbPsd0.etaBufWs topRow RsbSh RpsdRowErr R m5 := by
                  rw [hRsbAll, hRpsdArrs, hRpsdRowErr] at hmU2
                  dsimp only [psdFillMem, psdFillCore, RsbSh, topPtr, topRow]
                  rw [hProbEq, hRpsdRowErr]; unfold Shield at hmU2 ⊢
                  rw [hSaSplit] at hmU2; fperm hmU2
                have hErrScan : ∀ (errC tlo thi : BitVec 64)
                    (cj' eta' : List (BitVec 64)) (m' : Mem 64),
                    cj'.length = P.p → eta'.length = psd0.mCap.toNat →
                    psdFillMem probPtr stPtr psdPtr topPtr errC tlo thi
                      psd0.fixOff psd0.nFix psd0.nextPos ps pb st0 psd0 pbPsd0
                      sb0.tileF64Ws cj' eta' topRow RsbSh RpsdRowErr R m' →
                    Q (false, ()) m' := by
                  intro errC tlo thi cj' eta' m' hcjL hetaL hm'
                  exact hQ false
                    { st0 with
                      cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
                    { sb0 with cjWs := cj' } psd0 { pbPsd0 with etaBufWs := eta' } m'
                    hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    rfl rfl rfl rfl rfl rfl rfl
                    (psd_fill_mk_sb_wf hsbWf hsbWf.2.2.2.2.2.2.2.2.2.1 hcjL)
                    hPsdPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    (fun _ => psdActiveInv_upd_eta_offs hPsdInv hetaL)
                    (hPackAll errC tlo thi psd0.fixOff psd0.nFix psd0.nextPos
                      sb0.tileF64Ws cj' eta' m' hm') (fun h => nomatch h)
                have hOkScan : ∀ (tlo' thi' : BitVec 64)
                    (tf' cj' eta' : List (BitVec 64)) (m' : Mem 64),
                    tf'.length = 128 → cj'.length = P.p → eta'.length = psd0.mCap.toNat →
                    tf'.getD 2 0#64 = muB →
                    CachedDualBound P lam0 ndTop (tf'.getD 0 0#64) cj' →
                    psdFillMem probPtr stPtr psdPtr topPtr st0.cert.err_code tlo' thi'
                      (pos1BV + wCntBV) nFixBV (pos1BV + wCntBV + nFixBV + tBV * psd0.m)
                      ps pb st0 psd0 pbPsd0 tf' cj' eta' topRow RsbSh RpsdRowErr R m' →
                    Q (true, ()) m' := by
                  intro tlo' thi' tf' cj' eta' m' htfL' hcjL' hetaL' htf2 hCb hm'
                  refine hQ true
                    { st0 with cert := { st0.cert with tmp_lo := tlo', tmp_hi := thi' } }
                    { sb0 with tileF64Ws := tf', cjWs := cj' }
                    { psd0 with fixOff := pos1BV + wCntBV, nFix := nFixBV,
                                nextPos := pos1BV + wCntBV + nFixBV + tBV * psd0.m }
                    { pbPsd0 with etaBufWs := eta' } m'
                    hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    rfl rfl rfl rfl rfl rfl rfl (psd_fill_mk_sb_wf hsbWf htfL' hcjL')
                    hPsdPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    (fun _ => psdActiveInv_upd_eta_offs hPsdInv hetaL')
                    (hPackAll st0.cert.err_code tlo' thi' (pos1BV + wCntBV) nFixBV
                      (pos1BV + wCntBV + nFixBV + tBV * psd0.m) tf' cj' eta' m' hm')
                    fun _ => ?_
                  have htCntEq : tBV.toNat =
                      if hasW then (certWs.getD (st0.curPos.toNat + 1) 0#64).toNat else 1 := by
                    rw [htBVEq]; cases hasW <;> rfl
                  have hnFixNat : nFixBV.toNat =
                      if isScr then (certWs.getD (st0.curPos.toNat + 2) 0#64).toNat else 0 := by
                    rw [hnFixEq]; cases isScr <;> rfl
                  have hFixOffN :
                      (pos1BV + wCntBV).toNat = st0.curPos.toNat + hdrNat + wCntBV.toNat := by
                    rw [h1, hPos1Eq]
                  have hNextPosN : (pos1BV + wCntBV + nFixBV + tBV * psd0.m).toNat =
                      st0.curPos.toNat + hdrNat + wCntBV.toNat + nFixBV.toNat +
                        tBV.toNat * psd0.m.toNat := by
                    rw [hEndAdd, hPos1Eq]
                  have hPosLtNext : st0.curPos.toNat <
                      st0.curPos.toNat + hdrNat + wCntBV.toNat + nFixBV.toNat +
                        tBV.toNat * psd0.m.toNat := by
                    have : 1 ≤ hdrNat := by rw [hHdrDef]; split <;> (try split) <;> omega
                    omega
                  dsimp only [l0c1OpPsdMcPrune, l0c1OpPsdScreen]
                  refine ⟨hPsd0, hHasPsd, hsp1, hplEq, hActNe0, hOwnerLe,
                    by rw [← hHasWEq, ← htCntEq]; exact hT1,
                    by rw [← hHasWEq, ← htCntEq]; exact hT16,
                    by rw [hFixOffN, hHdrDef, hWCnt, ← hHasWEq, ← hIsScrEq, ← htCntEq],
                    by rw [← hIsScrEq]; exact hnFixNat,
                    by rw [hNextPosN, hHdrDef, hWCnt, ← hHasWEq, ← hIsScrEq, ← htCntEq, ← hnFixNat],
                    by rw [hNextPosN]; exact hPosLtNext,
                    by rw [hNextPosN, hclenEq]; rw [hPos1Eq] at hEndFit; exact hEndFit,
                    fun hTag21 => by
                      have hScrT : isScr = true := by rw [hIsScrEq, hTag21]; rfl
                      have ⟨hn1, hn2p⟩ := hScrNFix hScrT
                      refine ⟨hn1, hn2p, ?_⟩
                      rw [hFixOffN, hclenEq]; rw [hPos1Eq] at hEndFit; omega,
                    hCb.1, by rw [htf2]; exact hmuF, by rw [htf2]; exact hmuNN, hCb⟩
                fsplit_wp (psd_fill_scan_wp env cf hT1 hT16 hNoWT hWCnt hEndFit hclen58
                  hsbWf.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  htopL hTopRaw hmScan hErrScan hOkScan)

/-- Header parsing (`hdr_w, mu, T, n_fix, has_w, w_cnt`) of `l0c1_psd_fill_cj`. -/
private theorem psd_fill_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr clenW tag stPtr psdPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {certWs : List (BitVec 64)} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psd0 : BwenL0C1PsdStateStruct} {pbPsd0 : EvalPsdBufs}
    {cols : Fin psd0.m.toNat → Fin P.p}
    {B_diag : RVec psd0.m.toNat} {e : Fin psd0.m.toNat → Fin psd0.m.toNat → Rat}
    {RprobSh RsbAll RpsdRowErr RpsdArrs R : Mem 64 → Prop} {mem : Mem 64}
    (env : PsdFillEnv Γ)
    (cf : PsdCoreFacts certWPtr ps pb P certWs psd0 pbPsd0 cols B_diag e R)
    (hf : PsdHdrFacts probPtr clenW psdPtr ps pb P certWs st0 sb0 psd0 pbPsd0
      RprobSh RsbAll RpsdRowErr RpsdArrs)
    (hPosLe : st0.curPos.toNat ≤ clenW.toNat)
    (hmU2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        fillStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
        fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) mem)
    (hFail2 : ∀ (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        fillStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
        fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) m' →
      Q (false, ()) m')
    (hQ : PsdFillCont probPtr clenW tag stPtr psdPtr ps pb P lam0 certWs st0 sb0 psd0 pbPsd0 R Q) :
    wp Γ Q X (psdFillHdrSub probPtr certWPtr clenW stPtr psdPtr st0.curPos ps.p
      (tag == 20#64) (tag == 21#64) psd0.m) mem := by
  have hRo := cf.hRo; have hclenEq := hf.hclenEq; have hclen58 := hf.hclen58
  unfold psdFillHdrSub
  generalize hMcEq : (tag == 20#64) = isMc
  generalize hScrEq : (tag == 21#64) = isScr
  let hasW : Bool := isMc || isScr
  let hdrNat : Nat := if isScr then 3 else if isMc then 2 else 1
  have hHdrLe3 : hdrNat ≤ 3 := by dsimp only [hdrNat]; split <;> (try split) <;> omega
  obtain ⟨RhdrSh, hRhdrDef⟩ : ∃ RhdrSh : Mem 64 → Prop, RhdrSh =
    Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
      cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
      cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
      cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ fillStShield stPtr st0 ⋆ RsbAll ⋆
      fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs) := ⟨_, rfl⟩
  have hmHdr : ((cell64 (stPtr + 32#64) st0.cert.err_code ⋆ RhdrSh) ⋆ R) mem := by
    rw [hRhdrDef]; unfold Shield; fperm hmU2
  have hFailHdr : ∀ m', ((cell64 (stPtr + 32#64) 8#64 ⋆ RhdrSh) ⋆ R) m' → Q (false, ()) m' := by
    intro m' hm'; apply hFail2 m'; rw [hRhdrDef] at hm'; unfold Shield at hm'; fperm hm'
  have hUnpackHdr : ((cell64 (stPtr + 32#64) st0.cert.err_code ⋆ RhdrSh) ⋆ R) mem →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      fillStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
      fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) mem := by
    intro _; exact hmU2
  have hmCert : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mem := by
    rcases sep_iff.mp hmHdr with ⟨m1, m2, rfl, hdisj, h1, h2⟩
    obtain ⟨Rw, hRw⟩ := hRo m2 h2
    exact ⟨(cell64 (stPtr + 32#64) st0.cert.err_code ⋆ RhdrSh) ⋆ Rw,
      by have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRw⟩; fperm h⟩
  obtain ⟨Rw0, hmCert0⟩ := hmCert
  clear hRhdrDef hmU2
  refine wp_join_group_eb (ts := [i64])
    (fun (hdrBV, ()) mH => mH = mem ∧ hdrBV.toNat = hdrNat)
    (fun Jh hJh => ?_)
    (fun _ (hdrBV, ()) mH ⟨hmHEq, hHdrEq⟩ => ?_)
  · cases isScr
    · cases isMc <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
    · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
  · subst hmHEq
    have hPosHdrAdd : (st0.curPos + hdrBV).toNat = st0.curPos.toNat + hdrNat := by
      rw [bv64_add_toNat_of_lt (by omega), hHdrEq]
    sym =>
      fsteps_nogrp
      · tactic => exact hFailHdr _ (by framecalc)
      · ftactic =>
          have hHdrFit : st0.curPos.toNat + hdrNat ≤ certWs.length := by rw [← hclenEq]; omega
          have hPosLtC : st0.curPos.toNat < certWs.length := by
            dsimp only [hdrNat] at hHdrFit; split at hHdrFit <;> (try split at hHdrFit) <;> omega
          sym =>
            fsteps_nogrp
            ftactic =>
              let muB : BitVec 64 := certWs.getD st0.curPos.toNat 0#64
              have hmuRead : certWs[st0.curPos.toNat]'hPosLtC = muB :=
                getElem_eq_getD certWs 0#64 hPosLtC rfl
              refine wp_join_group_eb (ts := [i64])
                (fun (tBV, ()) m1 => m1 = mH ∧
                  tBV = if hasW then certWs.getD (st0.curPos.toNat + 1) 0#64 else 1#64)
                (fun J1 hJ1 => ?_)
                (fun _ (tBV, ()) m1 ⟨hm1Eq, htBVEq⟩ => ?_)
              · cases isMc
                · cases isScr
                  · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                  · have hp1 : st0.curPos.toNat + 1 < certWs.length := by
                      dsimp only [hdrNat] at hHdrFit; simp at hHdrFit; omega
                    sym => fsteps; tactic => exact ⟨rfl, getElem_eq_getD certWs 0#64 hp1 rfl⟩
                · have hp1 : st0.curPos.toNat + 1 < certWs.length := by
                    dsimp only [hdrNat] at hHdrFit; cases isScr <;> simp at hHdrFit <;> omega
                  sym => fsteps; tactic => exact ⟨rfl, getElem_eq_getD certWs 0#64 hp1 rfl⟩
              · subst hm1Eq
                refine wp_join_group_eb (ts := [i64])
                  (fun (nFixBV, ()) m2 => m2 = m1 ∧
                    nFixBV = if isScr then certWs.getD (st0.curPos.toNat + 2) 0#64 else 0#64)
                  (fun J2 hJ2 => ?_)
                  (fun _ (nFixBV, ()) m2 ⟨hm2Eq, hnFixEq⟩ => ?_)
                · cases isScr
                  · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                  · have hp2 : st0.curPos.toNat + 2 < certWs.length := by
                      dsimp only [hdrNat] at hHdrFit; simp at hHdrFit; omega
                    sym => fsteps; tactic => exact ⟨rfl, getElem_eq_getD certWs 0#64 hp2 rfl⟩
                · subst hm2Eq
                  refine wp_join_group_eb (ts := [.bool])
                    (fun (hasW', ()) m3 => m3 = m2 ∧ hasW' = hasW)
                    (fun J3 hJ3 => ?_)
                    (fun _ (hasW', ()) m3 ⟨hm3Eq, hHasWEq⟩ => ?_)
                  · cases isMc
                    · cases isScr <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
                    · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                  · subst hm3Eq; subst hHasWEq
                    refine wp_join_group_eb (ts := [i64])
                      (fun (wCntBV, ()) m4 => m4 = m3 ∧
                        wCntBV.toNat = if hasW then tBV.toNat else 0)
                      (fun J4 hJ4 => ?_)
                      (fun _ (wCntBV, ()) m4 ⟨hm4Eq, hWCnt⟩ => ?_)
                    · cases isMc
                      · cases isScr <;> (sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
                      · sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                    · subst hm4Eq
                      rw [hmuRead]
                      have hHasWEq' : hasW = ((tag == 20#64) || (tag == 21#64)) := by
                        change (isMc || isScr) = ((tag == 20#64) || (tag == 21#64))
                        rw [hMcEq, hScrEq]
                      have hHdrDef' :
                          hdrNat = if isScr then 3 else if (tag == 20#64) then 2 else 1 := by
                        dsimp only [hdrNat]; rw [hMcEq]
                      fsplit_wp (psd_fill_check_wp (hdrNat := hdrNat) env cf hf
                        hScrEq.symm hHasWEq' hHdrDef' hPosHdrAdd (hPosHdrAdd ▸ hHdrFit)
                        htBVEq hnFixEq hWCnt (hUnpackHdr hmHdr) hFail2 hQ)

private theorem eval_psd_fill_cj_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConjRho : Γ.Has "l0c1_coord_conj_hi_rho" l0c1CoordConjHiRhoSpec) :
    ∀ xs m Q X, evalPsdFillCjSpec xs m Q X →
      Func.wp Γ l0c1_psd_fill_cj_body xs m Q X := by
  rintro ⟨probPtr, certWPtr, clenW, tag, stPtr, psdPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, certWs, st0, sb0, psd0, pbPsd0, R, hm, hRo, hVal, hclenEq, hclen58,
      hPosLe, hsbWf, hStrEq, hM1, hMM, hspLe, hmdLe, hPsdInv0, hQ⟩
  unfold Func.wp l0c1_psd_fill_cj_body
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hPsdPtSelf : EvalPsdPtEq psd0 psd0 := evalPsdPtEq_refl psd0
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs)
  have hProbEq : L0C1ProbMem probPtr ps pb =
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh) := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords; dsimp only [RprobSh]
    unfold Shield; sep_perm!
  let RsbAll : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hEarlyFail : ∀ (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        fillStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
        (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd0 pbPsd0) ⋆ R) m' →
      Q (false, ()) m' := by
    intro m' hm'
    refine hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 psd0 pbPsd0 m'
      hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsbWf
      hPsdPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPsdInv0 ?_ (fun h => nomatch h)
    rw [hProbEq]; unfold L0C1StateMem; rw [← l0c1StMem_join_fill]
    dsimp only [RsbAll] at hm'; unfold Shield at hm'; fperm hm'
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      fillStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
      (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd0 pbPsd0) ⋆ R) mem := by
    rw [hProbEq] at hm; unfold L0C1StateMem at hm; rw [l0c1StMem_split_fill] at hm
    dsimp only [RsbAll]; unfold Shield; fperm hm
  clear hm
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJbad : J () mem := by
        apply hJ () mem; sym => fsteps_nogrp; tactic => exact hEarlyFail _ (by framecalc)
      clear hJ
      by_cases hPsd0 : psdPtr = 0#64
      · subst hPsd0; sym => fsteps_nogrp
      · rw [ite_eq_right hPsd0] at hmU hEarlyFail
        have hPsdInv := hPsdInv0 hPsd0
        have ⟨hBufWf, hmCap512, hy2Clause, hActClause⟩ := hPsdInv
        let RpsdRowErr : Mem 64 → Prop := Shield (array64 psd0.pRowErr pbPsd0.rowErrWs)
        let RpsdArrs : Mem 64 → Prop :=
          Shield (array (t := i32) psd0.pCols pbPsd0.colsWs ⋆ array64 psd0.pL pbPsd0.lWs ⋆
            array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆ array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆
            array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆ array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆
            array64 psd0.pEtaBuf pbPsd0.etaBufWs ⋆ RpsdRowErr)
        have hmU2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
            fillStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
            fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) mem := by
          unfold EvalPsdMem at hmU; rw [psdMem_split_fill] at hmU
          dsimp only [RpsdArrs, RpsdRowErr]; unfold Shield; fperm hmU
        have hFail2 : ∀ (m' : Mem 64),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
              fillStCells stPtr st0 8#64 st0.cert.tmp_lo st0.cert.tmp_hi ⋆ RsbAll ⋆
              fillPsdCells psdPtr psd0 psd0.fixOff psd0.nFix psd0.nextPos ⋆ RpsdArrs ⋆ R) m' →
            Q (false, ()) m' := by
          intro m' hm'
          apply hEarlyFail m'
          unfold EvalPsdMem; rw [← psdMem_join_fill]
          dsimp only [RpsdArrs, RpsdRowErr] at hm'; unfold Shield at hm'; fperm hm'
        clear hmU
        sym =>
          fsteps_nogrp
          ftactic =>
            have hHasPsd : l0c1HasNodePsd st0.flags = true := bne_iff_ne.mpr (by assumption)
            have hspNe0 : st0.sp ≠ 0#64 := by assumption
            have hsp1 : 1 ≤ st0.sp.toNat := by
              have : st0.sp.toNat ≠ 0 := fun h => hspNe0 (BitVec.eq_of_toNat_eq h); omega
            have hplEq : st0.poolLen = st0.poolM := by assumption
            have hActNe0 : psd0.active ≠ 0#64 := by assumption
            have hOwnerLe : psd0.ownerSp.toNat ≤ st0.sp.toNat := by omega
            obtain ⟨_, _, hm2, hmLeCap, _, _, hy2Ok, cols, hColVal, hSort, _, hTri, hPsdRows,
              B_diag, e, he, heSym, hrhoEff⟩ := hActClause hActNe0
            obtain ⟨_, hy2Le⟩ := hy2Clause hy2Ok
            fsplit_wp (psd_fill_hdr_wp
              ⟨hAddLo, hAddHi, hSubLo, hSubHi, hMulLo, hMulHi, hDivHi, hSqrtHi, hNorm,
                hDotNorm, hConjRho⟩
              ⟨hRo, hVal, hBufWf, hmCap512, hmLeCap, hy2Le, hColVal, hSort, hTri, hPsdRows,
                he, heSym, hrhoEff⟩
              ⟨hsbWf, hStrEq, hspLe, hmdLe, hPsd0, hHasPsd, hsp1, hplEq, hActNe0, hOwnerLe, hPsdInv,
                hclenEq, hclen58, hProbEq, rfl, rfl, rfl⟩
              hPosLe hmU2 hFail2 hQ)

/-! ## 6. Theorem 3: `l0c1_psd_finish_prune_wp` -/

private theorem eval_psd_finish_prune_wp (Γ : Env) :
    ∀ xs m Q X, evalPsdFinishPruneSpec xs m Q X →
      Func.wp Γ l0c1_psd_finish_prune_body xs m Q X := by
  rintro ⟨tolBit, stPtr, psdPtr, ⟨⟩⟩ mem Q X
    ⟨P, lam0, compId, st0, sb0, psd0, pbPsd0, extra, R, hm, hsbWf, hStrEq, hKLe, hM1, hMM,
      hplEq, hspPos, hspLe, hmdLe, htc0, hLcWrap, htolF, htolNN, hmuF, hmuNN,
      hValid, ⟨hInv0, hCb0, hEval0⟩, hPsdInv0, hQ⟩
  unfold Func.wp l0c1_psd_finish_prune_body
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hPsdPtSelf : EvalPsdPtEq psd0 psd0 := evalPsdPtEq_refl psd0
  have htfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  let RsbRest : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R)
  have hPackSt : ∀ (errC sp' lc' md' : BitVec 64) (psd' : BwenL0C1PsdStateStruct) (m' : Mem 64),
      (finStCells stPtr st0 errC sp' lc' md' ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
        (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd' pbPsd0) ⋆ RsbRest) m' →
      (L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC },
                   sp := sp', leavesChecked := lc', minDLo := md' } sb0 ⋆
        (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd' pbPsd0) ⋆ R) m' := by
    intro errC sp' lc' md' psd' m' hm'
    unfold L0C1StateMem; rw [← l0c1StMem_join_fin]
    dsimp only [RsbRest] at hm'; unfold Shield at hm'; fperm hm'
  have hmU : (finStCells stPtr st0 st0.cert.err_code st0.sp st0.leavesChecked st0.minDLo ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆
      (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd0 pbPsd0) ⋆ RsbRest) mem := by
    unfold L0C1StateMem at hm; rw [l0c1StMem_split_fin] at hm
    dsimp only [RsbRest]; unfold Shield; fperm hm
  clear hm
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hlc1 : (st0.leavesChecked + 1#64).toNat = st0.leavesChecked.toNat + 1 := by
    rw [bv64_add_toNat_of_lt (Nat.lt_trans (h1 ▸ hLcWrap) (by decide)), h1]
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    have hle1 : (1#64 : BitVec 64) ≤ st0.sp := BitVec.le_def.mpr hspPos
    rw [BitVec.toNat_sub_of_le hle1, h1]
  have _ : f64IsFinite st0.cert.D_lo = true := hEval0.1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h1Tf : 1 < sb0.tileF64Ws.length := htfL ▸ (by decide)
        have hgapEq : sb0.tileF64Ws[1]'h1Tf = sb0.tileF64Ws.getD 1 0#64 :=
          getElem_eq_getD sb0.tileF64Ws 0#64 h1Tf rfl
        have hgapF : f64IsFinite (sb0.tileF64Ws.getD 1 0#64) = true := hEval0.2.1
        have hgapLe : f64ValRat (sb0.tileF64Ws.getD 1 0#64) ≤ f64ValRat tolBit :=
          (fcmpLeaf_eq_rat_le hgapF htolF).mp (by rw [← hgapEq]; assumption)
        have hInvPop : L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
            compId st0.poolM.toNat
            (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolM.toNat)
            (f64ValRat tolBit)
            (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
              (st0.sp.toNat - 1)) [] extra := by
          have hcons := psd_stack_cons (p := P.p) (stride := st0.stride.toNat)
            (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hspPos
          rw [hplEq, hcons] at hInv0
          exact psd_prune_sound hValid hM1 hmuNN hInv0 hCb0 hEval0 hgapLe
        refine wp_join_group (ts := [])
          (fun () mM =>
            ∃ md' : BitVec 64,
              (finStCells stPtr st0 st0.cert.err_code st0.sp st0.leavesChecked md' ⋆
                array64 st0.pTileF64 sb0.tileF64Ws ⋆
                (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd0 pbPsd0) ⋆ RsbRest) mM)
          (fun _ () mM ⟨md', hmM⟩ => ?_)
          (fun Jm hJm => ?_)
        · by_cases hPsd0 : psdPtr = 0#64
          · subst hPsd0
            simp only [↓reduceIte, sep_emp] at hmM
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJpop : ∀ (mP : Mem 64),
                    (finStCells stPtr st0 st0.cert.err_code (st0.sp - 1#64)
                      (st0.leavesChecked + 1#64) md' ⋆
                      array64 st0.pTileF64 sb0.tileF64Ws ⋆ RsbRest) mP →
                    J () mP := by
                  intro mP hmP
                  apply hJ () mP
                  sym => fsteps_nogrp; tactic =>
                    refine hQ true
                      { st0 with sp := st0.sp - 1#64,
                                 leavesChecked := st0.leavesChecked + 1#64,
                                 minDLo := md' } psd0 mP hPtSelf rfl htc0 rfl hPsdPtSelf
                      rfl rfl rfl rfl rfl rfl rfl
                      (hPackSt st0.cert.err_code (st0.sp - 1#64) (st0.leavesChecked + 1#64) md'
                        psd0 mP (by simp only [↓reduceIte, sep_emp]; exact hmP))
                      (fun h => nomatch h) fun _ =>
                      ⟨hgapLe, hspm1, hlc1,
                        by dsimp only; rw [hplEq, hspm1]; exact hInvPop,
                        fun hne => absurd rfl hne⟩
                clear hJ
                sym =>
                  fstep
                  ftactic =>
                    have hJ1 : ∀ (mP : Mem 64),
                        (finStCells stPtr st0 st0.cert.err_code (st0.sp - 1#64)
                          (st0.leavesChecked + 1#64) md' ⋆
                          array64 st0.pTileF64 sb0.tileF64Ws ⋆ RsbRest) mP →
                        J () mP := by
                      intro mP hmP
                      apply hJ () mP; sym => fsteps_nogrp; tactic => exact hmP
                    clear hJ
                    sym => fsteps_nogrp; tactic => framecalc
          · rw [ite_eq_right hPsd0] at hmM
            have hPsdInv := hPsdInv0 hPsd0
            let RpsdBufs : Mem 64 → Prop :=
              Shield (array (t := i32) psd0.pCols pbPsd0.colsWs ⋆
                array64 psd0.pL pbPsd0.lWs ⋆ array64 psd0.pLNormHi pbPsd0.lNormHiWs ⋆
                array64 psd0.pRhoEff pbPsd0.rhoEffWs ⋆ array64 psd0.pRowErr pbPsd0.rowErrWs ⋆
                array64 psd0.pXtyLo pbPsd0.xtyLoWs ⋆ array64 psd0.pXtyHi pbPsd0.xtyHiWs ⋆
                array64 psd0.pEtaBuf pbPsd0.etaBufWs)
            have hmM2 : (finStCells stPtr st0 st0.cert.err_code st0.sp st0.leavesChecked md' ⋆
                finPsdCells psdPtr psd0 psd0.active ⋆
                array64 st0.pTileF64 sb0.tileF64Ws ⋆ RpsdBufs ⋆ RsbRest) mM := by
              unfold EvalPsdMem at hmM; rw [psdMem_split_fin] at hmM
              dsimp only [RpsdBufs]; unfold Shield; fperm hmM
            clear hmM
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJpop : ∀ (act' : BitVec 64) (mP : Mem 64),
                    (finStCells stPtr st0 st0.cert.err_code (st0.sp - 1#64)
                      (st0.leavesChecked + 1#64) md' ⋆
                      finPsdCells psdPtr psd0 act' ⋆
                      array64 st0.pTileF64 sb0.tileF64Ws ⋆ RpsdBufs ⋆ RsbRest) mP →
                    ((st0.sp - 1#64).toNat < psd0.ownerSp.toNat → act' = 0#64) →
                    EvalPsdActiveInv P { psd0 with active := act' } pbPsd0 (st0.sp - 1#64).toNat →
                    J () mP := by
                  intro act' mP hmP hClr hInvP
                  apply hJ () mP
                  sym => fsteps_nogrp; tactic =>
                    let st' : BwenL0C1StateStruct :=
                      { st0 with sp := st0.sp - 1#64,
                                 leavesChecked := st0.leavesChecked + 1#64,
                                 minDLo := md' }
                    let psd' : BwenL0C1PsdStateStruct := { psd0 with active := act' }
                    have hmPack : (L0C1StateMem stPtr st' sb0 ⋆
                        (if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd' pbPsd0) ⋆ R) mP := by
                      apply hPackSt st0.cert.err_code (st0.sp - 1#64) (st0.leavesChecked + 1#64)
                        md' psd' mP
                      rw [ite_eq_right hPsd0]
                      unfold EvalPsdMem; dsimp only [psd']; rw [← psdMem_join_fin]
                      dsimp only [RpsdBufs] at hmP; unfold Shield at hmP; fperm hmP
                    exact hQ true st' psd' mP hPtSelf rfl htc0 rfl hPsdPtSelf
                      rfl rfl rfl rfl rfl rfl rfl hmPack (fun h => nomatch h) fun _ =>
                      ⟨hgapLe, hspm1, hlc1,
                        by dsimp only [st']; rw [hplEq, hspm1]; exact hInvPop,
                        fun _ => ⟨by dsimp only [st', psd']; exact hClr,
                          by dsimp only [st', psd']; exact hInvP⟩⟩
                clear hJ
                sym =>
                  fstep
                  ftactic =>
                    have hJ1 : ∀ (act' : BitVec 64) (mP : Mem 64),
                        (finStCells stPtr st0 st0.cert.err_code (st0.sp - 1#64)
                          (st0.leavesChecked + 1#64) md' ⋆
                          finPsdCells psdPtr psd0 act' ⋆
                          array64 st0.pTileF64 sb0.tileF64Ws ⋆ RpsdBufs ⋆ RsbRest) mP →
                        ((st0.sp - 1#64).toNat < psd0.ownerSp.toNat → act' = 0#64) →
                        EvalPsdActiveInv P { psd0 with active := act' } pbPsd0
                          (st0.sp - 1#64).toNat →
                        J () mP := by
                      intro act' mP hmP hClr hInvP
                      apply hJ () mP
                      sym => fsteps_nogrp; tactic => exact hJpop act' mP hmP hClr hInvP
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          refine hJ1 0#64 _ ?_ (fun _ => rfl) (psdActiveInv_clear_active hPsdInv)
                          framecalc
                      · tactic =>
                          have hge : psd0.ownerSp.toNat ≤ (st0.sp - 1#64).toNat := by omega
                          refine hJ1 psd0.active _ ?_ (fun hlt => absurd hlt (by omega))
                            (psdActiveInv_mono_sp hPsdInv fun _ => hge)
                          framecalc
                      · tactic =>
                          have hact0 : psd0.active = 0#64 := by assumption
                          refine hJ1 psd0.active _ ?_ (fun _ => hact0)
                            (psdActiveInv_mono_sp hPsdInv fun hne => absurd hact0 hne)
                          framecalc
        · refine wp_join_same (ts := [])
            (fun () => True)
            (fun _ () _ => by
              sym => fsteps_nogrp; tactic => exact ⟨st0.cert.D_lo, by framecalc⟩)
            (fun Jset hJset => ?_)
          sym =>
            fsteps_nogrp
            · tactic => trivial
            · tactic => trivial
            · tactic => exact ⟨st0.minDLo, by framecalc⟩
    · tactic =>
        exact hQ false { st0 with cert := { st0.cert with err_code := 6#64 } } psd0 _
          hPtSelf rfl htc0 rfl hPsdPtSelf rfl rfl rfl rfl rfl rfl rfl
          (hPackSt 6#64 st0.sp st0.leavesChecked st0.minDLo psd0 _ (by framecalc))
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun h => nomatch h)

/-! ## 7. Bridge from `DepthPsdSpecs` (`L0C1PsdOptMem`, `PsdActiveInv`) to Public WPs -/

private def toEvalBufs (b : L0C1PsdBufs) : EvalPsdBufs :=
  ⟨b.colsUs, b.lWs, b.lNormHiWs, b.rhoEffWs, b.rowErrWs, b.xtyLoWs, b.xtyHiWs, b.etaBufWs⟩

private def fromEvalBufs (pad : List (BitVec 8)) (eb : EvalPsdBufs) : L0C1PsdBufs :=
  ⟨eb.colsWs, pad, eb.lWs, eb.lNormHiWs, eb.rhoEffWs, eb.rowErrWs, eb.xtyLoWs, eb.xtyHiWs,
   eb.etaBufWs⟩

private def psdPadFrame (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (pad : List (BitVec 8)) : Mem 64 → Prop :=
  if psdPtr ≠ 0#64 ∧ 2 ≤ psd.mCap.toNat then
    array (t := i8) (psd.pCols + BitVec.ofNat 64 (4 * psd.mCap.toNat)) pad
  else emp

private theorem evalPtEq_to_psdPtEq {a b : BwenL0C1PsdStateStruct} (h : EvalPsdPtEq a b) :
    L0C1PsdPtEq a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

private theorem psdPadFrame_ptEq {psdPtr : BitVec 64} {a b : BwenL0C1PsdStateStruct}
    {pad : List (BitVec 8)} (h : EvalPsdPtEq a b) :
    psdPadFrame psdPtr a pad = psdPadFrame psdPtr b pad := by
  unfold psdPadFrame
  rw [h.1, h.2.2.2.2.2.2.2.2.1]

private theorem psdBufsWf_to_eval {mc : Nat} {b : L0C1PsdBufs}
    (hmc : mc = 0 ∨ 2 ≤ mc) (hwf : L0C1PsdBufsWf mc b) :
    EvalPsdBufsWf mc (toEvalBufs b) := by
  unfold L0C1PsdBufsWf at hwf
  unfold EvalPsdBufsWf toEvalBufs; dsimp only
  rcases hmc with rfl | hge2
  · simp only [show (0 : Nat) < 2 from by decide, ↓reduceIte] at hwf
    rcases hwf with ⟨h1, _, h2, h3, h4, h5, h6, h7, h8⟩
    simp [h1, h2, h3, h4, h5, h6, h7, h8]
  · simp only [show ¬(mc < 2) from by omega, ↓reduceIte] at hwf
    exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
      hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2⟩

private theorem evalBufsWf_to_psd {mc : Nat} {b0 : L0C1PsdBufs} {eb : EvalPsdBufs}
    (hmc : mc = 0 ∨ 2 ≤ mc) (hwf0 : L0C1PsdBufsWf mc b0) (hewf : EvalPsdBufsWf mc eb) :
    L0C1PsdBufsWf mc (fromEvalBufs b0.colsPadBs eb) := by
  unfold L0C1PsdBufsWf at hwf0 ⊢
  unfold EvalPsdBufsWf at hewf
  unfold fromEvalBufs; dsimp only
  rcases hmc with rfl | hge2
  · simp only [show (0 : Nat) < 2 from by decide, ↓reduceIte] at hwf0 ⊢
    exact ⟨List.eq_nil_of_length_eq_zero hewf.1, hwf0.2.1,
      List.eq_nil_of_length_eq_zero hewf.2.1, List.eq_nil_of_length_eq_zero hewf.2.2.1,
      List.eq_nil_of_length_eq_zero hewf.2.2.2.1, List.eq_nil_of_length_eq_zero hewf.2.2.2.2.1,
      List.eq_nil_of_length_eq_zero hewf.2.2.2.2.2.1,
      List.eq_nil_of_length_eq_zero hewf.2.2.2.2.2.2.1,
      List.eq_nil_of_length_eq_zero hewf.2.2.2.2.2.2.2⟩
  · simp only [show ¬(mc < 2) from by omega, ↓reduceIte] at hwf0 ⊢
    exact ⟨hewf.1, hwf0.2.1, hewf.2.1, hewf.2.2.1, hewf.2.2.2.1, hewf.2.2.2.2.1,
      hewf.2.2.2.2.2.1, hewf.2.2.2.2.2.2.1, hewf.2.2.2.2.2.2.2⟩

private theorem psdOptMem_eq_evalMem (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (b : L0C1PsdBufs)
    (hWf : psdPtr ≠ 0#64 → (psd.mCap.toNat = 0 ∨ 2 ≤ psd.mCap.toNat) ∧
      L0C1PsdBufsWf psd.mCap.toNat b) :
    L0C1PsdOptMem psdPtr psd b =
      ((if psdPtr = 0#64 then emp else EvalPsdMem psdPtr psd (toEvalBufs b)) ⋆
        psdPadFrame psdPtr psd b.colsPadBs) := by
  unfold L0C1PsdOptMem psdPadFrame
  by_cases h0 : psdPtr = 0#64
  · subst h0; simp [sep_emp]
  · simp only [h0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    obtain ⟨hmc, hbwf⟩ := hWf h0
    unfold L0C1PsdMem EvalPsdMem toEvalBufs; dsimp only
    rcases hmc with hm0 | hge2
    · have hnot2 : ¬(2 ≤ psd.mCap.toNat) := by omega
      unfold L0C1PsdBufsWf at hbwf
      rw [hm0] at hbwf
      simp only [show (0 : Nat) < 2 from by decide, ↓reduceIte] at hbwf
      rcases hbwf with ⟨h1, _, h2, h3, h4, h5, h6, h7, h8⟩
      simp only [hnot2, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, array64, array, sep_emp]
    · simp only [hge2, ↓reduceIte]; sep_perm!

private theorem normSq_lowerTri_eq_prefix {m : Nat} {Lmat : Fin m → Fin m → Rat}
    (hTri : IsLowerTri Lmat) (a : Fin m) :
    normSq (fun k : Fin m => Lmat a k) =
      normSq (fun i : Fin (a.val + 1) => Lmat a ⟨i.val, Nat.lt_of_lt_of_le i.isLt a.isLt⟩) := by
  unfold normSq
  rw [finSum_prefix_eq_ite a.isLt (fun k => ratSq (Lmat a k))]
  refine finSum_congr fun k => ?_
  by_cases hk : k.val < a.val + 1
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hgt : a.val < k.val := by omega
    rw [hTri a k hgt]; unfold ratSq; exact Rat.zero_mul 0

private theorem psdActiveInv_to_eval {P : UnifiedProb} {psd : BwenL0C1PsdStateStruct}
    {b : L0C1PsdBufs} {sp : Nat}
    (hmc : psd.mCap.toNat = 0 ∨ 2 ≤ psd.mCap.toNat)
    (hmCapLe : psd.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hbwf : L0C1PsdBufsWf psd.mCap.toNat b)
    (hinv : PsdActiveInv P psd b sp) :
    EvalPsdActiveInv P psd (toEvalBufs b) sp := by
  refine ⟨psdBufsWf_to_eval hmc hbwf,
    Nat.le_trans hmCapLe (l0c1PsdMc_le_max P.n P.p), hinv.1, fun hact => ?_⟩
  obtain ⟨hm2, hmMin, hmCap, ho1, hoSp, hy2, hColsLt, hSort, hL, hLN, hXty, hRho, hSplit⟩ :=
    hinv.2 hact
  have hmn : psd.m.toNat ≤ P.n := Nat.le_trans hmMin (Nat.min_le_left _ _)
  have hmp : psd.m.toNat ≤ P.p :=
    Nat.le_trans hmMin (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
  let cols : Fin psd.m.toNat → Fin P.p := fun a => ⟨(b.colsUs.getD a.val 0#32).toNat, hColsLt a⟩
  have hTri : IsLowerTri (fun a k : Fin psd.m.toNat =>
      f64ValRat (b.lWs.getD (a.val * psd.m.toNat + k.val) 0#64)) :=
    fun a k hak => (hL a k).2 hak
  refine ⟨ho1, hoSp, hm2, hmCap, hmn, hmp, hy2, cols, (fun _ => rfl), hSort,
    (fun a k => (hL a k).1), hTri, (fun a => ?_), hSplit⟩
  refine ⟨(hLN a).1, (hLN a).2.1, ?_, (hXty a).1, (hXty a).2.1, (hXty a).2.2.1, (hXty a).2.2.2,
    (hRho a).1, (hRho a).2⟩
  dsimp only [toEvalBufs]
  rw [normSq_lowerTri_eq_prefix hTri a]
  exact (hLN a).2.2

private theorem evalActiveInv_to_psd {P : UnifiedProb} {psd : BwenL0C1PsdStateStruct}
    {pad : List (BitVec 8)} {eb : EvalPsdBufs} {sp : Nat}
    (hinv : EvalPsdActiveInv P psd eb sp) :
    PsdActiveInv P psd (fromEvalBufs pad eb) sp := by
  refine ⟨hinv.2.2.1, fun hact => ?_⟩
  obtain ⟨ho1, hoSp, hm2, hmCap, hmn, hmp, hy2, cols, hColVal, hSort, hLFin, hTri, hRows,
    hSplit⟩ := hinv.2.2.2 hact
  have hm512 : psd.m.toNat ≤ l0c1MaxPsdM := Nat.le_trans hmCap hinv.2.1
  have hmMin : psd.m.toNat ≤ min P.n (min P.p l0c1MaxPsdM) :=
    Nat.le_min.mpr ⟨hmn, Nat.le_min.mpr ⟨hmp, hm512⟩⟩
  have hColsLt : ∀ a : Fin psd.m.toNat,
      (eb.colsWs.getD a.val 0#32).toNat < P.p := by
    intro a; rw [← hColVal a]; exact (cols a).isLt
  have hColAt : ∀ a : Fin psd.m.toNat,
      (⟨(eb.colsWs.getD a.val 0#32).toNat, hColsLt a⟩ : Fin P.p) = cols a :=
    fun a => Fin.ext (hColVal a).symm
  refine ⟨hm2, hmMin, hmCap, ho1, hoSp, hy2, hColsLt, ?_⟩
  dsimp only [fromEvalBufs]
  simp only [hColAt]
  refine ⟨hSort, (fun a k => ⟨hLFin a k, fun hak => hTri a k hak⟩),
    (fun a => ⟨(hRows a).1, (hRows a).2.1, ?_⟩),
    (fun a => ⟨(hRows a).2.2.2.1, (hRows a).2.2.2.2.1, (hRows a).2.2.2.2.2.1,
      (hRows a).2.2.2.2.2.2.1⟩),
    (fun a => ⟨(hRows a).2.2.2.2.2.2.2.1, (hRows a).2.2.2.2.2.2.2.2⟩), hSplit⟩
  rw [← normSq_lowerTri_eq_prefix hTri a]
  exact (hRows a).2.2.1

public section

theorem l0c1_psd_fill_cj_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConjRho : Γ.Has "l0c1_coord_conj_hi_rho" l0c1CoordConjHiRhoSpec) :
    ∀ xs m Q X, l0c1PsdFillCjSpec xs m Q X →
      Func.wp Γ l0c1_psd_fill_cj_body xs m Q X := by
  rintro ⟨probPtr, certWPtr, clenW, tag, stPtr, psdPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, certWs, st0, sb0, psd0, psdb0, R, hm, hRo, hVal, hclenEq, hclen58,
      hPosLe, hsbWf, hStrEq, hM1, hMM, hspLe, hmdLe, hPsd0Hyp, hQ⟩
  refine eval_psd_fill_cj_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hDivHi hSqrtHi
    hNorm hDotNorm hConjRho (probPtr, certWPtr, clenW, tag, stPtr, psdPtr, ()) mem Q X ?_
  let R' : Mem 64 → Prop := psdPadFrame psdPtr psd0 psdb0.colsPadBs ⋆ R
  have hMemEq0 := psdOptMem_eq_evalMem psdPtr psd0 psdb0
    (fun hne => ⟨(hPsd0Hyp hne).1, (hPsd0Hyp hne).2.2.1⟩)
  refine ⟨ps, pb, P, lam0, certWs, st0, sb0, psd0, toEvalBufs psdb0, R',
    by rw [hMemEq0] at hm; dsimp only [R']; fperm hm,
    by
      intro mR' hmR'
      rcases sep_iff.mp hmR' with ⟨m1, m2, rfl, hd, h1, h2⟩
      obtain ⟨Rw, hRw⟩ := hRo m2 h2
      exact ⟨psdPadFrame psdPtr psd0 psdb0.colsPadBs ⋆ Rw,
        by have h := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, hRw⟩; fperm h⟩,
    hVal, hclenEq, hclen58, hPosLe, hsbWf, hStrEq, hM1, hMM, hspLe, hmdLe,
    fun hne => psdActiveInv_to_eval (hPsd0Hyp hne).1 (hPsd0Hyp hne).2.1
      (hPsd0Hyp hne).2.2.1 (hPsd0Hyp hne).2.2.2,
    fun ok st' sb' psd' eb' m' hPt hpl hsp htc hcp hlc hmd
      hPhi hBeta hCnH hCnO hSa hSm hTa hTt hTu hTcl hTmm hTmc hTb hsbWf'
      hPsdPt hact hosp hmEq hy2k hy2l _ _ _ _ _ _ _ hEvInv' hm' hok => ?_⟩
  let psdb' := fromEvalBufs psdb0.colsPadBs eb'
  have hmCapEq : psd'.mCap = psd0.mCap := hPsdPt.2.2.2.2.2.2.2.2.1
  have hPsdWf' : psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb' ∧
      PsdActiveInv P psd' psdb' st0.sp.toNat := fun hne => by
    have hev := hEvInv' hne
    refine ⟨evalBufsWf_to_psd (hPsd0Hyp hne).1 (hPsd0Hyp hne).2.2.1
      (hmCapEq ▸ hev.1), evalActiveInv_to_psd hev⟩
  have hMemEq' := psdOptMem_eq_evalMem psdPtr psd' psdb'
    (fun hne => ⟨hmCapEq ▸ (hPsd0Hyp hne).1, hmCapEq ▸ (hPsdWf' hne).1⟩)
  have hToFrom : toEvalBufs psdb' = eb' := by cases eb'; rfl
  have hPadEq : psdPadFrame psdPtr psd' psdb'.colsPadBs =
      psdPadFrame psdPtr psd0 psdb0.colsPadBs := psdPadFrame_ptEq hPsdPt
  refine hQ ok st' sb' psd' psdb' m' hPt hpl hsp htc hcp hlc hmd
    hPhi hBeta hCnH hCnO hSa hSm hTa hTt hTu hTcl hTmm hTmc hTb hsbWf'
    (evalPtEq_to_psdPtEq hPsdPt) hact hosp hmEq hy2k hy2l hPsdWf'
    (by rw [hMemEq', hToFrom, hPadEq]; dsimp only [R'] at hm'; fperm hm')
    fun hT => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _, _, hnextLt, hnextLe, hscr, hf0, hf2, hnn2, hCb⟩ :=
    hok hT
  exact ⟨h1, h2, h3, h4, h5, h6, hnextLt, hnextLe, hscr, hf0, hf2, hnn2, hCb⟩

theorem l0c1_psd_finish_prune_wp (Γ : Env) :
    ∀ xs m Q X, l0c1PsdFinishPruneSpec xs m Q X →
      Func.wp Γ l0c1_psd_finish_prune_body xs m Q X := by
  rintro ⟨tolBit, stPtr, psdPtr, ⟨⟩⟩ mem Q X
    ⟨P, lam0, compId, st0, sb0, psd0, psdb0, extra, R, hm, hsbWf, hStrEq, hKLe, hM1, hMM,
      hplEq, hspPos, hspLe, hmdLe, htc0, hLcWrap, htolF, htolNN, hmuF, hmuNN,
      hValid, hTriple, hPsd0Hyp, hQ⟩
  refine eval_psd_finish_prune_wp Γ (tolBit, stPtr, psdPtr, ()) mem Q X ?_
  let R' : Mem 64 → Prop := psdPadFrame psdPtr psd0 psdb0.colsPadBs ⋆ R
  have hMemEq0 := psdOptMem_eq_evalMem psdPtr psd0 psdb0
    (fun hne => ⟨(hPsd0Hyp hne).1, (hPsd0Hyp hne).2.2.1⟩)
  refine ⟨P, lam0, compId, st0, sb0, psd0, toEvalBufs psdb0, extra, R',
    by rw [hMemEq0] at hm; dsimp only [R']; fperm hm,
    hsbWf, hStrEq, hKLe, hM1, hMM, hplEq, hspPos, hspLe, hmdLe, htc0, hLcWrap, htolF, htolNN,
    hmuF, hmuNN, hValid, hTriple,
    fun hne => psdActiveInv_to_eval (hPsd0Hyp hne).1 (hPsd0Hyp hne).2.1
      (hPsd0Hyp hne).2.2.1 (hPsd0Hyp hne).2.2.2,
    fun ok st' psd' m' hPt hpl htc hcp hPsdPt hosp hmEq hy2k hy2l hfo hnf hnp hm' _ hok => ?_⟩
  have hmCapEq : psd'.mCap = psd0.mCap := hPsdPt.2.2.2.2.2.2.2.2.1
  have hMemEq' := psdOptMem_eq_evalMem psdPtr psd' psdb0
    (fun hne => ⟨hmCapEq ▸ (hPsd0Hyp hne).1, hmCapEq ▸ (hPsd0Hyp hne).2.2.1⟩)
  have hPadEq : psdPadFrame psdPtr psd' psdb0.colsPadBs =
      psdPadFrame psdPtr psd0 psdb0.colsPadBs := psdPadFrame_ptEq hPsdPt
  have hFromTo : fromEvalBufs psdb0.colsPadBs (toEvalBufs psdb0) = psdb0 := by cases psdb0; rfl
  refine hQ ok st' psd' m' hPt hpl htc hcp (evalPtEq_to_psdPtEq hPsdPt)
    hosp hmEq hy2k hy2l hfo hnf hnp
    (by rw [hMemEq', hPadEq]; dsimp only [R'] at hm'; fperm hm')
    fun hT => ?_
  obtain ⟨h1, h2, h3, h5, h6⟩ := hok hT
  refine ⟨h1, h2, h3, h5, fun hne => ?_⟩
  have hInv := evalActiveInv_to_psd (pad := psdb0.colsPadBs) (h6 hne).2
  rwa [hFromTo] at hInv

end

#assert_std3 l0c1_coord_conj_hi_rho_wp
#assert_std3 l0c1_psd_fill_cj_wp
#assert_std3 l0c1_psd_finish_prune_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdEval
