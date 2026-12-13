/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepAst
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.TileColStep`: WP Proof for `l0c1_tile_col_step` (`<= std3`)

Verifies `l0c1_tile_col_step` (`bwen_l0_card_checker.h:585-677`):
1. Lazy `col_norm_ok[j]` cache population (`iv_norm2_sq_f64` + `f64_sqrt_hi` → `ColNormCacheOk`).
2. Batched 4-leaf AVX2 `v4f64` FMA dot loop (`l0c1_dot4_tile`) + scalar tail (`iv_dot_norm_f64`)
   with unified Cauchy-Schwarz enclosure `v_lo ≤ (X^T θ)_j ≤ v_hi`.
3. Per-leaf `l0c1_coord_conj_hi` update for `FIXED1`, SOS1 `MP_BASE + g`, and `UNDEC`
   (`COMP_DISTINCT` cluster-max vs standard sum), advancing `TileColScanInv` from `j` to `j + 1`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepAst

fc_unfold colStepStCells

private theorem col_step_post_v_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr jBV stPtr tBV tloV thiV vLo vHi : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf2 tf3 clg3 mmax3 mcnt3 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {mV : Mem 64}
    {JtNext : Cont []}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hTileLe : st0.tileCnt.toNat ≤ l0c1TileB) (hjLt : jBV.toNat < P.p)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hb16 : st0.tileCnt.toNat ≤ 16) (hStrGeP : P.p ≤ bwenAlign8 P.p) (hStrLt : bwenAlign8 P.p <
      2 ^ 30)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (htf3L : tf3.length = 128) (hclg3L : clg3.length = l0c1TileB * P.p)
    (hmmax3L : mmax3.length = l0c1TileB * 64) (hmcnt3L : mcnt3.length = l0c1TileB * 64)
    (htLt3 : tBV.toNat < st0.tileCnt.toNat) (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (ht1 : (tBV + 1).toNat = tBV.toNat + 1)
    (hNotF0 : sb0.tileAssignBs.getD (tBV.toNat * bwenAlign8 P.p + jBV.toNat) 0#8 ≠ 1#8)
    (hKeep4 : ∀ k < st0.tileCnt.toNat,
      tf3.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
      tf3.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
      tf3.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
      tf3.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64)
    (hKeepDots : ∀ k < 16, tf3.getD (112 + k) 0#64 = tf2.getD (112 + k) 0#64)
    (hLeaves3 : ∀ k < st0.tileCnt.toNat,
      TileColScanLeafInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.cardK.toNat
        (if k < tBV.toNat then jBV.toNat + 1 else jBV.toNat)
        { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                   tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } k)
    (hLeafCur : TileColScanLeafInv P (fun k =>
      f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.cardK.toNat
      jBV.toNat
      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } tBV.toNat)
    (hPackProb : ∀ m1, (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
      ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest) m1 ↔
      L0C1ProbMem probPtr ps pb m1)
    (hVEnc : f64IsFinite vLo = true → f64IsFinite vHi = true →
      let θt : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)
      f64ValRat vLo ≤ P.xtVec θt ⟨jBV.toNat, hjLt⟩ ∧ P.xtVec θt ⟨jBV.toNat, hjLt⟩ ≤ f64ValRat vHi)
    (hmV : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) mV)
    (hErrRet : ∀ (errC tlo' thi' : BitVec 64) (cnHi' : List (BitVec 64)) (cnOk' : List (BitVec 8))
      (tf' clg' mmax' mcnt' : List (BitVec 64)) (m' : Mem 64),
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
      tf'.length = 128 → clg'.length = l0c1TileB * P.p →
      mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
      (∀ k < st0.tileCnt.toNat,
        tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
        tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
        tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
        tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo' thi' ⋆
        array64 st0.pColNormHi cnHi' ⋆ array (t := i8) st0.pColNormOk cnOk' ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax' ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hJtNext : ∀ (tlo' thi' : BitVec 64) (tf' clg' mmax' mcnt' : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 st0.cert.err_code tlo' thi' ⋆
        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax' ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' →
      tf'.length = 128 → clg'.length = l0c1TileB * P.p →
      mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
      (∀ k < st0.tileCnt.toNat,
        tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
        tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
        tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
        tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
      (∀ k < 16, tf'.getD (112 + k) 0#64 = tf2.getD (112 + k) 0#64) →
      (∀ k < st0.tileCnt.toNat,
        TileColScanLeafInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
          st0.nComps.toNat
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
            st0.cardK.toNat
          (if k < (tBV + 1).toNat then jBV.toNat + 1 else jBV.toNat)
          { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf',
                     tileClGWs := clg', tileMpMaxWs := mmax', tileMpCntWs := mcnt' } k) →
      JtNext () m') :
    wp Γ Q X (colStepPostVSub probPtr lam0Ptr compPtr jBV stPtr ps.p st0.stride compDB st0.pTileF64
      tBV (JtNext, ()) vLo vHi) mV := by
  unfold colStepPostVSub
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let θt : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)
  sym =>
    fsteps_nogrp; fstep
    ftactic =>
      have hJeV : J () mV := by
        apply hJ () mV; sym => fsteps_nogrp; tactic =>
          exact (hErrRet 5#64 tloV thiV cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _ hcnHiL hcnOkL htf3L
            hclg3L hmmax3L hmcnt3L hKeep4 (by framecalc))
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hvLoF : f64IsFinite vLo = true :=
            (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvHiF : f64IsFinite vHi = true :=
            (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          obtain ⟨hLoLe, hHiGe⟩ := hVEnc hvLoF hvHiF
          let Rconj : Mem 64 → Prop :=
            Shield (colStepStCells stPtr st0 st0.cert.err_code tloV thiV) ⋆
            array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
            array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
            array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
            array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
            array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R
          refine head_wp_call (vs := (probPtr, jBV, vLo, vHi, ())) rfl
            (hConj (probPtr, jBV, vLo, vHi, ()) mV _ X
              ⟨ps, pb, P, Rconj, hjLt,
                by
                  have hmVc : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                      Shield (colStepStCells stPtr st0 st0.cert.err_code tloV thiV) ⋆
                      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
                      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
                      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) mV := hmV
                  have h1 : ((array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                      array64 ps.pX pb.xWs ⋆ RprobRest) ⋆ Rconj) mV := by
                    dsimp only [Rconj]; framecalc using hmVc
                  obtain ⟨m1, m2, rfl, hsp, hm1, hm2⟩ := sep_iff.mp h1
                  exact sep_iff.mpr ⟨m1, m2, rfl, hsp, (hPackProb m1).mp hm1, hm2⟩,
                hVal, fun cj hCjPost => ?_⟩)
          sym =>
            fstep; fstep; fstep; fstep
            · ftactic =>
                have hcjF : f64IsFinite cj = true :=
                  (f64IsFinite_iff_expMask cj).mpr (by assumption)
                have hCjBd : ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                    P.xtVec θt jF * z ≤ P.penCoord jF z + f64ValRat cj :=
                  fun z hlo hhi => (hCjPost hcjF).2.2 (P.xtVec θt jF) z hLoLe hHiGe hlo hhi
                fsplit_wp (col_step_ast_wp hAddLo hAddHi hSubHi
                  hRo hlam0L hcompL hsbWf hStrEq hTileLe hjLt hValid hlam0Fin
                  hPp hpM hp16k hb16 hStrGeP hStrLt hCompD hcnHiL hcnOkL
                  htf3L hclg3L hmmax3L hmcnt3L htLt3 ht16 ht16' ht1 hNotF0
                  hKeep4 hKeepDots hLeaves3 hLeafCur hcjF hCjBd hmV hErrRet hJtNext)
            · fsteps; tactic =>
                exact hErrRet 4#64 tloV thiV cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _
                  hcnHiL hcnOkL htf3L hclg3L hmmax3L hmcnt3L hKeep4 (by framecalc)

private theorem tcs_dot_norm_enc {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {jF : Fin P.p} {tN : Nat} {cnJ tauHi errHi dLo dHi : BitVec 64}
    (hVal : ValidatedL0C1Prob ps pb P) (hPn : ps.n.toNat = P.n)
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n + i.val) 0#64) = true)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) ≤ ratSq (f64ValRat tauHi))
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (herrFPos : 0 < ps.n.toNat → f64IsFinite errHi = true)
    (hposD : 0 < ps.n.toNat →
      ∀ ca cb nuHi denLo coeffHi etaN,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (ps.n.toNat : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((ps.n.toNat : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        f64ValRat dLo ≤ dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat =>
            f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat =>
            f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) ≤
          f64ValRat dHi) :
    f64ValRat dLo ≤ P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ≤ f64ValRat dHi := by
  have hn1 := hVal.hn1
  have herrF : f64IsFinite errHi = true := herrFPos (by omega)
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  let θt : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)
  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
      let aV : RVec n' := fun i =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)
      let bV : RVec n' := fun i =>
        f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)
      normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
      dot aV bV = P.xtVec θt jF := by
    intro n' hnE; subst hnE
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) = P.col jF :=
      funext fun i => by rw [col_take_getD i.isLt, hVal.hxVal i jF (hxJFin i)]; rfl
    have hbE : (fun i : Fin P.n =>
        f64ValRat (((sb0.tileThetaWs.drop (tN * P.n)).take P.n).getD i.val 0#64)) = θt :=
      funext fun i => by rw [col_take_getD i.isLt]
    dsimp only; rw [hxE, hbE]; exact ⟨hcnJNorm, htauNorm, rfl⟩
  obtain ⟨hcaN', hcbN', hdotE⟩ := hfn ps.n.toNat hPn
  have hres := hposD (by omega) cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
    hcnJNN htau0 hcaN' hcbN' (by rw [hPn]; exact hnu) hden hdenP hcoeff
    (by rw [hPn]; exact heta) (herrBd herrF)
  rwa [hdotE] at hres

private theorem tcs_dot4_batch_slot_ok {P : UnifiedProb} {pb : L0C1ProbBufs} {sb0 : L0C1Bufs}
    {n' t0 t : Nat} {jF : Fin P.p} {out' : List (BitVec 64)}
    (hPn : n' = P.n) (htLo : t0 ≤ t) (htHi : t < t0 + 4)
    (hDot4Post : ∀ k : Fin 4, f64IsFinite (out'.getD k.val 0#64) = true →
      (∀ i : Fin n',
        f64IsFinite (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite ((match k.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64) = true) ∧
      ∀ ca cb nuHi denLo coeffHi etaN errHi : BitVec 64,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin n' =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin n' => f64ValRat ((match k.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (n' : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((n' : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        Rat.abs (f64ValRat (out'.getD k.val 0#64) -
          dot (fun i : Fin n' =>
              f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
            (fun i : Fin n' => f64ValRat ((match k.val with
              | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
              | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
              | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
              | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64))) ≤
          f64ValRat errHi) :
    Dot4SlotOk P pb sb0 jF t (out'.getD (t - t0) 0#64) := by
  let k4 : Fin 4 := ⟨t - t0, by omega⟩
  dsimp only [Dot4SlotOk]
  intro hsF ca cb nuHi denLo coeffHi etaN errHi hca0 hcb0 hcaN hcbN hnu hden hdenP hco heta herr
  have hpost := (hDot4Post k4 hsF).2 ca cb nuHi denLo coeffHi etaN errHi hca0 hcb0
  have hfn : ∀ (m : Nat) (hm : m = P.n),
      (normSq (fun i : Fin m =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
        ratSq (f64ValRat ca) →
       normSq (fun i : Fin m => f64ValRat ((match k4.val with
          | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
          | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
          | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
          | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) ≤
        ratSq (f64ValRat cb) →
       Rat.abs (f64ValRat (out'.getD k4.val 0#64) -
         dot (fun i : Fin m =>
             f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
           (fun i : Fin m => f64ValRat ((match k4.val with
             | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
             | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
             | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
             | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64))) ≤
         f64ValRat errHi) →
      Rat.abs (f64ValRat (out'.getD k4.val 0#64) -
        dot (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64))
          (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64))) ≤
        f64ValRat errHi := by
    intro m hm; subst hm; intro hUse
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) =
        (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) :=
      funext fun i => by rw [col_take_getD i.isLt]
    have hk4Eq : k4.val = t - t0 := rfl
    have hbE : (fun i : Fin P.n => f64ValRat ((match k4.val with
        | 0 => (sb0.tileThetaWs.drop (t0 * P.n)).take P.n
        | 1 => (sb0.tileThetaWs.drop ((t0 + 1) * P.n)).take P.n
        | 2 => (sb0.tileThetaWs.drop ((t0 + 2) * P.n)).take P.n
        | _ => (sb0.tileThetaWs.drop ((t0 + 3) * P.n)).take P.n).getD i.val 0#64)) =
        (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)) := by
      funext i
      have hd : k4.val = 0 ∨ k4.val = 1 ∨ k4.val = 2 ∨ k4.val = 3 := by omega
      rcases hd with h | h | h | h
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 by omega]
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 + 1 by omega]
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 + 2 by omega]
      · simp only [h]; rw [col_take_getD i.isLt, show t = t0 + 3 by omega]
    rw [hxE, hbE] at hUse; exact hUse hcaN hcbN
  exact hfn n' hPn fun h1 h2 =>
    hpost h1 h2 (by rw [hPn]; exact hnu) hden hdenP hco (by rw [hPn]; exact heta) herr

private theorem tcs_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {cnHi : List (BitVec 64)} {cnOk : List (BitVec 8)}
    {tf clg mmax mcnt : List (BitVec 64)}
    (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p) (h3 : tf.length = 128)
    (h4 : clg.length = l0c1TileB * p) (h5 : mmax.length = l0c1TileB * 64)
    (h6 : mcnt.length = l0c1TileB * 64) :
    L0C1BufsWf n p M maxD
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                 tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, h3, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
    h4, h5, h6, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem tcs_inactive_leaves {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {nC : Nat} {compId : Fin P.p → Nat} {K jN tN tileCnt stride : Nat}
    {sbCur : L0C1Bufs} {actMask : BitVec 64} {tBV : BitVec 64}
    (hjLt : jN < P.p) (htLt3 : tN < tileCnt) (hStrEq : stride = bwenAlign8 P.p)
    (ht1 : (tBV + 1).toNat = tN + 1) (htEq : tBV.toNat = tN)
    (hActMask : ∀ t < tileCnt, ((actMask >>> t) &&& 1#64) = 1#64 ↔
      sbCur.tileAssignBs.getD (t * stride + jN) 0#8 ≠ 1#8)
    (h0 : ((actMask >>> tBV.toNat) &&& 1#64) = 0#64)
    (hLeaves3 : ∀ k < tileCnt, TileColScanLeafInv P lam0 flags nC compId K
      (if k < tN then jN + 1 else jN) sbCur k) :
    ∀ k < tileCnt, TileColScanLeafInv P lam0 flags nC compId K
      (if k < (tBV + 1).toNat then jN + 1 else jN) sbCur k := by
  have hLeafCur : TileColScanLeafInv P lam0 flags nC compId K jN sbCur tN := by
    have h := hLeaves3 tN htLt3; simp [Nat.lt_irrefl] at h; exact h
  have hf0 : sbCur.tileAssignBs.getD (tN * bwenAlign8 P.p + jN) 0#8 = 1#8 := by
    refine Classical.byContradiction fun hne => ?_
    have h1 := (hActMask tN htLt3).mpr (by rwa [hStrEq])
    rw [← htEq, h0] at h1; exact absurd h1 (by decide)
  intro k hk
  by_cases hkt : k = tN
  · subst hkt; simp only [ht1, Nat.lt_succ_self, ↓reduceIte]
    exact tileColScanLeafInv_skip_fixed0 hjLt hLeafCur hf0
  · have hiff : (k < (tBV + 1).toNat) ↔ (k < tN) := by rw [ht1]; omega
    simp only [hiff]; exact hLeaves3 k hk

private theorem tcs_dot4_v_enc {P : UnifiedProb} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {jF : Fin P.p} {tN : Nat}
    {cnJ tauHi errHi sBit vLo vHi : BitVec 64}
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) = P.col jF)
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) ≤ ratSq (f64ValRat tauHi))
    (hSlot : Dot4SlotOk P pb sb0 jF tN sBit)
    (hsF : f64IsFinite sBit = true) (herrF : f64IsFinite errHi = true)
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (hVLo : f64IsFinite vLo = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat vLo ≤ f64ValRat sBit - f64ValRat errHi)
    (hVHi : f64IsFinite vHi = true → f64IsFinite sBit = true ∧ f64IsFinite errHi = true ∧
      f64ValRat sBit + f64ValRat errHi ≤ f64ValRat vHi)
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true) :
    f64ValRat vLo ≤ P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tN * P.n + i.val) 0#64)) jF ≤ f64ValRat vHi := by
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  have habs := hSlot hsF cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN errHi
    hcnJNN htau0 (by rw [hxVecEq]; exact hcnJNorm) htauNorm
    hnu hden hdenP hcoeff heta (herrBd herrF)
  rw [hxVecEq] at habs
  obtain ⟨_, _, hloLe⟩ := hVLo hvLoF
  obtain ⟨_, _, hhiGe⟩ := hVHi hvHiF
  have habs2 := rat_abs_sub_le habs
  exact ⟨Rat.le_trans hloLe habs2.1, Rat.le_trans habs2.2 hhiGe⟩

private theorem tcs_pack_prob {probPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {m0 : Mem 64} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
      Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)) m0 ↔
    L0C1ProbMem probPtr ps pb m0 := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords Shield
  constructor <;> (intro h; exact sep_cast h (by ac_rfl))

private theorem tcs_pack_all {probPtr stPtr errC tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi : List (BitVec 64)} {cnOk : List (BitVec 8)} {tf clg mmax mcnt : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
      Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
      colStepStCells stPtr st0 errC tlo thi ⋆
      array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
      array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
      array64 st0.pTileMpCnt mcnt ⋆
      Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆ R) m') :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } ⋆ R) m' := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
  rw [← l0c1StMem_join_colStep stPtr st0 errC tlo thi]
  unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)

private abbrev tcsMem (probPtr stPtr errC tlo thi : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHi tf clg mmax mcnt : List (BitVec 64)) (cnOk : List (BitVec 8))
    (RprobRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
    colStepStCells stPtr st0 errC tlo thi ⋆
    array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
    array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
    array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R

private theorem tile_col_step_phase3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr jBV actMask stPtr tlo1 thi1 tailStart : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf2 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hTileLe : st0.tileCnt.toNat ≤ l0c1TileB) (_hKLe : st0.cardK.toNat ≤ P.p)
    (hjLt : jBV.toNat < P.p) (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (_hNodeWf : ∀ t < st0.tileCnt.toNat,
      L0C1NodeWf st0.flags
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        (decodeL0C1Node P.p st0.stride.toNat sb0.tileAssignBs (sb0.tileU64Ws.drop 16) t))
    (hTau0 : ∀ t < st0.tileCnt.toNat,
      let θ : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)
      ∃ tau_hi : BitVec 64,
        f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
        normSq θ ≤ ratSq (f64ValRat tau_hi) ∧
        f64ValRat st0.nCoeffHi * f64ValRat tau_hi ≤ f64ValRat (sb0.tileF64Ws.getD (48 + t) 0#64))
    (hActMask : ∀ t < st0.tileCnt.toNat,
      (((actMask >>> t) &&& 1#64) = 1#64) ↔
        sb0.tileAssignBs.getD (t * st0.stride.toNat + jBV.toNat) 0#8 ≠ 1#8)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP)
    (hxL : pb.xWs.length = P.n * P.p) (_hlpL : pb.lpWs.length = P.p)
    (_hlnL : pb.lnWs.length = P.p) (_hrhoL : pb.rhoWs.length = P.p)
    (_hloL : pb.loWs.length = P.p) (_hhiL : pb.hiWs.length = P.p)
    (hn1M : P.n ≤ 1048576) (hp16k : P.p ≤ 16384) (hb16 : st0.tileCnt.toNat ≤ 16)
    (hPtSelf : L0C1PtEq st0 st0) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hStrGeP : P.p ≤ bwenAlign8 P.p) (hStrLt : bwenAlign8 P.p < 2 ^ 30)
    (hXColSplit : array64 ps.pX pb.xWs =
      (array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆
        (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
         array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
           (pb.xWs.drop (jBV.toNat * P.n + P.n)))))
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (hCn1 : ColNormCacheOk P pb cnHi1 cnOk1)
    (_hcnJF : f64IsFinite (cnHi1.getD jBV.toNat 0#64) = true)
    (hcnJNN : 0 ≤ f64ValRat (cnHi1.getD jBV.toNat 0#64))
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true)
    (hcnJNorm : normSq (P.col ⟨jBV.toNat, hjLt⟩) ≤ ratSq (f64ValRat (cnHi1.getD jBV.toNat 0#64)))
    (hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64)) =
      P.col ⟨jBV.toNat, hjLt⟩)
    (hm2 : tcsMem probPtr stPtr st0.cert.err_code tlo1 thi1 ps pb st0 sb0
      cnHi1 tf2 sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs cnOk1 RprobRest RsbSh R m2)
    (htf2L : tf2.length = 128) (_ht0Le : tailStart.toNat ≤ st0.tileCnt.toNat)
    (hDotsOk : ∀ t < tailStart.toNat, (((actMask >>> t) &&& 1#64) = 1#64) →
      Dot4SlotOk P pb sb0 ⟨jBV.toNat, hjLt⟩ t (tf2.getD (112 + t) 0#64))
    (hKeep4_init : ∀ t < st0.tileCnt.toNat,
      tf2.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
      tf2.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
      tf2.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
      tf2.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64)
    (hLeafInit : ∀ k < st0.tileCnt.toNat,
      TileColScanLeafInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.cardK.toNat jBV.toNat
        { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf2 } k)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hPackAll : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8))
      (tf clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo thi ⋆
        array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
        array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
        array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } ⋆ R) m')
    (hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8)) (tf clg mmax mcnt :
      List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt })
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8))
      (tf clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      (∀ t < st0.tileCnt.toNat,
        tf.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
        tf.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
        tf.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
        tf.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo thi ⋆
        array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
        array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
        array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.curPos = st0.curPos → st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs →
      sb'.stackMmWs = sb0.stackMmWs → sb'.tileAssignBs = sb0.tileAssignBs →
      sb'.tileThetaWs = sb0.tileThetaWs → sb'.tileU64Ws = sb0.tileU64Ws →
      (∀ t < st0.tileCnt.toNat,
        sb'.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
        sb'.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
        sb'.tileF64Ws.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
        sb'.tileF64Ws.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64) →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        TileColScanInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
          st0.tileCnt.toNat (jBV.toNat + 1) sb') →
      Q (ok, ()) m') :
    wp Γ Q X (colStepPhase3Sub probPtr lam0Ptr compPtr jBV actMask stPtr
      st0.tileCnt ps.n ps.p st0.stride compDB st0.pTileF64 (ps.pX + jBV * ps.n * 8#64)
      (cnHi1.getD jBV.toNat 0#64) tailStart) m2 := by
  unfold colStepPhase3Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  let cnJ := cnHi1.getD jBV.toNat 0#64
  have hxColL : xCol.length = P.n := col_take_len hxL hjLt
  refine wp_loop_inv (ts := [i64])
    (fun (tBV, ()) m3 =>
      ∃ (tlo3 thi3 : BitVec 64) (tf3 clg3 mmax3 mcnt3 : List (BitVec 64)),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
          colStepStCells stPtr st0 st0.cert.err_code tlo3 thi3 ⋆
          array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
          array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
          array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
          array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) m3 ∧
        tf3.length = 128 ∧ clg3.length = l0c1TileB * P.p ∧
        mmax3.length = l0c1TileB * 64 ∧ mcnt3.length = l0c1TileB * 64 ∧
        tBV.toNat ≤ st0.tileCnt.toNat ∧
        (∀ k < st0.tileCnt.toNat,
          tf3.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
          tf3.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
          tf3.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
          tf3.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) ∧
        (∀ k < 16, tf3.getD (112 + k) 0#64 = tf2.getD (112 + k) 0#64) ∧
        ∀ k < st0.tileCnt.toNat,
          TileColScanLeafInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
            (if k < tBV.toNat then jBV.toNat + 1 else jBV.toNat)
            { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                       tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } k)
    (fun (tBV, ()) _ => st0.tileCnt.toNat - tBV.toNat)
    (fun J3 hJ3 => by
      sym => fsteps; tactic =>
        exact ⟨tlo1, thi1, tf2, sb0.tileClGWs, sb0.tileMpMaxWs, sb0.tileMpCntWs, hm2,
          htf2L, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by omega, hKeep4_init,
          fun _ _ => rfl, fun k hk => by simp; exact hLeafInit k hk⟩)
    (fun J3 (tBV, ()) m3 ⟨tlo3, thi3, tf3, clg3, mmax3, mcnt3, hm3, htf3L, hclg3L,
      hmmax3L, hmcnt3L, htLe3, hKeep4, hKeepDots, hLeaves3⟩ ih3 => ?_)
  by_cases htDone3 : st0.tileCnt.toNat ≤ tBV.toNat
  · -- Exit Phase 3 (`t == b_cnt`): return `true`!
    have htEq3 : tBV.toNat = st0.tileCnt.toNat := by omega
    sym => fsteps_nogrp; tactic =>
      refine hQ true
        { st0 with cert := { st0.cert with tmp_lo := tlo3, tmp_hi := thi3 } }
        { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                   tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 }
        m3 hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hKeep4
        (hMkWf cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 hcnHiL hcnOkL htf3L hclg3L hmmax3L hmcnt3L)
        (hPackAll st0.cert.err_code tlo3 thi3 cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 m3 hm3)
        fun _ => ⟨hCn1, fun k hk => by
          have h := hLeaves3 k hk; rw [htEq3] at h; simp [hk] at h; exact h⟩
  · -- Body of Phase 3 (`t < b_cnt`)
    have htLt3 : tBV.toNat < st0.tileCnt.toNat := by omega
    have ht16 : tBV.toNat < l0c1TileB := by omega
    have ht16' : tBV.toNat < 16 := by omega
    have ht1 := bv64_add1_toNat tBV (by omega)
    have hRo3 := dualRo_lift (m := m3)
      (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 st0.cert.err_code tlo3 thi3 ⋆
        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
        array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
        array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh)
      (by framecalc) hRo
    obtain ⟨⟨Rl3, hRl3⟩, hComp3⟩ := hRo3
    let sbCur3 : L0C1Bufs :=
      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 }
    have hLeafCur : TileColScanLeafInv P lam0 st0.flags st0.nComps.toNat compId
        st0.cardK.toNat jBV.toNat sbCur3 tBV.toNat := by
      have h := hLeaves3 tBV.toNat htLt3; simp [Nat.lt_irrefl] at h; exact h
    sym =>
      fsteps_nogrp; fstep
      ftactic =>
        have hJtNext : ∀ (tlo' thi' : BitVec 64) (tf' clg' mmax' mcnt' : List (BitVec 64))
            (m' : Mem 64),
            tcsMem probPtr stPtr st0.cert.err_code tlo' thi' ps pb st0 sb0
              cnHi1 tf' clg' mmax' mcnt' cnOk1 RprobRest RsbSh R m' →
            tf'.length = 128 → clg'.length = l0c1TileB * P.p →
            mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
            (∀ k < st0.tileCnt.toNat,
              tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
              tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
              tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
              tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
            (∀ k < 16, tf'.getD (112 + k) 0#64 = tf2.getD (112 + k) 0#64) →
            (∀ k < st0.tileCnt.toNat,
              TileColScanLeafInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
                (if k < (tBV + 1).toNat then jBV.toNat + 1 else jBV.toNat)
                { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf',
                           tileClGWs := clg', tileMpMaxWs := mmax', tileMpCntWs := mcnt' } k) →
            J () m' := by
          intro tlo' thi' tf' clg' mmax' mcnt' m' hm' htfL' hclgL' hmmaxL' hmcntL' hK4' hKD' hLv'
          apply hJ () m'
          sym =>
            fsteps_nogrp
            · tactic => rw [ht1]; omega
            · tactic =>
                exact ⟨tlo', thi', tf', clg', mmax', mcnt', hm', htfL', hclgL', hmmaxL', hmcntL',
                  by rw [ht1]; omega, hK4', hKD', hLv'⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- Active leaf: `((act_mask >> t) & 1) != 0`!
            fcall hMulHi; rename_i prodErr hProdErr
            fsteps_nogrp
            fcall hAddHi; rename_i errHi hErrHi
            fsteps_nogrp
            ftactic =>
              have hAct1 : ((actMask >>> tBV.toNat) &&& 1#64) = 1#64 :=
                bit_test_ne_zero_iff.mp (by assumption)
              have hNotF0 : sb0.tileAssignBs.getD (tBV.toNat * bwenAlign8 P.p + jBV.toNat) 0#8 ≠
                1#8 :=
                by rw [← hStrEq]; exact (hActMask tBV.toNat htLt3).mp hAct1
              let θt : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n +
                i.val) 0#64)
              have hDotXt : dot (P.col jF) θt = P.xtVec θt jF := rfl
              obtain ⟨tauHi, htauF, htau0, htauNorm, htauCt⟩ := hTau0 tBV.toNat htLt3
              rw [← (hKeep4 tBV.toNat htLt3).2.2.2] at htauCt
              have hctEq : tf3[tBV.toNat + 48]'(by omega) =
                  tf3.getD (48 + tBV.toNat) 0#64 :=
                getElem_eq_getD tf3 0#64 (by omega) (by omega)
              have herrBd : f64IsFinite errHi = true →
                  f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
                    f64ValRat errHi := by
                intro herrF
                obtain ⟨hprodF, _, haddLe⟩ := hErrHi herrF
                obtain ⟨_, _, hmulLe⟩ := hProdErr hprodF
                rw [hctEq] at hmulLe
                exact cs_err_hi_bound hcnJNN htauCt hmulLe haddLe
              -- Join `(v_lo, v_hi)` from `t < tail_start` (`dot4`) vs `t >= tail_start`
              -- (`iv_dot_norm_f64`)!
              refine wp_join_group_eb (ts := [f64, f64])
                (fun (vLo, vHi, ()) mV =>
                  ∃ tloV thiV : BitVec 64,
                    tcsMem probPtr stPtr st0.cert.err_code tloV thiV ps pb st0 sb0
                      cnHi1 tf3 clg3 mmax3 mcnt3 cnOk1 RprobRest RsbSh R mV ∧
                    (f64IsFinite vLo = true → f64IsFinite vHi = true →
                      f64ValRat vLo ≤ P.xtVec θt jF ∧ P.xtVec θt jF ≤ f64ValRat vHi))
                (fun Jv hJv => ?_)
                (fun _ (vLo, vHi, ()) mV ⟨tloV, thiV, hmV, hVEnc⟩ => ?_)
              · -- Branches of `t < tail_start` vs `t >= tail_start`
                sym =>
                  fsteps_nogrp
                  · -- `t < tail_start`: use cached `s = tf3[112 + t]` from `l0c1_dot4_tile`!
                    fstep; ftactic =>
                      have hJe : J () m3 := by
                        apply hJ () m3; sym => fsteps_nogrp; tactic =>
                          exact hErrRet 5#64 tlo3 thi3 cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _ hcnHiL
                            hcnOkL htf3L hclg3L hmmax3L hmcnt3L hKeep4 (by framecalc)
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        fcall hSubLo; rename_i vLo hVLo
                        fcall hAddHi; rename_i vHi hVHi
                        fsteps
                        tactic =>
                          refine ⟨tlo3, thi3, hm3, fun hvLoF hvHiF => ?_⟩
                          have hsEq : tf3[tBV.toNat + 112]'(by omega) = tf3.getD (112 +
                            tBV.toNat) 0#64 :=
                            getElem_eq_getD tf3 0#64 (by omega) (by omega)
                          have hsF : f64IsFinite (tf3.getD (112 + tBV.toNat) 0#64) = true := by
                            rw [← hsEq]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                          have herrF : f64IsFinite errHi = true :=
                            (f64IsFinite_iff_expMask errHi).mpr (by assumption)
                          have hSlot := hDotsOk tBV.toNat (by omega) hAct1
                          rw [← hKeepDots tBV.toNat ht16] at hSlot
                          rw [hsEq] at hVLo hVHi
                          exact tcs_dot4_v_enc hCs hcnJNN hcnJNorm hxVecEq htau0 htauNorm
                            hSlot hsF herrF herrBd hVLo hVHi hvLoF hvHiF
                  ·
                    -- `t >= tail_start`: call `iv_dot_norm_f64(xj, tile_theta + t*n, n, err_hi,
                    -- &tmp_lo, &tmp_hi)`!
                    ftactic =>
                      have hthRowSplit := array64_row_split_16 (base := st0.pTileTheta)
                        hsbWf.2.2.2.2.2.2.2.2.1 ht16 hPn hnM
                      let thRow := (sb0.tileThetaWs.drop (tBV.toNat * P.n)).take P.n
                      have hthRowL : thRow.length = P.n := by
                        simp only [thRow, List.length_take, List.length_drop,
                          hsbWf.2.2.2.2.2.2.2.2.1]
                        have h1 : tBV.toNat * P.n + P.n = (tBV.toNat + 1) * P.n :=
                          (Nat.succ_mul _ _).symm
                        have h2 : (tBV.toNat + 1) * P.n ≤ l0c1TileB * P.n :=
                          Nat.mul_le_mul_right P.n ht16
                        omega
                      let RdotN : Mem 64 → Prop :=
                        array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg,
                          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                        colStepStNoTmp stPtr st0 st0.cert.err_code ⋆
                        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
                        array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
                        array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R
                      refine head_wp_call
                        (vs := (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + tBV * ps.n * 8#64,
                          ps.n, errHi, stPtr + 40#64, stPtr + 48#64, ())) rfl
                        (hDotNorm (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + tBV * ps.n * 8#64,
                          ps.n, errHi, stPtr + 40#64, stPtr + 48#64, ()) m3 _ X
                          ⟨xCol, thRow, tlo3, thi3, RdotN,
                            by
                              have hm3c : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                ps.pLamPos, ps.pLamNeg,
                                    ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                                  colStepStCells stPtr st0 st0.cert.err_code tlo3 thi3 ⋆
                                  array64 st0.pColNormHi cnHi1 ⋆
                                    array (t := i8) st0.pColNormOk cnOk1 ⋆
                                  array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                                  array64 st0.pTileTheta sb0.tileThetaWs ⋆
                                    array64 st0.pTileF64 tf3 ⋆
                                  array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
                                  array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) m3 := hm3
                              rw [colStepStCells_split_tmp] at hm3c; dsimp only [RdotN];
                              framecalc using hm3c,
                            fun mR hmR => ⟨by
                              dsimp only [RdotN] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                              exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                ps.pLamPos, ps.pLamNeg,
                                  ps.pRho, ps.pLo, ps.pHi] ⋆
                                (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                                 array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                                   (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ RprobRest ⋆
                                colStepStNoTmp stPtr st0 st0.cert.err_code ⋆
                                array64 st0.pColNormHi cnHi1 ⋆
                                  array (t := i8) st0.pColNormOk cnOk1 ⋆
                                array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                                array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
                                array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
                                array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R, by framecalc using hmR⟩,
                              by
                              dsimp only [RdotN] at hmR; rw [hthRowSplit] at hmR; dsimp only [thRow]
                              exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                ps.pLamPos, ps.pLamNeg,
                                  ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                                colStepStNoTmp stPtr st0 st0.cert.err_code ⋆
                                array64 st0.pColNormHi cnHi1 ⋆
                                  array (t := i8) st0.pColNormOk cnOk1 ⋆
                                array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                                (array64 st0.pTileTheta (sb0.tileThetaWs.take (tBV.toNat * P.n)) ⋆
                                 array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (tBV.toNat * P.n +
                                   P.n)))
                                   (sb0.tileThetaWs.drop (tBV.toNat * P.n + P.n))) ⋆
                                array64 st0.pTileF64 tf3 ⋆ array64 st0.pTileClG clg3 ⋆
                                array64 st0.pTileMpMax mmax3 ⋆ array64 st0.pTileMpCnt mcnt3 ⋆
                                  RsbSh ⋆ R,
                                by framecalc using hmR⟩⟩,
                            by omega, by omega, by unfold bwenMaxDim at hnM; omega,
                            fun okD dLo dHi mD hmD hokD => ?_⟩)
                      have hmD' : tcsMem probPtr stPtr st0.cert.err_code dLo dHi ps pb st0 sb0
                          cnHi1 tf3 clg3 mmax3 mcnt3 cnOk1 RprobRest RsbSh R mD := by
                        dsimp only [tcsMem, RdotN] at hmD ⊢; rw [colStepStCells_split_tmp]
                        framecalc using hmD
                      clear hmD
                      cases okD
                      · sym => fsteps; tactic =>
                          exact hErrRet 5#64 dLo dHi cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _
                            hcnHiL hcnOkL htf3L hclg3L hmmax3L hmcnt3L hKeep4 (by framecalc)
                      obtain ⟨_, _, _, _, hposD, herrFPos⟩ := hokD rfl
                      sym =>
                        fsteps
                        tactic =>
                          exact ⟨dLo, dHi, hmD', fun _ _ =>
                            tcs_dot_norm_enc hVal hPn hxJFin hCs hcnJNN hcnJNorm htau0 htauNorm
                              herrBd herrFPos hposD⟩
              -- Join after `(vLo, vHi)`: delegate to `col_step_post_v_wp`!
              fsplit_wp (col_step_post_v_wp hAddLo hAddHi hSubHi hConj
                hRo hVal hlam0L hcompL hsbWf hStrEq hTileLe hjLt hValid hlam0Fin
                hPp hpM hp16k hb16 hStrGeP hStrLt hCompD hcnHiL hcnOkL
                htf3L hclg3L hmmax3L hmcnt3L htLt3 ht16 ht16' ht1 hNotF0
                hKeep4 hKeepDots hLeaves3 hLeafCur hPackProb hVEnc hmV hErrRet hJtNext)
          · -- Inactive leaf (`((act_mask >> t) & 1) == 0`): `ast == FIXED0`, skip!
            tactic =>
              have h0 : ((actMask >>> tBV.toNat) &&& 1#64) = 0#64 := by assumption
              exact hJtNext tlo3 thi3 tf3 clg3 mmax3 mcnt3 m3 hm3 htf3L hclg3L hmmax3L hmcnt3L
                hKeep4 hKeepDots (tcs_inactive_leaves hjLt htLt3 hStrEq ht1 rfl hActMask h0
                  hLeaves3)

public section

theorem l0c1_tile_col_step_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    (hDot4 : Γ.Has "l0c1_dot4_tile" l0c1Dot4TileSpec) :
    ∀ xs m Q X, l0c1TileColStepSpec xs m Q X →
      Func.wp Γ l0c1_tile_col_step_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, jBV, actMask, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL, hsbWf, hStrEq,
     hTileLe, hKLe, hjLt, hCs, hCn0, ⟨hValid, hlam0Fin, hNodeWf, hScan0, hTau0, hActMask⟩, hQ⟩
  unfold Func.wp l0c1_tile_col_step_body
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hPn := hVal.hn; have hPp := hVal.hp
  have hn1 := hVal.hn1; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hxL := hVal.hxL; have hlpL := hVal.hlpL; have hlnL := hVal.hlnL
  have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hb16 : st0.tileCnt.toNat ≤ 16 := by unfold l0c1TileB at hTileLe; exact hTileLe
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hStrLt : bwenAlign8 P.p < 2 ^ 30 := by unfold bwenAlign8 l0c1MaxP at *; omega
  have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
  let RprobRest : Mem 64 → Prop :=
    Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0 := fun _ => tcs_pack_prob
  have hPackAll : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8))
      (tf clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      tcsMem probPtr stPtr errC tlo thi ps pb st0 sb0 cnHi tf clg mmax mcnt cnOk RprobRest RsbSh R
        m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                     tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } ⋆ R) m' :=
    fun _ _ _ _ _ _ _ _ _ _ hm' => tcs_pack_all hm'
  have hMkWf : ∀ (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8))
      (tf clg mmax mcnt : List (BitVec 64)),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } :=
    fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => tcs_mk_wf hsbWf h1 h2 h3 h4 h5 h6
  have hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8))
      (tf clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      (∀ t < st0.tileCnt.toNat,
        tf.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
        tf.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
        tf.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
        tf.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo thi ⋆
        array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
        array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
        array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro errC tlo thi cnHi cnOk tf clg mmax mcnt m' h1 h2 h3 h4 h5 h6 hKeep hm'
    exact hQ false
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf,
                 tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt }
      m' hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hKeep
      (hMkWf cnHi cnOk tf clg mmax mcnt h1 h2 h3 h4 h5 h6)
      (hPackAll errC tlo thi cnHi cnOk tf clg mmax mcnt m' hm') (fun h => nomatch h)
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_colStep] at hm
    dsimp only [RprobRest, RsbSh]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hm
  have hcnHi0L : sb0.colNormHiWs.length = P.p := hsbWf.2.2.2.1
  have hcnOk0L : sb0.colNormOkBs.length = bwenAlign8 P.p := hsbWf.2.2.2.2.1
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have htf0L : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  have hclg0L : sb0.tileClGWs.length = l0c1TileB * P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
  have hmmax0L : sb0.tileMpMaxWs.length = 1024 := by rw [hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hmcnt0L : sb0.tileMpCntWs.length = 1024 := by rw [hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  -- Phase 1: lazy `col_norm_ok[j]` check & join!
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group_eb (ts := [])
        (fun () m1 =>
          ∃ (tlo1 thi1 : BitVec 64) (cnHi1 : List (BitVec 64)) (cnOk1 : List (BitVec 8)),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
              colStepStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
              array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
              array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
              array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
              array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
              array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) m1 ∧
            cnHi1.length = P.p ∧ cnOk1.length = bwenAlign8 P.p ∧
            ColNormCacheOk P pb cnHi1 cnOk1 ∧ cnOk1.getD jBV.toNat 0#8 ≠ 0#8)
        (fun Jcn hJcn => ?_)
        (fun _ () m1 ⟨tlo1, thi1, cnHi1, cnOk1, hm1, hcnHiL, hcnOkL, hCn1, hOkJ⟩ => ?_)
      · -- Phase 1 branches: `col_norm_ok[j] == 0` vs `!= 0`
        sym =>
          fsteps_nogrp
          · -- `col_norm_ok[j] == 0`: call `iv_norm2_sq_f64(xj, n, &tmp_lo, &tmp_hi)`
            ftactic =>
              let Rnorm : Mem 64 → Prop :=
                array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi] ⋆
                (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                 array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                   (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ RprobRest ⋆
                cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
                cell64 (stPtr + 112#64) st0.pTileAssign ⋆ cell64 (stPtr + 120#64) st0.pTileTheta ⋆
                cell64 (stPtr + 128#64) st0.pTileF64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
                cell64 (stPtr + 256#64) st0.tileCnt ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                colStepStShield stPtr st0 ⋆
                array64 st0.pColNormHi sb0.colNormHiWs ⋆
                  array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
                array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
                array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R
              have hmNormPre : (cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆
                  cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
                  array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ Rnorm) mem := by
                rw [hXColSplit] at hmU; dsimp only [xCol, Rnorm]
                exact sep_cast hmU (by ac_rfl)
              refine head_wp_call
                (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
                (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mem _ X
                  ⟨xCol, st0.cert.tmp_lo, st0.cert.tmp_hi, Rnorm, hmNormPre,
                    by omega, by unfold bwenMaxDim at hnM; omega,
                    fun okN nLo nHi mN hmN hokN => ?_⟩)
              have hmN' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                  colStepStCells stPtr st0 st0.cert.err_code nLo nHi ⋆
                  array64 st0.pColNormHi sb0.colNormHiWs ⋆
                    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
                  array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                  array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
                  array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                  array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) mN := by
                dsimp only [Rnorm, xCol] at hmN; rw [hXColSplit]; dsimp only [colStepStCells]
                exact sep_cast hmN (by ac_rfl)
              clear hmN hmNormPre
              cases okN
              · sym => fsteps; tactic =>
                  exact hErrRet 1#64 nLo nHi sb0.colNormHiWs sb0.colNormOkBs sb0.tileF64Ws
                    sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs _ hsbWf.2.2.2.1 hsbWf.2.2.2.2.1
                    hsbWf.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
                    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (by framecalc)
              obtain ⟨_, hnHiF, _, hxColFin, _, hNormGe⟩ := hokN rfl
              sym =>
                fsteps_nogrp
                fcall hSqrtHi; rename_i cnHi hCnHi
                fsteps_nogrp
                · tactic =>
                    have hcnF : f64IsFinite cnHi = true :=
                      (f64IsFinite_iff_expMask cnHi).mpr (by assumption)
                    obtain ⟨_, _, hcnNN, hcnSq⟩ := hCnHi hcnF
                    have hxAllFin : ∀ i : Fin P.n,
                        f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true := by
                      intro i; have h := hxColFin ⟨i.val, by omega⟩
                      dsimp only [xCol] at h; rw [col_take_getD i.isLt] at h; exact h
                    have hColNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi) := by
                      have hEq : normSq (fun i : Fin ps.n.toNat =>
                        f64ValRat (xCol.getD i.val 0#64)) =
                          normSq (P.col jF) := by
                        unfold normSq UnifiedProb.col
                        have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                            finSum (fun i : Fin n' => ratSq (f64ValRat (xCol.getD i.val 0#64))) =
                            finSum (fun i : Fin P.n => ratSq (P.X i jF)) := by
                          intro n' hnE; subst hnE
                          refine finSum_congr fun i => ?_
                          dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF (hxAllFin i)]
                        exact hfn ps.n.toNat hPn
                      rw [hEq] at hNormGe; exact Rat.le_trans hNormGe hcnSq
                    refine ⟨nLo, nHi, sb0.colNormHiWs.set jBV.toNat cnHi,
                      sb0.colNormOkBs.set jBV.toNat 1#8, by framecalc,
                      by simp [hsbWf.2.2.2.1], by simp [hsbWf.2.2.2.2.1], ?_, ?_⟩
                    · intro k hok
                      rw [list_set_getD_eq _ _ _ _ _ (by rw [hsbWf.2.2.2.2.1]; omega)] at hok
                      rw [list_set_getD_eq _ _ _ _ _ (by rw [hsbWf.2.2.2.1]; omega)]
                      by_cases hkj : k.val = jBV.toNat
                      · have hkf : k = jF := Fin.ext hkj; subst hkf
                        simp only [jF, ↓reduceIte]; exact ⟨hcnF, hcnNN, hxAllFin, hColNorm⟩
                      · simp only [hkj, ↓reduceIte] at hok ⊢; exact hCn0 k hok
                    · rw [list_set_getD_eq _ _ _ _ _ (by rw [hsbWf.2.2.2.2.1]; omega)]
                      simp only [↓reduceIte]; decide
                · tactic =>
                    exact hErrRet 1#64 nLo nHi sb0.colNormHiWs sb0.colNormOkBs sb0.tileF64Ws
                      sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs _ hsbWf.2.2.2.1 hsbWf.2.2.2.2.1
                      hsbWf.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.1
                      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (by framecalc)
          · -- `col_norm_ok[j] != 0`: already cached!
            tactic =>
              have hne : sb0.colNormOkBs.getD jBV.toNat 0#8 ≠ 0#8 := by
                rw [← getElem_eq_getD sb0.colNormOkBs 0#8 (by rw [hsbWf.2.2.2.2.1]; omega) rfl]
                exact bv8_ne_of_setWidth32_ne (by assumption)
              exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, sb0.colNormHiWs, sb0.colNormOkBs, hmU,
                hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hCn0, hne⟩
      -- Join after Phase 1: `cn_j` cached and valid!
      obtain ⟨hcnJF, hcnJNN, hxJFin, hcnJNorm⟩ := hCn1 jF hOkJ
      let cnJ := cnHi1.getD jBV.toNat 0#64
      have hxVecEq : (fun i : Fin P.n => f64ValRat (pb.xWs.getD (jF.val * P.n + i.val) 0#64)) =
        P.col jF :=
        funext fun i => hVal.hxVal i jF (hxJFin i)
      -- Phase 2: 4-leaf AVX2 `l0c1_dot4_tile` loop (`while t0 + 4 <= b_cnt`)!
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64])
            (fun (t0BV, ()) m2 =>
              ∃ tf2 : List (BitVec 64),
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                  colStepStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                  array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                  array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                  array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf2 ⋆
                  array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                  array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) m2 ∧
                tf2.length = 128 ∧ t0BV.toNat ≤ st0.tileCnt.toNat ∧
                (∀ k < 112, tf2.getD k 0#64 = sb0.tileF64Ws.getD k 0#64) ∧
                (∀ t < t0BV.toNat, (((actMask >>> t) &&& 1#64) = 1#64) →
                  Dot4SlotOk P pb sb0 jF t (tf2.getD (112 + t) 0#64)))
            (fun (t0BV, ()) _ => st0.tileCnt.toNat - t0BV.toNat)
            (fun J2 hJ2 => by
              sym => fsteps; tactic =>
                exact ⟨sb0.tileF64Ws, hm1, hsbWf.2.2.2.2.2.2.2.2.2.1, by omega,
                  fun _ _ => rfl, fun _ ht => by omega⟩)
            (fun J2 (t0BV, ()) m2 ⟨tf2, hm2, htf2L, ht0Le, hKeep112, hDotsOk⟩ ih2 => ?_)
          have ht0Add4 : (t0BV + 4#64).toNat = t0BV.toNat + 4 := by
            rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; unfold l0c1TileB at *; omega
          by_cases ht0Done : st0.tileCnt.toNat < t0BV.toNat + 4
          · -- Exit Phase 2 (`t0 + 4 > b_cnt`): enter Phase 3 (`while t < b_cnt`)!
            let tailStart := t0BV
            have hKeep4_init : ∀ t < st0.tileCnt.toNat,
                tf2.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
                tf2.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
                tf2.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
                tf2.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64 := fun t ht =>
              ⟨hKeep112 t (by unfold l0c1TileB at *; omega),
               hKeep112 (16 + t) (by unfold l0c1TileB at *; omega),
               hKeep112 (32 + t) (by unfold l0c1TileB at *; omega),
               hKeep112 (48 + t) (by unfold l0c1TileB at *; omega)⟩
            have hLeafInit : ∀ k < st0.tileCnt.toNat,
                TileColScanLeafInv P lam0 st0.flags st0.nComps.toNat compId st0.cardK.toNat
                  jBV.toNat
                  { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf2 } k := by
              intro k hk
              exact tileColScanLeafInv_congr (sb1 := sb0) rfl rfl rfl
                (hKeep112 k (by unfold l0c1TileB at *; omega))
                (hKeep112 (32 + k) (by unfold l0c1TileB at *; omega))
                (hKeep112 (48 + k) (by unfold l0c1TileB at *; omega))
                (hKeep112 (64 + k) (by unfold l0c1TileB at *; omega))
                (hKeep112 (80 + k) (by unfold l0c1TileB at *; omega))
                (hKeep112 (96 + k) (by unfold l0c1TileB at *; omega))
                (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (hScan0 k hk)
            sym =>
              fsteps_nogrp
              ftactic =>
                have hCompDEq : decide ((st0.flags &&& 2#64) != 0#64) = l0c1HasCompDist st0.flags :=
                  by
                  unfold l0c1HasCompDist l0c1FlagCompDist;
                  cases (st0.flags &&& 2#64 != 0#64) <;> rfl
                rw [getElem_eq_getD cnHi1 0#64 (by omega) rfl]
                fsplit_wp (tile_col_step_phase3_wp hAddLo hAddHi hSubLo hSubHi hMulHi hDotNorm hConj
                  hRo hVal hlam0L hcompL hsbWf hStrEq hTileLe hKLe hjLt hCs hValid hlam0Fin
                  hNodeWf hTau0 hActMask hPn hPp hn1 hnM hpM hxL hlpL hlnL hrhoL hloL hhiL
                  hn1M hp16k hb16 hPtSelf h0BV hStrGeP hStrLt hXColSplit hCompDEq hcnHiL hcnOkL
                  hCn1 hcnJF hcnJNN hxJFin hcnJNorm hxVecEq hm2 htf2L ht0Le hDotsOk hKeep4_init
                  hLeafInit hPackProb hPackAll hMkWf hErrRet hQ)
          · -- Body of Phase 2 (`t0 + 4 <= b_cnt`): optional `l0c1_dot4_tile` call!
            have ht04 : t0BV.toNat + 4 ≤ st0.tileCnt.toNat := by omega
            have ht04_16 : t0BV.toNat + 4 ≤ l0c1TileB := by omega
            have ht0Add : (t0BV + 4).toNat = t0BV.toNat + 4 := by
              have h4BV : ((4 : BitVec 64)).toNat = 4 := rfl
              rw [BitVec.toNat_add, h4BV]
              exact Nat.mod_eq_of_lt (by unfold l0c1TileB at *; omega)
            sym =>
              fsteps
              · -- `(act_mask & (15 << t0)) != 0`: call `l0c1_dot4_tile`!
                ftactic =>
                  have hTh4 := array64_tile4_split (base := st0.pTileTheta)
                    hsbWf.2.2.2.2.2.2.2.2.1 ht04_16 hPn hnM
                  have hTf4 := array64_slice4_split (base := st0.pTileF64) htf2L
                    (by unfold l0c1TileB at *; omega)
                  let th0 := (sb0.tileThetaWs.drop (t0BV.toNat * P.n)).take P.n
                  let th1 := (sb0.tileThetaWs.drop ((t0BV.toNat + 1) * P.n)).take P.n
                  let th2 := (sb0.tileThetaWs.drop ((t0BV.toNat + 2) * P.n)).take P.n
                  let th3 := (sb0.tileThetaWs.drop ((t0BV.toNat + 3) * P.n)).take P.n
                  let out0 := (tf2.drop (112 + t0BV.toNat)).take 4
                  let Rdot4 : Mem 64 → Prop :=
                    array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                    colStepStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                    array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆
                    (array64 st0.pTileF64 (tf2.take (112 + t0BV.toNat)) ⋆
                     array64 (st0.pTileF64 + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
                       (tf2.drop (112 + t0BV.toNat + 4))) ⋆
                    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                    array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R
                  refine head_wp_call
                    (vs := (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + t0BV * ps.n * 8#64,
                      ps.n, ps.n, st0.pTileF64 + (112#64 + t0BV) * 8#64, ()))
                    (by
                      simp only [vals, Arg.val, Prod.mk.injEq, and_true]
                      have h1 : (112#64 : BitVec 64) * 8#64 + t0BV * 8#64 = (112#64 + t0BV) *
                        8#64 :=
                        (@BitVec.add_mul 64 112#64 t0BV 8#64).symm
                      exact ⟨rfl, rfl, trivial, trivial,
                        by rw [BitVec.add_assoc]; exact congrArg (st0.pTileF64 + ·) h1⟩)
                    (hDot4 (ps.pX + jBV * ps.n * 8#64, st0.pTileTheta + t0BV * ps.n * 8#64,
                      ps.n, ps.n, st0.pTileF64 + (112#64 + t0BV) * 8#64, ()) m2 _ X
                      ⟨xCol, th0, th1, th2, th3, out0, Rdot4,
                        by rw [hTf4] at hm2; dsimp only [out0, Rdot4]; framecalc,
                        fun mR hmR => ⟨by
                          dsimp only [Rdot4] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                          exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                            ps.pLamNeg,
                              ps.pRho, ps.pLo, ps.pHi] ⋆
                            (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                             array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                               (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ RprobRest ⋆
                            colStepStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                            array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                            array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                            array64 st0.pTileTheta sb0.tileThetaWs ⋆
                            (array64 st0.pTileF64 (tf2.take (112 + t0BV.toNat)) ⋆
                             array64 (st0.pTileF64 + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
                               (tf2.drop (112 + t0BV.toNat + 4))) ⋆
                            array64 st0.pTileClG sb0.tileClGWs ⋆
                              array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                            array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R, by framecalc⟩,
                          by
                          dsimp only [Rdot4] at hmR; rw [hTh4.2.2.2.2] at hmR;
                          dsimp only [th0, th1, th2, th3]
                          exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                            ps.pLamNeg,
                              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                            colStepStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                            array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                            array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                            (array64 st0.pTileTheta (sb0.tileThetaWs.take (t0BV.toNat * P.n)) ⋆
                             array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * ((t0BV.toNat + 4) *
                               P.n)))
                               (sb0.tileThetaWs.drop ((t0BV.toNat + 4) * P.n))) ⋆
                            (array64 st0.pTileF64 (tf2.take (112 + t0BV.toNat)) ⋆
                             array64 (st0.pTileF64 + BitVec.ofNat 64 (8 * (112 + t0BV.toNat + 4)))
                               (tf2.drop (112 + t0BV.toNat + 4))) ⋆
                            array64 st0.pTileClG sb0.tileClGWs ⋆
                              array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                            array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R, by framecalc⟩⟩,
                        rfl, by omega, by rw [hTh4.1, hPn], by rw [hTh4.2.1, hPn],
                        by rw [hTh4.2.2.1, hPn], by rw [hTh4.2.2.2.1, hPn],
                        by simp [out0, htf2L]; unfold l0c1TileB at *; omega,
                        by omega, by unfold bwenMaxDim at hnM; omega,
                        fun out' mD4 houtL hmD4 hDot4Post => ?_⟩)
                  have hRej := array64_slice4_rejoin (base := st0.pTileF64) htf2L houtL
                    (by unfold l0c1TileB at *; omega)
                  let tf2' := tf2.take (112 + t0BV.toNat) ++ out' ++ tf2.drop (112 + t0BV.toNat + 4)
                  have hm2' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
                      colStepStCells stPtr st0 st0.cert.err_code tlo1 thi1 ⋆
                      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf2' ⋆
                      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
                      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ RsbSh ⋆ R) mD4 := by
                    dsimp only [Rdot4] at hmD4; dsimp only [tf2']
                    rw [← hRej.2.2]; framecalc
                  sym =>
                    fsteps
                    · tactic => rw [ht0Add]; omega
                    · tactic =>
                        refine ⟨tf2', hm2', hRej.1, by rw [ht0Add]; omega, fun k hk =>
                          ?_, fun t ht hbit => ?_⟩
                        · rw [hRej.2.1 k (by omega)];
                          simp [show ¬(112 + t0BV.toNat ≤ k ∧ k < 112 + t0BV.toNat + 4) by omega]
                          exact hKeep112 k hk
                        · rw [ht0Add] at ht
                          rw [hRej.2.1 (112 + t) (by unfold l0c1TileB at *; omega)]
                          by_cases hlt : t < t0BV.toNat
                          · rw [ite_eq_right (by omega)]
                            exact hDotsOk t hlt hbit
                          · have hin : 112 + t0BV.toNat ≤ 112 + t ∧
                              112 + t < 112 + t0BV.toNat + 4 := by omega
                            rw [ite_eq_left hin,
                              show 112 + t - (112 + t0BV.toNat) = t - t0BV.toNat by omega]
                            exact tcs_dot4_batch_slot_ok hPn (by omega) (by omega) hDot4Post
              · -- `(act_mask & (15 << t0)) == 0`: `ih2` measure `<`!
                tactic => rw [ht0Add]; omega
              · -- `(act_mask & (15 << t0)) == 0`: skip `l0c1_dot4_tile`!
                tactic =>
                  have hz : (actMask &&& (15#64 <<< t0BV.toNat)) = 0#64 := by assumption
                  exact ⟨tf2, hm2, htf2L, by rw [ht0Add]; omega, hKeep112, fun t ht hbit => by
                    rw [ht0Add] at ht
                    by_cases hlt : t < t0BV.toNat
                    · exact hDotsOk t hlt hbit
                    · exact absurd hz (actMask_bit_implies_group4_nz ht04_16 ⟨by omega,
                        by omega⟩ hbit)⟩

end

#assert_std3 l0c1_tile_col_step_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStep
