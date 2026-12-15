/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.CheckBytesHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.CheckBytes`: WP Proof for `bwen_l0_card_check_bytes` (`<= std3`)

Verifies Function 19 (`bwen_l0_card_check_bytes`, `bwen_l0_card_checker.h:1225-1338`),
carving the caller-supplied byte buffer `work` into `pool_pHi`, `pool_beta`, `BwenL0C1Prob`,
`BwenL0C1State`, and all 14 scratch arrays, chaining `l0c1_work_bytes`, `l0c1_parse_prob_bytes`,
`l0c1_validate_prob`, and `l0c1_replay_stream`, and producing `BwenL0CardCheckerBytesWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytes

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Work-Buffer Carving/Rejoining & Cert Slicing -/

set_option maxRecDepth 2000 in
private theorem cb_scalars_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV nCoeffHi etaN : BitVec 64}
    {pb cb wb : List UInt8} {pws cws stW2 : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R Rtail : Mem 64 → Prop} {m2 : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hCsOk : CsConstsOk P.n nCoeffHi etaN)
    (hstW2L : stW2.length = 39)
    (hstW2Fields :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stW2.getD 7 0#64 = workPtr + BitVec.ofNat 64 L.o0 ∧
      stW2.getD 8 0#64 = workPtr + BitVec.ofNat 64 L.o1 ∧
      stW2.getD 9 0#64 = workPtr + BitVec.ofNat 64 L.o4 ∧
      stW2.getD 10 0#64 = workPtr + BitVec.ofNat 64 L.o5 ∧
      stW2.getD 11 0#64 = workPtr + BitVec.ofNat 64 L.o6 ∧
      stW2.getD 12 0#64 = workPtr + BitVec.ofNat 64 L.o7 ∧
      stW2.getD 13 0#64 = workPtr + BitVec.ofNat 64 L.o8 ∧
      stW2.getD 14 0#64 = workPtr + BitVec.ofNat 64 L.o9 ∧
      stW2.getD 15 0#64 = workPtr + BitVec.ofNat 64 L.o10 ∧
      stW2.getD 16 0#64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stW2.getD 17 0#64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stW2.getD 18 0#64 = workPtr + BitVec.ofNat 64 L.o13 ∧
      stW2.getD 19 0#64 = workPtr + BitVec.ofNat 64 L.o14 ∧
      stW2.getD 20 0#64 = workPtr + BitVec.ofNat 64 L.o15 ∧
      stW2.getD 21 0#64 = workPtr + BitVec.ofNat 64 L.o16 ∧
      stW2.getD 22 0#64 = workPtr + BitVec.ofNat 64 L.o17 ∧
      stW2.getD 36 0#64 = nCoeffHi ∧
      stW2.getD 37 0#64 = etaN)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hPackCb : ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
      (sbR : L0C1Bufs) (mF : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 →
      stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
      stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
      stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
      stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
      stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
      stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
      stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
      stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
      stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
      stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
      stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
      stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
      stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
      stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
      stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
      stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
      pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
      pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
      (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
        array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hm2 :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW2 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 Rtail)) m2)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbScalarsSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV
      maxDBV ph3
      (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV (workPtr +
        BitVec.ofNat 64 L.o3)) m2 := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  change wp Γ Q X (cbScalarsSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
    poolMBV maxDBV ph3
    (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) m2
  unfold cbScalarsSub
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 Rtail
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsEff)
  have hm2' : (array64 (workPtr + BitVec.ofNat 64 o3) stW2 ⋆ RstInitSh) m2 := hm2
  clear hm2
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hm2' ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk16 hpk16 _ hm16
      have hpk16L : pk16.length = 39 := by omega
      have hSp0 : array64 stPtr pk16 =
          (cell64 stPtr (pk16.getD 0 0#64) ⋆ array64 (stPtr + 8#64) (pk16.drop 1)) := by
        rw [array64_split_at stPtr pk16 1 (by omega)]
        have ht1 : pk16.take 1 = [pk16.getD 0 0#64] := by
          cases pk16 with | nil => simp at hpk16L | cons x xs => rfl
        rw [ht1, array64_one]
      have hJ0 : (cell64 stPtr 0#64 ⋆ array64 (stPtr + 8#64) (pk16.drop 1)) =
          array64 stPtr (pk16.set 0 0#64) := by
        rw [array64_split_at stPtr (pk16.set 0 0#64) 1 (by simp [hpk16L])]
        have ht1 : (pk16.set 0 0#64).take 1 = [0#64] := by
          cases pk16 with | nil => simp at hpk16L | cons x xs => rfl
        have hd1 : (pk16.set 0 0#64).drop 1 = pk16.drop 1 := by
          cases pk16 with | nil => simp at hpk16L | cons x xs => rfl
        rw [ht1, hd1, array64_one]
      rw [hSp0] at hm16
      sym =>
        fstep; ftactic =>
          rename_i hm0Post
          refine with_wp_st_mem (P := array64 stPtr (pk16.set 0 0#64) ⋆
            RstInitSh) ?_ fun m17 hm17 => ?_
          · rw [← hJ0]; exact sep_cast hm0Post (by ac_rfl)
          clear hm0Post hm16
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i pkFin hpkFin _ hmFin
              let hdrTailBV : BitVec 64 := BitVec.ofNat 64 (8 + ph3.toNat +
                if l0c1HasCompDist flagsBit then ph3.toNat else 0)
              let stInit : BwenL0C1StateStruct :=
                { cert :=
                    { certified := 0#64, D_lo := stW2.getD 1 0#64, P_hi := stW2.getD 2 0#64,
                      gap_hi := stW2.getD 3 0#64, err_code := 0#64,
                      tmp_lo := stW2.getD 5 0#64, tmp_hi := stW2.getD 6 0#64 },
                  pPoolPHi := workPtr + BitVec.ofNat 64 o0, pPoolBeta :=
                    workPtr + BitVec.ofNat 64 o1,
                  pWork2n := workPtr + BitVec.ofNat 64 o4, pColNormHi :=
                    workPtr + BitVec.ofNat 64 o5,
                  pColNormOk := workPtr + BitVec.ofNat 64 o6, pStackAssign :=
                    workPtr + BitVec.ofNat 64 o7,
                  pStackMm := workPtr + BitVec.ofNat 64 o8, pTileAssign :=
                    workPtr + BitVec.ofNat 64 o9,
                  pTileTheta := workPtr + BitVec.ofNat 64 o10, pTileF64 :=
                    workPtr + BitVec.ofNat 64 o11,
                  pTileU64 := workPtr + BitVec.ofNat 64 o12, pTileClG :=
                    workPtr + BitVec.ofNat 64 o13,
                  pTileMpMax := workPtr + BitVec.ofNat 64 o14, pTileMpCnt :=
                    workPtr + BitVec.ofNat 64 o15,
                  pCjBuf := workPtr + BitVec.ofNat 64 o16, pTmpBeta :=
                    workPtr + BitVec.ofNat 64 o17,
                  flags := flagsBit, cardK := kBit, poolM := poolMBV, maxDepth := maxDBV,
                  nComps := nCompsBit, nEvents := nEventsBit, stride :=
                    BitVec.ofNat 64 (bwenAlign8 ph3.toNat),
                  poolLen := 0#64, sp := 0#64, tileCnt := 0#64, curPos := hdrTailBV,
                  leavesChecked := 0#64, deltaMin := dminBit, nCoeffHi := nCoeffHi,
                  etaN := etaN, minDLo := ivPInfBits }
              have hPkEq : pkFin = l0c1StList stInit := by
                clear hstPtr hPn hPp hPoolMEq hMaxDEq hFlagsEq hKEq hDminEq hNcEq hNeEq
                clear hCompPtrEq hpwsB
                  hcwsB hCsOk hpk16L hSp0 hJ0 hm17 hmFin hm2'
                  hPackCb hQ hCertSp hValP hValEff hObbtHyp hValidP hLam0Fin hLayout hDminOk hsb0Wf
                  hSubHi hReplay hCertUnseenX hclenDiv hcwsGe8 hcb60 hcwsTail hMagic hVer hTolF
                  hTolNN hFlagsMask hpM hM1 hMM hd1 hdM hkLeP
                subst_vars
                rcases hstW2Fields with ⟨hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16,
                  hw17, hw18, hw19, hw20, hw21, hw22, hw36, hw37⟩
                rw [list39_sets_scalars_eq stW2 hstW2L 0#64 0#64 flagsBit kBit poolMBV maxDBV
                  nCompsBit nEventsBit (BitVec.ofNat 64 (bwenAlign8 ph3.toNat)) 0#64 0#64 0#64 _
                  0#64 dminBit _,
                  hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20,
                    hw21, hw22, hw36, hw37]
                rfl
              rw [hPkEq, ← l0c1StList_eq] at hmFin
              refine with_wp_st_mem (P := BwenL0C1StateMem stPtr stInit ⋆
                RstInitSh) hmFin fun mFin hmFin' => ?_
              rw [l0c1StMem_split_cnOk] at hmFin'
              subst hstPtr
              have hmCsPre : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
                  array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                  Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
                    0#64, 0#64] ⋆
                    l0c1StCnOkRest (workPtr + BitVec.ofNat 64 o3) stInit ⋆ RbufsEff)) mFin := by
                dsimp only [RstInitSh] at hmFin'; unfold Shield at hmFin' ⊢;
                exact sep_cast hmFin' (by ac_rfl)
              have hStFields :
                  stInit.pPoolPHi = workPtr + BitVec.ofNat 64 o0 ∧
                  stInit.pPoolBeta = workPtr + BitVec.ofNat 64 o1 ∧
                  stInit.pWork2n = workPtr + BitVec.ofNat 64 o4 ∧
                  stInit.pColNormHi = workPtr + BitVec.ofNat 64 o5 ∧
                  stInit.pColNormOk = workPtr + BitVec.ofNat 64 o6 ∧
                  stInit.pStackAssign = workPtr + BitVec.ofNat 64 o7 ∧
                  stInit.pStackMm = workPtr + BitVec.ofNat 64 o8 ∧
                  stInit.pTileAssign = workPtr + BitVec.ofNat 64 o9 ∧
                  stInit.pTileTheta = workPtr + BitVec.ofNat 64 o10 ∧
                  stInit.pTileF64 = workPtr + BitVec.ofNat 64 o11 ∧
                  stInit.pTileU64 = workPtr + BitVec.ofNat 64 o12 ∧
                  stInit.pTileClG = workPtr + BitVec.ofNat 64 o13 ∧
                  stInit.pTileMpMax = workPtr + BitVec.ofNat 64 o14 ∧
                  stInit.pTileMpCnt = workPtr + BitVec.ofNat 64 o15 ∧
                  stInit.pCjBuf = workPtr + BitVec.ofNat 64 o16 ∧
                  stInit.pTmpBeta = workPtr + BitVec.ofNat 64 o17 ∧
                  stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
                  stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
                  stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
                    stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
                  stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧ stInit.tileCnt = 0#64 ∧
                  stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
                    if l0c1HasCompDist flagsBit then ph3.toNat else 0) ∧
                  stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧
                    stInit.minDLo = ivPInfBits :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              fsplit_wp (cb_after_cs_wp hSubHi hReplay hCertUnseenX
                hclenDiv hcwsGe8 hcb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask hDminOk
                hpM hM1 hMM hd1 hdM hkLeP hPn hPp hPoolMEq hMaxDEq
                hFlagsEq hKEq hDminEq hNcEq hNeEq hCompPtrEq
                hLayout hpwsB hcwsB hCertSp hValP hValEff hObbtHyp hValidP hLam0Fin
                hsb0Wf hStFields hCsOk hPackCb hmCsPre hQ)

set_option maxRecDepth 2000 in
private theorem cb_cs_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV nf nuHi denomLo : BitVec 64}
    {pb cb wb : List UInt8} {pws cws stW1 : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hnM : ph2.toNat ≤ bwenMaxDim) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hDenF : f64IsFinite denomLo = true) (hDenPos : 0 < f64ValRat denomLo)
    (hNuF : f64IsFinite nuHi = true)
    (hnfEq : nf = f64OfInt (ph2.toNat : Int))
    (hNuGe : (P.n : Rat) * u64 ≤ f64ValRat nuHi)
    (hDenLe : f64ValRat denomLo ≤ 1 - f64ValRat nuHi)
    (hstW1L : stW1.length = 39)
    (hstW1Ptrs :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stW1.getD 7 0#64 = workPtr + BitVec.ofNat 64 L.o0 ∧
      stW1.getD 8 0#64 = workPtr + BitVec.ofNat 64 L.o1 ∧
      stW1.getD 9 0#64 = workPtr + BitVec.ofNat 64 L.o4 ∧
      stW1.getD 10 0#64 = workPtr + BitVec.ofNat 64 L.o5 ∧
      stW1.getD 11 0#64 = workPtr + BitVec.ofNat 64 L.o6 ∧
      stW1.getD 12 0#64 = workPtr + BitVec.ofNat 64 L.o7 ∧
      stW1.getD 13 0#64 = workPtr + BitVec.ofNat 64 L.o8 ∧
      stW1.getD 14 0#64 = workPtr + BitVec.ofNat 64 L.o9 ∧
      stW1.getD 15 0#64 = workPtr + BitVec.ofNat 64 L.o10 ∧
      stW1.getD 16 0#64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stW1.getD 17 0#64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stW1.getD 18 0#64 = workPtr + BitVec.ofNat 64 L.o13 ∧
      stW1.getD 19 0#64 = workPtr + BitVec.ofNat 64 L.o14 ∧
      stW1.getD 20 0#64 = workPtr + BitVec.ofNat 64 L.o15 ∧
      stW1.getD 21 0#64 = workPtr + BitVec.ofNat 64 L.o16 ∧
      stW1.getD 22 0#64 = workPtr + BitVec.ofNat 64 L.o17)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hErrCb : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rtail) m' →
      Q (0#64, ()) m')
    (hPackCb : ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
      (sbR : L0C1Bufs) (mF : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 →
      stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
      stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
      stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
      stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
      stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
      stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
      stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
      stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
      stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
      stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
      stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
      stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
      stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
      stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
      stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
      stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
      pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
      pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
      (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
        array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hm1 :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 Rtail)) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbCsInitSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV
      maxDBV ph3
      (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 L.o3)
      nf nuHi denomLo) m1 := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  change wp Γ Q X (cbCsInitSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
    poolMBV maxDBV ph3
    (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)
    nf nuHi denomLo) m1
  subst hnfEq
  unfold cbCsInitSub
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 Rtail
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsEff)
  have hm1' : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆ RstInitSh) m1 := hm1
  clear hm1
  have hErrInit : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64),
      ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsEff) m' →
      Q (0#64, ()) m' := hErrCb
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hm1' hErrInit ⊢
  sym =>
    fcall hDivHi; rename_i nCoeffHi hNCoeff
    fsteps_nogrp
    ftactic =>
      rename_i pk36 hpk36 _ _
      sym =>
        fcall hMulHi; rename_i nEtaHi hNEta
        fsteps_nogrp
        fcall hDivHi; rename_i etaN hEtaN
        fsteps_nogrp
        ftactic =>
          rename_i pk37 hpk37 _ _
          sym =>
            fstep; ftactic =>
              refine with_j_sep (J := J) (P := array64 stPtr) (R :=
                RstInitSh) (by assumption) (by omega)
                (fun stW2 m2 hstW2L hm2 => by
                  apply hJ () m2
                  have hUn : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
                    0#64, 0#64] ⋆
                      Shield (array64 stPtr stW2 ⋆
                        array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                          RbufsEff)) m2 := by
                    dsimp only [RstInitSh] at hm2; unfold Shield at hm2 ⊢;
                    exact sep_cast hm2 (by ac_rfl)
                  clear hm2
                  sym => fsteps; tactic =>
                    unfold Shield at *; exact hErrInit _ _ _ rfl hstW2L
                      (sep_cast (by assumption) (by ac_rfl)))
                fun hJeCs => ?_
              clear hJ
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep
                · fstep; fstep; fstep; fstep; fstep; fstep
                  · ftactic =>
                      have hpk36L : pk36.length = 39 := by omega
                      have hpk37L : pk37.length = 39 := by omega
                      have h36 : pk37[36]'(by omega) = nCoeffHi := by
                        rw [getElem_eq_getD pk37 0#64 (by omega) rfl, hpk37,
                          FrameHelpers.list_set_getD_eq _ _ _ _ _ (by omega),
                            ite_eq_right (by omega), hpk36,
                          FrameHelpers.list_set_getD_eq _ _ _ _ _ (by omega), ite_eq_left rfl]
                      have h37 : pk37[37]'(by omega) = etaN := by
                        rw [getElem_eq_getD pk37 0#64 (by omega) rfl, hpk37,
                          FrameHelpers.list_set_getD_eq _ _ _ _ _ (by omega), ite_eq_left rfl]
                      have hNcF : f64IsFinite nCoeffHi = true := by
                        rw [← h36]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hEtF : f64IsFinite etaN = true := by
                        rw [← h37]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                      obtain ⟨_, _, _, hNcGe⟩ := hNCoeff hNcF
                      obtain ⟨hNEtaF, _, _, hEtGe⟩ := hEtaN hEtF
                      obtain ⟨_, _, hNEtaGe⟩ := hNEta hNEtaF
                      have hNfEq := uitofp64_exact_lt_2_53 ph2.toNat
                        (by unfold bwenMaxDim at hnM; omega)
                      have hEtaEq : f64ValRat ivEtaBits = 2 * eta64 := f64ValRat_ivEta
                      have hCsOk : CsConstsOk P.n nCoeffHi etaN := by
                        refine ⟨hNcF, hEtF, nuHi, denomLo, hNuF, hDenF, hNuGe, hDenLe, hDenPos,
                          hNcGe, ?_⟩
                        rw [hPn]; change f64ValRat (f64OfInt (ph2.toNat : Int)) *
                          f64ValRat ivEtaBits ≤ f64ValRat nEtaHi at hNEtaGe
                        rw [hNfEq.2, hEtaEq] at hNEtaGe
                        have hEtaPos : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
                        have hNnn : (0 : Rat) ≤ (ph2.toNat : Rat) := by
                          exact_mod_cast Nat.zero_le ph2.toNat
                        have h1 : (ph2.toNat : Rat) * eta64 ≤ f64ValRat nEtaHi := by
                          have hle : eta64 ≤ 2 * eta64 := by
                            have h0 : eta64 + 0 ≤ eta64 + eta64 := Rat.add_le_add_left.mpr hEtaPos
                            rw [Rat.add_zero] at h0
                            have h2e : (2 : Rat) * eta64 = eta64 + eta64 := by grind
                            rwa [h2e]
                          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle hNnn) hNEtaGe
                        have hDiv : ((ph2.toNat : Rat) * eta64) / f64ValRat denomLo ≤
                          f64ValRat nEtaHi / f64ValRat denomLo := by
                          have hInv : (0 : Rat) ≤ (f64ValRat denomLo)⁻¹ :=
                            Rat.le_of_lt (Rat.inv_pos.mpr hDenPos)
                          rw [Rat.div_def, Rat.div_def]
                          exact Rat.mul_le_mul_of_nonneg_right h1 hInv
                        exact Rat.le_trans hDiv hEtGe
                      have hpk37Fields :
                          pk37.getD 7 0#64 = workPtr + BitVec.ofNat 64 o0 ∧
                          pk37.getD 8 0#64 = workPtr + BitVec.ofNat 64 o1 ∧
                          pk37.getD 9 0#64 = workPtr + BitVec.ofNat 64 o4 ∧
                          pk37.getD 10 0#64 = workPtr + BitVec.ofNat 64 o5 ∧
                          pk37.getD 11 0#64 = workPtr + BitVec.ofNat 64 o6 ∧
                          pk37.getD 12 0#64 = workPtr + BitVec.ofNat 64 o7 ∧
                          pk37.getD 13 0#64 = workPtr + BitVec.ofNat 64 o8 ∧
                          pk37.getD 14 0#64 = workPtr + BitVec.ofNat 64 o9 ∧
                          pk37.getD 15 0#64 = workPtr + BitVec.ofNat 64 o10 ∧
                          pk37.getD 16 0#64 = workPtr + BitVec.ofNat 64 o11 ∧
                          pk37.getD 17 0#64 = workPtr + BitVec.ofNat 64 o12 ∧
                          pk37.getD 18 0#64 = workPtr + BitVec.ofNat 64 o13 ∧
                          pk37.getD 19 0#64 = workPtr + BitVec.ofNat 64 o14 ∧
                          pk37.getD 20 0#64 = workPtr + BitVec.ofNat 64 o15 ∧
                          pk37.getD 21 0#64 = workPtr + BitVec.ofNat 64 o16 ∧
                          pk37.getD 22 0#64 = workPtr + BitVec.ofNat 64 o17 ∧
                          pk37.getD 36 0#64 = nCoeffHi ∧
                          pk37.getD 37 0#64 = etaN := by
                        have hPres : ∀ k < 36, pk37.getD k 0#64 = stW1.getD k 0#64 := fun k hk => by
                          rw [hpk37, FrameHelpers.list_set_getD_eq _ _ _ _ _ (by omega),
                            ite_eq_right (by omega),
                            hpk36, FrameHelpers.list_set_getD_eq _ _ _ _ _ (by omega),
                              ite_eq_right (by omega)]
                        rcases hstW1Ptrs with ⟨hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15,
                          hw16, hw17, hw18, hw19, hw20, hw21, hw22⟩
                        refine ⟨by rw [hPres 7 (by omega), hw7], by rw [hPres 8 (by omega), hw8],
                          by rw [hPres 9 (by omega), hw9], by rw [hPres 10 (by omega), hw10],
                          by rw [hPres 11 (by omega), hw11], by rw [hPres 12 (by omega), hw12],
                          by rw [hPres 13 (by omega), hw13], by rw [hPres 14 (by omega), hw14],
                          by rw [hPres 15 (by omega), hw15], by rw [hPres 16 (by omega), hw16],
                          by rw [hPres 17 (by omega), hw17], by rw [hPres 18 (by omega), hw18],
                          by rw [hPres 19 (by omega), hw19], by rw [hPres 20 (by omega), hw20],
                          by rw [hPres 21 (by omega), hw21], by rw [hPres 22 (by omega), hw22],
                          by rw [← getElem_eq_getD pk37 0#64 (by omega) rfl, h36],
                          by rw [← getElem_eq_getD pk37 0#64 (by omega) rfl, h37]⟩
                      refine with_wp_st_mem (P :=
                        array64 stPtr pk37 ⋆ RstInitSh) (by assumption) fun m2 hm2 => ?_
                      subst hstPtr
                      have hNextSc := cb_scalars_wp (X := X) (nEventsBit :=
                        nEventsBit) hSubHi hReplay hCertUnseenX
                        hclenDiv hcwsGe8 hcb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask hDminOk
                        hpM hM1 hMM hd1 hdM hkLeP hPn hPp hPoolMEq hMaxDEq
                        hFlagsEq hKEq hDminEq hNcEq hNeEq hCompPtrEq
                        hLayout hpwsB hcwsB hCertSp hValP hValEff hObbtHyp hValidP hLam0Fin
                        hCsOk hpk37L hpk37Fields hsb0Wf hPackCb hm2 hQ
                      fsplit_wp hNextSc
                  · fsteps_nogrp
                · fsteps_nogrp

set_option maxRecDepth 2000 in
private theorem cb_after_obbt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV : BitVec 64}
    {pb cb wb : List UInt8} {pws cws stW1 : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R Rtail : Mem 64 → Prop} {m1 : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hnM : ph2.toNat ≤ bwenMaxDim) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hstW1L : stW1.length = 39)
    (hstW1Ptrs :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stW1.getD 7 0#64 = workPtr + BitVec.ofNat 64 L.o0 ∧
      stW1.getD 8 0#64 = workPtr + BitVec.ofNat 64 L.o1 ∧
      stW1.getD 9 0#64 = workPtr + BitVec.ofNat 64 L.o4 ∧
      stW1.getD 10 0#64 = workPtr + BitVec.ofNat 64 L.o5 ∧
      stW1.getD 11 0#64 = workPtr + BitVec.ofNat 64 L.o6 ∧
      stW1.getD 12 0#64 = workPtr + BitVec.ofNat 64 L.o7 ∧
      stW1.getD 13 0#64 = workPtr + BitVec.ofNat 64 L.o8 ∧
      stW1.getD 14 0#64 = workPtr + BitVec.ofNat 64 L.o9 ∧
      stW1.getD 15 0#64 = workPtr + BitVec.ofNat 64 L.o10 ∧
      stW1.getD 16 0#64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stW1.getD 17 0#64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stW1.getD 18 0#64 = workPtr + BitVec.ofNat 64 L.o13 ∧
      stW1.getD 19 0#64 = workPtr + BitVec.ofNat 64 L.o14 ∧
      stW1.getD 20 0#64 = workPtr + BitVec.ofNat 64 L.o15 ∧
      stW1.getD 21 0#64 = workPtr + BitVec.ofNat 64 L.o16 ∧
      stW1.getD 22 0#64 = workPtr + BitVec.ofNat 64 L.o17)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hErrCb : ∀ (ows stW' : List (BitVec 64)) (m' : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rtail) m' →
      Q (0#64, ()) m')
    (hPackCb : ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
      (sbR : L0C1Bufs) (mF : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 →
      stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
      stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
      stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
      stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
      stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
      stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
      stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
      stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
      stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
      stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
      stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
      stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
      stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
      stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
      stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
      stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
      pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
      pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
      (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
        array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hm1 :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 Rtail)) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterObbtSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
      poolMBV maxDBV ph2 ph3
      (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV
      (workPtr + BitVec.ofNat 64 L.o3)) m1 := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  change wp Γ Q X (cbAfterObbtSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
    poolMBV maxDBV ph2 ph3
    (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) m1
  unfold cbAfterObbtSub
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 Rtail
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsEff)
  have hm1' : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆ RstInitSh) m1 := hm1
  clear hm1
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i nuHi hNuHi
    fsteps_nogrp
    fcall hSubLo; rename_i denomLo hDenomLo
    fsteps_nogrp; fstep; ftactic =>
      have hJeDen : J () m1 := by
        apply hJ () m1
        have hUn : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
            0#64] ⋆
            Shield (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsEff)) m1 := by
          dsimp only [RstInitSh] at hm1'; unfold Shield at hm1' ⊢; exact sep_cast hm1' (by fperm)
        clear hm1'
        sym => fsteps; tactic =>
          rename_i hmF
          unfold Shield at hmF; dsimp only [RbufsEff] at hmF
          exact hErrCb [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] stW1 _
            rfl hstW1L (sep_cast hmF (by fperm))
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hDenF : f64IsFinite denomLo = true :=
            (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
          have hDenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hDenF).mp (by assumption)
          obtain ⟨_, hNuF, hDenLe⟩ := hDenomLo hDenF
          obtain ⟨_, _, hNuGe⟩ := hNuHi hNuF
          have hNfEq := uitofp64_exact_lt_2_53 ph2.toNat (by unfold bwenMaxDim at hnM; omega)
          have hNuGe' : (P.n : Rat) * u64 ≤ f64ValRat nuHi := by
            rw [hPn]; change f64ValRat (f64OfInt (ph2.toNat : Int)) * f64ValRat ivUBits ≤
              f64ValRat nuHi at hNuGe
            have hUeq : f64ValRat ivUBits = u64 := f64ValRat_u64
            rwa [hNfEq.2, hUeq] at hNuGe
          have hDenLe' : f64ValRat denomLo ≤ 1 - f64ValRat nuHi := by
            change f64ValRat denomLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nuHi at hDenLe
            rwa [f64ValRat_one] at hDenLe
          fsplit_wp (cb_cs_init_wp (X := X) (nEventsBit := nEventsBit)
            hSubHi hMulHi hDivHi hReplay hCertUnseenX
            hclenDiv hcwsGe8 hcb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask hDminOk
            hnM hpM hM1 hMM hd1 hdM hkLeP hPn hPp hPoolMEq hMaxDEq
            hFlagsEq hKEq hDminEq hNcEq hNeEq hCompPtrEq
            hLayout hpwsB hcwsB hCertSp hValP hValEff hObbtHyp hValidP hLam0Fin
            hDenF hDenPos hNuF (nf := packFloat Fmt.d (Float.Model.UnpackedFloat.ofInt
              Float.Model.Format.binary64 (ph2.toNat : Int))) rfl
            hNuGe' hDenLe' hstW1L hstW1Ptrs hsb0Wf hErrCb hPackCb hm1' hQ)

private abbrev CbStW1Ptrs (workPtr : BitVec 64)
    (o0 o1 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat)
    (stW1 : List (BitVec 64)) : Prop :=
  stW1.getD 7 0#64 = workPtr + BitVec.ofNat 64 o0 ∧
  stW1.getD 8 0#64 = workPtr + BitVec.ofNat 64 o1 ∧
  stW1.getD 9 0#64 = workPtr + BitVec.ofNat 64 o4 ∧
  stW1.getD 10 0#64 = workPtr + BitVec.ofNat 64 o5 ∧
  stW1.getD 11 0#64 = workPtr + BitVec.ofNat 64 o6 ∧
  stW1.getD 12 0#64 = workPtr + BitVec.ofNat 64 o7 ∧
  stW1.getD 13 0#64 = workPtr + BitVec.ofNat 64 o8 ∧
  stW1.getD 14 0#64 = workPtr + BitVec.ofNat 64 o9 ∧
  stW1.getD 15 0#64 = workPtr + BitVec.ofNat 64 o10 ∧
  stW1.getD 16 0#64 = workPtr + BitVec.ofNat 64 o11 ∧
  stW1.getD 17 0#64 = workPtr + BitVec.ofNat 64 o12 ∧
  stW1.getD 18 0#64 = workPtr + BitVec.ofNat 64 o13 ∧
  stW1.getD 19 0#64 = workPtr + BitVec.ofNat 64 o14 ∧
  stW1.getD 20 0#64 = workPtr + BitVec.ofNat 64 o15 ∧
  stW1.getD 21 0#64 = workPtr + BitVec.ofNat 64 o16 ∧
  stW1.getD 22 0#64 = workPtr + BitVec.ofNat 64 o17

set_option maxRecDepth 2000 in
private theorem cb_after_val_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV : BitVec 64}
    {hasObbtB : Bool}
    {pb cb wb : List UInt8} {pws cws stW0 : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {tailBs : List UInt8} {R : Mem 64 → Prop} {mP : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length)
    (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hHasObbt : hasObbtB = l0c1HasObbt flagsBit)
    (htailLen : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 +
      tailBs.length = wb.length)
    (htailObbt : l0c1HasObbt flagsBit = true → 8 * ph3.toNat ≤ tailBs.length)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (_hn1 : 1 ≤ ph2.toNat) (hnM : ph2.toNat ≤ bwenMaxDim)
    (_hp1 : 1 ≤ ph3.toNat) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit)
    (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSp :
      pbP.xWs.length = psP.n.toNat * psP.p.toNat ∧ pbP.yWs.length = psP.n.toNat ∧
      pbP.lpWs.length = psP.p.toNat ∧ pbP.lnWs.length = psP.p.toNat ∧
      pbP.rhoWs.length = psP.p.toNat ∧ pbP.loWs.length = psP.p.toNat ∧
      pbP.hiWs.length = psP.p.toNat ∧
      (bytes probPtr (bytes64 pws) ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 (64 +
        l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8)) psP) =
        (L0C1ProbMem (workPtr + BitVec.ofNat 64 (64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit *
          ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hstW0L : stW0.length = 39)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hmP :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW0 ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsInitSh probPtr certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 L.o18
          pb psP cws sb0 tailBs R) mP)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterValSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV
      maxDBV hasObbtB ph2 ph3
      (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
      (workPtr + BitVec.ofNat 64 L.o0) (workPtr + BitVec.ofNat 64 L.o1) (workPtr +
        BitVec.ofNat 64 L.o2)
      (BitVec.ofNat 64 L.o3) (certPtr + 64#64) compPtrV) mP := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5
  let o6 := L.o6; let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10
  let o11 := L.o11; let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17; let o18 := L.o18
  change wp Γ Q X (cbAfterValSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
    poolMBV maxDBV hasObbtB ph2 ph3
    (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
    (workPtr + BitVec.ofNat 64 o0) (workPtr + BitVec.ofNat 64 o1) (workPtr + BitVec.ofNat 64 o2)
    (BitVec.ofNat 64 o3) (certPtr + 64#64) compPtrV) mP
  unfold cbAfterValSub
  let RbufsInit : Mem 64 → Prop :=
    cbBufsInitSh probPtr certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18
      pb psP cws sb0 tailBs R
  let RstInitSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RbufsInit)
  dsimp only at hmP
  have hmStInit : (array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆ RstInitSh) mP := by
    dsimp only [RstInitSh, RbufsInit, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13,
      o14, o15, o16, o17, o18]
    unfold Shield; exact sep_cast hmP (by fperm)
  clear hmP
  have ho3Lt : o3 < 2 ^ 50 := by
    dsimp only [o3, L, mkCbOffs]
    have hM64 : l0c1PoolM flagsBit ≤ 64 := by unfold l0c1MaxM at hMM; exact hMM
    have hp16k : ph3.toNat ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
    have hMp := Nat.mul_le_mul hM64 hp16k; omega
  obtain ⟨hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17⟩ :=
    cb_st_offs (o3 := o3) (o4 := o4) (o5 := o5) (o6 := o6) (o7 := o7) (o8 := o8)
      (o9 := o9) (o10 := o10) (o11 := o11) (o12 := o12) (o13 := o13) (o14 := o14)
      (o15 := o15) (o16 := o16) (o17 := o17)
      hnM hpM hdM hMaxDEq ho3Lt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let stW1 :=
    [stW0.getD 0 0#64, stW0.getD 1 0#64, stW0.getD 2 0#64, stW0.getD 3 0#64, stW0.getD 4 0#64,
     stW0.getD 5 0#64, stW0.getD 6 0#64,
     workPtr + BitVec.ofNat 64 o0, workPtr + BitVec.ofNat 64 o1, workPtr + BitVec.ofNat 64 o4,
     workPtr + BitVec.ofNat 64 o5, workPtr + BitVec.ofNat 64 o6, workPtr + BitVec.ofNat 64 o7,
     workPtr + BitVec.ofNat 64 o8, workPtr + BitVec.ofNat 64 o9, workPtr + BitVec.ofNat 64 o10,
     workPtr + BitVec.ofNat 64 o11, workPtr + BitVec.ofNat 64 o12, workPtr + BitVec.ofNat 64 o13,
     workPtr + BitVec.ofNat 64 o14, workPtr + BitVec.ofNat 64 o15, workPtr + BitVec.ofNat 64 o16,
     workPtr + BitVec.ofNat 64 o17,
     stW0.getD 23 0#64, stW0.getD 24 0#64, stW0.getD 25 0#64, stW0.getD 26 0#64, stW0.getD 27 0#64,
     stW0.getD 28 0#64, stW0.getD 29 0#64, stW0.getD 30 0#64, stW0.getD 31 0#64, stW0.getD 32 0#64,
     stW0.getD 33 0#64, stW0.getD 34 0#64, stW0.getD 35 0#64, stW0.getD 36 0#64, stW0.getD 37 0#64,
     stW0.getD 38 0#64]
  have hstW1Ptrs : CbStW1Ptrs workPtr o0 o1 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      stW1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmStInit' : (array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆ RstInitSh) mP := hmStInit
  clear hmStInit
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hmStInit' ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      refine with_wp_st_mem (P := array64 stPtr stW1 ⋆ RstInitSh) ?_ fun m1 hm1 => ?_
      · rename (array64 stPtr _ ⋆ RstInitSh) _ => hmLast
        have hPk18Eq : ∀ (pk18 : List (BitVec 64)) (m : Mem 64),
            (array64 stPtr pk18 ⋆ RstInitSh) m → pk18 = stW1 →
            (array64 stPtr stW1 ⋆ RstInitSh) m := fun _ _ hm h => h ▸ hm
        refine hPk18Eq _ _ hmLast ?_
        clear hstPtr hPn hPp hPoolMEq hMaxDEq hFlagsEq hKEq hDminEq hNcEq hNeEq
        clear hCompPtrEq hpwsB hcwsB
          hCertArr hmLast hmStInit' hstW1Ptrs hHasObbt htailLen htailObbt
          hWorkRejoin hQ hProbSp hCertSp hValP hValidP hLam0Fin hLayout hDminOk hsb0Wf
          hSubLo hSubHi hMulHi hDivHi hObbtNonneg hReplay hCertUnseenX
          hclenDiv hcwsGe8 hcb60 hwb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask _hn1 hnM _hp1
          hpM hM1 hMM hd1 hdM hkLeP ho3Lt
        subst_vars
        rw [hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17]
        exact list39_sets_ptrs_eq stW0 hstW0L 0#64 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      subst hstPtr
      have ho2Def : o2 = 64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8 := rfl
      refine wp_join_group (ts := [])
        (fun () mA =>
          ∃ (psEff : BwenL0C1ProbStruct) (Rtail : Mem 64 → Prop),
            ValidatedL0C1Prob psEff pbP P ∧
            (l0c1HasObbt flagsBit = true →
              psEff.pHi = (workPtr + BitVec.ofNat 64 o17) + BitVec.ofNat 64 (8 * P.p) ∧
              (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)) ∧
            (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
              (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 o3) stW' ⋆
                array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
                  o17 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
            CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail ∧
            (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
              Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
                0#64] ⋆
                array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
                  o17 psEff pbP cws sb0 Rtail)) mA)
        (fun _ () mA ⟨psEff, Rtail, hValEff, hObbtHyp, hErrCb, hPackCb, hmA⟩ => by
          fsplit_wp (cb_after_obbt_wp hSubLo hSubHi hMulHi hDivHi hReplay hCertUnseenX
            hclenDiv hcwsGe8 hcb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask hDminOk
            hnM hpM hM1 hMM hd1 hdM hkLeP hPn hPp hPoolMEq hMaxDEq
            hFlagsEq hKEq hDminEq hNcEq hNeEq hCompPtrEq
            hLayout hpwsB hcwsB hCertSp hValP hValEff hObbtHyp hValidP hLam0Fin
            rfl hstW1Ptrs hsb0Wf hErrCb hPackCb hmA hQ))
        (fun Jobbt hJobbt => ?_)
      have hm1Prob : ((L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
          array64 probPtr (pws.take 8)) ⋆
          (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
           array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)) m1 := by
        dsimp only [RstInitSh, RbufsInit] at hm1; unfold cbBufsInitSh Shield at hm1
        have h1 := cb_obbt_unpack_nonneg ▸ hm1
        rw [← hpwsB, ho2Def, hProbSp.2.2.2.2.2.2.2, ← ho2Def] at h1; exact h1
      by_cases hob : l0c1HasObbt flagsBit = true
      · have hobT : hasObbtB = true := hHasObbt.trans hob
        rw [hobT]
        let Rnn : Mem 64 → Prop :=
          array64 probPtr (pws.take 8) ⋆
          (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
           array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
           array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
           array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)
        have hmNnPre : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆ Rnn) m1 := by
          dsimp only [Rnn]; exact cb_obbt_nn_pre ▸ hm1Prob
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call (vs := (workPtr + BitVec.ofNat 64 o2, ())) rfl
              (hObbtNonneg _ m1 _ X ⟨psP, pbP, P, Rnn, hmNnPre, hValP, fun okNN hPostNN => ?_⟩)
            cases okNN
            · have hmNnFail : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64,
                  0#64, 0#64, 0#64] ⋆
                  Shield ((L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
                    array64 probPtr (pws.take 8)) ⋆
                    (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
                     array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                     array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
                     array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
                     array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
                     array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
                     array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
                     array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
                     bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R))) m1 := by
                unfold Shield; exact cb_obbt_nn_fail_sh ▸ hm1Prob
              clear hm1 hm1Prob hmNnPre
              sym => fsteps; tactic =>
                rename_i hmPost
                unfold Shield at hmPost
                have h1 := cb_obbt_repack_nn_fail ▸ hmPost
                rw [ho2Def, ← hProbSp.2.2.2.2.2.2.2, ← ho2Def, hpwsB] at h1
                obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ := hWorkRejoin
                  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64]
                  psP.toWords stW1 sb0 tailBs rfl rfl rfl hsb0Wf rfl
                refine hQ 0#64 wb' _ hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
                rw [← hwb'Eq, hCertArr]; unfold BwenL0C1ProbMem at h1
                exact cb_obbt_nn_fail_out ▸ h1
            obtain ⟨hLoAll0, hXAllNN0⟩ := hPostNN rfl
            have hXAllNN : ∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j := fun i j => (hXAllNN0 i j).2
            obtain ⟨effHi0, heffHi0L, _, hTailSplit⟩ := carve_u64_region
              (a := workPtr + BitVec.ofNat 64 o18) (bs := tailBs) ph3.toNat
              (htailObbt hob) (by omega)
            have ho18Lt : o18 < 2 ^ 60 := by
              have htl : o18 + tailBs.length = wb.length := htailLen; omega
            have ho17d : o17 + ph3.toNat * 8 = o18 := rfl
            have hNatEq : o17 + 8 * ph3.toNat = o18 := by
              rw [Nat.mul_comm 8 ph3.toNat]; exact ho17d
            have ho18Eq : (workPtr + BitVec.ofNat 64 o17) + ph3 * (8 : BitVec 64) =
                workPtr + BitVec.ofNat 64 o18 := by
              have hp16k : ph3.toNat ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
              have hp8 : ph3 * (8 : BitVec 64) = BitVec.ofNat 64 (8 * ph3.toNat) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
                  show ((8 : BitVec 64)).toNat = 8 from rfl]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hp8, bv64_add_ofNat_assoc workPtr o17 (8 * ph3.toNat) (by omega), hNatEq]
            let Rcopy : Mem 64 → Prop :=
              Shield (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
                array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
                  0#64] ⋆
                array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                array64 probPtr (pws.take 8) ⋆
                array64 psP.pX pbP.xWs ⋆ array64 psP.pY pbP.yWs ⋆
                array64 psP.pLamPos pbP.lpWs ⋆ array64 psP.pLamNeg pbP.lnWs ⋆
                array64 psP.pRho pbP.rhoWs ⋆ array64 psP.pLo pbP.loWs ⋆
                array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
                array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
                array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
                array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
                array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
                array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
                array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
                array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
                bytes (workPtr + BitVec.ofNat 64 o18 + BitVec.ofNat 64 (8 * ph3.toNat))
                  (tailBs.drop (8 * ph3.toNat)) ⋆ R)
            have hmCopy0 : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
                Shield (array64 (workPtr + BitVec.ofNat 64 o2) psP.toWords ⋆
                  array64 psP.pHi pbP.hiWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o18) effHi0 ⋆
                  array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
                    0#64] ⋆
                  array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
                  array64 probPtr (pws.take 8) ⋆
                  array64 psP.pX pbP.xWs ⋆ array64 psP.pY pbP.yWs ⋆
                  array64 psP.pLamPos pbP.lpWs ⋆ array64 psP.pLamNeg pbP.lnWs ⋆
                  array64 psP.pRho pbP.rhoWs ⋆ array64 psP.pLo pbP.loWs ⋆
                  array64 certPtr cws ⋆ array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
                  array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
                  array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
                  array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
                  array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
                  array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
                  bytes (workPtr + BitVec.ofNat 64 o18 + BitVec.ofNat 64 (8 * ph3.toNat))
                    (tailBs.drop (8 * ph3.toNat)) ⋆ R)) m1 := by
              rw [hTailSplit] at hm1Prob; unfold L0C1ProbMem BwenL0C1ProbMem at hm1Prob
              unfold Shield; exact cb_obbt_to_copy0 ▸ hm1Prob
            clear hm1 hm1Prob hmNnPre
            sym =>
              fsteps_nogrp
              ftactic =>
                have hmLoop0 : (array64 (workPtr + BitVec.ofNat 64 o2)
                    [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
                     psP.pRho, psP.pLo, psP.pHi] ⋆
                    array64 psP.pHi pbP.hiWs ⋆
                    array64 (workPtr + BitVec.ofNat 64 o18) effHi0 ⋆ Rcopy) m1 := by
                  unfold Shield at hmCopy0; dsimp only [Rcopy]; unfold Shield
                  unfold BwenL0C1ProbStruct.toWords at hmCopy0
                  exact cb_obbt_to_loop0 ▸ hmCopy0
                clear hmCopy0
                have hstW1Len : stW1.length = 39 := rfl
                have hst22 : stW1[22]'(by omega) = workPtr + BitVec.ofNat 64 o17 := rfl
                rw [hst22, ho18Eq]
                refine cb_obbt_copy_loop_wp hpM (by rw [← hPp]; exact hValP.hhiL) heffHi0L hmLoop0
                  fun mA hmAfterStore => head_wp_jump (vs := ()) rfl rfl (hJobbt () mA ?_)
                obtain ⟨hErrY, hPackY⟩ := cb_obbt_mk_pack_yes hwb60 htailLen (htailObbt hob)
                  hPp hLayout hValP hpwsB hCertArr hsb0Wf hWorkRejoin hQ
                let psEff : BwenL0C1ProbStruct :=
                  { psP with pHi := workPtr + BitVec.ofNat 64 o18 }
                let Rtail : Mem 64 → Prop :=
                  array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
                  bytes (workPtr + BitVec.ofNat 64 o18 + BitVec.ofNat 64 (8 * ph3.toNat))
                    (tailBs.drop (8 * ph3.toNat)) ⋆ R
                have hValEff : ValidatedL0C1Prob psEff pbP P :=
                  validatedL0C1Prob_with_pHi hValP (workPtr + BitVec.ofNat 64 o18)
                have hObbtHypY : l0c1HasObbt flagsBit = true →
                    psEff.pHi = (workPtr + BitVec.ofNat 64 o17) + BitVec.ofNat 64 (8 * P.p) ∧
                    (∀ j : Fin P.p, P.lo j = some 0) ∧
                    (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j) := fun _ => by
                  refine ⟨?_, hLoAll0, hXAllNN⟩
                  dsimp only [psEff]
                  rw [hPp, bv64_add_ofNat_assoc workPtr o17 (8 * ph3.toNat) (by omega), hNatEq]
                refine ⟨psEff, Rtail, hValEff, hObbtHypY, hErrY, hPackY, ?_⟩
                dsimp only [Rcopy] at hmAfterStore; unfold Shield at hmAfterStore
                unfold cbBufsEffSh Shield L0C1ProbMem BwenL0C1ProbMem
                  BwenL0C1ProbStruct.toWords
                dsimp only [psEff, Rtail]
                exact cb_obbt_unp_copy ▸ hmAfterStore
      · have hobF : l0c1HasObbt flagsBit = false := Bool.eq_false_iff.mpr hob
        have hobFB : hasObbtB = false := hHasObbt.trans hobF
        rw [hobFB]
        sym =>
          fsteps_nogrp
          tactic =>
            obtain ⟨hErrN, hPackN⟩ := cb_obbt_mk_pack_no hobF hpwsB hCertArr
              hProbSp.2.2.2.2.2.2.2 hsb0Wf hWorkRejoin hQ
            let Rtail : Mem 64 → Prop :=
              array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R
            refine ⟨psP, Rtail, hValP, fun h => absurd h hob, hErrN, hPackN, ?_⟩
            unfold cbBufsEffSh Shield; dsimp only [Rtail]
            exact cb_obbt_repack_no ▸ hm1Prob

private theorem cb_move3_front {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 :
  Mem 64 → Prop} :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17 ⋆ A18) =
    (A2 ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17 ⋆ A18)) := by ac_rfl

private theorem cb_move4_front {H A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18
  : Mem 64 → Prop} :
    (H ⋆ A2 ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ A18)) =
    (H ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17 ⋆ A18) := by ac_rfl

private theorem cb_pack_init {P0 P1 C H A0 A1 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
  A18 R : Mem 64 → Prop} :
    (P0 ⋆ P1 ⋆ C ⋆ H ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) =
    (A3 ⋆ H ⋆ A6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

private theorem cb_work_ptrs {poolMBV ph3 : BitVec 64} {M : Nat}
    (hPoolMEq : poolMBV.toNat = M) (hMM : M ≤ l0c1MaxM) (hpM : ph3.toNat ≤ l0c1MaxP) :
    (64 + poolMBV * 8) = BitVec.ofNat 64 (64 + M * 8) ∧
    (64 + poolMBV * 8 + poolMBV * ph3 * 8) = BitVec.ofNat 64 (64 + M * 8 + M * ph3.toNat * 8) ∧
    (64 + poolMBV * 8 + poolMBV * ph3 * 8 + ((80 + 7) &&& ~~~7)) =
      BitVec.ofNat 64 (64 + M * 8 + M * ph3.toNat * 8 + 80) := by
  have hM64 : M ≤ 64 := by unfold l0c1MaxM at hMM; exact hMM
  have hp16k : ph3.toNat ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hMp : M * ph3.toNat ≤ 64 * 16384 := Nat.mul_le_mul hM64 hp16k
  have h80 : (((80 : BitVec 64) + 7) &&& ~~~7) = 80#64 := by decide
  have h64 : (64 : BitVec 64).toNat = 64 := rfl
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have h1 : (64 + poolMBV * 8) = BitVec.ofNat 64 (64 + M * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, hPoolMEq, h64, h8]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : M * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 64 + M * 8 < 2 ^ 64)]
  have h2 : (64 + poolMBV * 8 + poolMBV * ph3 * 8) = BitVec.ofNat 64 (64 + M * 8 + M * ph3.toNat *
    8) := by
    rw [h1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, hPoolMEq, h8]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 64 + M * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : M * ph3.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : M * ph3.toNat * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 64 + M * 8 + M * ph3.toNat * 8 < 2 ^ 64)]
  refine ⟨h1, h2, ?_⟩
  rw [h2, h80]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 80 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 64 + M * 8 + M * ph3.toNat * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 64 + M * 8 + M * ph3.toNat * 8 + 80 < 2 ^ 64)]

private theorem cb_after_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hValidate : Γ.Has "l0c1_validate_prob" l0c1ValidateProbSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      : BitVec 64}
    {compDB hasObbtB : Bool}
    {pb cb wb : List UInt8} {pws cws stW0 : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {sb0 : L0C1Bufs} {tailBs : List UInt8}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length)
    (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hCompD : compDB = l0c1HasCompDist flagsBit) (hHasObbt : hasObbtB = l0c1HasObbt flagsBit)
    (htailLen : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 +
      tailBs.length = wb.length)
    (htailObbt : l0c1HasObbt flagsBit = true → 8 * ph3.toNat ≤ tailBs.length)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hn1 : 1 ≤ ph2.toNat) (hnM : ph2.toNat ≤ bwenMaxDim)
    (_hp1 : 1 ≤ ph3.toNat) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hpsN : psP.n = ph2) (hpsP : psP.p = ph3)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hstW0L : stW0.length = 39)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hmP :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psP ⋆
        array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        cbWorkRest workPtr L.o0 L.o1 L.o3 L.o4 L.o5 L.o6 L.o7 L.o8 L.o9 L.o10 L.o11 L.o12 L.o13
          L.o14 L.o15 L.o16 L.o17 L.o18 stW0 sb0 tailBs ⋆
        R) mP)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterParseSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
      poolMBV maxDBV compDB hasObbtB ph2 ph3
      (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
      (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
      (workPtr + BitVec.ofNat 64 L.o0) (workPtr + BitVec.ofNat 64 L.o1) (workPtr +
        BitVec.ofNat 64 L.o2)
      (BitVec.ofNat 64 L.o3)) mP := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5
  let o6 := L.o6; let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10
  let o11 := L.o11; let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17; let o18 := L.o18
  change wp Γ Q X (cbAfterParseSub certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit
    poolMBV maxDBV compDB hasObbtB ph2 ph3
    (BitVec.ofNat 64 (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))
    (BitVec.ofNat 64 (bwenAlign8 ph3.toNat))
    (workPtr + BitVec.ofNat 64 o0) (workPtr + BitVec.ofNat 64 o1) (workPtr + BitVec.ofNat 64 o2)
    (BitVec.ofNat 64 o3)) mP
  dsimp only at hmP
  unfold cbAfterParseSub
  have hProbSp := parsedL0C1Prob_split (bufPtr := probPtr) (probOutPtr :=
    workPtr + BitVec.ofNat 64 o2) hLayout
  have hCertSp := l0c1_cert_split_lam0_comp (certPtr := certPtr) hpM hcwsTail
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  let compPtrV : BitVec 64 :=
    if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat)) else 0#64
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_eb (ts := [i64])
        (fun (cp, ()) => cp = compPtrV)
        (fun Jcp hJcp => by
          sym =>
            fsteps_nogrp
            · tactic =>
                have hcdT : l0c1HasCompDist flagsBit = true := by rw [← hCompD]; assumption
                dsimp only [compPtrV]; rw [ite_eq_left hcdT, BitVec.add_assoc]
                apply congrArg (certPtr + ·); apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (8 : BitVec 64).toNat = 8 from rfl]
                rw [Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega),
                  Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega),
                  Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega),
                  Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)]; omega
            · tactic =>
                have hcdF : l0c1HasCompDist flagsBit = false := by rw [← hCompD]; assumption
                dsimp only [compPtrV]; rw [ite_eq_right (by rw [hcdF]; decide)]; rfl)
        (fun _ (cp, ()) hcpEq => ?_)
      subst hcpEq
      let Rval : Mem 64 → Prop :=
        array64 probPtr (pws.take 8) ⋆
        array64 certPtr (cws.take 8) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
          if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
          (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0)) ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 stW0 sb0
          tailBs ⋆ R
      have hmValPre : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
          array64 (certPtr + 64#64) lam0Ws ⋆
          (if l0c1HasCompDist flagsBit then array64 compPtrV compWs else emp) ⋆ Rval) mP := by
        have h1 : ((bytes probPtr (bytes64 pws) ⋆
          BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP) ⋆
            (array64 certPtr cws ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
              cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 stW0
                sb0 tailBs ⋆ R)) mP := by
          rw [hpwsB]; exact sep_cast hmP (by ac_rfl)
        rw [hProbSp.2.2.2.2.2.2.2, hCertSp.2.2.2.2] at h1
        dsimp only [Rval, lam0Ws, compWs, compPtrV]
        by_cases hcd : l0c1HasCompDist flagsBit = true
        · simp only [hcd, ↓reduceIte] at h1 ⊢; exact sep_cast h1 (by ac_rfl)
        · have hcdF : l0c1HasCompDist flagsBit = false := Bool.eq_false_iff.mpr hcd
          simp only [hcdF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact sep_cast h1 (by ac_rfl)
      refine head_wp_call
        (vs := (workPtr + BitVec.ofNat 64 o2, certPtr + 64#64, compPtrV, nCompsBit, flagsBit,
          ())) rfl
        (hValidate _ mP _ X
          ⟨psP, pbP, lam0Ws, compWs, Rval, hmValPre,
            fun hcd => by rw [hpsP]; exact hCertSp.2.1 hcd,
            hProbSp.1, hProbSp.2.1, hProbSp.2.2.1, hProbSp.2.2.2.1,
            hProbSp.2.2.2.2.1, hProbSp.2.2.2.2.2.1, hProbSp.2.2.2.2.2.2.1,
            by rw [hpsP]; exact hCertSp.1,
            fun okV hValOk => ?_⟩)
      clear hmValPre
      cases okV
      · sym => fsteps; tactic =>
          obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ := hWorkRejoin
            [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64] psP.toWords stW0 sb0
            tailBs rfl rfl hstW0L hsb0Wf rfl
          have hRejSh : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64,
            0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o2) psP.toWords ⋆
              cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 stW0
                sb0 tailBs) =
              bytes workPtr wb' := by
            unfold cbWorkRest Shield; exact cb_move4_front.trans hwb'Eq
          refine hQ 0#64 wb' _ hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
          rw [← hRejSh, hCertArr]; unfold BwenL0C1ProbMem at *;
          exact sep_cast (by assumption) (by ac_rfl)
      obtain ⟨P, hValP, hValidP, hLam0Fin⟩ := hValOk rfl
      have hPn : P.n = ph2.toNat := by rw [← hValP.hn, hpsN]
      have hPp : P.p = ph3.toNat := by rw [← hValP.hp, hpsP]
      have hmPUnp : (array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆
          array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
          cbBufsInitSh probPtr certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
            o17 o18
            pb psP cws sb0 tailBs R) mP := by
        unfold cbWorkRest Shield at hmP
        unfold cbBufsInitSh Shield
        exact cb_pack_init ▸ hmP
      sym =>
        fstep; ftactic =>
          fsplit_wp (cb_after_val_wp hSubLo hSubHi hMulHi hDivHi hObbtNonneg hReplay hCertUnseenX
            hclenDiv hcwsGe8 hcb60 hwb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask hHasObbt
            htailLen htailObbt hDminOk
            hn1 hnM _hp1 hpM hM1 hMM hd1 hdM hkLeP hPn hPp hPoolMEq hMaxDEq
            hFlagsEq hKEq hDminEq hNcEq hNeEq rfl
            hLayout hpwsB hcwsB hCertArr hProbSp hCertSp hValP hValidP hLam0Fin
            hstW0L hsb0Wf hWorkRejoin hmPUnp hQ)

private theorem cb_after_min_eff_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hWorkBytes : Γ.Has "l0c1_work_bytes" l0c1WorkBytesSpec)
    (hParse : Γ.Has "l0c1_parse_prob_bytes" l0c1ParseProbBytesSpec)
    (hValidate : Γ.Has "l0c1_validate_prob" l0c1ValidateProbSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr plen certPtr workPtr wlen clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV
      maxDBV ph0 ph1 ph2 ph3 ph4 ph5 ph6 ph7 : BitVec 64}
    {compDB hasObbtB : Bool}
    {pb cb wb : List UInt8} {cws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hpl : pb.length = plen.toNat) (hwl : wb.length = wlen.toNat)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length)
    (hpHdrB : bytes64 [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] = pb.take 64)
    (hpSplit64 : bytes probPtr pb = (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
      bytes (probPtr + 64#64) (pb.drop 64)))
    (hcwsB : bytes64 cws = cb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hCompD : compDB = l0c1HasCompDist flagsBit) (hHasObbt : hasObbtB = l0c1HasObbt flagsBit)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hm0 : (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0)
    (hRetZeroWC : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterMinEffSub probPtr plen certPtr workPtr wlen clenW flagsBit kBit dminBit
      nCompsBit nEventsBit poolMBV maxDBV compDB hasObbtB) m0 := by
  unfold cbAfterMinEffSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call rfl (hWorkBytes (ph2, ph3, poolMBV, maxDBV, ()) m0 _ X ?_)
      unfold l0c1WorkBytesSpec; dsimp only
      sym =>
        fsteps_nogrp; fstep; ftactic =>
      have hJeBuf : J () m0 := by
        apply hJ () m0; sym => fsteps; tactic =>
          exact hRetZeroWC _ _ rfl (sep_cast (by assumption) (by ac_rfl))
      clear hJ
      sym =>
        fsteps_nogrp; ftactic =>
        have hNeedPos : 0 < l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
          (l0c1MaxDepth flagsBit) := by
          have hne : BitVec.ofNat 64 (l0c1WorkBytes ph2.toNat ph3.toNat poolMBV.toNat maxDBV.toNat)
            ≠ 0 := by assumption
          rw [hPoolMEq, hMaxDEq] at hne
          refine Classical.byContradiction fun h0 => ?_
          have hz : l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) =
            0 := by omega
          rw [hz] at hne; exact hne rfl
        have hDims : 1 ≤ ph2.toNat ∧ ph2.toNat ≤ bwenMaxDim ∧ 1 ≤ ph3.toNat ∧ ph3.toNat ≤ l0c1MaxP ∧
            1 ≤ l0c1PoolM flagsBit ∧ l0c1PoolM flagsBit ≤ l0c1MaxM ∧
            1 ≤ l0c1MaxDepth flagsBit ∧ l0c1MaxDepth flagsBit ≤ ph3.toNat + 2 := by
          unfold l0c1WorkBytes at hNeedPos
          by_cases hbad : (ph2.toNat == 0 || ph3.toNat == 0 || l0c1PoolM flagsBit == 0 ||
              l0c1MaxDepth flagsBit == 0 || ph2.toNat > bwenMaxDim || ph3.toNat > l0c1MaxP ||
              l0c1PoolM flagsBit > l0c1MaxM || l0c1MaxDepth flagsBit > ph3.toNat + 2) = true
          · simp [hbad] at hNeedPos
          · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
        rcases hDims with ⟨hn1, hnM, hp1, hpM, hM1, hMM, hd1, hdM⟩
        have hNeedLt : l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
            (l0c1MaxDepth flagsBit) < 2 ^ 60 := by
          have hMp : l0c1PoolM flagsBit * ph3.toNat ≤ l0c1MaxM * l0c1MaxP :=
            Nat.mul_le_mul hMM hpM
          have hds : l0c1MaxDepth flagsBit * bwenAlign8 ph3.toNat ≤ (l0c1MaxP + 2) * (l0c1MaxP +
            8) :=
            Nat.mul_le_mul (by omega) (by unfold bwenAlign8; omega)
          have hStr : bwenAlign8 ph3.toNat ≤ l0c1MaxP + 8 := by unfold bwenAlign8; omega
          have hcond : (ph2.toNat == 0 || ph3.toNat == 0 || l0c1PoolM flagsBit == 0 ||
              l0c1MaxDepth flagsBit == 0 || ph2.toNat > bwenMaxDim || ph3.toNat > l0c1MaxP ||
              l0c1PoolM flagsBit > l0c1MaxM || l0c1MaxDepth flagsBit > ph3.toNat + 2) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
          unfold l0c1WorkBytes
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, bwenOutHdrBytes, l0c1TileB]
          have h80 : bwenAlign8 80 = 80 := by decide
          have h312 : bwenAlign8 312 = 312 := by decide
          rw [h80, h312]; unfold bwenMaxDim l0c1MaxP l0c1MaxM at *; omega
        have hkLeP : kBit.toNat ≤ ph3.toNat := by omega
        refine wp_join_same_eb (ts := [i64])
          (fun (needFin, ()) =>
            needFin.toNat = l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
              (l0c1MaxDepth flagsBit) + (if l0c1HasObbt flagsBit then 8 * ph3.toNat else 0))
          (fun Jnd hJnd => by
            by_cases hob : l0c1HasObbt flagsBit = true
            · have hobT : hasObbtB = true := hHasObbt.trans hob
              rw [hobT]
              sym => fsteps_nogrp; tactic =>
                simp only [hob, ↓reduceIte]
                rw [BitVec.toNat_add, BitVec.toNat_mul, hPoolMEq, hMaxDEq, BitVec.toNat_ofNat,
                  show (8 : BitVec 64).toNat = 8 from rfl]
                have hp16k : ph3.toNat ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
                rw [Nat.mod_eq_of_lt (by omega : l0c1WorkBytes _ _ _ _ < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : ph3.toNat * 8 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega)]; omega
            · have hobF : l0c1HasObbt flagsBit = false := Bool.eq_false_iff.mpr hob
              have hobFB : hasObbtB = false := hHasObbt.trans hobF
              rw [hobFB]
              sym => fsteps_nogrp; tactic =>
                simp only [hobF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                rw [hPoolMEq, hMaxDEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (fun _ (needFin, ()) hNeedFinEq => ?_)
        sym =>
          fsteps_nogrp
          · fsteps; tactic => exact hRetZeroWC _ _ rfl (sep_cast (by assumption) (by ac_rfl))
          · ftactic =>
            have hwGeNeedFin : l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
                (l0c1MaxDepth flagsBit) + (if l0c1HasObbt flagsBit then 8 * ph3.toNat else 0) ≤
                wb.length := by
              have h1 : needFin.toNat ≤ wlen.toNat := by omega
              rw [hNeedFinEq, ← hwl] at h1; exact h1
            have hwGeNeed : l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
                (l0c1MaxDepth flagsBit) ≤ wb.length := by omega
            refine wp_join_same_eb (ts := [i64])
              (fun (compOff, ()) =>
                compOff.toNat = if l0c1HasCompDist flagsBit then ph3.toNat else 0)
              (fun Jht hJht => by
                by_cases hcd : l0c1HasCompDist flagsBit = true
                · have hcT : compDB = true := hCompD.trans hcd
                  rw [hcT]
                  sym => fsteps_nogrp; tactic => simp only [hcd, ↓reduceIte]
                · have hcdF : l0c1HasCompDist flagsBit = false := Bool.eq_false_iff.mpr hcd
                  have hcF : compDB = false := hCompD.trans hcdF
                  rw [hcF]
                  sym =>
                    fsteps_nogrp
                    tactic => simp only [hcdF, Bool.false_eq_true, ↓reduceIte]; rfl)
              (fun _ (compOff, ()) hCompOffEq => ?_)
            let htBV : BitVec 64 := (8#64 + ph3) + compOff
            have hHtEq : htBV.toNat = 8 + ph3.toNat +
              if l0c1HasCompDist flagsBit then ph3.toNat else 0 := by
              have hp16k : ph3.toNat ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
              have hlt1 : 8 + ph3.toNat < 2 ^ 64 :=
                Nat.lt_of_le_of_lt (Nat.add_le_add_left hp16k 8) (by decide)
              have hlt2 : 8 + ph3.toNat + ph3.toNat < 2 ^ 64 :=
                Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hp16k 8) hp16k) (by decide)
              have hlt3 : 8 + ph3.toNat + 0 < 2 ^ 64 := by simpa using hlt1
              dsimp only [htBV]
              rw [BitVec.toNat_add, BitVec.toNat_add, hCompOffEq]
              have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
              rw [h8, Nat.mod_eq_of_lt hlt1]
              by_cases hcd : l0c1HasCompDist flagsBit = true
              · rw [ite_eq_left hcd, Nat.mod_eq_of_lt hlt2]
              · rw [ite_eq_right hcd, Nat.mod_eq_of_lt hlt3]
            sym =>
              fsteps_nogrp
              · fsteps; tactic => exact hRetZeroWC _ _ rfl (sep_cast (by assumption) (by ac_rfl))
              · ftactic =>
                have hcwsTail : 8 + ph3.toNat +
                    (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length := by
                  have hle : 8 + ph3.toNat + compOff.toNat ≤ clenW.toNat := by assumption
                  rw [hCompOffEq, hclenDiv] at hle; exact hle
                obtain ⟨probW0, stW0, sb0, tailBs, hprW0L, hstW0L, hsb0Wf, htailLen, hWorkCarve,
                  hWorkRejoin⟩ :=
                  (l0c1_work_carve (workPtr := workPtr) hn1 hnM hp1 hpM hM1 hMM hd1 hdM hwGeNeed
                    hwb60).carved
                have htailObbt : l0c1HasObbt flagsBit = true → 8 * ph3.toNat ≤ tailBs.length := by
                  intro hob
                  rw [ite_eq_left hob] at hwGeNeedFin
                  have ho18EqW : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
                      (l0c1MaxDepth flagsBit)).o18 =
                      l0c1WorkBytes ph2.toNat ph3.toNat (l0c1PoolM flagsBit)
                        (l0c1MaxDepth flagsBit) := by
                    have hcond : (ph2.toNat == 0 || ph3.toNat == 0 || l0c1PoolM flagsBit == 0 ||
                        l0c1MaxDepth flagsBit == 0 || ph2.toNat > bwenMaxDim ||
                        ph3.toNat > l0c1MaxP || l0c1PoolM flagsBit > l0c1MaxM ||
                        l0c1MaxDepth flagsBit > ph3.toNat + 2) = false := by
                      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
                      omega
                    unfold mkCbOffs l0c1WorkBytes
                    simp only [hcond, Bool.false_eq_true, ↓reduceIte, bwenOutHdrBytes]
                    have h80 : bwenAlign8 80 = 80 := by decide
                    have h312 : bwenAlign8 312 = 312 := by decide
                    rw [h80, h312]; omega
                  omega
                let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
                let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
                let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
                let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
                let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
                let o16 := L.o16; let o17 := L.o17; let o18 := L.o18
                obtain ⟨ps0, hps0Eq⟩ := bwenL0C1Prob_of_words (workPtr +
                  BitVec.ofNat 64 o2) probW0 hprW0L
                have ho0Ptr : workPtr + 64 = workPtr + BitVec.ofNat 64 o0 := rfl
                obtain ⟨ho1Off, ho2Off, ho3Off⟩ := cb_work_ptrs hPoolMEq hMM hpM
                have ho1Ptr : workPtr + (64 + poolMBV * 8) = workPtr + BitVec.ofNat 64 o1 := by
                  rw [ho1Off]; rfl
                have ho2Ptr : workPtr + (64 + poolMBV * 8 + poolMBV * ph3 * 8) = workPtr +
                  BitVec.ofNat 64 o2 := by rw [ho2Off]; rfl
                have hWorkCarveSh : bytes (workPtr + 64#64) (wb.drop 64) =
                    (array64 (workPtr + BitVec.ofNat 64 o2) probW0 ⋆
                     cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
                       o18 stW0 sb0 tailBs) := by
                  unfold cbWorkRest Shield; exact hWorkCarve.trans cb_move3_front
                let Rparse : Mem 64 → Prop :=
                  array64 certPtr cws ⋆
                  array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
                    0#64] ⋆
                  cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18
                    stW0 sb0 tailBs ⋆ R
                refine head_wp_call
                  (vs := (probPtr, plen, workPtr + BitVec.ofNat 64 o2,
                    ())) (by dsimp only [vals]; rw [ho2Ptr]; rfl)
                  (hParse _ _ _ X
                    ⟨pb, ps0, Rparse,
                      by
                        have h0 := hm0
                        rw [hWorkCarveSh, hps0Eq] at h0
                        have h1 : ((array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
                            bytes (probPtr + 64#64) (pb.drop 64)) ⋆
                            (BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 o2) ps0 ⋆ Rparse)) m0 := by
                          dsimp only [Rparse]; exact sep_cast h0 (by ac_rfl)
                        rw [← hpSplit64] at h1; exact sep_cast h1 (by ac_rfl),
                      hpl.symm, hpb60, fun okP psP mP hmP hParseOk => ?_⟩)
                cases okP
                · dsimp only [Rparse] at hmP
                  sym => fsteps; tactic =>
                    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ := hWorkRejoin
                      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64,
                        0#64] psP.toWords stW0 sb0 tailBs
                      rfl rfl hstW0L hsb0Wf rfl
                    have hRejSh : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64,
                      0#64, 0#64, 0#64] ⋆
                        array64 (workPtr + BitVec.ofNat 64 o2) psP.toWords ⋆
                        cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
                          o17 o18 stW0 sb0 tailBs) =
                        bytes workPtr wb' := by
                      unfold cbWorkRest Shield; exact cb_move4_front.trans hwb'Eq
                    refine hQ 0#64 wb' _ hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
                    rw [← hRejSh, hCertArr]; unfold BwenL0C1ProbMem at *;
                    exact sep_cast (by assumption) (by ac_rfl)
                obtain ⟨_, _, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hParseOk rfl
                have hpwsTake8 : pws.take 8 = [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] := by
                  apply bytes64_inj
                  rw [bytes64_take_eq pws 8, hpwsB, ← hpHdrB]
                have hpsN : psP.n = ph2 := by
                  have h1 := hLayout.2.2.2.1
                  have h2 : (pws.take 8).getD 2 0#64 = pws.getD 2 0#64 := by
                    simp [List.getD_eq_getElem?_getD]
                  rw [← h1, ← h2, hpwsTake8]; rfl
                have hpsP : psP.p = ph3 := by
                  have h1 := hLayout.2.2.2.2.1
                  have h2 : (pws.take 8).getD 3 0#64 = pws.getD 3 0#64 := by
                    simp [List.getD_eq_getElem?_getD]
                  rw [← h1, ← h2, hpwsTake8]; rfl
                have hStrBV : ((ph3 + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  change ((ph3 + 7#64) &&& ~~~7#64).toNat = _
                  rw [bwenAlign8_bv_eq ph3 (by unfold l0c1MaxP at hpM; omega), BitVec.toNat_ofNat]
                  exact (Nat.mod_eq_of_lt (by unfold bwenAlign8 l0c1MaxP at *; omega)).symm
                have hHtBV : (8 + ph3) + compOff = BitVec.ofNat 64 (8 + ph3.toNat +
                  if l0c1HasCompDist flagsBit then ph3.toNat else 0) := by
                  apply BitVec.eq_of_toNat_eq
                  change htBV.toNat = _
                  rw [hHtEq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by unfold l0c1MaxP at hpM; omega)]
                have ho3Off' : (64 + poolMBV * 8 + poolMBV * ph3 * 8 + ((80 + 7) &&& ~~~7)) =
                  BitVec.ofNat 64 o3 := ho3Off
                have hmP' : (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
                    array64 certPtr cws ⋆
                    array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
                      0#64] ⋆
                    cbWorkRest workPtr o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
                      o18 stW0 sb0 tailBs ⋆
                    R) mP := by
                  dsimp only [Rparse] at hmP; exact sep_cast hmP (by ac_rfl)
                sym =>
                  fstep; ftactic =>
                    rw [hStrBV, hHtBV, ho0Ptr, ho1Ptr, ho2Ptr, ho3Off']
                    fsplit_wp (cb_after_parse_wp hSubLo hSubHi hMulHi hDivHi hValidate hObbtNonneg
                      hReplay hCertUnseenX
                      hclenDiv hcwsGe8 hcb60 hwb60 hcwsTail hMagic hVer hTolF hTolNN hFlagsMask
                      hFlagsEq hKEq hDminEq hNcEq hNeEq hPoolMEq hMaxDEq hCompD hHasObbt htailLen
                      htailObbt hDminOk
                      hn1 hnM hp1 hpM hM1 hMM hd1 hdM hkLeP hpsN hpsP
                      hLayout hpwsB hcwsB hCertArr hstW0L hsb0Wf hWorkRejoin hmP' hQ)

set_option maxRecDepth 2000 in
private theorem cb_after_guards_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hWorkBytes : Γ.Has "l0c1_work_bytes" l0c1WorkBytesSpec)
    (hParse : Γ.Has "l0c1_parse_prob_bytes" l0c1ParseProbBytesSpec)
    (hValidate : Γ.Has "l0c1_validate_prob" l0c1ValidateProbSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hpl : pb.length = plen.toNat) (hcl : cb.length = clen.toNat) (hwl : wb.length = wlen.toNat)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hpGe64 : 64 ≤ pb.length) (hcGe64 : 64 ≤ cb.length)
    (hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64)
    (hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64)
    (hm0 : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0)
    (hRetZeroHdr : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr ows ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterGuardsSub probPtr plen certPtr clen workPtr wlen) m0 := by
  unfold cbAfterGuardsSub
  have hpMod8 : pb.length % 8 = 0 := by rw [hpl]; exact mod8_of_or_and7 probPtr plen hpAl
  have hcMod8 : cb.length % 8 = 0 := by rw [hcl]; exact mod8_of_or_and7 certPtr clen hcAl
  obtain ⟨cws, hcwsL, hcwsB, hCertArr⟩ := bytes_to_array64_of_mod8 (a := certPtr) hcMod8 (by omega)
  have hcwsGe8 : 8 ≤ cws.length := by omega
  have hclenDiv : (clen / 8#64).toNat = cws.length := by
    rw [BitVec.toNat_udiv, ← hcl]; have : (8#64 : BitVec 64).toNat = 8 := rfl; rw [this, hcwsL]
  obtain ⟨pHdr0, hpHdrL, hpHdrB, hpSplit64⟩ := split_work_hdr64 (workPtr := probPtr) hpGe64 hpb60
  obtain ⟨ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7, rfl⟩ := list_len8_elim pHdr0 hpHdrL
  have hmWC : (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
      bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0 := by
    rw [hpSplit64, hCertArr] at hm0; exact sep_cast hm0 (by ac_rfl)
  have hRetZeroWC : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (array64 probPtr [ph0, ph1, ph2, ph3, ph4, ph5, ph6, ph7] ⋆
        bytes (probPtr + 64#64) (pb.drop 64) ⋆ array64 certPtr cws ⋆
        array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro ows m' howL hm'
    refine hRetZeroHdr ows m' howL ?_; rw [hpSplit64, hCertArr]; exact sep_cast hm' (by ac_rfl)
  clear hm0
  sym =>
    fsteps_nogrp
    fstep; ftactic =>
      have hJeHdr : J () m0 := by
        apply hJ () m0; sym => fsteps; tactic =>
          exact hRetZeroWC _ _ rfl (sep_cast (by assumption) (by ac_rfl))
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          let flagsBit := cws.getD 3 0#64
          let kBit := cws.getD 4 0#64
          let dminBit := cws.getD 5 0#64
          let nCompsBit := cws.getD 6 0#64
          have hc0 : cws[0]'(by omega) = cws.getD 0 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
          have hc1 : cws[1]'(by omega) = cws.getD 1 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
          have hc2 : cws[2]'(by omega) = cws.getD 2 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
          have hc3 : cws[3]'(by omega) = flagsBit := getElem_eq_getD cws 0#64 (by omega) rfl
          have hMagic : cws.getD 0 0#64 = l0c1Magic := by rw [← hc0]; unfold l0c1Magic; assumption
          have hVer : cws.getD 1 0#64 = l0c1Version := by rw [← hc1]; unfold l0c1Version; assumption
          have hTolF : f64IsFinite (cws.getD 2 0#64) = true := by
            rw [← hc2]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64) := by
            rw [← hc2] at hTolF ⊢; exact (fcmpLeaf_ge_zero_iff hTolF).mp (by assumption)
          have hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64 := by
            rw [← hc3]; assumption
          refine wp_join_same_eb (ts := [])
            (fun () => if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
              0 < f64ValRat dminBit else dminBit = 0#64)
            (fun Jme hJme => by
              sym =>
                fsteps_nogrp
                · fstep; ftactic =>
                    have hJeMe : J () m0 := by
                      apply hJ () m0; sym => fsteps; tactic =>
                        exact hRetZeroWC _ _ rfl (sep_cast (by assumption) (by ac_rfl))
                    clear hJ; sym =>
                      fsteps_nogrp
                      tactic =>
                        have hmeT : l0c1HasMinEff flagsBit = true := by
                          unfold l0c1HasMinEff l0c1FlagMinEff; rw [← hc3]
                          have hne : (cws[3]'(by omega) &&& 4#64) ≠ 0#64 := by assumption
                          simp [hne]
                        rw [ite_eq_left hmeT]
                        have hc5' : cws[5]'(by omega) = dminBit :=
                          getElem_eq_getD cws 0#64 (by omega) rfl
                        have hdF : f64IsFinite dminBit = true := by
                          rw [← hc5']; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                        have hdPos : 0 < f64ValRat dminBit := by
                          rw [← hc5'] at hdF ⊢; exact (fcmpLeaf_gt_zero_iff hdF).mp (by assumption)
                        exact ⟨hdF, hdPos⟩
                · fsteps; tactic => exact hRetZeroWC _ _ rfl (sep_cast (by assumption) (by ac_rfl))
                · tactic =>
                    have hmeF : l0c1HasMinEff flagsBit = false := by
                      unfold l0c1HasMinEff l0c1FlagMinEff; rw [← hc3]
                      have h0 : (cws[3]'(by omega) &&& 4#64) = 0#64 := by assumption
                      simp [h0]
                    rw [ite_eq_right (by rw [hmeF]; decide)]
                    have hc5' : cws[5]'(by omega) = dminBit :=
                      getElem_eq_getD cws 0#64 (by omega) rfl
                    rw [← hc5']; assumption)
            (fun _ () hDminOk => by
              have hc3 : cws[3]'(by omega) = flagsBit := getElem_eq_getD cws 0#64 (by omega) rfl
              have hc4 : cws[4]'(by omega) = kBit := getElem_eq_getD cws 0#64 (by omega) rfl
              have hc5 : cws[5]'(by omega) = dminBit := getElem_eq_getD cws 0#64 (by omega) rfl
              have hc6 : cws[6]'(by omega) = nCompsBit := getElem_eq_getD cws 0#64 (by omega) rfl
              have hc7 : cws[7]'(by omega) = cws.getD 7 0#64 :=
                getElem_eq_getD cws 0#64 (by omega) rfl
              fsplit_wp (cb_after_min_eff_wp hSubLo hSubHi hMulHi hDivHi hWorkBytes hParse hValidate
                hObbtNonneg hReplay hCertUnseenX
                (flagsBit := cws[3]'(by omega)) (kBit := cws[4]'(by omega))
                (dminBit := cws[5]'(by omega)) (nCompsBit := cws[6]'(by omega))
                (nEventsBit := cws[7]'(by omega))
                (poolMBV := cws[3]'(by omega) >>> OfNat.ofNat 8 &&& 255)
                (maxDBV := cws[3]'(by omega) >>> OfNat.ofNat 16 &&& 65535)
                (compDB := cws[3]'(by omega) &&& 2 != 0)
                (hasObbtB := cws[3]'(by omega) &&& 8 != 0)
                hpl hwl hpb60 hcb60 hwb60 hclenDiv hcwsGe8 hpHdrB hpSplit64 hcwsB hCertArr
                hMagic hVer hTolF hTolNN (by rw [hc3]; exact hFlagsMask) hc3 hc4 hc5 hc6 hc7
                rfl rfl rfl rfl (by rw [hc3, hc5]; exact hDminOk) hmWC hRetZeroWC hQ))

set_option maxRecDepth 2000 in
private theorem cb_after_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hWorkBytes : Γ.Has "l0c1_work_bytes" l0c1WorkBytesSpec)
    (hParse : Γ.Has "l0c1_parse_prob_bytes" l0c1ParseProbBytesSpec)
    (hValidate : Γ.Has "l0c1_validate_prob" l0c1ValidateProbSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hpl : pb.length = plen.toNat) (hcl : cb.length = clen.toNat) (hwl : wb.length = wlen.toNat)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwGe64 : 64 ≤ wb.length)
    (hm0 : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterInitHdrSub probPtr plen certPtr clen workPtr wlen) m0 := by
  unfold cbAfterInitHdrSub
  have hRetZeroHdr : ∀ (ows : List (BitVec 64)) (m' : Mem 64), ows.length = 8 →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 workPtr ows ⋆
        bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro ows m' howL hm'
    have hJ := join_u64_region (a := workPtr) (ws := ows) (rest := wb.drop 64) howL (by simp; omega)
    refine hQ 0#64 (bytes64 ows ++ wb.drop 64) m' (by
      simp [bytes64_length,
      howL]; omega) (Or.inl rfl) ?_ (fun h => nomatch h)
    have h1 : ((array64 workPtr ows ⋆ bytes (workPtr + 64#64) (wb.drop 64)) ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ R)) m' := sep_cast hm' (by ac_rfl)
    rw [hJ] at h1; exact sep_cast h1 (by ac_rfl)
  -- 6-way direct-return guard `prob == 0 || cert == 0 || plen < 64 || clen < 64 || align != 0`!
  -- Step ONLY the 6 guards (`fstep`) so we stop BEFORE `cw[0..7]` loads and delegate to
  -- `cb_after_guards_wp`!
  sym =>
    fstep; fstep
    · fstep; tactic => exact hRetZeroHdr _ _ rfl hm0
    · fstep; fstep
      · fstep; tactic => exact hRetZeroHdr _ _ rfl hm0
      · fstep; fstep
        · fstep; tactic => exact hRetZeroHdr _ _ rfl hm0
        · fstep; fstep; fstep
          · fstep; tactic => exact hRetZeroHdr _ _ rfl hm0
          · fstep; fstep; fstep; fstep
            · fstep; tactic => exact hRetZeroHdr _ _ rfl hm0
            · fstep; fstep; fstep; fstep
              · fstep; tactic => exact hRetZeroHdr _ _ rfl hm0
              · ftactic =>
                  have h64BV : ((64 : BitVec 64)).toNat = 64 := rfl
                  have hpGe64 : 64 ≤ pb.length := by rw [hpl]; omega
                  have hcGe64 : 64 ≤ cb.length := by rw [hcl]; omega
                  have hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64 := by assumption
                  have hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64 := by assumption
                  fsplit_wp (cb_after_guards_wp hSubLo hSubHi hMulHi hDivHi hWorkBytes hParse
                    hValidate hObbtNonneg hReplay hCertUnseenX
                    hpl hcl hwl hpb60 hcb60 hwb60 hpGe64 hcGe64 hpAl hcAl hm0 hRetZeroHdr hQ)
set_option maxRecDepth 2000 in
private theorem cb_mid_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hWorkBytes : Γ.Has "l0c1_work_bytes" l0c1WorkBytesSpec)
    (hParse : Γ.Has "l0c1_parse_prob_bytes" l0c1ParseProbBytesSpec)
    (hValidate : Γ.Has "l0c1_validate_prob" l0c1ValidateProbSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr plen certPtr clen workPtr wlen h4 h5 h6 h7 : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hpl : pb.length = plen.toNat) (hcl : cb.length = clen.toNat) (hwl : wb.length = wlen.toNat)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwGe64 : 64 ≤ wb.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
        OpaqueFrame (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes (workPtr + 64#64) (wb.drop 64) ⋆
          R)) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbMidInitHdrSub probPtr plen certPtr clen workPtr wlen) m0 := by
  let Rh0 : Mem 64 → Prop := bytes probPtr pb ⋆ bytes certPtr cb ⋆
    bytes (workPtr + 64#64) (wb.drop 64) ⋆ R
  let initHdr : List (BitVec 64) := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
    0#64]
  unfold cbMidInitHdrSub
  sym =>
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun mNext => (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) mNext)
        (fun _ mNext hmNext => ?_) (fun J hJ => ?_)
      · have hmNext' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
            array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
            bytes (workPtr + 64#64) (wb.drop 64) ⋆ R) mNext := by
          unfold OpaqueFrame at hmNext; dsimp only [Rh0, initHdr] at hmNext; framecalc
        fsplit_wp (cb_after_init_hdr_wp hSubLo hSubHi hMulHi hDivHi hWorkBytes hParse hValidate
          hObbtNonneg hReplay hCertUnseenX
          hpl hcl hwl hpb60 hcb60 hwb60 hwGe64 hmNext' hQ)
      · sym => fsteps_nogrp; tactic => dsimp only [initHdr, ivNInfBits, ivPInfBits]; assumption

public section

set_option maxRecDepth 2000 in
theorem bwen_l0_card_check_bytes_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hWorkBytes : Γ.Has "l0c1_work_bytes" l0c1WorkBytesSpec)
    (hParse : Γ.Has "l0c1_parse_prob_bytes" l0c1ParseProbBytesSpec)
    (hValidate : Γ.Has "l0c1_validate_prob" l0c1ValidateProbSpec)
    (hObbtNonneg : Γ.Has "l0c1_obbt_check_nonneg" l0c1ObbtCheckNonnegSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec) :
    ∀ xs m Q X, bwenL0CardCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  unfold Func.wp bwen_l0_card_check_bytes_body
  have hRet0Same : Q (0#64, ()) mem := hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0Same
    · tactic => exact hRet0Same
    · tactic => exact hRet0Same
    · ftactic =>
        have hwGe64 : 64 ≤ wb.length := by
          have h : ¬ wlen.toNat < 64 := by assumption
          omega
        obtain ⟨hdr0, hhdr0L, _, hwSplit64⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hwb60
        obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
        let Rh0 : Mem 64 → Prop := bytes probPtr pb ⋆ bytes certPtr cb ⋆
          bytes (workPtr + 64#64) (wb.drop 64) ⋆ R
        have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
          unfold OpaqueFrame; dsimp only [Rh0]; rw [hwSplit64] at hm; framecalc
        clear hm hwSplit64
        sym =>
          fstep; fsteps_nogrp
          fstep; fsteps_nogrp; fstep; fsteps_nogrp
          fstep; fsteps_nogrp; fstep; fsteps_nogrp
          ftactic =>
            refine wp_join0 (fun mMid => (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
              h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mMid)
              (fun _ mMid hmMid => ?_) (fun J hJ => ?_)
            · fsplit_wp (cb_mid_init_hdr_wp hSubLo hSubHi hMulHi hDivHi hWorkBytes hParse hValidate
                hObbtNonneg hReplay hCertUnseenX
                hpl.symm hcl.symm hwl.symm hpb60 hcb60 hwb60 hwGe64 hmMid hQ)
            · sym => fsteps; tactic => dsimp only [ivNInfBits, ivPInfBits]; assumption

end

#assert_std3 bwen_l0_card_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytes
