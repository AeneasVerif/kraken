/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.L0Card.DfsTopMStepED`: Step E (Recount/Push) & Step D (Dual/Screen) WP Proofs

Modular sliced WP proofs for Phases 4–6 of `bwen_l0_card_dfs_core`:
`dfs_push_wp`, `dfs_stepE_leaf_wp`, `dfs_stepE_wp`, `dfs_try_close_wp`,
`dfs_prune_screen_wp`, `dfs_dual_lower_wp`, and `dfs_stepD_wp` (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepED

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 3. Phase 6: `dfs_push_wp` (Two-Child Copy & Branch Push) -/

public theorem dfs_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap bestJ jVal spCur : BitVec 64}
    {pruned : Bool} {JstepE : Cont [i64, i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hspLe : spCur.toNat ≤ P.p + 2)
    (hWfA : L0CardBufsWf P.n P.p M sbA) (hPtA : L0CardPtEq stA st0)
    (hInvPr : pruned = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hInvUn : pruned = false →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : pruned = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
      L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbA ⋆ R) mE →
      Q (false, ()) mE)
    (hStepEOut : ∀ (jN spN : BitVec 64) (prN : Bool) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
      JstepE (jN, spN, prN, ()) mN') :
    wp Γ Q X (dfsPushSub stPtr pBV strideBV stackCap (JstepE, ()) bestJ jVal spCur pruned) mA := by
  subst hpBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0CardMaxP at hPpMax; omega), hPp]
  unfold dfsPushSub
  sym =>
    fstep
    ftactic =>
      have hJif : ∀ (jN spN : BitVec 64) (sbN' : L0CardBufs) (mN' : Mem 64),
          spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
          sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
            (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
          J (jN, spN, ()) mN' := by
        intro jN spN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN'
        refine hJ (jN, spN, ()) mN' ?_
        clear hJ
        sym =>
          fsteps_nogrp
          tactic =>
            exact hStepEOut jN spN pruned sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN'
      clear hJ
      cases pruned
      · have hInvOpen := hInvUn rfl
        have hmAExp := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
        clear hmAFull
        unfold CardDfsExpMem at hmAExp
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJfail : J () mA := by
              refine hJ () mA ?_
              clear hJ
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJerr : ∀ (ec : BitVec 64), J (ec, ()) mA := by
                    intro ec
                    refine hJ (ec, ()) mA ?_
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        let stE : BwenL0CardStateStruct :=
                          { stA with cert := { stA.cert with errCode := ec } }
                        exact hQfail rfl stE _ hPtA rfl
                          ((cardDfsFullMem_iff_expMem stE hPtA sbA _).mpr
                            (by unfold CardDfsExpMem; dsimp only [stE]; framecalc))
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    all_goals (tactic => exact hJerr _)
            clear hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                  have hbjLt : bestJ.toNat < P.p := by
                    have : ¬(ps.p.toNat ≤ bestJ.toNat) := by assumption
                    omega
                  have hspNext : (spCur + 2#64).toNat = spCur.toNat + 2 := by
                    have := bv64_add_toNat spCur 2#64
                      (by simp only [BitVec.toNat_ofNat]; unfold l0CardMaxP at hPpMax; omega)
                    simp only [BitVec.toNat_ofNat] at this; omega
                  have hcapToNat : (ps.p + 2#64).toNat = P.p + 2 := by
                    have := bv64_add_toNat ps.p 2#64
                      (by simp only [BitVec.toNat_ofNat]; unfold l0CardMaxP at hPpMax; omega)
                    simp only [BitVec.toNat_ofNat] at this; omega
                  have hsp2Le : spCur.toNat + 2 ≤ P.p + 2 := by
                    have : spCur.toNat + 2 ≤ ps.p.toNat + 2 := by assumption
                    omega
                  have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
                  have hbetaLA : sbA.betaCandWs.length = P.p := hWfA.2.2.1
                  have hTwo := array_i8_two_slots_split (base := st0.pStackBuf)
                    hWfA.2.2.2.2.2.2.2.2.2 hsp2Le rfl hPpMax rfl hStrBv
                  let caInit := (sbA.stackBs.drop (spCur.toNat * stride)).take stride
                  let cbInit := (sbA.stackBs.drop ((spCur.toNat + 1) * stride)).take stride
                  have hcaL0 : caInit.length = stride := by
                    dsimp only [caInit]
                    simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2.2.2.2]
                    have h1 : (spCur.toNat + 1) * stride = spCur.toNat * stride + stride :=
                      Nat.succ_mul spCur.toNat stride
                    have h2 : (spCur.toNat + 1) * stride ≤ (P.p + 2) * stride :=
                      Nat.mul_le_mul_right stride (by omega)
                    have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
                    omega
                  have hcbL0 : cbInit.length = stride := by
                    dsimp only [cbInit]
                    simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2.2.2.2]
                    have h1 : (spCur.toNat + 2) * stride = (spCur.toNat + 1) * stride + stride :=
                      Nat.succ_mul (spCur.toNat + 1) stride
                    have h2 : (spCur.toNat + 2) * stride ≤ (P.p + 2) * stride :=
                      Nat.mul_le_mul_right stride hsp2Le
                    have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
                    omega
                  have hmATwo :
                      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                          ps.pGroupW] ⋆
                        array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi,
                          stA.cert.rad_hi, stA.cert.tmp_lo, stA.cert.tmp_hi, stA.cert.certified,
                          stA.cert.screenedCount, stA.cert.errCode, st0.pPoolPHi, st0.pPoolBeta,
                          st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf,
                          st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                          stA.poolLen, stA.minDLo, stA.nodesExplored] ⋆
                        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                        array64 st0.pPoolPHi sbA.poolPHiWs ⋆
                        array64 st0.pBetaCand sbA.betaCandWs ⋆
                        array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
                        array (t := i8) (st0.pStackBuf + spCur * strideBV) caInit ⋆
                        array (t := i8) (st0.pStackBuf + (spCur + 1#64) * strideBV) cbInit ⋆
                        ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (spCur.toNat * stride)) ⋆
                          array (t := i8)
                            (st0.pStackBuf + (spCur + 1#64) * strideBV + BitVec.ofNat 64 stride)
                            (sbA.stackBs.drop ((spCur.toNat + 2) * stride))) ⋆
                         CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs
                           sbA.thetaCandWs sbA.rCandWs sbA.w2nWs sbA.cjWs sbA.gWs R)) mA := by
                    dsimp only [caInit, cbInit, stride, strideBV] at hTwo hmAExp ⊢
                    rw [hTwo] at hmAExp; framecalc
                  clear hmAExp
                  refine wp_loop_inv (ts := [i64])
                    (fun (j2, ()) mP2 =>
                      j2.toNat ≤ P.p ∧
                      ∃ (ca cb : List (BitVec 8)),
                        ca.length = stride ∧ cb.length = stride ∧
                        (∀ q : Fin P.p, q.val < j2.toNat →
                          ca.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8 ∧
                          cb.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8) ∧
                        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                            ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                            ps.pGroupW] ⋆
                          array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi,
                            stA.cert.rad_hi, stA.cert.tmp_lo, stA.cert.tmp_hi, stA.cert.certified,
                            stA.cert.screenedCount, stA.cert.errCode, st0.pPoolPHi, st0.pPoolBeta,
                            st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf,
                            st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                            stA.poolLen, stA.minDLo, stA.nodesExplored] ⋆
                          array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                          array64 st0.pPoolPHi sbA.poolPHiWs ⋆
                          array64 st0.pBetaCand sbA.betaCandWs ⋆
                          array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
                          array (t := i8) (st0.pStackBuf + spCur * strideBV) ca ⋆
                          array (t := i8) (st0.pStackBuf + (spCur + 1#64) * strideBV) cb ⋆
                          ((array (t := i8) st0.pStackBuf
                              (sbA.stackBs.take (spCur.toNat * stride)) ⋆
                            array (t := i8)
                              (st0.pStackBuf + (spCur + 1#64) * strideBV + BitVec.ofNat 64 stride)
                              (sbA.stackBs.drop ((spCur.toNat + 2) * stride))) ⋆
                           CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs
                             sbA.thetaCandWs sbA.rCandWs sbA.w2nWs sbA.cjWs sbA.gWs R)) mP2)
                    (fun (j2, ()) _ => P.p - j2.toNat)
                    (fun Jp hJp => ?_) (fun Jp (j2, ()) mP2 hinvP2 ihP2 => ?_)
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        exact ⟨Nat.zero_le _, caInit, cbInit, hcaL0, hcbL0,
                          fun _ h => by simp at h, hmATwo⟩
                  · rcases hinvP2 with ⟨hjLe2, ca, cb, hcaL, hcbL, hcEq, hmP2⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hjLt : j2.toNat < P.p := by omega
                          have hj1 := bv64_add1_toNat j2 (by unfold l0CardMaxP at hPpMax; omega)
                          rw [hj1]; omega
                      · tactic =>
                          have hjLt : j2.toNat < P.p := by omega
                          have hj1 := bv64_add1_toNat j2 (by unfold l0CardMaxP at hPpMax; omega)
                          let v := sbA.curAssignBs[j2.toNat]'(by omega)
                          refine ⟨by rw [hj1]; omega, ca.set j2.toNat v, cb.set j2.toNat v,
                            by simp [hcaL], by simp [hcbL], fun q hq => ?_, by framecalc⟩
                          rw [hj1] at hq
                          by_cases hqj : q.val = j2.toNat
                          · have hvE : v = sbA.curAssignBs.getD q.val 0#8 :=
                              getElem_eq_getD sbA.curAssignBs 0#8 (by omega) hqj.symm
                            rw [← hvE]
                            simp [List.getD_eq_getElem?_getD, hqj,
                              show j2.toNat < ca.length by omega,
                              show j2.toNat < cb.length by omega]
                          · have hne : j2.toNat ≠ q.val := by omega
                            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                            exact hcEq q (by omega)
                      · fstep
                        ftactic =>
                          have hJflip : ∀ (va vb : BitVec 8) (sa sb : NodeState) (mF : Mem 64),
                              decodeNodeState va = sa → decodeNodeState vb = sb →
                              ((sa = .fixed0 ∧ sb = .fixed1) ∨ (sa = .fixed1 ∧ sb = .fixed0)) →
                              (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                                  ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                                  ps.pGroupW] ⋆
                                array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi,
                                  stA.cert.rad_hi, stA.cert.tmp_lo, stA.cert.tmp_hi,
                                  stA.cert.certified, stA.cert.screenedCount, stA.cert.errCode,
                                  st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
                                  st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign,
                                  st0.pStackBuf, st0.cardK, st0.poolM, stA.poolLen, stA.minDLo,
                                  stA.nodesExplored] ⋆
                                array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                                array64 st0.pPoolPHi sbA.poolPHiWs ⋆
                                array64 st0.pBetaCand sbA.betaCandWs ⋆
                                array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
                                array (t := i8) (st0.pStackBuf + spCur * strideBV)
                                  (ca.set bestJ.toNat va) ⋆
                                array (t := i8) (st0.pStackBuf + (spCur + 1#64) * strideBV)
                                  (cb.set bestJ.toNat vb) ⋆
                                ((array (t := i8) st0.pStackBuf
                                    (sbA.stackBs.take (spCur.toNat * stride)) ⋆
                                  array (t := i8)
                                    (st0.pStackBuf + (spCur + 1#64) * strideBV +
                                      BitVec.ofNat 64 stride)
                                    (sbA.stackBs.drop ((spCur.toNat + 2) * stride))) ⋆
                                 CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs
                                   sbA.thetaCandWs sbA.rCandWs sbA.w2nWs sbA.cjWs sbA.gWs R)) mF →
                              J () mF := by
                            intro va vb sa sb mF hva hvb hord hmF
                            refine hJ () mF ?_
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                let ca' := ca.set bestJ.toNat va
                                let cb' := cb.set bestJ.toNat vb
                                have hca'L : ca'.length = stride := by simp [ca', hcaL]
                                have hcb'L : cb'.length = stride := by simp [cb', hcbL]
                                obtain ⟨hStk'L, hPre, hcas, hcbs, hRej⟩ :=
                                  array_i8_two_slots_rejoin (base := st0.pStackBuf)
                                    hWfA.2.2.2.2.2.2.2.2.2 hca'L hcb'L hsp2Le rfl hPpMax rfl hStrBv
                                let sbs' := sbA.stackBs.take (spCur.toNat * stride) ++ ca' ++ cb' ++
                                  sbA.stackBs.drop ((spCur.toNat + 2) * stride)
                                let sbNext : L0CardBufs := { sbA with stackBs := sbs' }
                                have hDecPush :
                                    decodeStack P.p stride sbs' (spCur + 2#64).toNat =
                                      setAssign (decodeAssign P.p sbA.curAssignBs)
                                        ⟨bestJ.toNat, hbjLt⟩ sb ::
                                      setAssign (decodeAssign P.p sbA.curAssignBs)
                                        ⟨bestJ.toNat, hbjLt⟩ sa ::
                                      decodeStack P.p stride sbA.stackBs spCur.toNat := by
                                  rw [hspNext]
                                  refine decodeStack_push2 hpLeStr hPre hcas hcbs
                                    (fun q => ?_) (fun q => ?_)
                                  · unfold setAssign
                                    by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
                                    · subst hq
                                      rw [list_set_getD_eq ca 0#8 bestJ.toNat bestJ.toNat va
                                        (by omega)]
                                      simp [hva]
                                    · have hne : q.val ≠ bestJ.toNat := fun h => hq (Fin.ext h)
                                      rw [list_set_getD_eq ca 0#8 bestJ.toNat q.val va (by omega)]
                                      simp only [hne, ↓reduceIte, hq]
                                      rw [(hcEq q (by omega)).1]; rfl
                                  · unfold setAssign
                                    by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
                                    · subst hq
                                      rw [list_set_getD_eq cb 0#8 bestJ.toNat bestJ.toNat vb
                                        (by omega)]
                                      simp [hvb]
                                    · have hne : q.val ≠ bestJ.toNat := fun h => hq (Fin.ext h)
                                      rw [list_set_getD_eq cb 0#8 bestJ.toNat q.val vb (by omega)]
                                      simp only [hne, ↓reduceIte, hq]
                                      rw [(hcEq q (by omega)).2]; rfl
                                have hInvNext : UnifiedL0TopMPoolInv P lam0
                                    (decodeCardMode flags st0.cardK.toNat) M
                                    (decodePool P.p sbNext.poolPHiWs sbNext.poolBetaWs
                                      stA.poolLen.toNat)
                                    (f64ValRat tol)
                                    (decodeStack P.p stride sbNext.stackBs
                                      (spCur + 2#64).toNat) := by
                                  dsimp only [sbNext]; rw [hDecPush]
                                  have hbr := unifiedL0_topm_branch hInvOpen ⟨bestJ.toNat, hbjLt⟩
                                  rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                  · exact hbr.2
                                  · exact hbr.1
                                refine hJif j2 (spCur + 2#64) sbNext mF
                                  (by rw [hspNext]; exact hsp2Le)
                                  ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
                                    hWfA.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.2.1,
                                    hWfA.2.2.2.2.2.2.2.2.1, hStk'L⟩
                                  rfl rfl hInvNext ?_
                                refine (cardDfsFullMem_iff_expMem stA hPtA sbNext mF).mpr ?_
                                unfold CardDfsExpMem; dsimp only [sbNext]; rw [hRej]
                                exact sep_cast hmF (by ac_rfl)
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                exact hJflip 1#8 2#8 .fixed0 .fixed1 _ rfl rfl (Or.inl ⟨rfl, rfl⟩)
                                  (by framecalc)
                            · tactic =>
                                exact hJflip 2#8 1#8 .fixed1 .fixed0 _ rfl rfl (Or.inr ⟨rfl, rfl⟩)
                                  (by framecalc)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJif jVal spCur sbA mA hspLe hWfA rfl rfl (hInvPr rfl) hmAFull

/-! ## 4a. Phase 5b: `dfs_stepE_leaf_wp` (Complete-Leaf Single-Slot Re-Push) -/

private theorem dfs_stepE_leaf_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap sp1 jVal up : BitVec 64}
    {pruned : Bool} {Jpost : Cont [i64, i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64) (hPrF : pruned = false)
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hWfA : L0CardBufsWf P.n P.p M sbA) (hPtA : L0CardPtEq stA st0)
    (hInvOpen : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
      L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbA ⋆ R) mE →
      Q (false, ()) mE)
    (hOut : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
      spO.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbO →
      sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
      (prO = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat)) →
      (prO = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbO.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbO ⋆ R) mO →
      (prO = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
        L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stE sbO ⋆ R) mE →
        Q (false, ()) mE) →
      Jpost (jO, spO, prO, ()) mO) :
    wp Γ Q X (dfsStepELeafSub stPtr pBV strideBV stackCap sp1 pruned jVal up (Jpost, ())) mA := by
  subst hpBV hStrDef hCapDef hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0CardMaxP at hPpMax; omega), hPp]
  have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
  have hmAExp := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
  clear hmAFull; unfold CardDfsExpMem at hmAExp
  unfold dfsStepELeafSub
  sym =>
    fstep
    ftactic =>
      have hJleaf : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
          spO.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbO →
          sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
          (prO = true →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbO.stackBs spO.toNat)) →
          (prO = false →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol)
              (decodeAssign P.p sbO.curAssignBs ::
                decodeStack P.p stride sbO.stackBs spO.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbO ⋆ R) mO →
          (prO = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
            L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr stE sbO ⋆ R) mE →
            Q (false, ()) mE) →
          J (jO, spO, prO, ()) mO := by
        intro jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO hQfO
        refine hJ (jO, spO, prO, ()) mO ?_
        clear hJ
        sym =>
          fsteps_nogrp
          tactic => exact hOut jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO hQfO
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `u_post == 0`: re-push 1 complete-leaf slot (`sp1 + 1 ≤ stack_cap` from `hsp1Le`)
          ftactic =>
            have hsp1Next : (sp1 + 1#64).toNat = sp1.toNat + 1 :=
              bv64_add1_toNat sp1 (by unfold l0CardMaxP at hPpMax; omega)
            have hsp1Lt : sp1.toNat < P.p + 2 := by omega
            have hOne := array_i8_slot_split (base := st0.pStackBuf)
              hWfA.2.2.2.2.2.2.2.2.2 hsp1Lt rfl hPpMax rfl hStrBv
            let lfInit := (sbA.stackBs.drop (sp1.toNat * stride)).take stride
            have hlfL0 : lfInit.length = stride := by
              dsimp only [lfInit]
              simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2.2.2.2]
              have h1 : (sp1.toNat + 1) * stride = sp1.toNat * stride + stride :=
                Nat.succ_mul sp1.toNat stride
              have h2 : (sp1.toNat + 1) * stride ≤ (P.p + 2) * stride :=
                Nat.mul_le_mul_right stride hsp1Lt
              have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
              omega
            have hmAOne :
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                  array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi, stA.cert.rad_hi,
                    stA.cert.tmp_lo, stA.cert.tmp_hi, stA.cert.certified, stA.cert.screenedCount,
                    stA.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
                    st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
                    st0.cardK, st0.poolM, stA.poolLen, stA.minDLo, stA.nodesExplored] ⋆
                  array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                  array64 st0.pPoolPHi sbA.poolPHiWs ⋆ array64 st0.pBetaCand sbA.betaCandWs ⋆
                  array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
                  array (t := i8) (st0.pStackBuf + sp1 * strideBV) lfInit ⋆
                  ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
                    array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                      ((sbA.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                   CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs
                     sbA.rCandWs sbA.w2nWs sbA.cjWs sbA.gWs R)) mA := by
              dsimp only [lfInit, stride, strideBV] at hOne hmAExp ⊢
              rw [hOne] at hmAExp; framecalc
            clear hmAExp
            refine wp_loop_inv (ts := [i64])
              (fun (jL, ()) mL =>
                jL.toNat ≤ P.p ∧
                ∃ lf : List (BitVec 8),
                  lf.length = stride ∧
                  (∀ q : Fin P.p, q.val < jL.toNat →
                    lf.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8) ∧
                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi, stA.cert.rad_hi,
                      stA.cert.tmp_lo, stA.cert.tmp_hi, stA.cert.certified, stA.cert.screenedCount,
                      stA.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
                      st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign,
                      st0.pStackBuf, st0.cardK, st0.poolM, stA.poolLen, stA.minDLo,
                      stA.nodesExplored] ⋆
                    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    array64 st0.pPoolPHi sbA.poolPHiWs ⋆ array64 st0.pBetaCand sbA.betaCandWs ⋆
                    array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
                    array (t := i8) (st0.pStackBuf + sp1 * strideBV) lf ⋆
                    ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
                      array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                        ((sbA.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                     CardDfsTail lam0Ptr ps pb lam0Ws st0 sbA.poolBetaWs sbA.thetaCandWs
                       sbA.rCandWs sbA.w2nWs sbA.cjWs sbA.gWs R)) mL)
              (fun (jL, ()) _ => P.p - jL.toNat)
              (fun Jl hJl => ?_) (fun Jl (jL, ()) mL hinvL ihL => ?_)
            · sym =>
                fsteps_nogrp
                tactic =>
                  exact ⟨Nat.zero_le _, lfInit, hlfL0, fun _ h => by simp at h, hmAOne⟩
            · rcases hinvL with ⟨hjLLe, lf, hlfL, hlfEq, hmL⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hjLt : jL.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat jL (by unfold l0CardMaxP at hPpMax; omega)
                    rw [hj1]; omega
                · tactic =>
                    have hjLt : jL.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat jL (by unfold l0CardMaxP at hPpMax; omega)
                    let v := sbA.curAssignBs[jL.toNat]'(by omega)
                    refine ⟨by rw [hj1]; omega, lf.set jL.toNat v,
                      by simp [hlfL], fun q hq => ?_, by framecalc⟩
                    rw [hj1] at hq
                    by_cases hqj : q.val = jL.toNat
                    · have hvE : v = sbA.curAssignBs.getD q.val 0#8 :=
                        getElem_eq_getD sbA.curAssignBs 0#8 (by omega) hqj.symm
                      rw [← hvE]
                      simp [List.getD_eq_getElem?_getD, hqj,
                        show jL.toNat < lf.length by omega]
                    · have hne : jL.toNat ≠ q.val := by omega
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                      exact hlfEq q (by omega)
                · tactic =>
                    obtain ⟨hStk'L, hPre, hcs, hRej⟩ :=
                      array_i8_slot_rejoin (base := st0.pStackBuf)
                        hWfA.2.2.2.2.2.2.2.2.2 hlfL hsp1Lt rfl hPpMax rfl hStrBv
                    let sbs' := sbA.stackBs.take (sp1.toNat * stride) ++ lf ++
                      (sbA.stackBs.drop (sp1.toNat * stride)).drop stride
                    let sbNext : L0CardBufs := { sbA with stackBs := sbs' }
                    have hDec1 :
                        decodeStack P.p stride sbs' (sp1 + 1#64).toNat =
                          decodeAssign P.p sbA.curAssignBs ::
                            decodeStack P.p stride sbA.stackBs sp1.toNat := by
                      rw [hsp1Next]
                      refine decodeStack_push1 hpLeStr hPre hcs
                        (fun q => by rw [hlfEq q (by omega)]; rfl)
                    refine hJleaf jL (sp1 + 1#64) true sbNext mL (by rw [hsp1Next]; omega)
                      ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
                        hWfA.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.2.1,
                        hWfA.2.2.2.2.2.2.2.2.1, hStk'L⟩
                      rfl rfl
                      (fun _ => by dsimp only [sbNext]; rw [hDec1]; exact hInvOpen)
                      (fun h => nomatch h)
                      ((cardDfsFullMem_iff_expMem stA hPtA sbNext mL).mpr (by
                        unfold CardDfsExpMem; dsimp only [sbNext]
                        rw [hRej]; exact sep_cast hmL (by ac_rfl)))
                      (fun h => nomatch h)
        · -- `u_post ≠ 0`: fall through to `dfsPushSub`
          tactic =>
            exact hJleaf jVal sp1 false sbA mA (by omega) hWfA rfl rfl
              (fun h => nomatch h) (fun _ => hInvOpen)
              ((cardDfsFullMem_iff_expMem stA hPtA sbA mA).mpr hmAExp)
              (fun _ => hQfail)

/-! ## 4b. Phase 5a: `dfs_stepE_wp` (Post-Screening Recount, Infeasibility, & Branching) -/

public theorem dfs_stepE_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV strideBV stackCap sp1 jVal : BitVec 64}
    {exactCard wasLeaf pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hWfA : L0CardBufsWf P.n P.p M sbA) (hPtA : L0CardPtEq stA st0)
    (hInvPr : pruned = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hInvUn : pruned = false →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
      L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbA ⋆ R) mE →
      Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsStepESub probPtr stPtr pBV kBV strideBV stackCap exactCard (Jtop, ())
      sp1 wasLeaf jVal pruned) mA := by
  subst hpBV hkBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0CardMaxP at hPpMax; omega), hPp]
  unfold dfsStepESub
  sym =>
    fstep
    ftactic =>
      have hStepEOut : ∀ (jN spN : BitVec 64) (prN : Bool) (sbN' : L0CardBufs) (mN' : Mem 64),
          spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
          sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
            (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
          J (jN, spN, prN, ()) mN' := by
        intro jN spN prN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN'
        refine hJ (jN, spN, prN, ()) mN' ?_
        clear hJ
        sym =>
          fsteps_nogrp
          tactic => exact hLoopBack jN spN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN'
      clear hJ
      let JstepE := J
      cases pruned
      · have hInvOpen := hInvUn rfl
        have hmAExp := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
        clear hmAFull
        unfold CardDfsExpMem at hmAExp
        cases wasLeaf
        · have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
          have hbetaLA : sbA.betaCandWs.length = P.p := hWfA.2.2.1
          have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          let ν := decodeAssign P.p sbA.curAssignBs
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv_same (ts := [i64, i64, i64, .bool, i64, f64])
                (fun (j, k1p, up, zcp, _, _, ()) =>
                  j.toNat ≤ P.p ∧
                  k1p.toNat = prefixCount (fun q => ν q == .fixed1) j.toNat ∧
                  up.toNat = prefixCount (fun q => ν q == .undec) j.toNat ∧
                  (zcp = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0))
                (fun (j, _, _, _, _, _, ()) => P.p - j.toNat)
                (fun Jrc hJrc => ?_)
                (fun Jrc (j, k1p, up, zcp, bestJ, bestSc, ()) hinvR ihR => ?_)
              · sym =>
                  fsteps_nogrp
                  tactic => exact ⟨Nat.zero_le _, rfl, rfl, fun h => nomatch h⟩
              · rcases hinvR with ⟨hjLe, hk1p, hup, hzcp⟩
                sym =>
                  fsteps_nogrp
                  · -- `j < p`: step into loop-body join `J (k1n, un, zcn, bjn, bsn, ())`
                    fstep
                    ftactic =>
                      have hjLt : j.toNat < P.p := by omega
                      have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                      have hJbody : ∀ (k1n un : BitVec 64) (zcn : Bool) (bjn bsn : BitVec 64),
                          k1n.toNat = prefixCount (fun q => ν q == .fixed1) (j.toNat + 1) →
                          un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
                          (zcn = true → ∃ q : Fin P.p,
                            ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
                          J (k1n, un, zcn, bjn, bsn, ()) mA := by
                        intro k1n un zcn bjn bsn hk1n hun hzcn
                        refine hJ (k1n, un, zcn, bjn, bsn, ()) mA ?_
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hj1]; omega
                          · tactic => rw [hj1]; exact ⟨by omega, hk1n, hun, hzcn⟩
                      clear hJ
                      have hcurG : sbA.curAssignBs[j.toNat]'(by omega) =
                          sbA.curAssignBs.getD j.toNat 0#8 :=
                        getElem_eq_getD sbA.curAssignBs 0#8 (by omega) rfl
                      have hk1Le : k1p.toNat ≤ j.toNat := by
                        rw [hk1p]; exact prefixCount_le _ _ hjLe
                      have huLe : up.toNat ≤ j.toNat := by
                        rw [hup]; exact prefixCount_le _ _ hjLe
                      sym =>
                        fsteps_nogrp
                        · -- `s == 2` (`FIXED1`)
                          fstep
                          ftactic =>
                            have hs2 : sbA.curAssignBs[j.toNat]'(by omega) = 2#8 :=
                              (bv8_zext32_eq_iff _ 2 (by omega)).mp (by assumption)
                            have hνj : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                              dsimp only [ν]; unfold decodeAssign
                              rw [← hcurG, hs2]; rfl
                            have hk1_1 := bv64_add1_toNat k1p
                              (by unfold l0CardMaxP at hPpMax; omega)
                            have hJzc : ∀ zcn : Bool,
                                (zcn = true → ∃ q : Fin P.p,
                                  ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
                                J (zcn, ()) mA := by
                              intro zcn hzcn
                              refine hJ (zcn, ()) mA ?_
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    rw [hk1_1, hk1p, prefixCount_succ _ hjLt, hνj]; simp
                                · tactic =>
                                    rw [hup, prefixCount_succ _ hjLt, hνj]; simp
                                · tactic => exact hzcn
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  intro _
                                  refine ⟨⟨j.toNat, hjLt⟩, hνj, ?_, ?_⟩
                                  · have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      ⟨j.toNat, hjLt⟩
                                    have hloE : pb.loWs[j.toNat]'(by omega) =
                                        pb.loWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                                    refine decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1 ?_
                                    rw [← hloE]; assumption
                                  · have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      ⟨j.toNat, hjLt⟩
                                    have hhiE : pb.hiWs[j.toNat]'(by omega) =
                                        pb.hiWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                                    refine decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2 ?_
                                    rw [← hhiE]; assumption
                              · tactic => exact hzcp
                              · tactic => exact hzcp
                        · -- `s != 2`: branch on `s != 1`
                          fstep
                          ftactic =>
                            have hsNe2 : sbA.curAssignBs[j.toNat]'(by omega) ≠ 2#8 := fun h => by
                              have h1 : (sbA.curAssignBs[j.toNat]'(by omega)).zeroExtend 32 =
                                  2#32 := (bv8_zext32_eq_iff _ 2 (by omega)).mpr h
                              have h2 : (sbA.curAssignBs[j.toNat]'(by omega)).zeroExtend 32 ≠
                                  2#32 := by assumption
                              exact h2 h1
                            have hJelse : ∀ (un bjn bsn : BitVec 64),
                                un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
                                J (un, bjn, bsn, ()) mA := by
                              intro un bjn bsn hun
                              refine hJ (un, bjn, bsn, ()) mA ?_
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hnf1 : (ν ⟨j.toNat, hjLt⟩ == .fixed1) = false := by
                                      cases hq : (ν ⟨j.toNat, hjLt⟩ == .fixed1)
                                      · rfl
                                      · exfalso; dsimp only [ν] at hq; unfold decodeAssign at hq
                                        rw [← hcurG] at hq
                                        exact hsNe2 ((decodeNodeState_eq_fixed1_iff _).mp hq)
                                    rw [hk1p, prefixCount_succ _ hjLt, hnf1]; simp
                                · tactic => exact hun
                                · tactic => exact hzcp
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · -- `s != 1` (`UNDEC`): update `u_post`, `sc`, `best_j`
                                fstep
                                ftactic =>
                                  have hsNe1 : sbA.curAssignBs[j.toNat]'(by omega) ≠ 1#8 :=
                                    fun h => by
                                      have h1 :
                                          (sbA.curAssignBs[j.toNat]'(by omega)).zeroExtend 32 =
                                            1#32 := (bv8_zext32_eq_iff _ 1 (by omega)).mpr h
                                      have h2 :
                                          (sbA.curAssignBs[j.toNat]'(by omega)).zeroExtend 32 ≠
                                            1#32 := by assumption
                                      exact h2 h1
                                  have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                                    dsimp only [ν]; unfold decodeAssign
                                    rw [← hcurG]; unfold decodeNodeState; simp [hsNe1, hsNe2]
                                  have hu_1 := bv64_add1_toNat up
                                    (by unfold l0CardMaxP at hPpMax; omega)
                                  have huEq : (up + 1).toNat =
                                      prefixCount (fun q => ν q == .undec) (j.toNat + 1) := by
                                    rw [hu_1, hup, prefixCount_succ _ hjLt, hνu]; simp
                                  have hJsc : ∀ sc : BitVec 64, J (sc, ()) mA := by
                                    intro sc
                                    refine hJ (sc, ()) mA ?_
                                    clear hJ
                                    sym =>
                                      fstep
                                      ftactic =>
                                        have hJbest : ∀ (bjn bsn : BitVec 64),
                                            J (bjn, bsn, ()) mA := by
                                          intro bjn bsn
                                          refine hJ (bjn, bsn, ()) mA ?_
                                          clear hJ
                                          sym =>
                                            fsteps_nogrp
                                            tactic => exact huEq
                                        clear hJ
                                        sym =>
                                          fsteps_nogrp
                                          all_goals (tactic => exact hJbest _ _)
                                  clear hJ
                                  sym =>
                                    fsteps_nogrp
                                    all_goals (tactic => exact hJsc _)
                              · tactic =>
                                  have hs1 : sbA.curAssignBs[j.toNat]'(by omega) = 1#8 :=
                                    (bv8_zext32_eq_iff _ 1 (by omega)).mp (by assumption)
                                  have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
                                    dsimp only [ν]; unfold decodeAssign
                                    rw [← hcurG, hs1]; rfl
                                  rw [hup, prefixCount_succ _ hjLt, hν0]; simp
                  · -- Loop exit (`j = p`): post-recount check -> `dfsPushSub`
                    fstep
                    ftactic =>
                      have hjEqP : j.toNat = P.p := by omega
                      have hk1All : k1p.toNat = nodeFixed1Count ν := by
                        rw [hk1p, hjEqP, prefixCount_full]; rfl
                      have huAll : up.toNat = nodeUndecCount ν := by
                        rw [hup, hjEqP, prefixCount_full]; rfl
                      have hJpost : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs)
                          (mO : Mem 64),
                          spO.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbO →
                          sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
                          (prO = true →
                            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                              (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
                              (f64ValRat tol) (decodeStack P.p stride sbO.stackBs spO.toNat)) →
                          (prO = false →
                            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                              (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
                              (f64ValRat tol)
                              (decodeAssign P.p sbO.curAssignBs ::
                                decodeStack P.p stride sbO.stackBs spO.toNat)) →
                          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                            L0CardStateMem stPtr stA sbO ⋆ R) mO →
                          (prO = false → ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
                            L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
                            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                              L0CardStateMem stPtr stE sbO ⋆ R) mE →
                            Q (false, ()) mE) →
                          J (jO, spO, prO, ()) mO := by
                        intro jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO hQfO
                        refine hJ (jO, spO, prO, ()) mO ?_
                        clear hJ
                        fsplit_wp (dfs_push_wp hVal hL0Val rfl rfl rfl hspO hWfO hPtA
                          hPrO hUnO hmO hQfO
                          (fun jN spN prN sbN' mN' hspN hWfN hPhiN hBetaN hInvN hmN' =>
                            hStepEOut jN spN prN sbN' mN' hspN hWfN (hPhiN.trans hPhiO)
                              (hBetaN.trans hBetaO) hInvN hmN'))
                      clear hJ
                      have hJpostA_pr :
                          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                            (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                            (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat) →
                          J (j, sp1, true, ()) mA := fun hPr =>
                        hJpost j sp1 true sbA mA (by omega) hWfA rfl rfl
                          (fun _ => hPr) (fun h => nomatch h)
                          ((cardDfsFullMem_iff_expMem stA hPtA sbA mA).mpr hmAExp)
                          (fun h => nomatch h)
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzcp (by assumption)
                            exact hJpostA_pr (unifiedL0_topm_infeasible_zero_box hInvOpen q hqf1
                              hqlo hqhi)
                        · tactic =>
                            have hgt : st0.cardK.toNat < k1p.toNat := by assumption
                            exact hJpostA_pr (unifiedL0_topm_infeasible_gt hInvOpen
                              (by rw [decodeCardMode_cap, ← hk1All]; exact hgt))
                        · -- `exact_card && k1_post + u_post < K` group
                          fstep
                          ftactic =>
                            have hJnotInf : J () mA := by
                              refine hJ () mA ?_
                              clear hJ
                              have hmAFull' : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                  L0CardStateMem stPtr stA sbA ⋆ R) mA :=
                                (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mpr hmAExp
                              fsplit_wp (dfs_stepE_leaf_wp hVal hL0Val rfl rfl rfl rfl hsp1Le
                                hWfA hPtA hInvOpen hmAFull' hQfail hJpost)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hExTrue : exactCard = true := by assumption
                                  have hNe0 : (flags &&& 1#64) ≠ 0#64 :=
                                    bne_iff_ne.mp (hExactDef.symm.trans hExTrue)
                                  have hMode : decodeCardMode flags st0.cardK.toNat =
                                      .exact st0.cardK.toNat := decodeCardMode_eq_exact hNe0
                                  have hk1LeP : k1p.toNat ≤ P.p := by
                                    rw [hk1All]; exact finCount_le_card _
                                  have huLeP : up.toNat ≤ P.p := by
                                    rw [huAll]; exact finCount_le_card _
                                  have hSumToNat : (k1p + up).toNat = k1p.toNat + up.toNat :=
                                    bv64_add_toNat k1p up
                                      (by unfold l0CardMaxP at hPpMax; omega)
                                  have hLt : (k1p + up).toNat < st0.cardK.toNat := by assumption
                                  rw [hMode] at hInvOpen hJpostA_pr
                                  dsimp only [ν] at hk1All huAll
                                  exact hJpostA_pr (unifiedL0_topm_exact_infeasible_lt hInvOpen
                                    (by omega))
        · -- `wasLeaf = true`: `err_code = 6; return false`
          sym =>
            fsteps_nogrp
            tactic =>
              let stE : BwenL0CardStateStruct :=
                { stA with cert := { stA.cert with errCode := 6#64 } }
              exact hQfail stE _ hPtA rfl
                ((cardDfsFullMem_iff_expMem stE hPtA sbA _).mpr
                  (by unfold CardDfsExpMem; dsimp only [stE]; framecalc))
      · -- `pruned = true`
        sym =>
          fsteps_nogrp
          tactic =>
            exact hStepEOut jVal sp1 true sbA mA (by omega) hWfA rfl rfl (hInvPr rfl) hmAFull

/-! ## 5. Phase 4c: `dfs_try_close_wp` & `dfs_prune_screen_wp` -/

private theorem dfs_try_close_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV uVal sp1 dLoBit muBit : BitVec 64}
    {pr1 : Bool} {Jdl : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws theta0Ws cj0Ws : List (BitVec 64)} {cur0Bs : List (BitVec 8)}
    {st0 st1 : BwenL0CardStateStruct} {sb1 : L0CardBufs} {M : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM)
    (htolF : f64IsFinite tol = true) (hDloF : f64IsFinite dLoBit = true)
    (hpBV : pBV = ps.p)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p cur0Bs))
    (huSame : uVal = 0#64 → sb1.curAssignBs = cur0Bs)
    (hWf1 : L0CardBufsWf P.n P.p M sb1) (hPt1 : L0CardPtEq st1 st0)
    (hPoolLe : st1.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hDualCert : L0CardNodeDualCert P lam0 (decodeAssign P.p cur0Bs) st0.cardK.toNat
      (fun i => f64ValRat (theta0Ws.getD i.val 0#64))
      (f64ValRat muBit) (f64ValRat dLoBit)
      (fun j => f64ValRat (cj0Ws.getD j.val 0#64)))
    (hPr1 : pr1 = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hUn1 : pr1 = false →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sb1.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st1 sb1 ⋆ R) m1)
    (hOut : ∀ (pr2 : Bool) (st2 : BwenL0CardStateStruct) (m2 : Mem 64),
      L0CardPtEq st2 st0 → st2.nodesExplored = st1.nodesExplored →
      st2.poolLen = st1.poolLen →
      (pr2 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (pr2 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st2 sb1 ⋆ R) m2 →
      Jdl (pr2, ()) m2) :
    wp Γ Q X (dfsTryCloseSub stPtr tol pBV uVal (Jdl, ()) dLoBit pr1) m1 := by
  subst hpBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  unfold dfsTryCloseSub
  sym =>
    fstep
    ftactic =>
      have hJleafOut : ∀ (pr2 : Bool) (st2 : BwenL0CardStateStruct) (m2 : Mem 64),
          L0CardPtEq st2 st0 → st2.nodesExplored = st1.nodesExplored →
          st2.poolLen = st1.poolLen →
          (pr2 = true →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
          (pr2 = false →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
              (f64ValRat tol)
              (decodeAssign P.p sb1.curAssignBs ::
                decodeStack P.p stride sb1.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr st2 sb1 ⋆ R) m2 →
          J (pr2, ()) m2 := by
        intro pr2 st2 m2 hPt2 hNod2 hLen2 hPr2 hUn2 hm2
        refine hJ (pr2, ()) m2 ?_
        clear hJ
        sym =>
          fsteps_nogrp
          tactic => exact hOut pr2 st2 m2 hPt2 hNod2 hLen2 hPr2 hUn2 hm2
      clear hJ
      cases pr1
      · sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have hu0 : uVal = 0#64 := by assumption
              have hCurSame : sb1.curAssignBs = cur0Bs := huSame hu0
              have hLeaf : ∀ j : Fin P.p, decodeAssign P.p sb1.curAssignBs j ≠ .undec := by
                rw [hCurSame]
                refine nodeUndecCount_zero_imp ?_
                rw [← huCnt, hu0]; rfl
              have hJtry : ∀ (pr3 : Bool) (st3 : BwenL0CardStateStruct) (m3 : Mem 64),
                  L0CardPtEq st3 st0 → st3.nodesExplored = st1.nodesExplored →
                  st3.poolLen = st1.poolLen →
                  (pr3 = true →
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st3.poolLen.toNat)
                      (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
                  (pr3 = false →
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st3.poolLen.toNat)
                      (f64ValRat tol)
                      (decodeAssign P.p sb1.curAssignBs ::
                        decodeStack P.p stride sb1.stackBs sp1.toNat)) →
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0CardStateMem stPtr st3 sb1 ⋆ R) m3 →
                  J (pr3, ()) m3 := by
                intro pr3 st3 m3 hPt3 hNod3 hLen3 hPr3 hUn3 hm3
                refine hJ (pr3, ()) m3 ?_
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic => exact hJleafOut pr3 st3 m3 hPt3 hNod3 hLen3 hPr3 hUn3 hm3
              clear hJ
              have hmTryCall :
                  (BwenL0CardStateMem stPtr st1 ⋆
                    array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                    array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                    array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      array64 st1.pBetaCand sb1.betaCandWs ⋆
                      array64 st1.pThetaCand sb1.thetaCandWs ⋆
                      array64 st1.pRCand sb1.rCandWs ⋆
                      array64 st1.pWork2n sb1.w2nWs ⋆
                      array64 st1.pCjBuf sb1.cjWs ⋆
                      array64 st1.pGBuf sb1.gWs ⋆
                      array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) m1 := by
                unfold L0CardStateMem at hm1Full
                exact sep_cast hm1Full (by ac_rfl)
              refine head_wp_call
                (vs := (stPtr, dLoBit, tol, ps.p, ())) rfl
                (hTryClose (stPtr, dLoBit, tol, ps.p, ()) m1 _ X
                  ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.curAssignBs, M, _,
                    hmTryCall, by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
                    hM1, hMMax, hPoolLe, hWf1.1, by rw [hPp]; exact hWf1.2.1,
                    by rw [hPp, hWf1.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                    by rw [hWf1.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                    by rw [hPp]; exact hPoolFin, hDloF, htolF, fun okCl hokCl => ?_⟩)
              cases okCl
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact hJtry false st1 m1 hPt1 rfl rfl (fun h => nomatch h) hUn1 hm1Full
              · obtain ⟨a, ha, hConsA, hGapA⟩ := hokCl rfl
                have hInvClosed :
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                      (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat) := by
                  have hDual1 : L0CardNodeDualCert P lam0
                      (decodeAssign P.p sb1.curAssignBs)
                      (decodeCardMode flags st0.cardK.toNat).cap
                      (fun i => f64ValRat (theta0Ws.getD i.val 0#64))
                      (f64ValRat muBit) (f64ValRat dLoBit)
                      (fun j => f64ValRat (cj0Ws.getD j.val 0#64)) := by
                    rw [hCurSame, decodeCardMode_cap]; exact hDualCert
                  have hConsA' : Consistent (decodeAssign P.p sb1.curAssignBs)
                      ((decodePool P.p sb1.poolPHiWs sb1.poolBetaWs
                        st1.poolLen.toNat).beta a) := by
                    have hpE : ps.p.toNat = P.p := hPp
                    revert hConsA; rw [hpE]; exact id
                  have hGapA' : (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs
                      st1.poolLen.toNat).pHi a - f64ValRat dLoBit ≤ f64ValRat tol := by
                    have hpE : ps.p.toNat = P.p := hPp
                    revert hGapA; rw [hpE]; exact id
                  exact unifiedL0_topm_close_leaf (hUn1 rfl) hLeaf a
                    (by rw [decodePool_len]; exact ha) hConsA' hDual1 hGapA'
                have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPt1 sb1 m1).mp hm1Full
                clear hm1Full hmTryCall; unfold CardDfsExpMem at hm1Exp
                sym =>
                  fsteps_nogrp
                  fstep
                  ftactic =>
                    have hJmin : ∀ (minD : BitVec 64) (mMin : Mem 64),
                        CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                          { st1 with minDLo := minD } sb1 R mMin → J () mMin := by
                      intro minD mMin hmMin
                      refine hJ () mMin ?_
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          let stMin : BwenL0CardStateStruct := { st1 with minDLo := minD }
                          exact hJtry true stMin mMin hPt1 rfl rfl
                            (fun _ => hInvClosed) (fun h => nomatch h)
                            ((cardDfsFullMem_iff_expMem stMin hPt1 sb1 mMin).mpr hmMin)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hJmin dLoBit _ (by unfold CardDfsExpMem; dsimp only; framecalc)
                      · tactic => exact hJmin st1.minDLo m1 hm1Exp
          · tactic =>
              exact hJleafOut false st1 m1 hPt1 rfl rfl (fun h => nomatch h) hUn1 hm1Full
      · sym =>
          fsteps_nogrp
          tactic => exact hJleafOut true st1 m1 hPt1 rfl rfl hPr1 (fun h => nomatch h) hm1Full

private theorem dfs_prune_screen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV uVal sp1 muBit dLoBit gapHi uM : BitVec 64}
    {screenOn pruned : Bool} {Jmid : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stD : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mD : Mem 64}
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hPrF : pruned = false)
    (hFullNat : stD.poolLen.toNat = M)
    (huM_val : f64ValRat uM =
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat).pHi (M - 1))
    (hGapSub : f64IsFinite gapHi = true →
      f64IsFinite uM = true ∧ f64IsFinite dLoBit = true ∧
      f64ValRat uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtC : L0CardPtEq stD st0)
    (hDualCert : L0CardNodeDualCert P lam0 (decodeAssign P.p sbC.curAssignBs) st0.cardK.toNat
      (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64))
      (f64ValRat muBit) (f64ValRat dLoBit)
      (fun j => f64ValRat (sbC.cjWs.getD j.val 0#64)))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmDFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stD sbC ⋆ R) mD)
    (hOut : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p M sb1 → L0CardPtEq st1 st0 →
      st1.nodesExplored = stD.nodesExplored → st1.poolLen = stD.poolLen →
      sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
      sb1.stackBs = sbC.stackBs →
      (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
      (pr1 = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (pr1 = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
      Jmid (pr1, ()) m1) :
    wp Γ Q X (dfsPruneScreenSub lam0Ptr stPtr tol pBV screenOn uVal pruned muBit dLoBit
      (Jmid, ()) gapHi) mD := by
  subst hpBV hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  have hPtRW : stD.pPoolPHi = st0.pPoolPHi ∧ stD.pPoolBeta = st0.pPoolBeta ∧
      stD.pBetaCand = st0.pBetaCand ∧ stD.pThetaCand = st0.pThetaCand ∧
      stD.pRCand = st0.pRCand ∧ stD.pWork2n = st0.pWork2n ∧
      stD.pCjBuf = st0.pCjBuf ∧ stD.pGBuf = st0.pGBuf ∧
      stD.pCurAssign = st0.pCurAssign ∧ stD.pStackBuf = st0.pStackBuf :=
    ⟨hPtC.1, hPtC.2.1, hPtC.2.2.1, hPtC.2.2.2.1, hPtC.2.2.2.2.1, hPtC.2.2.2.2.2.1,
      hPtC.2.2.2.2.2.2.1, hPtC.2.2.2.2.2.2.2.1, hPtC.2.2.2.2.2.2.2.2.1,
      hPtC.2.2.2.2.2.2.2.2.2.1⟩
  have hmDExp := (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mp hmDFull
  clear hmDFull; unfold CardDfsExpMem at hmDExp
  unfold dfsPruneScreenSub
  sym =>
    fstep
    ftactic =>
      have hJpr : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
          L0CardBufsWf P.n P.p M sb1 → L0CardPtEq st1 st0 →
          st1.nodesExplored = stD.nodesExplored → st1.poolLen = stD.poolLen →
          sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
          sb1.stackBs = sbC.stackBs →
          (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
          (pr1 = true →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
          (pr1 = false →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
              (f64ValRat tol)
              (decodeAssign P.p sb1.curAssignBs ::
                decodeStack P.p stride sb1.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
          J (pr1, ()) m1 := by
        intro pr1 st1 sb1 m1 hWf1 hPt1 hNod1 hLen1 hPhi1 hBeta1 hStk1 huSame hPr1 hUn1 hm1
        refine hJ (pr1, ()) m1 ?_
        clear hJ
        sym =>
          fsteps_nogrp
          tactic =>
            exact hOut pr1 st1 sb1 m1 hWf1 hPt1 hNod1 hLen1 hPhi1 hBeta1 hStk1 huSame
              hPr1 hUn1 hm1
      clear hJ
      let Jpr := J
      sym =>
        fstep
        ftactic =>
          have hJscr : J () mD := by
            refine hJ () mD ?_
            clear hJ
            sym =>
              fstep
              ftactic =>
                have hJscrDone : ∀ (sb1 : L0CardBufs) (m1 : Mem 64),
                    L0CardBufsWf P.n P.p M sb1 →
                    sb1.poolPHiWs = sbC.poolPHiWs →
                    sb1.poolBetaWs = sbC.poolBetaWs →
                    sb1.stackBs = sbC.stackBs →
                    (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs stD.poolLen.toNat)
                      (f64ValRat tol)
                      (decodeAssign P.p sb1.curAssignBs ::
                        decodeStack P.p stride sb1.stackBs sp1.toNat) →
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      L0CardStateMem stPtr stD sb1 ⋆ R) m1 →
                    J () m1 := by
                  intro sb1 m1 hWf1 hPhi1 hBeta1 hStk1 huSame hInv1 hm1
                  refine hJ () m1 ?_
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact hJpr false stD sb1 m1 hWf1 hPtC rfl rfl hPhi1 hBeta1 hStk1 huSame
                        (fun h => nomatch h) (fun _ => hInv1) hm1
                have hJscrSkip : J () mD :=
                  hJscrDone sbC mD hWfC rfl rfl rfl (fun _ => rfl) hInvC
                    ((cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp)
                clear hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have huPos : 0 < uVal.toNat := by
                        have : (0 : BitVec 64).toNat < uVal.toNat := by assumption
                        exact this
                      have hGapF : f64IsFinite gapHi = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
                      have hGapPool :
                          (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs
                            stD.poolLen.toNat).pHi (M - 1) -
                            f64ValRat dLoBit ≤ f64ValRat gapHi := by
                        rw [← huM_val]; exact hGapLe
                      have hmScrCall :
                          (array64 lam0Ptr lam0Ws ⋆
                            array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
                            array64 st0.pCjBuf sbC.cjWs ⋆
                            (ProbMem probPtr ps pb ⋆ BwenL0CardStateMem stPtr stD ⋆
                              array64 st0.pPoolPHi sbC.poolPHiWs ⋆
                              array64 st0.pPoolBeta sbC.poolBetaWs ⋆
                              array64 st0.pBetaCand sbC.betaCandWs ⋆
                              array64 st0.pThetaCand sbC.thetaCandWs ⋆
                              array64 st0.pRCand sbC.rCandWs ⋆
                              array64 st0.pWork2n sbC.w2nWs ⋆
                              array64 st0.pGBuf sbC.gWs ⋆
                              array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) mD := by
                        have h1 := (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp
                        unfold L0CardStateMem at h1
                        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW
                        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at h1
                        exact sep_cast h1 (by ac_rfl)
                      refine head_wp_call
                        (vs := (lam0Ptr, st0.pCurAssign, st0.pCjBuf, ps.p, muBit, gapHi, ())) rfl
                        (hScreen (lam0Ptr, st0.pCurAssign, st0.pCjBuf, ps.p, muBit, gapHi, ())
                          mD _ X
                          ⟨lam0Ws, sbC.cjWs, sbC.curAssignBs, _, hmScrCall,
                            by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
                            by rw [hPp]; exact hlamLen,
                            by rw [hPp]; exact hWfC.2.2.2.2.2.2.1,
                            by rw [hPp, hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                            by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                            fun j => (hlamVal ⟨j.val, by rw [← hPp]; exact j.isLt⟩).1,
                            fun _ curBsS mS hcurSL hmS hScrSound => ?_⟩)
                      let sbS : L0CardBufs := { sbC with curAssignBs := curBsS }
                      have hInvS : UnifiedL0TopMPoolInv P lam0
                          (decodeCardMode flags st0.cardK.toNat) M
                          (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stD.poolLen.toNat)
                          (f64ValRat tol)
                          (decodeAssign P.p sbS.curAssignBs ::
                            decodeStack P.p stride sbS.stackBs sp1.toNat) := by
                        dsimp only [sbS]
                        refine unifiedL0_topm_screen_partial hInvC (by omega)
                          (by rw [decodePool_len]; exact hFullNat) htolNN
                          (by rw [decodeCardMode_cap]; exact hDualCert) hGapPool (fun j => ?_)
                        have hstep := hScrSound ⟨j.val, by rw [hPp]; exact j.isLt⟩
                        have hlamEq := (hlamVal j).2
                        rcases hstep with h1 | ⟨hu, hf0, _, _, _, _, _, hlt⟩ |
                          ⟨hu, hf1, _, _, _, _, _, hlt⟩
                        · exact Or.inl h1
                        · rw [hlamEq] at hlt; exact Or.inr (Or.inl ⟨hu, hf0, hlt⟩)
                        · rw [hlamEq] at hlt; exact Or.inr (Or.inr ⟨hu, hf1, hlt⟩)
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          refine hJscrDone sbS mS
                            ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1,
                              hWfC.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.1,
                              by rw [hcurSL]; exact hWfC.2.2.2.2.2.2.2.2.1,
                              hWfC.2.2.2.2.2.2.2.2.2⟩
                            rfl rfl rfl (fun h0 => by rw [h0] at huPos; simp at huPos) hInvS ?_
                          unfold L0CardStateMem
                          obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW
                          rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
                          exact sep_cast hmS (by ac_rfl)
                  all_goals (tactic => exact hJscrSkip)
          clear hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hGapF : f64IsFinite gapHi = true :=
                  (f64IsFinite_iff_expMask _).mpr (by assumption)
                obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
                have hLeTol : f64ValRat gapHi ≤ f64ValRat tol :=
                  (fcmpLeaf_eq_rat_le hGapF htolF).mp (by assumption)
                have hPruneInv : UnifiedL0TopMPoolInv P lam0
                    (decodeCardMode flags st0.cardK.toNat) M
                    (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat)
                    (f64ValRat tol) (decodeStack P.p stride sbC.stackBs sp1.toNat) :=
                  unifiedL0_topm_prune hInvC (by omega)
                    (by rw [decodePool_len]; exact hFullNat)
                    (by rw [decodeCardMode_cap]; exact hDualCert)
                    (by rw [← huM_val]; exact Rat.le_trans hGapLe hLeTol)
                sym =>
                  fstep
                  ftactic =>
                    have hJmin : ∀ (minD : BitVec 64) (mMin : Mem 64),
                        CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                          { stD with minDLo := minD } sbC R mMin → J () mMin := by
                      intro minD mMin hmMin
                      refine hJ () mMin ?_
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          let stMin : BwenL0CardStateStruct := { stD with minDLo := minD }
                          exact hJpr true stMin sbC mMin hWfC hPtC rfl rfl
                            rfl rfl rfl (fun _ => rfl) (fun _ => hPruneInv) (fun h => nomatch h)
                            ((cardDfsFullMem_iff_expMem stMin hPtC sbC mMin).mpr hmMin)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      all_goals (tactic =>
                        exact hJmin _ _ (by unfold CardDfsExpMem; dsimp only; framecalc))
            all_goals (tactic => exact hJscr)

/-! ## 5b. Phase 4b: `dfs_dual_lower_wp` (`node_dual_lower` + Dispatch) -/

private theorem dfs_dual_lower_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV uVal sp1 muBit : BitVec 64}
    {screenOn pruned : Bool} {JdualOut : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mC : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hPrF : pruned = false)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtC : L0CardPtEq stC st0)
    (hPoolLe : stC.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hThetaF : ∀ i : Fin P.n, f64IsFinite (sbC.thetaCandWs.getD i.val 0#64) = true)
    (hConj : ConjBounds P (decodeAssign P.p sbC.curAssignBs)
      (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)) sbC.cjWs)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbA.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      JdualOut (prOut, ()) mA) :
    wp Γ Q X (dfsDualLowerSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn uVal pruned
      (JdualOut, ()) muBit) mC := by
  subst hpBV hkBV hmBV hPrF
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  unfold dfsDualLowerSub
  sym =>
    fstep
    ftactic =>
      have hJdl : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
          L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
          stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
          sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
          sbA.stackBs = sbC.stackBs →
          (prOut = true →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
          (prOut = false →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol)
              (decodeAssign P.p sbA.curAssignBs ::
                decodeStack P.p stride sbA.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbA ⋆ R) mA →
          J (prOut, ()) mA := by
        intro prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA
        refine hJ (prOut, ()) mA ?_
        clear hJ
        sym =>
          fsteps_nogrp
          tactic =>
            exact hOut prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA
      clear hJ
      have hmDualCall :
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stC ⋆
            array64 stC.pThetaCand sbC.thetaCandWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
            array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
            (array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
              array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pRCand sbC.rCandWs ⋆
              array64 stC.pWork2n sbC.w2nWs ⋆ array64 stC.pGBuf sbC.gWs ⋆
              array (t := i8) stC.pStackBuf sbC.stackBs ⋆ R)) mC := by
        unfold L0CardStateMem at hmCFull
        exact sep_cast hmCFull (by ac_rfl)
      refine head_wp_call (vs := (probPtr, lam0Ptr, stPtr, st0.cardK, muBit, ())) rfl
        (hDual (probPtr, lam0Ptr, stPtr, st0.cardK, muBit, ()) mC _ X
          ⟨ps, pb, P, lam0, lam0Ws, sbC.thetaCandWs, sbC.cjWs, sbC.curAssignBs, stC, _,
            hmDualCall, hVal, hL0Val, hlamLen, hWfC.2.2.2.1, hWfC.2.2.2.2.2.2.1,
            by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
            by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
            hkLeP, hlamVal, hThetaF, hConj,
            fun okD certD mD hmD hokD => ?_⟩)
      let stD : BwenL0CardStateStruct := { stC with cert := certD }
      have hmDFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stD sbC ⋆ R) mD := by
        unfold L0CardStateMem; exact sep_cast hmD (by ac_rfl)
      clear hmD hmCFull hmDualCall
      cases okD
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJdl false stD sbC mD hWfC hPtC rfl rfl rfl rfl rfl
              (fun h => nomatch h) (fun _ => hInvC) hmDFull
      obtain ⟨hDloF, _, _, hDualCert⟩ := hokD rfl
      have hmDExp := (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mp hmDFull
      clear hmDFull; unfold CardDfsExpMem at hmDExp
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJmid : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs)
              (m1 : Mem 64),
              L0CardBufsWf P.n P.p M sb1 → L0CardPtEq st1 st0 →
              st1.nodesExplored = stC.nodesExplored → st1.poolLen = stC.poolLen →
              sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
              sb1.stackBs = sbC.stackBs →
              (uVal = 0#64 → sb1.curAssignBs = sbC.curAssignBs) →
              (pr1 = true →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                  (f64ValRat tol) (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
              (pr1 = false →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sb1.curAssignBs ::
                    decodeStack P.p stride sb1.stackBs sp1.toNat)) →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
              J (pr1, ()) m1 := by
            intro pr1 st1 sb1 m1 hWf1 hPt1 hNod1 hLen1 hPhi1 hBeta1 hStk1 huSame
              hPr1 hUn1 hm1Full
            refine hJ (pr1, ()) m1 ?_
            clear hJ
            have hPoolLe1 : st1.poolLen.toNat ≤ M := by rw [hLen1]; exact hPoolLe
            have hPoolFin1 :
                PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs := by
              rw [hLen1, hPhi1, hBeta1]; exact hPoolFin
            fsplit_wp (dfs_try_close_wp (muBit := muBit) hTryClose hVal hL0Val hM1 hMMax
              htolF hDloF rfl huCnt huSame hWf1 hPt1 hPoolLe1 hPoolFin1
              hDualCert hPr1 hUn1 hm1Full
              (fun pr2 st2 m2 hPt2 hNod2 hLen2 hPr2 hUn2 hm2 =>
                hJdl pr2 st2 sb1 m2 hWf1 hPt2 (hNod2.trans hNod1) (hLen2.trans hLen1)
                  hPhi1 hBeta1 hStk1 hPr2 hUn2 hm2))
          clear hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hFullEq : stD.poolLen = st0.poolM := by assumption
                have hFullNat : stD.poolLen.toNat = M := by
                  have := congrArg BitVec.toNat hFullEq; rw [hPoolM] at this; exact this
                have hMm1 : (st0.poolM - 1#64).toNat = M - 1 := by
                  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                  rw [BitVec.toNat_sub]; omega
                have hPhiLen : sbC.poolPHiWs.length = M := hWfC.1
                have hMm1Lt : (st0.poolM - 1#64).toNat < sbC.poolPHiWs.length := by omega
                have hMm1Lt' : st0.poolM.toNat - 1 < sbC.poolPHiWs.length := by omega
                sym =>
                  fsteps_nogrp
                  fcall hSubHi; rename_i gapHi hGapSub
                  ftactic =>
                    have huM_val : f64ValRat (sbC.poolPHiWs[st0.poolM.toNat - 1]'hMm1Lt') =
                        (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stD.poolLen.toNat).pHi
                          (M - 1) := by
                      rw [decodePool_pHi (len := stD.poolLen.toNat) (a := M - 1) (by omega)]
                      rw [getElem_eq_getD sbC.poolPHiWs 0#64 hMm1Lt'
                        (show st0.poolM.toNat - 1 = M - 1 by omega)]
                    have hDfull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0CardStateMem stPtr stD sbC ⋆ R) mD :=
                      (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp
                    fsplit_wp (dfs_prune_screen_wp hScreen hVal hL0Val hM1
                      hlamLen hlamVal htolF htolNN rfl rfl hFullNat huM_val hGapSub
                      hWfC hPtC hDualCert hInvC hDfull hJmid)
            · tactic =>
                exact hJmid false stD sbC mD hWfC hPtC rfl rfl rfl rfl rfl (fun _ => rfl)
                  (fun h => nomatch h) (fun _ => hInvC)
                  ((cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp)

/-! ## 6. Phase 4a: `dfs_stepD_wp` (`compute_conj`, `select_mu`, & `dfs_dual_lower_wp`) -/

public theorem dfs_stepD_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV k1Val uVal jVal sp1 : BitVec 64}
    {screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mC : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hPrF : pruned = false)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtC : L0CardPtEq stC st0)
    (hPoolLe : stC.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
      (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbA.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jcd (jOut, prOut, ()) mA) :
    wp Γ Q X (dfsStepDSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn k1Val uVal pruned
      (Jcd, ()) jVal) mC := by
  subst hpBV hkBV hmBV hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  have hPtRW : ∀ (stX : BwenL0CardStateStruct), L0CardPtEq stX st0 →
      stX.pPoolPHi = st0.pPoolPHi ∧ stX.pPoolBeta = st0.pPoolBeta ∧
      stX.pBetaCand = st0.pBetaCand ∧ stX.pThetaCand = st0.pThetaCand ∧
      stX.pRCand = st0.pRCand ∧ stX.pWork2n = st0.pWork2n ∧
      stX.pCjBuf = st0.pCjBuf ∧ stX.pGBuf = st0.pGBuf ∧
      stX.pCurAssign = st0.pCurAssign ∧ stX.pStackBuf = st0.pStackBuf :=
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have hmCExp := (cardDfsFullMem_iff_expMem stC hPtC sbC mC).mp hmCFull
  clear hmCFull; unfold CardDfsExpMem at hmCExp
  unfold dfsStepDSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmConjCall :
          (ProbMem probPtr ps pb ⋆ array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
            array64 st0.pThetaCand sbC.thetaCandWs ⋆ array64 st0.pCjBuf sbC.cjWs ⋆
            BwenCertOutMem stPtr stC.cert ⋆
            (array64 (stPtr + 72#64)
                [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                 st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                 st0.poolM, stC.poolLen, stC.minDLo, stC.nodesExplored] ⋆
              array64 lam0Ptr lam0Ws ⋆ array64 st0.pPoolPHi sbC.poolPHiWs ⋆
              array64 st0.pPoolBeta sbC.poolBetaWs ⋆ array64 st0.pBetaCand sbC.betaCandWs ⋆
              array64 st0.pRCand sbC.rCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
              array64 st0.pGBuf sbC.gWs ⋆ array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) mC := by
        have h1 := (cardDfsFullMem_iff_expMem stC hPtC sbC mC).mpr hmCExp
        unfold L0CardStateMem at h1; rw [cardStateMem_split_cert] at h1
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW stC hPtC
        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtC.2.2.2.2.2.2.2.2.2.2.1,
          hPtC.2.2.2.2.2.2.2.2.2.2.2] at h1
        exact sep_cast h1 (by ac_rfl)
      refine head_wp_call
        (vs := (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ())) rfl
        (hConj (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ()) mC _ X
          ⟨ps, pb, P, sbC.thetaCandWs, sbC.cjWs, sbC.curAssignBs, stC.cert, _, hmConjCall,
            hVal, hPpMax, by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
            by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
            hWfC.2.2.2.1, hWfC.2.2.2.2.2.2.1,
            fun okCj cjWs1 cert1 m1 hcjL hm1 hokCj => ?_⟩)
      let st1 : BwenL0CardStateStruct := { stC with cert := cert1 }
      let sb1 : L0CardBufs := { sbC with cjWs := cjWs1 }
      have hWf1 : L0CardBufsWf P.n P.p M sb1 :=
        ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hWfC.2.2.2.2.2.1, hcjL,
          hWfC.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.2⟩
      have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
        unfold L0CardStateMem; rw [cardStateMem_split_cert]
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtC.2.2.2.2.2.2.2.2.2.2.1,
          hPtC.2.2.2.2.2.2.2.2.2.2.2]
        exact sep_cast hm1 (by ac_rfl)
      clear hm1 hmCExp hmConjCall
      sym =>
        fstep
        ftactic =>
          have hJdualOut : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs)
              (mA : Mem 64),
              L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
              stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
              sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
              sbA.stackBs = sbC.stackBs →
              (prOut = true →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                  (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
              (prOut = false →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sbA.curAssignBs ::
                    decodeStack P.p stride sbA.stackBs sp1.toNat)) →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0CardStateMem stPtr stA sbA ⋆ R) mA →
              J (prOut, ()) mA := by
            intro prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA
            refine hJ (prOut, ()) mA ?_
            clear hJ
            sym =>
              fsteps_nogrp
              tactic =>
                exact hOut jVal prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA
                  hPrA hUnA hmA
          clear hJ
          let JdualOut := J
          cases okCj
          · sym =>
              fsteps_nogrp
              tactic =>
                exact hJdualOut false st1 sb1 m1 hWf1 hPtC rfl rfl rfl rfl rfl
                  (fun h => nomatch h) (fun _ => hInvC) hm1Full
          · obtain ⟨hThetaF, hConj1⟩ := hokCj rfl
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJmu : ∀ (muBit : BitVec 64) (sb2 : L0CardBufs) (m2 : Mem 64),
                    L0CardBufsWf P.n P.p M sb2 →
                    sb2.poolPHiWs = sbC.poolPHiWs → sb2.poolBetaWs = sbC.poolBetaWs →
                    sb2.thetaCandWs = sbC.thetaCandWs → sb2.cjWs = cjWs1 →
                    sb2.curAssignBs = sbC.curAssignBs → sb2.stackBs = sbC.stackBs →
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      L0CardStateMem stPtr st1 sb2 ⋆ R) m2 →
                    J (muBit, ()) m2 := by
                  intro muBit sb2 m2 hWf2 hPhi2 hBeta2 hTh2 hCj2 hCur2 hStk2 hm2
                  refine hJ (muBit, ()) m2 ?_
                  clear hJ
                  have hInv2 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st1.poolLen.toNat)
                      (f64ValRat tol)
                      (decodeAssign P.p sb2.curAssignBs ::
                        decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) := by
                    rw [hPhi2, hBeta2, hCur2, hStk2]; exact hInvC
                  have huCnt2 : uVal.toNat = nodeUndecCount (decodeAssign P.p sb2.curAssignBs) := by
                    rw [hCur2]; exact huCnt
                  have hPoolFin2 :
                      PoolWordsFinite P.p st1.poolLen.toNat sb2.poolPHiWs sb2.poolBetaWs := by
                    rw [hPhi2, hBeta2]; exact hPoolFin
                  have hThetaF2 :
                      ∀ i : Fin P.n, f64IsFinite (sb2.thetaCandWs.getD i.val 0#64) = true := by
                    rw [hTh2]; exact hThetaF
                  have hConj2 : ConjBounds P (decodeAssign P.p sb2.curAssignBs)
                      (fun i => f64ValRat (sb2.thetaCandWs.getD i.val 0#64)) sb2.cjWs := by
                    rw [hCur2, hTh2, hCj2]; exact hConj1
                  fsplit_wp (dfs_dual_lower_wp (stC := st1) hSubHi hTryClose hDual hScreen
                    hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl
                    huCnt2 hWf2 hPtC hPoolLe hPoolFin2 hThetaF2 hConj2 hInv2 hm2
                    (fun prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA =>
                      hJdualOut prOut stA sbA mA hWfA hPtA hNodA hLenA
                        (hPhiA.trans hPhi2) (hBetaA.trans hBeta2) (hStkA.trans hStk2)
                        hPrA hUnA hmA))
                clear hJ
                have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPtC sb1 m1).mp hm1Full
                unfold CardDfsExpMem at hm1Exp
                sym =>
                  fsteps_nogrp
                  · -- `u > 0`: call `select_mu` & sanitize
                    ftactic =>
                      have hmSelCall :
                          (array64 lam0Ptr lam0Ws ⋆
                            array (t := i8) st0.pCurAssign sb1.curAssignBs ⋆
                            array64 st0.pCjBuf sb1.cjWs ⋆ array64 st0.pGBuf sb1.gWs ⋆
                            (ProbMem probPtr ps pb ⋆ BwenL0CardStateMem stPtr st1 ⋆
                              array64 st0.pPoolPHi sb1.poolPHiWs ⋆
                              array64 st0.pPoolBeta sb1.poolBetaWs ⋆
                              array64 st0.pBetaCand sb1.betaCandWs ⋆
                              array64 st0.pThetaCand sb1.thetaCandWs ⋆
                              array64 st0.pRCand sb1.rCandWs ⋆
                              array64 st0.pWork2n sb1.w2nWs ⋆
                              array (t := i8) st0.pStackBuf sb1.stackBs ⋆ R)) m1 := by
                        unfold L0CardStateMem at hm1Full
                        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
                        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at hm1Full
                        exact sep_cast hm1Full (by ac_rfl)
                      refine head_wp_call
                        (vs := (lam0Ptr, st0.pCurAssign, st0.pCjBuf, st0.pGBuf, ps.p,
                          st0.cardK - k1Val, ())) rfl
                        (hSelMu (lam0Ptr, st0.pCurAssign, st0.pCjBuf, st0.pGBuf, ps.p,
                          st0.cardK - k1Val, ()) m1 _ X
                          ⟨lam0Ws, sb1.cjWs, sb1.gWs, sb1.curAssignBs, _, hmSelCall,
                            by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
                            by rw [hPp]; exact hlamLen,
                            by rw [hPp, hWf1.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                            by rw [hWf1.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                            by rw [hPp]; exact hWf1.2.2.2.2.2.2.1,
                            by rw [hPp]; exact hWf1.2.2.2.2.2.2.2.1,
                            fun muRaw gWs2 m2 hgL hm2 => ?_⟩)
                      let sb2 : L0CardBufs := { sb1 with gWs := gWs2 }
                      have hWf2 : L0CardBufsWf P.n P.p M sb2 :=
                        ⟨hWf1.1, hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                          hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1, by rw [← hPp]; exact hgL,
                          hWf1.2.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.2⟩
                      have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0CardStateMem stPtr st1 sb2 ⋆ R) m2 := by
                        unfold L0CardStateMem
                        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
                        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
                        exact sep_cast hm2 (by ac_rfl)
                      sym =>
                        fstep
                        ftactic =>
                          have hJsan : ∀ muOut : BitVec 64, J (muOut, ()) m2 := by
                            intro muOut
                            refine hJ (muOut, ()) m2 ?_
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                exact hJmu muOut sb2 m2 hWf2 rfl rfl rfl rfl rfl rfl hm2Full
                          clear hJ
                          sym => fsteps_nogrp
                  · -- `u == 0`
                    tactic => exact hJmu 0#64 sb1 m1 hWf1 rfl rfl rfl rfl rfl rfl hm1Full

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepED
