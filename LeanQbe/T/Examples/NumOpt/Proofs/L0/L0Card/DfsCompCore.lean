/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompInv
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepAB
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.DfsCompCore`: Master Completeness WP (`bwen_l0_card_dfs_core_comp_wp`)

Proves `bwen_l0_card_dfs_core_comp_wp` against `bwenL0CardDfsCoreCompSpec` (`M = 1`, BOTH
`.atMost K` & `.exact K`, **unconditional `return true`**, `<= std3`, zero `sorry`, zero
`maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompInv
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepAB
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Slot Pop & Counting (`dfs_comp_pop_and_A_wp`) -/

private theorem dfs_comp_pop_and_A_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters sp sp1 slotPtr : BitVec 64}
    {exactCard screenOn : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 stL : BwenL0CardStateStruct}
    {sbL : L0CardBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hSw1 : 1 ≤ (leafIters &&& 65535#64).toNat)
    (hSwMax : (leafIters &&& 65535#64).toNat ≤ l0CardMaxLeafIt)
    (hSwGe : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ (leafIters &&& 65535#64).toNat)
    (hSwEx : ((leafIters &&& 65536#64) != 0#64) = exactCard)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Def : sp1 = sp - 1#64)
    (hslotDef : slotPtr = st0.pStackBuf + sp1 * strideBV)
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 1)
    (hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hBudg : stL.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat) ≤
      cardTreeBound P.p st0.cardK.toNat)
    (hWfL : L0CardBufsWf P.n P.p 1 sbL) (hPtL : L0CardPtEq stL st0)
    (hPoolLe : stL.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stL.poolLen.toNat sbL.poolPHiWs sbL.poolBetaWs)
    (hMinL : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stL sbL
      (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat))
    (hStkInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat))
    (hmLFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stL sbL ⋆ R) mL)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
      (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
      stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 → L0CardPtEq stN' st0 →
      stN'.poolLen.toNat ≤ 1 →
      PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN' sbN'
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsPopAndASub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 slotPtr) mL := by
  subst hpBV hkBV hmBV hStrDef hCapDef hslotDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0CardMaxP at hPpMax; omega), hPp]
  have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by rw [hsp1Def]; bv_omega
  have hsp1Le : sp1.toNat ≤ P.p + 1 := by omega
  have hsp1Lt : sp1.toNat < P.p + 2 := by omega
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStkSplit := array_i8_slot_split (base := st0.pStackBuf)
    hWfL.2.2.2.2.2.2.2.2.2 hsp1Lt rfl hPpMax rfl hStrBv
  let slotBs := (sbL.stackBs.drop (sp1.toNat * stride)).take stride
  have hslotLen : slotBs.length = stride := by
    dsimp only [slotBs, stride]
    simp only [List.length_take, List.length_drop, hWfL.2.2.2.2.2.2.2.2.2]
    have h1 : (sp1.toNat + 1) * bwenAlign8 P.p ≤ (P.p + 2) * bwenAlign8 P.p :=
      Nat.mul_le_mul_right (bwenAlign8 P.p) hsp1Lt
    have h2 : sp1.toNat * bwenAlign8 P.p + bwenAlign8 P.p =
        (sp1.toNat + 1) * bwenAlign8 P.p := (Nat.succ_mul _ _).symm
    omega
  have hslotGet : ∀ q : Fin P.p, slotBs.getD q.val 0#8 =
      sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8 := fun q => by
    dsimp only [slotBs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      show q.val < stride by omega, ↓reduceIte]
  let ν := decodeStackSlot P.p stride sbL.stackBs sp1.toNat
  have hStkCons : decodeStack P.p stride sbL.stackBs sp.toNat =
      ν :: decodeStack P.p stride sbL.stackBs sp1.toNat := by
    have hspEq : sp.toNat = sp1.toNat + 1 := by omega
    rw [hspEq]; rfl
  have hDepthS : StackDepthInv (decodeStackSlot P.p stride sbL.stackBs) sp1.toNat :=
    fun k hk => hDepth k (by omega)
  have hDepthA : undecCount ν + sp1.toNat ≤ P.p := hDepth sp1.toNat (by omega)
  rw [hStkCons] at hStkInv hMinL hBudg
  have hmLExp := (cardDfsFullMem_iff_expMem stL hPtL sbL mL).mp hmLFull
  clear hmLFull; unfold CardDfsExpMem at hmLExp
  have hmLSlot :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
          ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi, stL.cert.rad_hi,
          stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified, stL.cert.screenedCount,
          stL.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
          st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
          st0.cardK, st0.poolM, stL.poolLen, stL.minDLo, stL.nodesExplored] ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 st0.pPoolPHi sbL.poolPHiWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
        array (t := i8) st0.pCurAssign sbL.curAssignBs ⋆
        array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
        ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
          array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
            ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
         CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs sbL.rCandWs
           sbL.w2nWs sbL.cjWs sbL.gWs R)) mL := by
    dsimp only [slotBs, stride, strideBV] at hStkSplit hmLExp ⊢
    rw [hStkSplit] at hmLExp; exact sep_cast hmLExp (by sep_perm)
  clear hmLExp
  unfold dfsPopAndASub
  refine wp_loop_inv (ts := [i64, i64, i64, .bool])
    (fun (j, k1, u, zc, ()) mC =>
      j.toNat ≤ P.p ∧
      k1.toNat = prefixCount (fun q => ν q == .fixed1) j.toNat ∧
      u.toNat = prefixCount (fun q => ν q == .undec) j.toNat ∧
      (zc = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) ∧
      (zc = false → ∀ q : Fin P.p, q.val < j.toNat → ν q = .fixed1 →
        ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
      ∃ curBs : List (BitVec 8),
        curBs.length = stride ∧
        (∀ q : Fin P.p, q.val < j.toNat →
          curBs.getD q.val 0#8 = sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8) ∧
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
            ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi, stL.cert.rad_hi,
            stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified, stL.cert.screenedCount,
            stL.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
            st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
            st0.cardK, st0.poolM, stL.poolLen, stL.minDLo, stL.nodesExplored] ⋆
          array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          array64 st0.pPoolPHi sbL.poolPHiWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
          array (t := i8) st0.pCurAssign curBs ⋆
          array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
          ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
            array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
              ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
           CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs sbL.rCandWs
             sbL.w2nWs sbL.cjWs sbL.gWs R)) mC)
    (fun (j, _, _, _, ()) _ => P.p - j.toNat)
    (fun Jc hJc => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.zero_le _, rfl, rfl, (fun h => nomatch h), (fun _ _ h => by simp at h),
          sbL.curAssignBs, hWfL.2.2.2.2.2.2.2.2.1, fun _ h => by simp at h, hmLSlot⟩)
    (fun Jc (j, k1, u, zc, ()) mC ⟨hjLe, hk1, hu, hzcT, hzcF, curBs, hcurL, hcurEq, hmC⟩ ihC => ?_)
  sym =>
    fsteps_nogrp
    · ftactic => rename_i pk pk_h _ hm'
      fstep
      ftactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        have hk1Le : k1.toNat ≤ j.toNat := by rw [hk1]; exact prefixCount_le _ _ hjLe
        have huLe : u.toNat ≤ j.toNat := by rw [hu]; exact prefixCount_le _ _ hjLe
        have hidx : j.toNat + sp1.toNat * (ps.p.toNat + 7 &&& 18446744073709551608) -
            sp1.toNat * (ps.p.toNat + 7 &&& 18446744073709551608) = j.toNat := by omega
        let s := slotBs[j.toNat]'(by omega)
        let curBs' := curBs.set j.toNat s
        have hpkCur : pk = curBs' := by rw [pk_h]; dsimp only [curBs', s]; simp only [hidx]
        rw [hpkCur] at hm'
        have hcurL' : curBs'.length = stride := by simp [curBs', hcurL]
        have hsEq : s = sbL.stackBs.getD (sp1.toNat * stride + j.toNat) 0#8 := by
          dsimp only [s]; rw [getElem_eq_getD slotBs 0#8 (by omega) rfl, hslotGet ⟨j.toNat, hjLt⟩]
        have hcurEq' : ∀ q : Fin P.p, q.val < j.toNat + 1 →
            curBs'.getD q.val 0#8 =
              sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8 := fun q hq => by
          dsimp only [curBs']; rw [list_set_getD_eq curBs 0#8 j.toNat q.val s (by omega)]
          by_cases hqj : q.val = j.toNat
          · simp [hqj, hsEq]
          · simp only [hqj, ↓reduceIte]; exact hcurEq q (by omega)
        have hJbody : ∀ (k1n un : BitVec 64) (zcn : Bool) (m1 : Mem 64),
            k1n.toNat = prefixCount (fun q => ν q == .fixed1) (j.toNat + 1) →
            un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
            (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
            (zcn = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → ν q = .fixed1 →
              ¬(loVal q = 0 ∧ hiVal q = 0)) →
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi, stL.cert.rad_hi,
                stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified, stL.cert.screenedCount,
                stL.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
                st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
                st0.cardK, st0.poolM, stL.poolLen, stL.minDLo, stL.nodesExplored] ⋆
              array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
              array64 st0.pPoolPHi sbL.poolPHiWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
              array (t := i8) st0.pCurAssign curBs' ⋆
              array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
              ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                  ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
               CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs sbL.rCandWs
                 sbL.w2nWs sbL.cjWs sbL.gWs R)) m1 →
            J (k1n, un, zcn, ()) m1 := fun k1n un zcn m1 hk1n hun hztn hzfn hm1 =>
          hJ (k1n, un, zcn, ()) m1 (by
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  rw [hj1]; exact ⟨by omega, hk1n, hun, hztn, hzfn, curBs', hcurL', hcurEq', hm1⟩)
        clear hJ
        sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have hs2 : s = 2#8 :=
                (bv8_zext32_eq_iff _ 2 (by omega)).mp (by simp only [hidx] at *; assumption)
              have hνj : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq, hs2]; rfl
              have hk1_1 := bv64_add1_toNat k1 (by unfold l0CardMaxP at hPpMax; omega)
              have hJzc : ∀ (zcn : Bool) (m1 : Mem 64),
                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi, stL.cert.rad_hi,
                      stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified,
                      stL.cert.screenedCount, stL.cert.errCode, st0.pPoolPHi, st0.pPoolBeta,
                      st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf,
                      st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                      stL.poolLen, stL.minDLo, stL.nodesExplored] ⋆
                    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    array64 st0.pPoolPHi sbL.poolPHiWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
                    array (t := i8) st0.pCurAssign curBs' ⋆
                    array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                    ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                      array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                        ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                     CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs
                       sbL.rCandWs sbL.w2nWs sbL.cjWs sbL.gWs R)) m1 →
                  (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
                  (zcn = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → ν q = .fixed1 →
                    ¬(loVal q = 0 ∧ hiVal q = 0)) →
                  J (zcn, ()) m1 := fun zcn m1 hm1 hztn hzfn =>
                hJ (zcn, ()) m1 (by
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hk1_1, hk1, prefixCount_succ _ hjLt, hνj]; simp
                    · tactic => rw [hu, prefixCount_succ _ hjLt, hνj]; simp
                    · tactic => exact hztn
                    · tactic => exact hzfn
                    · tactic => exact hm1)
              clear hJ
              have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
              have hloE := getElem_eq_getD pb.loWs 0#64 (show j.toNat < pb.loWs.length by omega) rfl
              have hhiE := getElem_eq_getD pb.hiWs 0#64 (show j.toNat < pb.hiWs.length by omega) rfl
              sym =>
                fsteps_nogrp
                · tactic => exact sep_cast hm' (by sep_perm)
                · tactic =>
                    intro _
                    exact ⟨⟨j.toNat, hjLt⟩, hνj,
                      decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1 (by rw [← hloE]; assumption),
                      decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2 (by rw [← hhiE]; assumption)⟩
                · tactic => intro h; cases h
                · tactic => exact sep_cast hm' (by sep_perm)
                · tactic => exact hzcT
                · tactic =>
                    intro hf q hq hqf1
                    by_cases hqj : q.val = j.toNat
                    · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                      have hd := hC.2.2.2.2.2.2.2; rw [hhi ⟨j.toNat, hjLt⟩] at hd
                      exact not_zero_box_of_hi_ne_zero hd (by rw [← hhiE]; assumption)
                    · exact hzcF hf q (by omega) hqf1
                · tactic => exact sep_cast hm' (by sep_perm)
                · tactic => exact hzcT
                · tactic =>
                    intro hf q hq hqf1
                    by_cases hqj : q.val = j.toNat
                    · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                      have hd := hC.2.2.2.2.2.2.1; rw [hlo ⟨j.toNat, hjLt⟩] at hd
                      exact not_zero_box_of_lo_ne_zero hd (by rw [← hloE]; assumption)
                    · exact hzcF hf q (by omega) hqf1
          · fstep
            ftactic =>
              have hsNe2 : s ≠ 2#8 := fun h =>
                (by simp only [hidx] at *; assumption : s.zeroExtend 32 ≠ 2#32)
                  ((bv8_zext32_eq_iff _ 2 (by omega)).mpr h)
              have hnf1 : (ν ⟨j.toNat, hjLt⟩ == .fixed1) = false := by
                cases hq : (ν ⟨j.toNat, hjLt⟩ == .fixed1)
                · rfl
                · exfalso; dsimp only [ν] at hq; unfold decodeStackSlot at hq
                  rw [← hsEq] at hq; exact hsNe2 ((decodeNodeState_eq_fixed1_iff _).mp hq)
              have hzcF' : zc = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → ν q = .fixed1 →
                  ¬(loVal q = 0 ∧ hiVal q = 0) := fun hf q hq hqf1 => by
                by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                  rw [hqf1] at hnf1; cases hnf1
                · exact hzcF hf q (by omega) hqf1
              have hJelse : ∀ (un : BitVec 64) (m1 : Mem 64),
                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                    array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi, stL.cert.rad_hi,
                      stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified,
                      stL.cert.screenedCount, stL.cert.errCode, st0.pPoolPHi, st0.pPoolBeta,
                      st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf,
                      st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
                      stL.poolLen, stL.minDLo, stL.nodesExplored] ⋆
                    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    array64 st0.pPoolPHi sbL.poolPHiWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
                    array (t := i8) st0.pCurAssign curBs' ⋆
                    array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                    ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                      array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                        ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                     CardDfsTail lam0Ptr ps pb lam0Ws st0 sbL.poolBetaWs sbL.thetaCandWs
                       sbL.rCandWs sbL.w2nWs sbL.cjWs sbL.gWs R)) m1 →
                  un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
                  J (un, ()) m1 := fun un m1 hm1 hun =>
                hJ (un, ()) m1 (by
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hk1, prefixCount_succ _ hjLt, hnf1]; simp
                    · tactic => exact hun
                    · tactic => exact hzcT
                    · tactic => exact hzcF'
                    · tactic => exact hm1)
              clear hJ
              sym =>
                fsteps_nogrp
                · tactic => exact sep_cast hm' (by sep_perm)
                · tactic =>
                    have hsNe1 : s ≠ 1#8 := fun h =>
                      (by simp only [hidx] at *; assumption : s.zeroExtend 32 ≠ 1#32)
                        ((bv8_zext32_eq_iff _ 1 (by omega)).mpr h)
                    have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                      dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq]
                      unfold decodeNodeState; simp [hsNe1, hsNe2]
                    have hu_1 := bv64_add1_toNat u (by unfold l0CardMaxP at hPpMax; omega)
                    rw [hu_1, hu, prefixCount_succ _ hjLt, hνu]; simp
                · tactic => exact sep_cast hm' (by sep_perm)
                · tactic =>
                    have hs1 : s = 1#8 :=
                      (bv8_zext32_eq_iff _ 1 (by omega)).mp (by simp only [hidx] at *; assumption)
                    have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
                      dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq, hs1]; rfl
                    rw [hu, prefixCount_succ _ hjLt, hν0]; simp
    · ftactic =>
        have hjEqP : j.toNat = P.p := by omega
        have hCurEqSlot : decodeAssign P.p curBs = ν := by
          funext q; unfold decodeAssign; dsimp only [ν]; unfold decodeStackSlot
          rw [hcurEq q (by omega)]
        have hk1All : k1.toNat = nodeFixed1Count ν := by rw [hk1, hjEqP, prefixCount_full]; rfl
        have huAll : u.toNat = nodeUndecCount ν := by rw [hu, hjEqP, prefixCount_full]; rfl
        let sbC : L0CardBufs := { sbL with curAssignBs := curBs }
        have hWfC : L0CardBufsWf P.n P.p 1 sbC :=
          ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1, hWfL.2.2.2.2.1, hWfL.2.2.2.2.2.1,
            hWfL.2.2.2.2.2.2.1, hWfL.2.2.2.2.2.2.2.1, hcurL, hWfL.2.2.2.2.2.2.2.2.2⟩
        let stN : BwenL0CardStateStruct := { stL with nodesExplored := stL.nodesExplored + 1#64 }
        have hNodesN : stN.nodesExplored.toNat = stL.nodesExplored.toNat + 1 := by
          dsimp only [stN]
          exact bv64_add1_toNat stL.nodesExplored (by have := maxNodes.isLt; omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            have hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbC
                (decodeAssign P.p sbC.curAssignBs ::
                  decodeStack P.p stride sbC.stackBs sp1.toNat) := by
              dsimp only [stN, sbC]; rw [hCurEqSlot]; exact hMinL
            have hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
                (decodeAssign P.p sbC.curAssignBs ::
                  decodeStack P.p stride sbC.stackBs sp1.toNat) := by
              dsimp only [stN, sbC]; rw [hCurEqSlot]; exact hStkInv
            have hBudgN : stN.nodesExplored.toNat +
                cardStackPotential st0.cardK.toNat
                  (decodeAssign P.p sbC.curAssignBs ::
                    decodeStack P.p stride sbC.stackBs sp1.toNat) ≤
                cardTreeBound P.p st0.cardK.toNat + 1 := by
              dsimp only [sbC]; rw [hNodesN, hCurEqSlot]; omega
            have hFrame : ∀ (e : Expr Val Cont [.bool]) (mN : Mem 64),
                (CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN sbC R mN →
                  wp Γ Q X e mN) →
                CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN sbC R mN →
                wp Γ Q X e mN := fun _ _ h hm => h hm
            refine hFrame _ _ (fun hmNExp => ?_) (by
              unfold CardDfsExpMem; dsimp only [stN, sbC, slotBs, stride, strideBV] at hStkSplit ⊢
              rw [hStkSplit]; exact sep_cast (by assumption) (by sep_perm))
            have hmNFull := (cardDfsFullMem_iff_expMem stN hPtL sbC _).mpr hmNExp
            have hCall := dfs_comp_stepA_wp (Q := Q) (X := X) (hl0 := hl0) (hlo := hlo)
              (hhi := hhi) (hcurv := hcurv) (Rg := Rg) (M_lam0 := M_lam0) (sbC := sbC)
              (leafIters := leafIters) (j := j) (screenOn := screenOn)
              hSubHi hSubHiC hPrimal hPrimalC hPoolInsC hConj hConjC
              hSelMu hDual hDualLeafC hScreen hPropose hProposeC hVal hReg hM1 hkLeP hlamLen
              hlamVal htolF htolNN hFloor hSw1 hSwMax hSwGe hSwEx rfl rfl rfl rfl rfl hExactDef
              hsp1Le hDepthS (by dsimp only [sbC]; rw [hCurEqSlot]; exact hDepthA) hBudgN hWfC
              hPtL hPoolLe hPoolFin (by dsimp only [sbC]; rw [hCurEqSlot]; exact hk1All)
              (by dsimp only [sbC]; rw [hCurEqSlot]; exact huAll)
              (fun ht => by dsimp only [sbC]; rw [hCurEqSlot]; exact hzcT ht)
              (fun hf q hq => by
                dsimp only [sbC] at hq; rw [hCurEqSlot] at hq
                exact hzcF hf q (by omega) hq)
              hMinC hInvC hmNFull
              (fun jN spN stN' sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hmN' =>
                hLoopBack jN spN stN' sbN' mN' h1 h2 (by rw [h3, hNodesN]) h4 h5 h6 h7 h8 h9 h10
                  hmN')
            fsplit_wp hCall

/-! ## 2. Main DFS Loop (`dfs_comp_loop_wp`) & Root Push (`dfs_comp_root_wp`) -/

private theorem dfs_comp_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters jInit : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st2 : BwenL0CardStateStruct}
    {sb1 : L0CardBufs} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hSw1 : 1 ≤ (leafIters &&& 65535#64).toNat)
    (hSwMax : (leafIters &&& 65535#64).toNat ≤ l0CardMaxLeafIt)
    (hSwGe : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ (leafIters &&& 65535#64).toNat)
    (hSwEx : ((leafIters &&& 65536#64) != 0#64) = exactCard)
    (hBudgMax : cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hNodes0 : st2.nodesExplored = 0#64)
    (hDepth0 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1)
    (hBudg0 : cardStackPotential st0.cardK.toNat
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) ≤ cardTreeBound P.p st0.cardK.toNat)
    (hWf1 : L0CardBufsWf P.n P.p 1 sb1) (hPt2 : L0CardPtEq st2 st0)
    (hPoolLe : st2.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p st2.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hMin0 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb1
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st2 sb1 ⋆ R) m2)
    (hQ : ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
      st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      f64IsFinite st'.minDLo = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tol) [] →
      Q (true, ()) m') :
    wp Γ Q X (dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters jInit) m2 := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  let stride := bwenAlign8 P.p
  unfold dfsLoopSub
  refine wp_loop_group (ts := [i64, i64])
    (fun k (_, sp, ()) mD =>
      sp.toNat ≤ P.p + 1 ∧
      ∃ (stL : BwenL0CardStateStruct) (sbL : L0CardBufs),
        L0CardBufsWf P.n P.p 1 sbL ∧
        stL.nodesExplored.toNat ≤ cardTreeBound P.p st0.cardK.toNat ∧
        cardTreeBound P.p st0.cardK.toNat - stL.nodesExplored.toNat = k ∧
        L0CardPtEq stL st0 ∧
        stL.poolLen.toNat ≤ 1 ∧
        PoolWordsFinite P.p stL.poolLen.toNat sbL.poolPHiWs sbL.poolBetaWs ∧
        StackDepthInv (decodeStackSlot P.p stride sbL.stackBs) sp.toNat ∧
        stL.nodesExplored.toNat +
          cardStackPotential st0.cardK.toNat (decodeStack P.p stride sbL.stackBs sp.toNat) ≤
          cardTreeBound P.p st0.cardK.toNat ∧
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stL sbL
          (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat) (f64ValRat tol)
          (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stL sbL ⋆ R) mD)
    (fun Jt k (_, sp, ()) mD ihD hinvD => ?_) (fun Jt hJt => ?_)
  · rcases hinvD with ⟨hspLe, stL, sbL, hWfL, hNodesLe, hkEq, hPtL, hPoolLeL, hPoolFinL,
      hDepthL, hBudgL, hMinL, hStkInv, hmDFull⟩
    have hmD := (cardDfsFullMem_iff_expMem stL hPtL sbL mD).mp hmDFull
    unfold CardDfsExpMem at hmD
    sym =>
      fstep
      ftactic =>
        have hJexit : (sp = 0#64 ∨ ¬(stL.nodesExplored.toNat < maxNodes.toNat)) →
            True ∧ J () mD := fun hExitCond => by
          have hsp0 : sp = 0#64 := by
            rcases hExitCond with h0 | hge
            · exact h0
            · exact Classical.byContradiction fun hne => by
                have hspPos : 0 < sp.toNat :=
                  Classical.byContradiction fun h0 =>
                    hne (BitVec.eq_of_toNat_eq (by change sp.toNat = 0; omega))
                have hneNil : decodeStack P.p stride sbL.stackBs sp.toNat ≠ [] := by
                  have : sp.toNat = (sp.toNat - 1) + 1 := by omega
                  rw [this]; intro hc; cases hc
                exact hge (l0Card_bnb_nodes_lt_budget_of_open hBudgL hneNil hBudgMax)
          have hsp0N : sp.toNat = 0 := by rw [hsp0]; rfl
          rw [hsp0N] at hMinL hStkInv
          have hMinFin : f64IsFinite stL.minDLo = true :=
            Classical.byContradiction fun hnf => by
              have hnfB : f64IsFinite stL.minDLo = false := by
                cases h : f64IsFinite stL.minDLo; rfl; exact absurd h hnf
              exact strictUncoveredInv_empty_false hPoolLeL
                (decodePool_len P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat)
                hStkInv.1 (fun hl1 => by rw [decodePool_pHi (by omega)])
                hFeasBox hFeasCard (hMinL.2.2 hnfB)
          have hLen1 : stL.poolLen = 1#64 := hMinL.2.1 hMinFin
          have hLen1N : stL.poolLen.toNat = 1 := by rw [hLen1]; rfl
          have hMinNotBad := (f64IsFinite_iff_expMask stL.minDLo).mp hMinFin
          refine ⟨trivial, hJ () mD ?_⟩; clear hJ
          sym =>
            fsteps_nogrp
            fstep
            ftactic =>
              clear hJ
              sym =>
                fsteps_nogrp
                tactic =>
                  let stOk : BwenL0CardStateStruct :=
                    { stL with cert := { stL.cert with certified := 1#64, errCode := 0#64 } }
                  rw [hLen1N] at hPoolFinL hStkInv
                  exact hQ stOk sbL _ hWfL hPtL hLen1 hPoolFinL
                    ((cardDfsFullMem_iff_expMem stOk hPtL sbL _).mpr
                      (by unfold CardDfsExpMem; dsimp only [stOk]; framecalc))
                    hMinFin hStkInv
        clear hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hspPos : 0 < sp.toNat := by assumption
              have hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat := by assumption
              have hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
                  (sbN' : L0CardBufs) (mN' : Mem 64),
                  spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
                  stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 → L0CardPtEq stN' st0 →
                  stN'.poolLen.toNat ≤ 1 →
                  PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
                  StackDepthInv (decodeStackSlot P.p stride sbN'.stackBs) spN.toNat →
                  stN'.nodesExplored.toNat +
                    cardStackPotential st0.cardK.toNat
                      (decodeStack P.p stride sbN'.stackBs spN.toNat) ≤
                    cardTreeBound P.p st0.cardK.toNat →
                  DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN' sbN'
                    (decodeStack P.p stride sbN'.stackBs spN.toNat) →
                  UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                    (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat)
                    (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
                  Jt (jN, spN, ()) mN' :=
                fun jN spN stN' sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hmN' =>
                  ihD (cardTreeBound P.p st0.cardK.toNat - stN'.nodesExplored.toNat)
                    (jN, spN, ()) mN' (by omega)
                    ⟨h1, stN', sbN', h2, by omega, rfl, h4, h5, h6, h7, h8, h9, h10, hmN'⟩
              fsplit_wp (dfs_comp_pop_and_A_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
                (hcurv := hcurv) (Rg := Rg) (M_lam0 := M_lam0) (maxNodes := maxNodes) (sp := sp)
                hSubHi hSubHiC hPrimal hPrimalC hPoolInsC hConj hConjC hSelMu hDual hDualLeafC
                hScreen hPropose hProposeC hVal hReg hM1 hkLeP hlamLen hlamVal htolF htolNN
                hFloor hSw1 hSwMax hSwGe hSwEx rfl rfl rfl rfl rfl hExactDef rfl rfl hspPos hspLe
                hNodesLt hDepthL hBudgL hWfL hPtL hPoolLeL hPoolFinL hMinL hStkInv hmDFull
                hLoopBack)
          · tactic => exact (hJexit (Or.inr (by assumption))).2
          · tactic =>
              have h0 : ¬((0 : BitVec 64).toNat < sp.toNat) := by assumption
              exact (hJexit (Or.inl (BitVec.eq_of_toNat_eq (by simp at h0 ⊢; omega)))).2
  · sym =>
      fsteps_nogrp
      tactic =>
        exact hJt (cardTreeBound P.p st0.cardK.toNat) (jInit, 1#64, ()) m2
          ⟨by have := P.hp.1; simp, st2, sb1, hWf1, by rw [hNodes0]; exact Nat.zero_le _,
            by rw [hNodes0]; simp, hPt2, hPoolLe, hPoolFin, hDepth0,
            by rw [hNodes0]; simpa using hBudg0, hMin0, hInitInv, hm2Full⟩

private theorem dfs_comp_root_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stS : BwenL0CardStateStruct}
    {sbS : L0CardBufs} {R : Mem 64 → Prop} {mS : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hSw1 : 1 ≤ (leafIters &&& 65535#64).toNat)
    (hSwMax : (leafIters &&& 65535#64).toNat ≤ l0CardMaxLeafIt)
    (hSwGe : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ (leafIters &&& 65535#64).toNat)
    (hSwEx : ((leafIters &&& 65536#64) != 0#64) = exactCard)
    (hBudgMax : cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hWfS : L0CardBufsWf P.n P.p 1 sbS) (hPtS : L0CardPtEq stS st0)
    (hPoolLe : stS.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stS.poolLen.toNat sbS.poolPHiWs sbS.poolBetaWs)
    (hPoolVal : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stS.poolLen.toNat))
    (hmSFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stS sbS ⋆ R) mS)
    (hQ : ∀ (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p 1 sb' → L0CardPtEq st' st0 →
      st'.poolLen = 1#64 → PoolWordsFinite P.p 1 sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      f64IsFinite st'.minDLo = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs 1) (f64ValRat tol) [] →
      Q (true, ()) m') :
    wp Γ Q X (dfsRootSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters) mS := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  unfold dfsRootSub
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) m1 =>
      j.toNat ≤ P.p ∧
      ∃ sbs : List (BitVec 8),
        sbs.length = (P.p + 2) * bwenAlign8 P.p ∧
        (∀ k : Fin P.p, k.val < j.toNat → sbs.getD k.val 0#8 = 0#8) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stS { sbS with stackBs := sbs } ⋆ R) m1)
    (fun (j, ()) _ => P.p - j.toNat)
    (fun Jr hJr => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.zero_le _, sbS.stackBs, hWfS.2.2.2.2.2.2.2.2.2,
          fun _ h => by simp at h, hmSFull⟩)
    (fun Jr (j, ()) m1 ⟨hjLe, sbs, hsbsL, hZero, hm1Full⟩ ih1 => ?_)
  let sb1 : L0CardBufs := { sbS with stackBs := sbs }
  have hm1 := (cardDfsFullMem_iff_expMem stS hPtS sb1 m1).mp hm1Full
  clear hm1Full; unfold CardDfsExpMem at hm1; dsimp only [sb1] at hm1
  have hstkGeP : ps.p.toNat ≤ sbs.length := by
    have := P.hp.1; have h2 : 0 < bwenAlign8 P.p := by unfold bwenAlign8; omega
    have h3 : P.p + 2 ≤ (P.p + 2) * bwenAlign8 P.p := Nat.le_mul_of_pos_right _ h2; omega
  sym =>
    fsteps_nogrp
    · tactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        rw [hj1]; omega
    · tactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        let sbs' := sbs.set j.toNat 0#8
        refine ⟨by rw [hj1]; omega, sbs', by simp [sbs', hsbsL], fun k hk => ?_,
          (cardDfsFullMem_iff_expMem stS hPtS { sbS with stackBs := sbs' } _).mpr
            (by unfold CardDfsExpMem; dsimp only [sbs']; framecalc)⟩
        rw [hj1] at hk; dsimp only [sbs']
        rw [list_set_getD_eq sbs 0#8 j.toNat k.val 0#8 (by omega)]
        by_cases hkj : k.val = j.toNat
        · simp [hkj]
        · simp only [hkj, ↓reduceIte]; exact hZero k (by omega)
    · ftactic =>
        have hRootAll : ∀ k : Fin P.p, sbs.getD k.val 0#8 = 0#8 := fun k => hZero k (by omega)
        have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
          ⟨hWfS.1, hWfS.2.1, hWfS.2.2.1, hWfS.2.2.2.1, hWfS.2.2.2.2.1, hWfS.2.2.2.2.2.1,
            hWfS.2.2.2.2.2.2.1, hWfS.2.2.2.2.2.2.2.1, hWfS.2.2.2.2.2.2.2.2.1, hsbsL⟩
        let st2 : BwenL0CardStateStruct :=
          { stS with minDLo := ivPInfBits, nodesExplored := 0#64 }
        have hRootEq : decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1 = [fun _ => .undec] :=
          decodeStack_root sbs hRootAll
        have hDepth0 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1 := by
          intro k hk; have hk0 : k = 0 := by omega
          subst hk0
          have hslot : decodeStackSlot P.p (bwenAlign8 P.p) sbs 0 = fun _ => .undec := by
            funext q; unfold decodeStackSlot
            simp only [Nat.zero_mul, Nat.zero_add, hRootAll q]; rfl
          dsimp only [sb1]; rw [hslot, undecCount_all_undec]; omega
        have hBudg0 : cardStackPotential st0.cardK.toNat
            (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) ≤
            cardTreeBound P.p st0.cardK.toNat := by
          rw [hRootEq, cardStackPotential_root]; exact Nat.le_refl _
        have hMin0 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb1
            (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) := by
          rw [hRootEq]; exact dfsCompPoolMin_root rfl
        have hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
            (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat) (f64ValRat tol)
            (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) := by
          rw [hRootEq]; exact unifiedL0_topm_init_of_valid hPoolVal
        sym =>
          fsteps_nogrp
          ftactic =>
            have hFrame : ∀ (e : Expr Val Cont [.bool]) (m2 : Mem 64),
                (CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 st2 sb1 R m2 →
                  wp Γ Q X e m2) →
                CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 st2 sb1 R m2 →
                wp Γ Q X e m2 := fun _ _ h hm => h hm
            refine hFrame _ _ (fun hm2Exp => ?_) ?_
            · have hm2Full := (cardDfsFullMem_iff_expMem st2 hPtS sb1 _).mpr hm2Exp
              fsplit_wp (dfs_comp_loop_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
                (Rg := Rg) (M_lam0 := M_lam0) (β_feas := β_feas) (st2 := st2)
                hSubHi hSubHiC hPrimal hPrimalC hPoolInsC hConj hConjC hSelMu hDual hDualLeafC
                hScreen hPropose hProposeC hVal hReg hM1 hkLeP hlamLen hlamVal htolF htolNN
                hFloor hSw1 hSwMax hSwGe hSwEx hBudgMax hFeasBox hFeasCard rfl rfl rfl rfl rfl
                hExactDef rfl hDepth0 hBudg0 hWf1 hPtS hPoolLe hPoolFin hMin0 hInitInv hm2Full hQ)
            · unfold CardDfsExpMem; dsimp only [st2, sb1, ivPInfBits]; framecalc

/-! ## 3. Main Entry: `bwen_l0_card_dfs_core_comp_wp` (`<= std3`) -/

/-- **Master DFS Completeness WP (`bwen_l0_card_dfs_core_comp_wp`, `<= std3`):**
Proves unconditional `return true` + certified `M = 1` global `tol`-optimality for BOTH `.atMost K`
and `.exact K` under `L0CardCompleteRegime` and `cardTreeBound P.p K ≤ maxNodes`. -/
public theorem bwen_l0_card_dfs_core_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hProposeC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeCompSpec) :
    ∀ xs m Q X, bwenL0CardDfsCoreCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_dfs_core_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
      lam0Ws, st0, sb0, R, hm, hVal, hl0, hReg, hM1, hkLeP, hPoolLe0, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hPoolFin0, hPoolVal0, hBudgMax, hFloor, hEffIt, hFeasBox, hFeasCard, hQ⟩
  unfold Func.wp bwen_l0_card_dfs_core_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hPt0 : L0CardPtEq st0 st0 := l0CardPtEq_refl st0
  have hm0 := (cardDfsFullMem_iff_expMem st0 hPt0 sb0 mem).mp hm
  unfold CardDfsExpMem at hm0
  let raw := ((flags >>> 16) &&& 65535#64).toNat
  let exactCard := ((flags &&& 1#64) != 0#64)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [i64])
        (fun (li1, ()) => li1.toNat = if raw = 0 then l0CardDefLeafIt else raw)
        ?_ (fun J1 hJ1 => by
          sym =>
            fsteps_nogrp
            · tactic =>
                have h0 : ((flags >>> 16) &&& 65535#64) = 0#64 := by assumption
                have hr0 : raw = 0 := by dsimp only [raw]; rw [h0]; rfl
                simp only [hr0, ↓reduceIte]; rfl
            · tactic =>
                have hne : ((flags >>> 16) &&& 65535#64) ≠ 0#64 := by assumption
                have hrne : raw ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                simp only [hrne, ↓reduceIte]; rfl)
      rintro _ ⟨li1, ⟨⟩⟩ hli1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i64])
            (fun (li2, ()) => li2.toNat = l0CardEffLeafIters flags)
            ?_ (fun J2 hJ2 => by
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hgt : l0CardMaxLeafIt < li1.toNat := by assumption
                    have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl
                    simp only [l0CardEffLeafIters, l0CardDefLeafIt, l0CardMaxLeafIt] at hli1 hgt ⊢
                    dsimp only [raw] at hli1 ⊢; split at hli1 <;> split <;> omega
                · tactic =>
                    have hle : ¬(l0CardMaxLeafIt < li1.toNat) := by assumption
                    simp only [l0CardEffLeafIters, l0CardDefLeafIt, l0CardMaxLeafIt] at hli1 hle ⊢
                    dsimp only [raw] at hli1 ⊢; split at hli1 <;> split <;> omega)
          rintro _ ⟨li2, ⟨⟩⟩ hli2
          have hli2Bd : 1 ≤ li2.toNat ∧ li2.toNat ≤ l0CardMaxLeafIt := by
            rw [hli2]; simp only [l0CardEffLeafIters, l0CardDefLeafIt, l0CardMaxLeafIt]
            split <;> omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same (ts := [i64])
                (fun (li3, ()) => (li3 &&& 65535#64).toNat = l0CardEffLeafIters flags ∧
                  ((li3 &&& 65536#64) != 0#64) = exactCard)
                ?_ (fun J3 hJ3 => by
                  have hli2Le : li2.toNat ≤ 4096 := hli2Bd.2
                  have hAndMask : (li2 &&& 65535#64).toNat = li2.toNat := by
                    rw [BitVec.toNat_and]
                    have hM : (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 := rfl
                    rw [hM, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
                  have hBit16Zero : (li2 &&& 65536#64) = 0#64 := by
                    apply BitVec.eq_of_getElem_eq; intro k hk
                    simp only [BitVec.getElem_and, BitVec.getElem_zero]
                    by_cases hk16 : k = 16
                    · subst hk16
                      have hf : li2[16] = false := by
                        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq,
                          Nat.div_eq_of_lt (by omega : li2.toNat < 2 ^ 16)]; rfl
                      simp [hf]
                    · have hf : (65536#64 : BitVec 64)[k] = false := by
                        rw [BitVec.getElem_eq_testBit_toNat]
                        change Nat.testBit (2 ^ 16) k = false
                        rw [Nat.testBit_two_pow]; simp [Ne.symm hk16]
                      simp [hf]
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hEx1 : (flags &&& 1#64) ≠ 0#64 := by assumption
                        have hEx : exactCard = true := bne_iff_ne.mpr hEx1
                        rw [hEx]
                        constructor
                        · rw [← hli2, BitVec.and_or_distrib_right,
                            show ((65536 : BitVec 64) &&& 65535#64) = 0#64 by decide,
                            BitVec.or_zero, hAndMask]
                        · rw [BitVec.and_or_distrib_right, hBit16Zero, BitVec.zero_or]
                          decide
                    · tactic =>
                        have hEx0 : (flags &&& 1#64) = 0#64 := by assumption
                        have hEx : exactCard = false := by dsimp only [exactCard]; rw [hEx0]; rfl
                        rw [hEx]
                        constructor
                        · rw [← hli2, hAndMask]
                        · rw [hBit16Zero]; rfl)
              rintro _ ⟨li3, ⟨⟩⟩ ⟨hli3Sw, hli3Ex⟩
              have hSw1 : 1 ≤ (li3 &&& 65535#64).toNat := by rw [hli3Sw, ← hli2]; exact hli2Bd.1
              have hSwMax : (li3 &&& 65535#64).toNat ≤ l0CardMaxLeafIt := by
                rw [hli3Sw, ← hli2]; exact hli2Bd.2
              have hSwGe : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤
                  (li3 &&& 65535#64).toNat := by rw [hli3Sw]; exact hEffIt
              sym =>
                fstep
                ftactic =>
                  have hJseed : ∀ (stS : BwenL0CardStateStruct) (sbS : L0CardBufs) (mS : Mem 64),
                      L0CardBufsWf P.n P.p 1 sbS → L0CardPtEq stS st0 →
                      stS.poolLen.toNat ≤ 1 →
                      PoolWordsFinite P.p stS.poolLen.toNat sbS.poolPHiWs sbS.poolBetaWs →
                      UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                        (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stS.poolLen.toNat) →
                      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0CardStateMem stPtr stS sbS ⋆ R) mS →
                      J () mS := fun stS sbS mS hWfS hPtS hLenS hFinS hValS hmS =>
                    hJ () mS (by
                      have hExactDef : exactCard = ((flags &&& 1#64) != 0#64) := rfl
                      fsplit_wp (dfs_comp_root_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
                        (hcurv := hcurv) (Rg := Rg) (M_lam0 := M_lam0) (β_feas := β_feas)
                        hSubHi hSubHiC hPrimal hPrimalC hPoolInsC hConj hConjC hSelMu hDual
                        hDualLeafC hScreen hPropose hProposeC hVal hReg hM1 hkLeP hlamLen hlamVal
                        htolF htolNN hFloor hSw1 hSwMax hSwGe hli3Ex hBudgMax hFeasBox hFeasCard
                        rfl rfl rfl rfl rfl hExactDef hWfS hPtS hLenS hFinS hValS hmS hQ))
                  have hSkipSeed : J () mem :=
                    hJseed st0 sb0 mem hWf0 hPt0 hPoolLe0 hPoolFin0 hPoolVal0 hm
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hSkipSeed
                    · ftactic =>
                        have hFlag0 : (flags &&& 1#64) = 0#64 := by assumption
                        have hMode0 : decodeCardMode flags st0.cardK.toNat =
                            .atMost st0.cardK.toNat := decodeCardMode_eq_atMost hFlag0
                        refine wp_loop_inv (ts := [i64])
                          (fun (jz, ()) mZ =>
                            jz.toNat ≤ P.p ∧
                            ∃ bW : List (BitVec 64),
                              bW.length = P.p ∧
                              (∀ q : Fin P.p, q.val < jz.toNat → bW.getD q.val 0#64 = 0#64) ∧
                              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                L0CardStateMem stPtr st0 { sb0 with betaCandWs := bW } ⋆ R) mZ)
                          (fun (jz, ()) _ => P.p - jz.toNat)
                          (fun Jz hJz => by
                            sym => fsteps_nogrp; tactic =>
                              exact ⟨Nat.zero_le _, sb0.betaCandWs, hWf0.2.2.1,
                                fun _ h => by simp at h, hm⟩)
                          (fun Jz (jz, ()) mZ ⟨hjzLe, bW, hbWL, hbZ, hmZFull⟩ ihZ => ?_)
                        let sbZ : L0CardBufs := { sb0 with betaCandWs := bW }
                        have hmZ := (cardDfsFullMem_iff_expMem st0 hPt0 sbZ mZ).mp hmZFull
                        clear hmZFull; unfold CardDfsExpMem at hmZ; dsimp only [sbZ] at hmZ
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hjLt : jz.toNat < P.p := by omega
                              have hj1 := bv64_add1_toNat jz (by unfold l0CardMaxP at hPpMax; omega)
                              rw [hj1]; omega
                          · tactic =>
                              have hjLt : jz.toNat < P.p := by omega
                              have hj1 := bv64_add1_toNat jz (by unfold l0CardMaxP at hPpMax; omega)
                              let bW' := bW.set jz.toNat 0#64
                              refine ⟨by rw [hj1]; omega, bW', by simp [bW', hbWL],
                                fun q hq => ?_,
                                (cardDfsFullMem_iff_expMem st0 hPt0
                                  { sb0 with betaCandWs := bW' } _).mpr
                                  (by unfold CardDfsExpMem; dsimp only [bW']; framecalc)⟩
                              rw [hj1] at hq; dsimp only [bW']
                              rw [list_set_getD_eq bW 0#64 jz.toNat q.val 0#64 (by omega)]
                              by_cases hqj : q.val = jz.toNat
                              · simp [hqj]
                              · simp only [hqj, ↓reduceIte]; exact hbZ q (by omega)
                          · ftactic =>
                              have hbAll0 : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64 :=
                                fun q => hbZ q (by omega)
                              have hBetaF0 : ∀ q : Fin P.p,
                                  f64IsFinite (bW.getD q.val 0#64) = true :=
                                fun q => by rw [hbAll0 q]; exact f64IsFinite_zero
                              have hBBox0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
                                  (fun q => f64ValRat (bW.getD q.val 0#64)) := fun q => by
                                dsimp only; rw [hbAll0 q, f64ValRat_zero]
                                have ⟨h1, h2, _⟩ := hl0.2.2.2 q
                                rw [hlo q] at h1; rw [hhi q] at h2; exact ⟨h1, h2⟩
                              have hWfZ : L0CardBufsWf P.n P.p 1 sbZ :=
                                ⟨hWf0.1, hWf0.2.1, hbWL, hWf0.2.2.2.1, hWf0.2.2.2.2.1,
                                  hWf0.2.2.2.2.2.1, hWf0.2.2.2.2.2.2.1, hWf0.2.2.2.2.2.2.2.1,
                                  hWf0.2.2.2.2.2.2.2.2.1, hWf0.2.2.2.2.2.2.2.2.2⟩
                              have hmPrCall :
                                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                    array64 st0.pBetaCand bW ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
                                    BwenCertOutMem stPtr st0.cert ⋆
                                    (array64 (stPtr + 72#64)
                                        [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand,
                                         st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCjBuf,
                                         st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                                         st0.poolM, st0.poolLen, st0.minDLo,
                                         st0.nodesExplored] ⋆
                                      array64 st0.pPoolPHi sb0.poolPHiWs ⋆
                                      array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                                      array64 st0.pThetaCand sb0.thetaCandWs ⋆
                                      array64 st0.pRCand sb0.rCandWs ⋆
                                      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pGBuf sb0.gWs ⋆
                                      array (t := i8) st0.pCurAssign sb0.curAssignBs ⋆
                                      array (t := i8) st0.pStackBuf sb0.stackBs ⋆ R)) mZ := by
                                have h1 := (cardDfsFullMem_iff_expMem st0 hPt0 sbZ mZ).mpr hmZ
                                unfold L0CardStateMem at h1; rw [cardStateMem_split_cert] at h1
                                exact sep_cast h1 (by sep_perm)
                              refine head_wp_call
                                (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n,
                                  stPtr, ())) rfl
                                (hPrimalC (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())
                                  mZ _ X
                                  ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
                                    lam0Ws, bW, sb0.w2nWs, st0.cert, _, hmPrCall, hVal, hl0, hReg,
                                    hlamLen, hbWL, hWf0.2.2.2.2.2.1, hlamVal, hBetaF0, hBBox0,
                                    fun w2n1 cert1 m1 hw2nL hm1 hPHiF hBox0 hObj0 _ _ => ?_⟩)
                              let st1 : BwenL0CardStateStruct := { st0 with cert := cert1 }
                              let sb1 : L0CardBufs := { sbZ with w2nWs := w2n1 }
                              have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
                                ⟨hWfZ.1, hWfZ.2.1, hWfZ.2.2.1, hWfZ.2.2.2.1, hWfZ.2.2.2.2.1,
                                  hw2nL, hWfZ.2.2.2.2.2.2.1, hWfZ.2.2.2.2.2.2.2.1,
                                  hWfZ.2.2.2.2.2.2.2.2.1, hWfZ.2.2.2.2.2.2.2.2.2⟩
                              have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                  L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
                                unfold L0CardStateMem; rw [cardStateMem_split_cert]
                                exact sep_cast hm1 (by sep_perm)
                              clear hm1 hmZ hmPrCall
                              have hβ0Eq : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) =
                                  fun _ => (0 : Rat) := by
                                funext q; rw [hbAll0 q, f64ValRat_zero]
                              have hCard0 : CardFeas (decodeCardMode flags st0.cardK.toNat)
                                  (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) := by
                                rw [hMode0, hβ0Eq]; unfold CardFeas; rw [supportCount_zero]
                                exact Nat.zero_le _
                              have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPt0 sb1 m1).mp hm1Full
                              unfold CardDfsExpMem at hm1Exp
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hmInsCall :
                                      (BwenL0CardStateMem stPtr st1 ⋆
                                        array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                                        array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                                        array64 st0.pBetaCand sb1.betaCandWs ⋆
                                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                          array64 st1.pThetaCand sb1.thetaCandWs ⋆
                                          array64 st1.pRCand sb1.rCandWs ⋆
                                          array64 st1.pWork2n sb1.w2nWs ⋆
                                          array64 st1.pCjBuf sb1.cjWs ⋆
                                          array64 st1.pGBuf sb1.gWs ⋆
                                          array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                                          array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) m1 := by
                                    unfold L0CardStateMem at hm1Full
                                    exact sep_cast hm1Full (by sep_perm)
                                  refine head_wp_call
                                    (vs := (stPtr, st0.pBetaCand, cert1.P_hi, ps.p, st0.poolM, ()))
                                    rfl
                                    (hPoolInsC (stPtr, st0.pBetaCand, cert1.P_hi, ps.p, st0.poolM,
                                      ()) m1 _ X
                                      ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.betaCandWs, _,
                                        hmInsCall, by rw [hPp]; exact P.hp.1,
                                        by rw [hPp]; exact hPpMax, hM1, hPoolLe0, hWf1.1,
                                        by rw [hPp]; simpa using hWf1.2.1,
                                        by rw [hPp]; exact hWf1.2.2.1,
                                        by rw [hPp]; exact hPoolFin0, hPHiF,
                                        fun q => hBetaF0 ⟨q.val, by rw [← hPp]; exact q.isLt⟩,
                                        fun pHiWs2 pBetaWs2 m2 hpHiL2 hpBetaL2 hFin2 _ _ hm2
                                          hPost => ?_⟩)
                                  let st2 : BwenL0CardStateStruct := { st1 with poolLen := 1#64 }
                                  let sb2 : L0CardBufs :=
                                    { sb1 with poolPHiWs := pHiWs2, poolBetaWs := pBetaWs2 }
                                  have hFin2' : PoolWordsFinite P.p 1 pHiWs2 pBetaWs2 := by
                                    rw [← hPp]; exact hFin2
                                  have hVal2 : UnifiedTopMPoolValid P lam0
                                      (decodeCardMode flags st0.cardK.toNat) 1
                                      (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs 1) := by
                                    have hTr : ∀ pN : Nat, pN = P.p →
                                        (let pool0 := decodePool pN sb1.poolPHiWs sb1.poolBetaWs
                                           st1.poolLen.toNat
                                         let pool' := decodePool pN pHiWs2 pBetaWs2 1
                                         let cand : TopMEntry pN :=
                                           ⟨fun j => f64ValRat (bW.getD j.val 0#64),
                                             f64ValRat cert1.P_hi⟩
                                         (∀ a b : Nat, a ≤ b → b < st1.poolLen.toNat →
                                           pool0.pHi a ≤ pool0.pHi b) →
                                         (∀ a b : Nat, a < st1.poolLen.toNat →
                                           b < st1.poolLen.toNat → a ≠ b →
                                           ¬ suppEq (pool0.beta a) (pool0.beta b)) →
                                         pool' = pool0 ∨
                                         (∃ idx : Nat, idx < st1.poolLen.toNat ∧
                                           suppEq cand.beta (pool0.beta idx) ∧
                                           cand.pHi ≤ pool0.pHi idx ∧
                                           pool' = poolUpdateSameSupp pool0 idx cand) ∨
                                         ((∀ a : Nat, a < st1.poolLen.toNat →
                                           ¬ suppEq cand.beta (pool0.beta a)) ∧
                                           (st1.poolLen.toNat < 1 ∨
                                             (st1.poolLen.toNat = 1 ∧ cand.pHi ≤ pool0.pHi 0)) ∧
                                           pool' = poolInsertDistinct 1 pool0 cand)) →
                                        UnifiedTopMPoolValid P lam0
                                          (decodeCardMode flags st0.cardK.toNat) 1
                                          (decodePool P.p pHiWs2 pBetaWs2 1) := by
                                      rintro _ rfl hP2
                                      exact pool_valid_of_insert_post (M := 1)
                                        (pool0 := decodePool P.p sb1.poolPHiWs sb1.poolBetaWs
                                          st1.poolLen.toNat)
                                        (pool' := decodePool P.p pHiWs2 pBetaWs2 1)
                                        (cand := ⟨fun j => f64ValRat (bW.getD j.val 0#64),
                                          f64ValRat cert1.P_hi⟩)
                                        hPoolVal0
                                        (decodePool_len P.p sb1.poolPHiWs sb1.poolBetaWs
                                          st1.poolLen.toNat)
                                        hBox0 hCard0 hObj0 hP2
                                    exact hTr ps.p.toNat hPp hPost
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      refine hJseed st2 sb2 m2
                                        ⟨hpHiL2, by rw [hPp] at hpBetaL2; simpa using hpBetaL2,
                                          hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                                          hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1,
                                          hWf1.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.1,
                                          hWf1.2.2.2.2.2.2.2.2.2⟩
                                        hPt0 (by change (1#64 : BitVec 64).toNat ≤ 1; decide)
                                        hFin2' hVal2 ?_
                                      unfold L0CardStateMem; exact sep_cast hm2 (by sep_perm)
                    all_goals (tactic => exact hSkipSeed)

#assert_std3 bwen_l0_card_dfs_core_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompCore
