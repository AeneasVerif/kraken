/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMStepCB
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
# `NumOpt.Proofs.L0Card.DfsTopM`: Verified Unified `ℓ₀`-Card & Rashomon Top-`M` DFS BnB Core

Proves `bwen_l0_card_dfs_core_wp` against `bwenL0CardDfsCoreSpec` (`<= std3`, zero `sorry`,
zero `maxHeartbeats` overrides) by assembling the outer DFS loop, slot pop + Step A
infeasibility pruning, root push, and optional zero-vector seed on top of the modular phase
proofs in `DfsTopMHelpers`, `DfsTopMStepED`, and `DfsTopMStepCB`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopM

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepCB
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Phase 1c: `dfs_stepA_wp` (Step A Infeasibility Pruning & Step B Dispatch) -/

private theorem dfs_stepA_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 j k1 u : BitVec 64}
    {exactCard screenOn zc : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mN : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hWfC : L0CardBufsWf P.n P.p M sbC) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hk1All : k1.toNat = nodeFixed1Count (decodeAssign P.p sbC.curAssignBs))
    (huAll : u.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hzc : zc = true → ∃ q : Fin P.p,
      decodeAssign P.p sbC.curAssignBs q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbC ⋆ R) mN)
    (hQfail : ∀ (stE : BwenL0CardStateStruct) (sbE : L0CardBufs) (mE : Mem 64),
      L0CardBufsWf P.n P.p M sbE → L0CardPtEq stE st0 →
      stE.poolLen.toNat ≤ M →
      PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbE ⋆ R) mE →
      Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
      (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      stN'.nodesExplored = stN.nodesExplored → L0CardPtEq stN' st0 →
      stN'.poolLen.toNat ≤ M →
      PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsStepASub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 j k1 u zc) mN := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  unfold dfsStepASub
  sym =>
    fstep
    ftactic =>
      have hJstepA : ∀ (prA : Bool),
          (prA = true →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbC.stackBs sp1.toNat)) →
          (prA = false →
            zc = false ∧
            k1.toNat = nodeFixed1Count (decodeAssign P.p sbC.curAssignBs) ∧
            u.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat)
              (f64ValRat tol)
              (decodeAssign P.p sbC.curAssignBs ::
                decodeStack P.p stride sbC.stackBs sp1.toNat)) →
          J (prA, ()) mN := by
        intro prA hPrA hUnA
        refine hJ (prA, ()) mN ?_
        clear hJ
        fsplit_wp (dfs_stepB_wp hSubHi hPrimal hPoolIns hTryClose hConj hSelMu hDual
          hScreen hPropose hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF
          htolNN rfl rfl rfl rfl rfl hExactDef hsp1Le hWfC hPtN hPoolLe hPoolFin
          hPrA hUnA hmNFull hQfail hLoopBack)
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `zc = true` (`prA = true`)
          tactic =>
            intro _
            obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzc (by assumption)
            exact unifiedL0_topm_infeasible_zero_box hInvC q hqf1 hqlo hqhi
        · tactic => intro h; cases h
        · -- `k1 > K` (`prA = true`)
          tactic =>
            intro _
            have hgt : st0.cardK.toNat < k1.toNat := by assumption
            exact unifiedL0_topm_infeasible_gt hInvC
              (by rw [decodeCardMode_cap, ← hk1All]; exact hgt)
        · tactic => intro h; cases h
        · -- `exact_card && k1 + u < K` (`prA = true`)
          tactic =>
            intro _
            have hExTrue : exactCard = true := by assumption
            have hNe0 : (flags &&& 1#64) ≠ 0#64 := bne_iff_ne.mp (hExactDef.symm.trans hExTrue)
            have hMode : decodeCardMode flags st0.cardK.toNat = .exact st0.cardK.toNat :=
              decodeCardMode_eq_exact hNe0
            have hk1LeP : k1.toNat ≤ P.p := by rw [hk1All]; exact finCount_le_card _
            have huLeP : u.toNat ≤ P.p := by rw [huAll]; exact finCount_le_card _
            have hSumBV : (k1 + u).toNat = k1.toNat + u.toNat :=
              bv64_add_toNat k1 u (by unfold l0CardMaxP at hPpMax; omega)
            have hLt : (k1 + u).toNat < st0.cardK.toNat := by assumption
            rw [hMode] at hInvC ⊢
            exact unifiedL0_topm_exact_infeasible_lt hInvC (by omega)
        · tactic => intro h; cases h
        · -- `exact_card` true, `k1 + u ≥ K` (`prA = false`)
          tactic => intro h; cases h
        · tactic => intro _; exact ⟨by assumption, hk1All, huAll, hInvC⟩
        · -- `exact_card` false (`prA = false`)
          tactic => intro h; cases h
        · tactic => intro _; exact ⟨by assumption, hk1All, huAll, hInvC⟩

/-! ## 2. Phase 1b: `dfs_pop_and_A_wp` (Slot Pop, Counting, & Step A Dispatch) -/

private theorem dfs_pop_and_A_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters sp sp1 slotPtr : BitVec 64}
    {exactCard screenOn : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stL : BwenL0CardStateStruct}
    {sbL : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mL : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Def : sp1 = sp - 1#64)
    (hslotDef : slotPtr = st0.pStackBuf + sp1 * strideBV)
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat)
    (hWfL : L0CardBufsWf P.n P.p M sbL) (hPtL : L0CardPtEq stL st0)
    (hPoolLe : stL.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stL.poolLen.toNat sbL.poolPHiWs sbL.poolBetaWs)
    (hStkInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat)
      (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat))
    (hmLFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stL sbL ⋆ R) mL)
    (hQfail : ∀ (stE : BwenL0CardStateStruct) (sbE : L0CardBufs) (mE : Mem 64),
      L0CardBufsWf P.n P.p M sbE → L0CardPtEq stE st0 →
      stE.poolLen.toNat ≤ M →
      PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stE sbE ⋆ R) mE →
      Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
      (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
      stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 → L0CardPtEq stN' st0 →
      stN'.poolLen.toNat ≤ M →
      PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsPopAndASub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 slotPtr) mL := by
  subst hpBV hkBV hmBV hStrDef hCapDef hslotDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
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
  rw [hStkCons] at hStkInv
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
    rw [hStkSplit] at hmLExp; framecalc
  clear hmLExp
  unfold dfsPopAndASub
  refine wp_loop_inv (ts := [i64, i64, i64, .bool])
    (fun (j, k1, u, zc, ()) mC =>
      j.toNat ≤ P.p ∧
      k1.toNat = prefixCount (fun q => ν q == .fixed1) j.toNat ∧
      u.toNat = prefixCount (fun q => ν q == .undec) j.toNat ∧
      (zc = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) ∧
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
    (fun Jc hJc => ?_) (fun Jc (j, k1, u, zc, ()) mC hinvC ihC => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        exact ⟨Nat.zero_le _, rfl, rfl, (fun h => nomatch h), sbL.curAssignBs,
          hWfL.2.2.2.2.2.2.2.2.1, fun _ h => by simp at h, hmLSlot⟩
  · rcases hinvC with ⟨hjLe, hk1, hu, hzc, curBs, hcurL, hcurEq, hmC⟩
    sym =>
      fsteps_nogrp
      · -- `j < p`: load `slot[j]`, store to `cur_assign[j]`, update `(k1, u, zc)`
        ftactic => rename_i pk pk_h _ hm'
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
            dsimp only [s]
            rw [getElem_eq_getD slotBs 0#8 (by omega) rfl, hslotGet ⟨j.toNat, hjLt⟩]
          have hcurEq' : ∀ q : Fin P.p, q.val < j.toNat + 1 →
              curBs'.getD q.val 0#8 = sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8 := by
            intro q hq; dsimp only [curBs']
            rw [list_set_getD_eq curBs 0#8 j.toNat q.val s (by omega)]
            by_cases hqj : q.val = j.toNat
            · simp [hqj, hsEq]
            · simp only [hqj, ↓reduceIte]; exact hcurEq q (by omega)
          have hJbody : ∀ (k1n un : BitVec 64) (zcn : Bool) (m1 : Mem 64),
              k1n.toNat = prefixCount (fun q => ν q == .fixed1) (j.toNat + 1) →
              un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
              (zcn = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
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
              J (k1n, un, zcn, ()) m1 := by
            intro k1n un zcn m1 hk1n hun hzcn hm1
            refine hJ (k1n, un, zcn, ()) m1 ?_
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  rw [hj1]
                  exact ⟨by omega, hk1n, hun, hzcn, curBs', hcurL', hcurEq', hm1⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `s == 2` (`FIXED1`)
              fstep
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
                    (zcn = true →
                      ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
                    J (zcn, ()) m1 := by
                  intro zcn m1 hm1 hzcn
                  refine hJ (zcn, ()) m1 ?_
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hk1_1, hk1, prefixCount_succ _ hjLt, hνj]; simp
                    · tactic => rw [hu, prefixCount_succ _ hjLt, hνj]; simp
                    · tactic => exact hzcn
                    · tactic => exact hm1
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => exact sep_cast hm' (by ac_rfl)
                  · tactic =>
                      intro _
                      refine ⟨⟨j.toNat, hjLt⟩, hνj, ?_, ?_⟩
                      · have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                        have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                          getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                        refine decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1 ?_
                        rw [← hloE]; assumption
                      · have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                        have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                          getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                        refine decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2 ?_
                        rw [← hhiE]; assumption
                  · tactic => exact sep_cast hm' (by ac_rfl)
                  · tactic => exact hzc
                  · tactic => exact sep_cast hm' (by ac_rfl)
                  · tactic => exact hzc
            · -- `s != 2`: branch on `s != 1`
              fstep
              ftactic =>
                have hsNe2 : s ≠ 2#8 := fun h => by
                  have h1 := (bv8_zext32_eq_iff _ 2 (by omega)).mpr h
                  have h2 : s.zeroExtend 32 ≠ 2#32 := by simp only [hidx] at *; assumption
                  exact h2 h1
                have hnf1 : (ν ⟨j.toNat, hjLt⟩ == .fixed1) = false := by
                  cases hq : (ν ⟨j.toNat, hjLt⟩ == .fixed1)
                  · rfl
                  · exfalso; dsimp only [ν] at hq; unfold decodeStackSlot at hq
                    rw [← hsEq] at hq
                    exact hsNe2 ((decodeNodeState_eq_fixed1_iff _).mp hq)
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
                    J (un, ()) m1 := by
                  intro un m1 hm1 hun
                  refine hJ (un, ()) m1 ?_
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hk1, prefixCount_succ _ hjLt, hnf1]; simp
                    · tactic => exact hun
                    · tactic => exact hzc
                    · tactic => exact hm1
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => exact sep_cast hm' (by ac_rfl)
                  · tactic =>
                      have hsNe1 : s ≠ 1#8 := fun h => by
                        have h1 := (bv8_zext32_eq_iff _ 1 (by omega)).mpr h
                        have h2 : s.zeroExtend 32 ≠ 1#32 := by simp only [hidx] at *; assumption
                        exact h2 h1
                      have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                        dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq]
                        unfold decodeNodeState; simp [hsNe1, hsNe2]
                      have hu_1 := bv64_add1_toNat u (by unfold l0CardMaxP at hPpMax; omega)
                      rw [hu_1, hu, prefixCount_succ _ hjLt, hνu]; simp
                  · tactic => exact sep_cast hm' (by ac_rfl)
                  · tactic =>
                      have hs1 : s = 1#8 :=
                        (bv8_zext32_eq_iff _ 1 (by omega)).mp (by simp only [hidx] at *; assumption)
                      have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
                        dsimp only [ν]; unfold decodeStackSlot; rw [← hsEq, hs1]; rfl
                      rw [hu, prefixCount_succ _ hjLt, hν0]; simp
      · -- Pop loop exit (`j = p`): rejoin stack, `nodes_explored++`, Step A -> Step B
        ftactic =>
          have hjEqP : j.toNat = P.p := by omega
          have hCurEqSlot : decodeAssign P.p curBs = ν := by
            funext q; unfold decodeAssign; dsimp only [ν]; unfold decodeStackSlot
            rw [hcurEq q (by omega)]
          have hk1All : k1.toNat = nodeFixed1Count ν := by
            rw [hk1, hjEqP, prefixCount_full]; rfl
          have huAll : u.toNat = nodeUndecCount ν := by
            rw [hu, hjEqP, prefixCount_full]; rfl
          let sbC : L0CardBufs := { sbL with curAssignBs := curBs }
          have hWfC : L0CardBufsWf P.n P.p M sbC :=
            ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1, hWfL.2.2.2.2.1, hWfL.2.2.2.2.2.1,
              hWfL.2.2.2.2.2.2.1, hWfL.2.2.2.2.2.2.2.1, hcurL, hWfL.2.2.2.2.2.2.2.2.2⟩
          have hmCRejoin :
              CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stL sbC R mC := by
            unfold CardDfsExpMem
            dsimp only [sbC, slotBs, stride, strideBV] at hmC hStkSplit ⊢
            rw [hStkSplit]; exact sep_cast hmC (by ac_rfl)
          clear hmC; unfold CardDfsExpMem at hmCRejoin
          let stN : BwenL0CardStateStruct :=
            { stL with nodesExplored := stL.nodesExplored + 1#64 }
          have hNodesN : stN.nodesExplored.toNat = stL.nodesExplored.toNat + 1 := by
            dsimp only [stN]
            have hlt64 : stL.nodesExplored.toNat + 1 < 2 ^ 64 := by
              have := maxNodes.isLt; omega
            exact bv64_add1_toNat stL.nodesExplored hlt64
          sym =>
            fsteps_nogrp
            ftactic =>
              have hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sbC.curAssignBs ::
                    decodeStack P.p stride sbC.stackBs sp1.toNat) := by
                dsimp only [stN, sbC]; rw [hCurEqSlot]; exact hStkInv
              have hk1C : k1.toNat = nodeFixed1Count (decodeAssign P.p sbC.curAssignBs) := by
                dsimp only [sbC]; rw [hCurEqSlot]; exact hk1All
              have huC : u.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs) := by
                dsimp only [sbC]; rw [hCurEqSlot]; exact huAll
              have hzcC : zc = true → ∃ q : Fin P.p,
                  decodeAssign P.p sbC.curAssignBs q = .fixed1 ∧
                  P.lo q = some 0 ∧ P.hi q = some 0 := by
                dsimp only [sbC]; rw [hCurEqSlot]; exact hzc
              have hLoopBackA : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
                  (sbN' : L0CardBufs) (mN' : Mem 64),
                  spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
                  stN'.nodesExplored = stN.nodesExplored → L0CardPtEq stN' st0 →
                  stN'.poolLen.toNat ≤ M →
                  PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
                  UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                    (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat)
                    (f64ValRat tol)
                    (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
                  Jtop (jN, spN, ()) mN' :=
                fun jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hLenN' hFinN' hInvN' hmN' =>
                  hLoopBack jN spN stN' sbN' mN' hspN hWfN'
                    (by rw [hNodN', hNodesN]) hPtN' hLenN' hFinN' hInvN' hmN'
              have hFrame : ∀ (e : Expr Val Cont [.bool]) (mN : Mem 64),
                  (CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN sbC R mN →
                    wp Γ Q X e mN) →
                  CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN sbC R mN →
                  wp Γ Q X e mN := fun _ _ h hm => h hm
              refine hFrame _ _ (fun hmNExp => ?_) ?_
              · have hmNFull := (cardDfsFullMem_iff_expMem stN hPtL sbC _).mpr hmNExp
                fsplit_wp (dfs_stepA_wp (stN := stN) hSubHi hPrimal hPoolIns hTryClose hConj
                  hSelMu hDual hScreen hPropose hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen
                  hlamVal htolF htolNN rfl rfl rfl rfl rfl hExactDef hsp1Le hWfC hPtL
                  hPoolLe hPoolFin hk1C huC hzcC hInvC hmNFull hQfail hLoopBackA)
              · unfold CardDfsExpMem
                dsimp only [stN, sbC, slotBs, stride, strideBV] at hStkSplit ⊢
                rw [hStkSplit]; framecalc

/-! ## 11. Phase 1a: `dfs_loop_wp` (Main Open-Stack DFS Loop & Certification Exit) -/

private theorem dfs_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters jInit : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st2 : BwenL0CardStateStruct}
    {sb1 : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hNodes0 : st2.nodesExplored = 0#64)
    (hWf1 : L0CardBufsWf P.n P.p M sb1) (hPt2 : L0CardPtEq st2 st0)
    (hPoolLe : st2.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p st2.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
      (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st2 sb1 ⋆ R) m2)
    (hQ : ∀ (ok : Bool) (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p M sb' → L0CardPtEq st' st0 →
      st'.poolLen.toNat ≤ M →
      PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        1 ≤ st'.poolLen.toNat ∧
        f64IsFinite st'.minDLo = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
          (f64ValRat tol) []) →
      Q (ok, ()) m') :
    wp Γ Q X (dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters jInit) m2 := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  let stride := bwenAlign8 P.p
  unfold dfsLoopSub
  refine wp_loop_group (ts := [i64, i64])
    (fun k (_, sp, ()) mD =>
      sp.toNat ≤ P.p + 2 ∧
      ∃ (stL : BwenL0CardStateStruct) (sbL : L0CardBufs),
        L0CardBufsWf P.n P.p M sbL ∧
        stL.nodesExplored.toNat ≤ maxNodes.toNat ∧
        maxNodes.toNat - stL.nodesExplored.toNat = k ∧
        L0CardPtEq stL st0 ∧
        stL.poolLen.toNat ≤ M ∧
        PoolWordsFinite P.p stL.poolLen.toNat sbL.poolPHiWs sbL.poolBetaWs ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stL.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stL sbL ⋆ R) mD)
    (fun Jt k (_, sp, ()) mD ihD hinvD => ?_) (fun Jt hJt => ?_)
  · rcases hinvD with ⟨hspLe, stL, sbL, hWfL, hNodesLe, hkEq, hPtL, hPoolLeL, hPoolFinL,
      hStkInv, hmDFull⟩
    have hmD := (cardDfsFullMem_iff_expMem stL hPtL sbL mD).mp hmDFull
    unfold CardDfsExpMem at hmD
    sym =>
      fstep
      ftactic =>
        have hJexit : J () mD := by
          refine hJ () mD ?_
          clear hJ
          sym =>
            fsteps_nogrp
            fstep
            ftactic =>
              have hExitFail : J () mD := by
                refine hJ () mD ?_
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    let stFail : BwenL0CardStateStruct :=
                      { stL with cert := { stL.cert with certified := 0#64, errCode := 6#64 } }
                    exact hQ false stFail sbL _ hWfL hPtL hPoolLeL hPoolFinL
                      ((cardDfsFullMem_iff_expMem stFail hPtL sbL _).mpr
                        (by unfold CardDfsExpMem; dsimp only [stFail]; framecalc))
                      (fun h => nomatch h)
              clear hJ
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hsp0 : sp.toNat = 0 := by rw [show sp = 0#64 from by assumption]; rfl
                    have hplPos : 1 ≤ stL.poolLen.toNat := by
                      have hlt : (0 : BitVec 64).toNat < stL.poolLen.toNat := by assumption
                      exact hlt
                    have hminDF : f64IsFinite stL.minDLo = true :=
                      (f64IsFinite_iff_expMask stL.minDLo).mpr (by assumption)
                    rw [hsp0] at hStkInv
                    let stOk : BwenL0CardStateStruct :=
                      { stL with cert := { stL.cert with certified := 1#64, errCode := 0#64 } }
                    exact hQ true stOk sbL _ hWfL hPtL hPoolLeL hPoolFinL
                      ((cardDfsFullMem_iff_expMem stOk hPtL sbL _).mpr
                        (by unfold CardDfsExpMem; dsimp only [stOk]; framecalc))
                      (fun _ => ⟨hplPos, hminDF, hStkInv⟩)
                all_goals (tactic => exact hExitFail)
        clear hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have hspPos : 0 < sp.toNat := by
              have : (0 : BitVec 64).toNat < sp.toNat := by assumption
              exact this
            have hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat := by assumption
            have hQfail : ∀ (stE : BwenL0CardStateStruct) (sbE : L0CardBufs) (mE : Mem 64),
                L0CardBufsWf P.n P.p M sbE → L0CardPtEq stE st0 →
                stE.poolLen.toNat ≤ M →
                PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs →
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr stE sbE ⋆ R) mE →
                Q (false, ()) mE := fun stE sbE mE hWfE hPtE hLenE hFinE hmE =>
              hQ false stE sbE mE hWfE hPtE hLenE hFinE hmE (fun h => nomatch h)
            have hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
                (sbN' : L0CardBufs) (mN' : Mem 64),
                spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
                stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 → L0CardPtEq stN' st0 →
                stN'.poolLen.toNat ≤ M →
                PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat)
                  (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
                Jt (jN, spN, ()) mN' :=
              fun jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hLenN' hFinN' hInvN' hmN' =>
                ihD (maxNodes.toNat - stN'.nodesExplored.toNat) (jN, spN, ()) mN' (by omega)
                  ⟨hspN, stN', sbN', hWfN', by omega, rfl, hPtN', hLenN', hFinN', hInvN', hmN'⟩
            fsplit_wp (dfs_pop_and_A_wp (maxNodes := maxNodes) (sp := sp)
              hSubHi hPrimal hPoolIns hTryClose hConj hSelMu hDual hScreen hPropose
              hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF htolNN
              rfl rfl rfl rfl rfl hExactDef rfl rfl hspPos hspLe hNodesLt
              hWfL hPtL hPoolLeL hPoolFinL hStkInv hmDFull hQfail hLoopBack)
  · sym =>
      fsteps_nogrp
      tactic =>
        exact hJt maxNodes.toNat (jInit, 1#64, ()) m2
          ⟨by simp, st2, sb1, hWf1, by rw [hNodes0]; exact Nat.zero_le _,
            by rw [hNodes0]; simp, hPt2, hPoolLe, hPoolFin, hInitInv, hm2Full⟩

/-! ## 12. Phase 0b: `dfs_root_wp` (Root Push `stack_buf[0..p) = 0`, Init State, & Loop Entry) -/

private theorem dfs_root_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags maxNodes pBV kBV mBV strideBV stackCap
      leafIters : BitVec 64}
    {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stS : BwenL0CardStateStruct}
    {sbS : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mS : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hWfS : L0CardBufsWf P.n P.p M sbS) (hPtS : L0CardPtEq stS st0)
    (hPoolLe : stS.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stS.poolLen.toNat sbS.poolPHiWs sbS.poolBetaWs)
    (hPoolVal : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stS.poolLen.toNat))
    (hmSFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stS sbS ⋆ R) mS)
    (hQ : ∀ (ok : Bool) (st' : BwenL0CardStateStruct) (sb' : L0CardBufs) (m' : Mem 64),
      L0CardBufsWf P.n P.p M sb' → L0CardPtEq st' st0 →
      st'.poolLen.toNat ≤ M →
      PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        1 ≤ st'.poolLen.toNat ∧
        f64IsFinite st'.minDLo = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
          (f64ValRat tol) []) →
      Q (ok, ()) m') :
    wp Γ Q X (dfsRootSub probPtr lam0Ptr stPtr tol maxNodes pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters) mS := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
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
    (fun Jr hJr => ?_) (fun Jr (j, ()) m1 hinv1 ih1 => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        exact ⟨Nat.zero_le _, sbS.stackBs, hWfS.2.2.2.2.2.2.2.2.2,
          fun _ h => by simp at h, hmSFull⟩
  · rcases hinv1 with ⟨hjLe, sbs, hsbsL, hZero, hm1Full⟩
    let sb1 : L0CardBufs := { sbS with stackBs := sbs }
    have hm1 := (cardDfsFullMem_iff_expMem stS hPtS sb1 m1).mp hm1Full
    clear hm1Full; unfold CardDfsExpMem at hm1; dsimp only [sb1] at hm1
    have hstkGeP : ps.p.toNat ≤ sbs.length := by
      have := P.hp.1
      have h2 : 0 < bwenAlign8 P.p := by unfold bwenAlign8; omega
      have h3 : P.p + 2 ≤ (P.p + 2) * bwenAlign8 P.p := Nat.le_mul_of_pos_right _ h2
      omega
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
          have hWf1 : L0CardBufsWf P.n P.p M sb1 :=
            ⟨hWfS.1, hWfS.2.1, hWfS.2.2.1, hWfS.2.2.2.1, hWfS.2.2.2.2.1, hWfS.2.2.2.2.2.1,
              hWfS.2.2.2.2.2.2.1, hWfS.2.2.2.2.2.2.2.1, hWfS.2.2.2.2.2.2.2.2.1, hsbsL⟩
          let st2 : BwenL0CardStateStruct :=
            { stS with minDLo := ivPInfBits, nodesExplored := 0#64 }
          have hInitInv : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st2.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) := by
            dsimp only [sb1, st2]
            rw [decodeStack_root sbs hRootAll]
            exact unifiedL0_topm_init_of_valid hPoolVal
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
                fsplit_wp (dfs_loop_wp (st2 := st2) hSubHi hPrimal hPoolIns hTryClose hConj
                  hSelMu hDual hScreen hPropose hVal hL0Val hM1 hMMax hPoolM hkLeP
                  hlamLen hlamVal htolF htolNN rfl rfl rfl rfl rfl hExactDef rfl
                  hWf1 hPtS hPoolLe hPoolFin hInitInv hm2Full hQ)
              · unfold CardDfsExpMem; dsimp only [st2, sb1, ivPInfBits]; framecalc

/-! ## 13. Main Entry: `bwen_l0_card_dfs_core_wp` -/

public theorem bwen_l0_card_dfs_core_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hTryClose : Γ.Has "bwen_l0_card_try_close_leaf" bwenL0CardTryCloseLeafSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec) :
    ∀ xs m Q X, bwenL0CardDfsCoreSpec xs m Q X →
      Func.wp Γ bwen_l0_card_dfs_core_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, st0, sb0, M, R, hm, hVal, hL0Val, hM1, hMMax, hPoolM, hkLeP,
      hPoolLe0, hWf0, hlamLen, hlamVal, htolF, htolNN, hPoolFin0, hPoolVal0, hQ⟩
  unfold Func.wp bwen_l0_card_dfs_core_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hPt0 : L0CardPtEq st0 st0 := l0CardPtEq_refl st0
  have hm0 := (cardDfsFullMem_iff_expMem st0 hPt0 sb0 mem).mp hm
  unfold CardDfsExpMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_uncond (ts := [i64]) (fun _ (_li1, ()) => ?_) ?_
      rotate_left 1
      · intro J1 hJ1; sym => fsteps_nogrp
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same_uncond (ts := [i64]) (fun _ (_li2, ()) => ?_) ?_
          rotate_left 1
          · intro J2 hJ2; sym => fsteps_nogrp
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_uncond (ts := [i64]) (fun _ (_li3, ()) => ?_) ?_
              rotate_left 1
              · intro J3 hJ3; sym => fsteps_nogrp
              sym =>
                fstep
                ftactic =>
                  have hJseed : ∀ (stS : BwenL0CardStateStruct) (sbS : L0CardBufs) (mS : Mem 64),
                      L0CardBufsWf P.n P.p M sbS → L0CardPtEq stS st0 →
                      stS.poolLen.toNat ≤ M →
                      PoolWordsFinite P.p stS.poolLen.toNat sbS.poolPHiWs sbS.poolBetaWs →
                      UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) M
                        (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs stS.poolLen.toNat) →
                      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0CardStateMem stPtr stS sbS ⋆ R) mS →
                      J () mS := by
                    intro stS sbS mS hWfS hPtS hLenS hFinS hValS hmS
                    refine hJ () mS ?_
                    clear hJ
                    have hExactDef : ((flags &&& 1#64) != 0#64) = ((flags &&& 1#64) != 0#64) := rfl
                    fsplit_wp (dfs_root_wp hSubHi hPrimal hPoolIns hTryClose hConj hSelMu hDual
                      hScreen hPropose hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF
                      htolNN rfl rfl rfl rfl rfl hExactDef hWfS hPtS hLenS hFinS hValS hmS hQ)
                  have hSkipSeed : J () mem :=
                    hJseed st0 sb0 mem hWf0 hPt0 hPoolLe0 hPoolFin0 hPoolVal0 hm
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hSkipSeed
                    · -- `!exact_card && st->pool_len == 0`: zero-vector seed
                      ftactic =>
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
                          (fun Jz hJz => ?_) (fun Jz (jz, ()) mZ hinvZ ihZ => ?_)
                        · sym =>
                            fsteps_nogrp
                            tactic =>
                              exact ⟨Nat.zero_le _, sb0.betaCandWs, hWf0.2.2.1,
                                fun _ h => by simp at h, hm⟩
                        · rcases hinvZ with ⟨hjzLe, bW, hbWL, hbZ, hmZFull⟩
                          let sbZ : L0CardBufs := { sb0 with betaCandWs := bW }
                          have hmZ := (cardDfsFullMem_iff_expMem st0 hPt0 sbZ mZ).mp hmZFull
                          clear hmZFull; unfold CardDfsExpMem at hmZ; dsimp only [sbZ] at hmZ
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hjLt : jz.toNat < P.p := by omega
                                have hj1 := bv64_add1_toNat jz
                                  (by unfold l0CardMaxP at hPpMax; omega)
                                rw [hj1]; omega
                            · tactic =>
                                have hjLt : jz.toNat < P.p := by omega
                                have hj1 := bv64_add1_toNat jz
                                  (by unfold l0CardMaxP at hPpMax; omega)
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
                                have hWfZ : L0CardBufsWf P.n P.p M sbZ :=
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
                                  exact sep_cast h1 (by ac_rfl)
                                refine head_wp_call
                                  (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n,
                                    stPtr, ())) rfl
                                  (hPrimal (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n,
                                    stPtr, ()) mZ _ X
                                    ⟨ps, pb, P, lam0, lam0Ws, bW, sb0.w2nWs, st0.cert, _, hmPrCall,
                                      hVal, hL0Val, hlamLen, hbWL, hWf0.2.2.2.2.2.1, hlamVal,
                                      fun okZ w2n1 cert1 m1 hw2nL hm1 hokZ => ?_⟩)
                                let st1 : BwenL0CardStateStruct := { st0 with cert := cert1 }
                                let sb1 : L0CardBufs := { sbZ with w2nWs := w2n1 }
                                have hWf1 : L0CardBufsWf P.n P.p M sb1 :=
                                  ⟨hWfZ.1, hWfZ.2.1, hWfZ.2.2.1, hWfZ.2.2.2.1, hWfZ.2.2.2.2.1,
                                    hw2nL, hWfZ.2.2.2.2.2.2.1, hWfZ.2.2.2.2.2.2.2.1,
                                    hWfZ.2.2.2.2.2.2.2.2.1, hWfZ.2.2.2.2.2.2.2.2.2⟩
                                have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                    L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
                                  unfold L0CardStateMem; rw [cardStateMem_split_cert]
                                  exact sep_cast hm1 (by ac_rfl)
                                clear hm1 hmZ hmPrCall
                                cases okZ
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact hQ false st1 sb1 m1 hWf1 hPt0 hPoolLe0 hPoolFin0
                                        hm1Full (fun h => nomatch h)
                                · obtain ⟨hPHiF, hBetaF, hBox0, hObj0⟩ := hokZ rfl
                                  have hβ0Eq : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) =
                                      fun _ => (0 : Rat) := by
                                    funext q; rw [hbAll0 q, f64ValRat_zero]
                                  have hCard0 : CardFeas (decodeCardMode flags st0.cardK.toNat)
                                      (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) := by
                                    rw [hMode0, hβ0Eq]; unfold CardFeas
                                    rw [supportCount_zero]; exact Nat.zero_le _
                                  have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPt0 sb1 m1).mp
                                    hm1Full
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
                                              array (t := i8) st1.pStackBuf sb1.stackBs ⋆
                                              R)) m1 := by
                                        unfold L0CardStateMem at hm1Full
                                        exact sep_cast hm1Full (by ac_rfl)
                                      refine head_wp_call
                                        (vs := (stPtr, st0.pBetaCand, cert1.P_hi, ps.p,
                                          st0.poolM, ())) rfl
                                        (hPoolIns (stPtr, st0.pBetaCand, cert1.P_hi, ps.p,
                                          st0.poolM, ()) m1 _ X
                                          ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.betaCandWs, _,
                                            hmInsCall, by rw [hPp]; exact P.hp.1,
                                            by rw [hPp]; exact hPpMax, by rw [hPoolM]; exact hM1,
                                            by rw [hPoolM]; exact hMMax,
                                            by rw [hPoolM]; exact hPoolLe0,
                                            by rw [hPoolM]; exact hWf1.1,
                                            by rw [hPoolM, hPp]; exact hWf1.2.1,
                                            by rw [hPp]; exact hWf1.2.2.1,
                                            by rw [hPp]; exact hPoolFin0, hPHiF,
                                            fun q => hBetaF ⟨q.val, by rw [← hPp]; exact q.isLt⟩,
                                            fun retLen pHiWs2 pBetaWs2 m2 hpHiL2 hpBetaL2 _ hRetLeM
                                              hFin2 hm2 hPost => ?_⟩)
                                      let st2 : BwenL0CardStateStruct :=
                                        { st1 with poolLen := retLen }
                                      let sb2 : L0CardBufs :=
                                        { sb1 with poolPHiWs := pHiWs2, poolBetaWs := pBetaWs2 }
                                      have hRetLeM' : retLen.toNat ≤ M := by
                                        rw [← hPoolM]; exact hRetLeM
                                      have hFin2' : PoolWordsFinite P.p retLen.toNat pHiWs2
                                          pBetaWs2 := by
                                        rw [← hPp]; exact hFin2
                                      have hVal2 : UnifiedTopMPoolValid P lam0
                                          (decodeCardMode flags st0.cardK.toNat) M
                                          (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs
                                            st2.poolLen.toNat) := by
                                        have hTr : ∀ (pN mN : Nat), pN = P.p → mN = M →
                                            (let pool0 := decodePool pN sb1.poolPHiWs
                                              sb1.poolBetaWs st1.poolLen.toNat
                                             let pool' := decodePool pN pHiWs2 pBetaWs2
                                              retLen.toNat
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
                                               (st1.poolLen.toNat < mN ∨
                                                 (st1.poolLen.toNat = mN ∧
                                                   cand.pHi ≤ pool0.pHi (mN - 1))) ∧
                                               pool' = poolInsertDistinct mN pool0 cand)) →
                                            UnifiedTopMPoolValid P lam0
                                              (decodeCardMode flags st0.cardK.toNat) M
                                              (decodePool P.p pHiWs2 pBetaWs2 retLen.toNat) := by
                                          rintro _ _ rfl rfl hP2
                                          exact pool_valid_of_insert_post
                                            (pool0 := decodePool P.p sb1.poolPHiWs sb1.poolBetaWs
                                              st1.poolLen.toNat)
                                            (pool' := decodePool P.p pHiWs2 pBetaWs2 retLen.toNat)
                                            (cand := ⟨fun j => f64ValRat (bW.getD j.val 0#64),
                                              f64ValRat cert1.P_hi⟩)
                                            hPoolVal0
                                            (decodePool_len P.p sb1.poolPHiWs sb1.poolBetaWs
                                              st1.poolLen.toNat)
                                            hBox0 hCard0 hObj0 hP2
                                        exact hTr ps.p.toNat st0.poolM.toNat hPp hPoolM hPost
                                      sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          refine hJseed st2 sb2 m2
                                            ⟨by rw [← hPoolM]; exact hpHiL2,
                                              by rw [← hPoolM, ← hPp]; exact hpBetaL2,
                                              hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                                              hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1,
                                              hWf1.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.1,
                                              hWf1.2.2.2.2.2.2.2.2.2⟩
                                            hPt0 hRetLeM' hFin2' hVal2 ?_
                                          unfold L0CardStateMem
                                          exact sep_cast hm2 (by ac_rfl)
                    all_goals (tactic => exact hSkipSeed)

#assert_std3 bwen_l0_card_dfs_core_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopM
