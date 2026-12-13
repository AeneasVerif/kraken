/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMStepED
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
# `NumOpt.Proofs.L0Card.DfsTopMStepCB`: Step C (Primal/Pool) & Step B (Leaf Collapse) WP Proofs

Modular sliced WP proofs for Phases 2–3 of `bwen_l0_card_dfs_core`:
`dfs_pool_ins_wp`, `dfs_stepC_wp`, `dfs_stepCD_wp`, `dfs_stepB2_wp`, and `dfs_stepB_wp`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepCB

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepED
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 7a. Phase 3c: `dfs_pool_ins_wp` (`card_ok` & `pool_insert`) -/

private theorem dfs_pool_ins_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV jVal supp sp1 : BitVec 64}
    {exactCard : Bool} {JstepC : Cont [i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st1 : BwenL0CardStateStruct}
    {sb1 : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : 1 ≤ M) (hMMax : M ≤ l0CardMaxM) (hPoolM : st0.poolM.toNat = M)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hWf1 : L0CardBufsWf P.n P.p M sb1) (hPt1 : L0CardPtEq st1 st0)
    (hPoolLe : st1.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hPHiF : f64IsFinite st1.cert.P_hi = true)
    (hBetaF : ∀ q : Fin P.p, f64IsFinite (sb1.betaCandWs.getD q.val 0#64) = true)
    (hBox : P.BoxFeas (fun q => f64ValRat (sb1.betaCandWs.getD q.val 0#64)))
    (hObj : unifiedL0Obj P lam0 (fun q => f64ValRat (sb1.betaCandWs.getD q.val 0#64)) ≤
      f64ValRat st1.cert.P_hi)
    (hSuppAll : supp.toNat =
      supportCount (fun q : Fin P.p => f64ValRat (sb1.betaCandWs.getD q.val 0#64)))
    (hInv1 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sb1.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st1 sb1 ⋆ R) m1)
    (hOut : ∀ (jAfter : BitVec 64) (st2 : BwenL0CardStateStruct) (sb2 : L0CardBufs) (m2 : Mem 64),
      L0CardBufsWf P.n P.p M sb2 → L0CardPtEq st2 st0 →
      st2.nodesExplored = st1.nodesExplored → st2.poolLen.toNat ≤ M →
      PoolWordsFinite P.p st2.poolLen.toNat sb2.poolPHiWs sb2.poolBetaWs →
      sb2.curAssignBs = sb1.curAssignBs → sb2.stackBs = sb1.stackBs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st2.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sb2.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr st2 sb2 ⋆ R) m2 →
      JstepC (jAfter, ()) m2) :
    wp Γ Q X (dfsPoolInsSub stPtr pBV kBV mBV exactCard (JstepC, ()) jVal supp) m1 := by
  subst hpBV hkBV hmBV
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let β : RVec P.p := fun q => f64ValRat (sb1.betaCandWs.getD q.val 0#64)
  have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPt1 sb1 m1).mp hm1Full
  unfold CardDfsExpMem at hm1Exp
  unfold dfsPoolInsSub
  sym =>
    fstep
    ftactic =>
      have hJcard : ∀ (cOk : BitVec 32),
          (cOk ≠ 0#32 → CardFeas (decodeCardMode flags st0.cardK.toNat) β) →
          J (cOk, ()) m1 := by
        intro cOk hcOk
        refine hJ (cOk, ()) m1 ?_
        clear hJ
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJins : ∀ (st2 : BwenL0CardStateStruct) (sb2 : L0CardBufs) (m2 : Mem 64),
                L0CardBufsWf P.n P.p M sb2 → L0CardPtEq st2 st0 →
                st2.nodesExplored = st1.nodesExplored → st2.poolLen.toNat ≤ M →
                PoolWordsFinite P.p st2.poolLen.toNat sb2.poolPHiWs sb2.poolBetaWs →
                sb2.curAssignBs = sb1.curAssignBs → sb2.stackBs = sb1.stackBs →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st2.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sb2.curAssignBs ::
                    decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) →
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr st2 sb2 ⋆ R) m2 →
                J () m2 := by
              intro st2 sb2 m2 hWf2 hPt2 hNod2 hLen2 hFin2 hCur2 hStk2 hInv2 hm2
              refine hJ () m2 ?_
              clear hJ
              sym =>
                fsteps_nogrp
                tactic =>
                  exact hOut jVal st2 sb2 m2 hWf2 hPt2 hNod2 hLen2 hFin2 hCur2 hStk2 hInv2 hm2
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hCardFeas := hcOk (by assumption)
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
                    rw [hPt1.2.2.1] at hm1Full
                    exact sep_cast hm1Full (by ac_rfl)
                  refine head_wp_call
                    (vs := (stPtr, st0.pBetaCand, st1.cert.P_hi, ps.p, st0.poolM, ())) rfl
                    (hPoolIns (stPtr, st0.pBetaCand, st1.cert.P_hi, ps.p, st0.poolM, ()) m1 _ X
                      ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.betaCandWs, _,
                        hmInsCall, by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax,
                        by rw [hPoolM]; exact hM1, by rw [hPoolM]; exact hMMax,
                        by rw [hPoolM]; exact hPoolLe, by rw [hPoolM]; exact hWf1.1,
                        by rw [hPoolM, hPp]; exact hWf1.2.1, by rw [hPp]; exact hWf1.2.2.1,
                        by rw [hPp]; exact hPoolFin, hPHiF,
                        fun q => hBetaF ⟨q.val, by rw [← hPp]; exact q.isLt⟩,
                        fun retLen pHiWs2 pBetaWs2 m2 hpHiL2 hpBetaL2 _ hRetLeM
                          hFin2 hm2 hPost => ?_⟩)
                  let st2 : BwenL0CardStateStruct := { st1 with poolLen := retLen }
                  let sb2 : L0CardBufs :=
                    { sb1 with poolPHiWs := pHiWs2, poolBetaWs := pBetaWs2 }
                  have hPt2 : L0CardPtEq st2 st0 := hPt1
                  have hRetLeM' : retLen.toNat ≤ M := by rw [← hPoolM]; exact hRetLeM
                  have hFin2' : PoolWordsFinite P.p retLen.toNat pHiWs2 pBetaWs2 := by
                    rw [← hPp]; exact hFin2
                  have hInv2 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st2.poolLen.toNat)
                      (f64ValRat tol)
                      (decodeAssign P.p sb2.curAssignBs ::
                        decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) := by
                    have hTransfer : ∀ (pN mN : Nat), pN = P.p → mN = M →
                        (let pool0 := decodePool pN sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat
                         let pool' := decodePool pN pHiWs2 pBetaWs2 retLen.toNat
                         let cand : TopMEntry pN :=
                           ⟨fun j => f64ValRat (sb1.betaCandWs.getD j.val 0#64),
                             f64ValRat st1.cert.P_hi⟩
                         (∀ a b : Nat, a ≤ b → b < st1.poolLen.toNat →
                           pool0.pHi a ≤ pool0.pHi b) →
                         (∀ a b : Nat, a < st1.poolLen.toNat → b < st1.poolLen.toNat → a ≠ b →
                           ¬ suppEq (pool0.beta a) (pool0.beta b)) →
                         pool' = pool0 ∨
                         (∃ idx : Nat, idx < st1.poolLen.toNat ∧
                           suppEq cand.beta (pool0.beta idx) ∧
                           cand.pHi ≤ pool0.pHi idx ∧
                           pool' = poolUpdateSameSupp pool0 idx cand) ∨
                         ((∀ a : Nat, a < st1.poolLen.toNat →
                           ¬ suppEq cand.beta (pool0.beta a)) ∧
                           (st1.poolLen.toNat < mN ∨
                             (st1.poolLen.toNat = mN ∧ cand.pHi ≤ pool0.pHi (mN - 1))) ∧
                           pool' = poolInsertDistinct mN pool0 cand)) →
                        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                          (decodePool P.p pHiWs2 pBetaWs2 retLen.toNat) (f64ValRat tol)
                          (decodeAssign P.p sb1.curAssignBs ::
                            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat) := by
                      rintro _ _ rfl rfl hP2
                      exact pool_inv_of_insert_post
                        (pool0 := decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                        (pool' := decodePool P.p pHiWs2 pBetaWs2 retLen.toNat)
                        (cand := ⟨fun j => f64ValRat (sb1.betaCandWs.getD j.val 0#64),
                          f64ValRat st1.cert.P_hi⟩)
                        (by omega) hInv1
                        (decodePool_len P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                        hBox hCardFeas hObj hP2
                    exact hTransfer ps.p.toNat st0.poolM.toNat hPp hPoolM hPost
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hJins st2 sb2 m2
                        ⟨by rw [← hPoolM]; exact hpHiL2,
                          by rw [← hPoolM, ← hPp]; exact hpBetaL2,
                          hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1, hWf1.2.2.2.2.2.1,
                          hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.1,
                          hWf1.2.2.2.2.2.2.2.2.2⟩
                        hPt2 rfl hRetLeM' hFin2' rfl rfl hInv2 ?_
                      unfold L0CardStateMem
                      rw [hPt1.2.2.1]
                      exact sep_cast hm2 (by ac_rfl)
              · tactic =>
                  exact hJins st1 sb1 m1 hWf1 hPt1 rfl hPoolLe hPoolFin rfl rfl hInv1 hm1Full
      clear hJ
      cases exactCard
      · sym =>
          fsteps_nogrp
          tactic =>
            intro hne
            have hEq0 : (flags &&& 1#64) = 0#64 := by
              by_cases hc : (flags &&& 1#64) = 0#64
              · exact hc
              · exfalso
                have ht := bne_iff_ne.mpr hc
                rw [← hExactDef] at ht; cases ht
            rw [decodeCardMode_eq_atMost hEq0]
            unfold CardFeas
            have hle : supp.toNat ≤ st0.cardK.toNat := by
              cases h : supp.ule st0.cardK
              · simp [h] at hne
              · exact BitVec.ule_iff_le.mp h
            dsimp only [β]; omega
      · sym =>
          fsteps_nogrp
          tactic =>
            intro hne
            have hNe0 : (flags &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hExactDef.symm
            rw [decodeCardMode_eq_exact hNe0]
            unfold CardFeas
            have heq : supp = st0.cardK := by
              by_cases heq' : supp = st0.cardK
              · exact heq'
              · exfalso
                have hbf : (supp == st0.cardK) = false := beq_eq_false_iff_ne.mpr heq'
                simp [hbf] at hne
            dsimp only [β]; rw [← hSuppAll, heq]

/-! ## 7b. Phase 3b: `dfs_stepC_wp` (`primal_upper`, `supp` Count, & Dispatch to Pool/Step D) -/

private theorem dfs_stepC_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV jVal k1Val uVal sp1 : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stP : BwenL0CardStateStruct}
    {sbP : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mP : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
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
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hPrF : pruned = false)
    (huCnt : uVal.toNat = nodeUndecCount (decodeAssign P.p sbP.curAssignBs))
    (hWfP : L0CardBufsWf P.n P.p M sbP) (hPtP : L0CardPtEq stP st0)
    (hPoolLe : stP.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stP.poolLen.toNat sbP.poolPHiWs sbP.poolBetaWs)
    (hInvP : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbP.poolPHiWs sbP.poolBetaWs stP.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stP sbP ⋆ R) mP)
    (hOut : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
      (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stP.nodesExplored → stA.poolLen.toNat ≤ M →
      PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs →
      sbA.stackBs = sbP.stackBs →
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
    wp Γ Q X (dfsStepCSub probPtr lam0Ptr stPtr tol pBV kBV mBV exactCard screenOn
      jVal k1Val uVal pruned (Jcd, ())) mP := by
  subst hpBV hkBV hmBV hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hPtRW : ∀ (stX : BwenL0CardStateStruct), L0CardPtEq stX st0 →
      stX.pPoolPHi = st0.pPoolPHi ∧ stX.pPoolBeta = st0.pPoolBeta ∧
      stX.pBetaCand = st0.pBetaCand ∧ stX.pThetaCand = st0.pThetaCand ∧
      stX.pRCand = st0.pRCand ∧ stX.pWork2n = st0.pWork2n ∧
      stX.pCjBuf = st0.pCjBuf ∧ stX.pGBuf = st0.pGBuf ∧
      stX.pCurAssign = st0.pCurAssign ∧ stX.pStackBuf = st0.pStackBuf :=
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have hmPExp := (cardDfsFullMem_iff_expMem stP hPtP sbP mP).mp hmPFull
  clear hmPFull; unfold CardDfsExpMem at hmPExp
  unfold dfsStepCSub
  sym =>
    fstep
    ftactic =>
      have hJstepC : ∀ (jAfter : BitVec 64) (stC : BwenL0CardStateStruct) (sbC : L0CardBufs)
          (mC : Mem 64),
          L0CardBufsWf P.n P.p M sbC → L0CardPtEq stC st0 →
          stC.nodesExplored = stP.nodesExplored → stC.poolLen.toNat ≤ M →
          PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs →
          sbC.curAssignBs = sbP.curAssignBs → sbC.stackBs = sbP.stackBs →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
            (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat)
            (f64ValRat tol)
            (decodeAssign P.p sbC.curAssignBs ::
              decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stC sbC ⋆ R) mC →
          J (jAfter, ()) mC := by
        intro jAfter stC sbC mC hWfC hPtC hNodC hLenC hFinC hCurC hStkC hInvC hmC
        refine hJ (jAfter, ()) mC ?_
        clear hJ
        have huCntC : uVal.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs) := by
          rw [hCurC]; exact huCnt
        have hOutD : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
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
            Jcd (jOut, prOut, ()) mA :=
          fun jOut prOut stA sbA mA hWfA hPtA hNodA hLenA hPhiA hBetaA hStkA hPrA hUnA hmA =>
            hOut jOut prOut stA sbA mA hWfA hPtA (hNodA.trans hNodC)
              (by rw [hLenA]; exact hLenC)
              (by rw [hLenA, hPhiA, hBetaA]; exact hFinC) (hStkA.trans hStkC) hPrA hUnA hmA
        fsplit_wp (dfs_stepD_wp hSubHi hTryClose hConj hSelMu hDual hScreen hVal hL0Val
          hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl huCntC
          hWfC hPtC hLenC hFinC hInvC hmC hOutD)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hmPrCall :
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                array64 st0.pBetaCand sbP.betaCandWs ⋆ array64 st0.pWork2n sbP.w2nWs ⋆
                BwenCertOutMem stPtr stP.cert ⋆
                (array64 (stPtr + 72#64)
                    [st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                     st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK,
                     st0.poolM, stP.poolLen, stP.minDLo, stP.nodesExplored] ⋆
                  array64 st0.pPoolPHi sbP.poolPHiWs ⋆ array64 st0.pPoolBeta sbP.poolBetaWs ⋆
                  array64 st0.pThetaCand sbP.thetaCandWs ⋆ array64 st0.pRCand sbP.rCandWs ⋆
                  array64 st0.pCjBuf sbP.cjWs ⋆ array64 st0.pGBuf sbP.gWs ⋆
                  array (t := i8) st0.pCurAssign sbP.curAssignBs ⋆
                  array (t := i8) st0.pStackBuf sbP.stackBs ⋆ R)) mP := by
            have h1 := (cardDfsFullMem_iff_expMem stP hPtP sbP mP).mpr hmPExp
            unfold L0CardStateMem at h1; rw [cardStateMem_split_cert] at h1
            obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW stP hPtP
            rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtP.2.2.2.2.2.2.2.2.2.2.1,
              hPtP.2.2.2.2.2.2.2.2.2.2.2] at h1
            exact sep_cast h1 (by ac_rfl)
          refine head_wp_call
            (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
            (hPrimal (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP _ X
              ⟨ps, pb, P, lam0, lam0Ws, sbP.betaCandWs, sbP.w2nWs, stP.cert, _, hmPrCall,
                hVal, hL0Val, hlamLen, hWfP.2.2.1, hWfP.2.2.2.2.2.1, hlamVal,
                fun okPr w2n1 cert1 m1 hw2nL hm1 hokPr => ?_⟩)
          let st1 : BwenL0CardStateStruct := { stP with cert := cert1 }
          let sb1 : L0CardBufs := { sbP with w2nWs := w2n1 }
          have hWf1 : L0CardBufsWf P.n P.p M sb1 :=
            ⟨hWfP.1, hWfP.2.1, hWfP.2.2.1, hWfP.2.2.2.1, hWfP.2.2.2.2.1, hw2nL,
              hWfP.2.2.2.2.2.2.1, hWfP.2.2.2.2.2.2.2.1, hWfP.2.2.2.2.2.2.2.2.1,
              hWfP.2.2.2.2.2.2.2.2.2⟩
          have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
            unfold L0CardStateMem; rw [cardStateMem_split_cert]
            obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtP
            rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtP.2.2.2.2.2.2.2.2.2.2.1,
              hPtP.2.2.2.2.2.2.2.2.2.2.2]
            exact sep_cast hm1 (by ac_rfl)
          clear hm1 hmPExp hmPrCall
          cases okPr
          · sym =>
              fsteps_nogrp
              tactic =>
                exact hJstepC jVal st1 sb1 m1 hWf1 hPtP rfl hPoolLe hPoolFin rfl rfl hInvP hm1Full
          · obtain ⟨hPHiF, hBetaF, hBox, hObj⟩ := hokPr rfl
            let β : RVec P.p := fun q => f64ValRat (sb1.betaCandWs.getD q.val 0#64)
            have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPtP sb1 m1).mp hm1Full
            unfold CardDfsExpMem at hm1Exp
            have hbetaL : sb1.betaCandWs.length = P.p := hWf1.2.2.1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv_same (ts := [i64, i64])
                  (fun (j, supp, ()) =>
                    j.toNat ≤ P.p ∧
                    supp.toNat = prefixCount (fun q => if β q = 0 then false else true) j.toNat)
                  (fun (j, _, ()) => P.p - j.toNat)
                  (fun Js hJs => ?_) (fun Js (j, supp, ()) hinvS ihS => ?_)
                · sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, rfl⟩
                · rcases hinvS with ⟨hjLe, hsupp⟩
                  sym =>
                    fsteps_nogrp
                    · -- `j < p`: check `beta_cand[j] != 0.0`
                      fstep
                      ftactic =>
                        have hjLt : j.toNat < P.p := by omega
                        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                        have hsuppLe : supp.toNat ≤ j.toNat := by
                          rw [hsupp]; exact prefixCount_le _ _ hjLe
                        have hJsupp : ∀ sn : BitVec 64,
                            sn.toNat =
                              prefixCount (fun q => if β q = 0 then false else true) (j.toNat + 1) →
                            J (sn, ()) m1 := by
                          intro sn hsn
                          refine hJ (sn, ()) m1 ?_
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [hj1]; omega
                            · tactic => rw [hj1]; exact ⟨by omega, hsn⟩
                        clear hJ
                        have hbG : sb1.betaCandWs[j.toNat]'(by omega) =
                            sb1.betaCandWs.getD j.toNat 0#64 :=
                          getElem_eq_getD sb1.betaCandWs 0#64 (by omega) rfl
                        have hbFin := hBetaF ⟨j.toNat, hjLt⟩
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hne : fcmpLeaf .ne .d (sb1.betaCandWs.getD j.toNat 0#64) 0#64 =
                                  true := by rw [← hbG]; assumption
                              have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 :=
                                (fcmpLeaf_ne_zero_iff hbFin).mp hne
                              have hs1 := bv64_add1_toNat supp
                                (by unfold l0CardMaxP at hPpMax; omega)
                              rw [hs1, hsupp, prefixCount_succ _ hjLt]; simp [hnz]
                          · tactic =>
                              have heqF : fcmpLeaf .ne .d (sb1.betaCandWs.getD j.toNat 0#64) 0#64 =
                                  false := by rw [← hbG]; assumption
                              have hz : β ⟨j.toNat, hjLt⟩ = 0 := by
                                by_cases hz' : β ⟨j.toNat, hjLt⟩ = 0
                                · exact hz'
                                · exfalso
                                  have ht := (fcmpLeaf_ne_zero_iff hbFin).mpr hz'
                                  rw [ht] at heqF; cases heqF
                              rw [hsupp, prefixCount_succ _ hjLt]; simp [hz]
                    · -- Loop exit (`j = p`): dispatch to `dfs_pool_ins_wp`
                      ftactic =>
                        have hjEqP : j.toNat = P.p := by omega
                        have hSuppAll : supp.toNat = supportCount β := by
                          rw [hsupp, hjEqP, prefixCount_full]; rfl
                        fsplit_wp (dfs_pool_ins_wp (st1 := st1) (sb1 := sb1) hPoolIns hVal hL0Val
                          hM1 hMMax hPoolM rfl rfl rfl hExactDef hWf1 hPtP hPoolLe hPoolFin
                          hPHiF hBetaF hBox hObj hSuppAll hInvP hm1Full hJstepC)

/-! ## 8. Phase 3a: `dfs_stepCD_wp` (`if (!pruned) { node_propose; Step C; Step D; }; Step E`) -/

private theorem dfs_stepCD_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 jVal k1Val uVal : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mN : Mem 64}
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
    (hWfN : L0CardBufsWf P.n P.p M sbN) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbN.poolPHiWs sbN.poolBetaWs)
    (hInvPr : pruned = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hInvUn : pruned = false →
      uVal.toNat = nodeUndecCount (decodeAssign P.p sbN.curAssignBs) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN)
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
    wp Γ Q X (dfsStepCDSub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 jVal k1Val uVal pruned) mN := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  unfold dfsStepCDSub
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJcd : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
          (sbA : L0CardBufs) (mA : Mem 64),
          L0CardBufsWf P.n P.p M sbA → L0CardPtEq stA st0 →
          stA.nodesExplored = stN.nodesExplored → stA.poolLen.toNat ≤ M →
          PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs →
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
          J (jOut, prOut, ()) mA := by
        intro jOut prOut stA sbA mA hWfA hPtA hNodA hLenA hFinA hPrA hUnA hmA
        refine hJ (jOut, prOut, ()) mA ?_
        clear hJ
        have hQfailE : ∀ (stE : BwenL0CardStateStruct) (mE : Mem 64),
            L0CardPtEq stE st0 → stE.poolLen = stA.poolLen →
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr stE sbA ⋆ R) mE →
            Q (false, ()) mE := fun stE mE hPtE hLenE hmE =>
          hQfail stE sbA mE hWfA hPtE (by rw [hLenE]; exact hLenA)
            (by rw [hLenE]; exact hFinA) hmE
        have hLoopBackE : ∀ (jN spN : BitVec 64) (sbN' : L0CardBufs) (mN' : Mem 64),
            spN.toNat ≤ P.p + 2 → L0CardBufsWf P.n P.p M sbN' →
            sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
            Jtop (jN, spN, ()) mN' := fun jN spN sbN' mN' hspN hWfN' hPhiN hBetaN hInvN hmN' =>
          hLoopBack jN spN stA sbN' mN' hspN hWfN' hNodA hPtA hLenA
            (by rw [hPhiN, hBetaN]; exact hFinA) hInvN hmN'
        fsplit_wp (dfs_stepE_wp hVal hL0Val rfl rfl rfl rfl hExactDef hsp1Le hWfA hPtA
          hPrA hUnA hmA hQfailE hLoopBackE)
      clear hJ
      cases pruned
      · obtain ⟨huCnt, hInvOpen⟩ := hInvUn rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmPropCall :
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stN ⋆
                  array64 stN.pBetaCand sbN.betaCandWs ⋆
                  array64 stN.pThetaCand sbN.thetaCandWs ⋆
                  array64 stN.pRCand sbN.rCandWs ⋆
                  array (t := i8) stN.pCurAssign sbN.curAssignBs ⋆
                  (array64 stN.pPoolPHi sbN.poolPHiWs ⋆ array64 stN.pPoolBeta sbN.poolBetaWs ⋆
                    array64 stN.pWork2n sbN.w2nWs ⋆ array64 stN.pCjBuf sbN.cjWs ⋆
                    array64 stN.pGBuf sbN.gWs ⋆
                    array (t := i8) stN.pStackBuf sbN.stackBs ⋆ R)) mN := by
              unfold L0CardStateMem at hmNFull
              exact sep_cast hmNFull (by ac_rfl)
            refine head_wp_call
              (vs := (probPtr, lam0Ptr, stPtr, uVal, leafIters, tol, ())) rfl
              (hPropose (probPtr, lam0Ptr, stPtr, uVal, leafIters, tol, ()) mN _ X
                ⟨ps, pb, P, lam0, lam0Ws, sbN.betaCandWs, sbN.thetaCandWs, sbN.rCandWs,
                  sbN.curAssignBs, stN, _, hmPropCall, hVal, hL0Val, hlamLen,
                  hWfN.2.2.1, hWfN.2.2.2.1, hWfN.2.2.2.2.1,
                  by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                  by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                  fun bC1 tC1 rC1 mP hbCL htCL hrCL hmP => ?_⟩)
            let sbP : L0CardBufs :=
              { sbN with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
            have hWfP : L0CardBufsWf P.n P.p M sbP :=
              ⟨hWfN.1, hWfN.2.1, hbCL, htCL, hrCL, hWfN.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.1,
                hWfN.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.2⟩
            have hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0CardStateMem stPtr stN sbP ⋆ R) mP := by
              unfold L0CardStateMem; exact sep_cast hmP (by ac_rfl)
            clear hmP hmNFull hmPropCall
            fsplit_wp (dfs_stepC_wp (sbP := sbP) hSubHi hPrimal hPoolIns hTryClose hConj hSelMu
              hDual hScreen hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF htolNN
              rfl rfl rfl hExactDef rfl huCnt hWfP hPtN hPoolLe hPoolFin hInvOpen hmPFull
              (fun jOut prOut stA sbA mA hWfA hPtA hNodA hLenA hFinA _ hPrA hUnA hmA =>
                hJcd jOut prOut stA sbA mA hWfA hPtA hNodA hLenA hFinA hPrA hUnA hmA))
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJcd jVal true stN sbN mN hWfN hPtN rfl hPoolLe hPoolFin
              hInvPr (fun h => nomatch h) hmNFull

/-! ## 9. Phase 2: `dfs_stepB2_wp` & `dfs_stepB_wp` (Exact Leaf Collapse) -/

private theorem dfs_stepB2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV sp1 : BitVec 64}
    {zc pruned : Bool} {JstepB : Cont [i64, i64, i64, .bool, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mN : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK)
    (hPrF : pruned = false) (hZcF : zc = false)
    (hMode : decodeCardMode flags st0.cardK.toNat = .exact st0.cardK.toNat)
    (hSumEq : nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) +
        nodeUndecCount (decodeAssign P.p sbN.curAssignBs) = st0.cardK.toNat)
    (hWfN : L0CardBufsWf P.n P.p M sbN) (hPtN : L0CardPtEq stN st0)
    (hInvOpen : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbN.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN)
    (hOut : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool) (sbB : L0CardBufs) (mB : Mem 64),
      L0CardBufsWf P.n P.p M sbB →
      sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
      sbB.stackBs = sbN.stackBs →
      (prOut = true →
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbB.stackBs sp1.toNat)) →
      (prOut = false →
        uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
          (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
          (f64ValRat tol)
          (decodeAssign P.p sbB.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbB.stackBs sp1.toNat)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stN sbB ⋆ R) mB →
      JstepB (jOut, k1Out, uOut, zcOut, prOut, ()) mB) :
    wp Γ Q X (dfsStepB2Sub probPtr stPtr pBV kBV zc pruned (JstepB, ())) mN := by
  subst hpBV hkBV hPrF hZcF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let ν := decodeAssign P.p sbN.curAssignBs
  have hInvCol : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
      (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
      (f64ValRat tol)
      (collapseUndecTo1 ν :: decodeStack P.p stride sbN.stackBs sp1.toNat) := by
    rw [hMode] at hInvOpen ⊢
    exact unifiedL0_topm_exact_collapse_to1 hInvOpen hSumEq
  unfold dfsStepB2Sub
  refine wp_loop_inv (ts := [i64, .bool])
    (fun (j, zc', ()) mL =>
      j.toNat ≤ P.p ∧
      (zc' = true → ∃ q : Fin P.p, collapseUndecTo1 ν q = .fixed1 ∧
        P.lo q = some 0 ∧ P.hi q = some 0) ∧
      ∃ curBs : List (BitVec 8),
        curBs.length = stride ∧
        (∀ q : Fin P.p, decodeAssign P.p curBs q =
          if q.val < j.toNat then collapseUndecTo1 ν q else ν q) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stN { sbN with curAssignBs := curBs } ⋆ R) mL)
    (fun (j, _, ()) _ => P.p - j.toNat)
    (fun Jb hJb => ?_) (fun Jb (j, zc', ()) mL hinvL ihL => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        exact ⟨Nat.zero_le _, (fun h => nomatch h), sbN.curAssignBs,
          hWfN.2.2.2.2.2.2.2.2.1, fun q => by simp [ν], hmNFull⟩
  · rcases hinvL with ⟨hjLe, hzc', curBs, hcurL, hcurDec, hmLFull⟩
    let sbL : L0CardBufs := { sbN with curAssignBs := curBs }
    have hmL := (cardDfsFullMem_iff_expMem stN hPtN sbL mL).mp hmLFull
    clear hmLFull; unfold CardDfsExpMem at hmL; dsimp only [sbL] at hmL
    sym =>
      fsteps_nogrp
      · -- `j < p`
        fstep
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
          have hJnext : ∀ (zcN : Bool) (curBs' : List (BitVec 8)) (m1 : Mem 64),
              curBs'.length = stride →
              (zcN = true → ∃ q : Fin P.p, collapseUndecTo1 ν q = .fixed1 ∧
                P.lo q = some 0 ∧ P.hi q = some 0) →
              (∀ q : Fin P.p, decodeAssign P.p curBs' q =
                if q.val < j.toNat + 1 then collapseUndecTo1 ν q else ν q) →
              CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN
                { sbN with curAssignBs := curBs' } R m1 →
              J (zcN, ()) m1 := by
            intro zcN curBs' m1 hcL' hzcN hcDec' hm1
            refine hJ (zcN, ()) m1 ?_
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  exact ⟨by rw [hj1]; omega, hzcN, curBs', hcL',
                    fun q => by rw [hj1]; exact hcDec' q,
                    (cardDfsFullMem_iff_expMem stN hPtN _ m1).mpr hm1⟩
          clear hJ
          have hcurG : curBs[j.toNat]'(by omega) = curBs.getD j.toNat 0#8 :=
            getElem_eq_getD curBs 0#8 (by omega) rfl
          have hνjEq : decodeNodeState (curBs.getD j.toNat 0#8) = ν ⟨j.toNat, hjLt⟩ := by
            have := hcurDec ⟨j.toNat, hjLt⟩
            simp only [Nat.lt_irrefl, ↓reduceIte] at this
            exact this
          sym =>
            fsteps_nogrp
            · -- `cur_assign[j] != 1 && cur_assign[j] != 2`: set to 2, check zero_conflict
              fstep
              ftactic =>
                have hsNe1 : curBs[j.toNat]'(by omega) ≠ 1#8 := fun h => by
                  have h1 := (bv8_zext32_eq_iff _ 1 (by omega)).mpr h
                  have h2 : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32 := by assumption
                  exact h2 h1
                have hsNe2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h => by
                  have h1 := (bv8_zext32_eq_iff _ 2 (by omega)).mpr h
                  have h2 : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32 := by assumption
                  exact h2 h1
                have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                  rw [← hνjEq, ← hcurG]; unfold decodeNodeState; simp [hsNe1, hsNe2]
                have hcol1 : collapseUndecTo1 ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                  unfold collapseUndecTo1; rw [hνu]
                let curBs' := curBs.set j.toNat 2#8
                have hcL' : curBs'.length = stride := by simp [curBs', hcurL]
                have hcDec' : ∀ q : Fin P.p, decodeAssign P.p curBs' q =
                    if q.val < j.toNat + 1 then collapseUndecTo1 ν q else ν q := by
                  intro q; unfold decodeAssign; dsimp only [curBs']
                  rw [list_set_getD_eq curBs 0#8 j.toNat q.val 2#8 (by omega)]
                  by_cases hqj : q.val = j.toNat
                  · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj
                    subst hqf; simp [decodeNodeState, hcol1]
                  · simp only [hqj, ↓reduceIte]
                    have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                    simp only [hlt]; exact hcurDec q
                have hJzc : ∀ (zcN : Bool) (m1 : Mem 64),
                    CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN
                      { sbN with curAssignBs := curBs' } R m1 →
                    (zcN = true → ∃ q : Fin P.p, collapseUndecTo1 ν q = .fixed1 ∧
                      P.lo q = some 0 ∧ P.hi q = some 0) →
                    J (zcN, ()) m1 := by
                  intro zcN m1 hm1 hzcN
                  refine hJ (zcN, ()) m1 ?_
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact hJnext zcN curBs' m1 hcL' hzcN hcDec' hm1
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => unfold CardDfsExpMem; dsimp only [curBs']; framecalc
                  · tactic =>
                      intro _
                      refine ⟨⟨j.toNat, hjLt⟩, hcol1, ?_, ?_⟩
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
                  · tactic => unfold CardDfsExpMem; dsimp only [curBs']; framecalc
                  · tactic => exact hzc'
                  · tactic => unfold CardDfsExpMem; dsimp only [curBs']; framecalc
                  · tactic => exact hzc'
            · -- `cur_assign[j] == 2` (`FIXED1`)
              tactic =>
                have hs2 : curBs[j.toNat]'(by omega) = 2#8 :=
                  (bv8_zext32_eq_iff _ 2 (by omega)).mp (by assumption)
                have hν1 : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                  rw [← hνjEq, ← hcurG, hs2]; rfl
                refine hJnext zc' curBs mL hcurL hzc' (fun q => ?_) hmL
                by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj
                  subst hqf
                  have := hcurDec ⟨j.toNat, hjLt⟩
                  simp only [Nat.lt_irrefl, ↓reduceIte] at this
                  simp [this, collapseUndecTo1, hν1]
                · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                  simp only [hlt]; exact hcurDec q
            · -- `cur_assign[j] == 1` (`FIXED0`)
              tactic =>
                have hs1 : curBs[j.toNat]'(by omega) = 1#8 :=
                  (bv8_zext32_eq_iff _ 1 (by omega)).mp (by assumption)
                have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
                  rw [← hνjEq, ← hcurG, hs1]; rfl
                refine hJnext zc' curBs mL hcurL hzc' (fun q => ?_) hmL
                by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj
                  subst hqf
                  have := hcurDec ⟨j.toNat, hjLt⟩
                  simp only [Nat.lt_irrefl, ↓reduceIte] at this
                  simp [this, collapseUndecTo1, hν0]
                · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                  simp only [hlt]; exact hcurDec q
      · -- Loop exit (`j = p`)
        fstep
        ftactic =>
          have hjEqP : j.toNat = P.p := by omega
          have hDecAll : decodeAssign P.p curBs = collapseUndecTo1 ν := by
            funext q; have := hcurDec q; simp [hjEqP, q.isLt] at this; exact this
          have hWfL : L0CardBufsWf P.n P.p M sbL :=
            ⟨hWfN.1, hWfN.2.1, hWfN.2.2.1, hWfN.2.2.2.1, hWfN.2.2.2.2.1, hWfN.2.2.2.2.2.1,
              hWfN.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.1, hcurL, hWfN.2.2.2.2.2.2.2.2.2⟩
          have hJpr : ∀ prOut : Bool,
              (prOut = true →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stN.poolLen.toNat)
                  (f64ValRat tol) (decodeStack P.p stride sbL.stackBs sp1.toNat)) →
              (prOut = false →
                (0#64 : BitVec 64).toNat = nodeUndecCount (decodeAssign P.p sbL.curAssignBs) ∧
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                  (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stN.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sbL.curAssignBs ::
                    decodeStack P.p stride sbL.stackBs sp1.toNat)) →
              J (prOut, ()) mL := by
            intro prOut hPrO hUnO
            refine hJ (prOut, ()) mL ?_
            clear hJ
            sym =>
              fsteps_nogrp
              tactic =>
                exact hOut j st0.cardK 0#64 zc' prOut sbL mL hWfL rfl rfl rfl hPrO hUnO
                  ((cardDfsFullMem_iff_expMem stN hPtN sbL mL).mpr hmL)
          clear hJ
          cases zc'
          · sym =>
              fsteps_nogrp
              · tactic => intro h; cases h
              · tactic =>
                  intro _; rw [hDecAll]
                  exact ⟨(nodeUndecCount_collapseUndecTo1 ν).symm, hInvCol⟩
          · sym =>
              fsteps_nogrp
              · tactic =>
                  intro _
                  obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzc' rfl
                  exact unifiedL0_topm_infeasible_zero_box hInvCol q hqf1 hqlo hqhi
              · tactic => intro h; cases h

public theorem dfs_stepB_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 jVal k1Val uVal : BitVec 64}
    {exactCard screenOn zc pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {M : Nat} {R : Mem 64 → Prop} {mN : Mem 64}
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
    (hWfN : L0CardBufsWf P.n P.p M sbN) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ M)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbN.poolPHiWs sbN.poolBetaWs)
    (hInvPr : pruned = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hInvUn : pruned = false →
      zc = false ∧
      k1Val.toNat = nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) ∧
      uVal.toNat = nodeUndecCount (decodeAssign P.p sbN.curAssignBs) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN)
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
    wp Γ Q X (dfsStepBSub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 jVal k1Val uVal zc pruned) mN := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  unfold dfsStepBSub
  sym =>
    fstep
    ftactic =>
      have hJstepB : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool)
          (sbB : L0CardBufs) (mB : Mem 64),
          L0CardBufsWf P.n P.p M sbB →
          sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
          sbB.stackBs = sbN.stackBs →
          (prOut = true →
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbB.stackBs sp1.toNat)) →
          (prOut = false →
            uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
              (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
              (f64ValRat tol)
              (decodeAssign P.p sbB.curAssignBs ::
                decodeStack P.p stride sbB.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stN sbB ⋆ R) mB →
          J (jOut, k1Out, uOut, zcOut, prOut, ()) mB := by
        intro jOut k1Out uOut zcOut prOut sbB mB hWfB hPhiB hBetaB hStkB hPrB hUnB hmB
        refine hJ (jOut, k1Out, uOut, zcOut, prOut, ()) mB ?_
        clear hJ
        have hPoolFinB : PoolWordsFinite P.p stN.poolLen.toNat sbB.poolPHiWs sbB.poolBetaWs := by
          rw [hPhiB, hBetaB]; exact hPoolFin
        fsplit_wp (dfs_stepCD_wp hSubHi hPrimal hPoolIns hTryClose hConj hSelMu hDual hScreen
          hPropose hVal hL0Val hM1 hMMax hPoolM hkLeP hlamLen hlamVal htolF htolNN
          rfl rfl rfl rfl rfl hExactDef hsp1Le hWfB hPtN hPoolLe hPoolFinB hPrB hUnB hmB
          hQfail hLoopBack)
      clear hJ
      cases pruned
      · obtain ⟨hZcF, hk1Cnt, huCnt, hInvOpen⟩ := hInvUn rfl
        have hKeep : J (jVal, k1Val, uVal, zc, false, ()) mN :=
          hJstepB jVal k1Val uVal zc false sbN mN hWfN rfl rfl rfl
            (fun h => nomatch h) (fun _ => ⟨huCnt, hInvOpen⟩) hmNFull
        sym =>
          fsteps_nogrp
          · -- `u > 0`: branch on `k1 == K` vs `exact_card && k1 + u == K`
            fstep
            ftactic =>
              have hJbIn : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool)
                  (sbB : L0CardBufs) (mB : Mem 64),
                  L0CardBufsWf P.n P.p M sbB →
                  sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
                  sbB.stackBs = sbN.stackBs →
                  (prOut = true →
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                      (f64ValRat tol) (decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                  (prOut = false →
                    uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                      (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                      (f64ValRat tol)
                      (decodeAssign P.p sbB.curAssignBs ::
                        decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0CardStateMem stPtr stN sbB ⋆ R) mB →
                  J (jOut, k1Out, uOut, zcOut, prOut, ()) mB := by
                intro jOut k1Out uOut zcOut prOut sbB mB hWfB hPhiB hBetaB hStkB hPrB hUnB hmB
                refine hJ (jOut, k1Out, uOut, zcOut, prOut, ()) mB ?_
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact hJstepB jOut k1Out uOut zcOut prOut sbB mB hWfB hPhiB hBetaB hStkB
                      hPrB hUnB hmB
              clear hJ
              sym =>
                fsteps_nogrp
                · -- `k1 == K`: collapse all `undec` to `FIXED0`
                  ftactic =>
                    have hk1EqK : k1Val = st0.cardK := by assumption
                    let ν := decodeAssign P.p sbN.curAssignBs
                    have hInvCol0 : UnifiedL0TopMPoolInv P lam0
                        (decodeCardMode flags st0.cardK.toNat) M
                        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
                        (f64ValRat tol)
                        (collapseUndecTo0 ν :: decodeStack P.p stride sbN.stackBs sp1.toNat) :=
                      unifiedL0_topm_collapse hInvOpen
                        (by rw [decodeCardMode_cap, ← hk1Cnt, hk1EqK])
                    refine wp_loop_inv (ts := [i64])
                      (fun (j, ()) mL =>
                        j.toNat ≤ P.p ∧
                        ∃ curBs : List (BitVec 8),
                          curBs.length = stride ∧
                          (∀ q : Fin P.p, decodeAssign P.p curBs q =
                            if q.val < j.toNat then collapseUndecTo0 ν q else ν q) ∧
                          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                            L0CardStateMem stPtr stN { sbN with curAssignBs := curBs } ⋆ R) mL)
                      (fun (j, ()) _ => P.p - j.toNat)
                      (fun Jc hJc => ?_) (fun Jc (j, ()) mL hinvL ihL => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨Nat.zero_le _, sbN.curAssignBs, hWfN.2.2.2.2.2.2.2.2.1,
                            fun q => by simp [ν], hmNFull⟩
                    · rcases hinvL with ⟨hjLe, curBs, hcurL, hcurDec, hmLFull⟩
                      let sbL : L0CardBufs := { sbN with curAssignBs := curBs }
                      have hmL := (cardDfsFullMem_iff_expMem stN hPtN sbL mL).mp hmLFull
                      clear hmLFull; unfold CardDfsExpMem at hmL; dsimp only [sbL] at hmL
                      sym =>
                        fsteps_nogrp
                        · fstep
                          ftactic =>
                            have hjLt : j.toNat < P.p := by omega
                            have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                            have hJnext : ∀ (curBs' : List (BitVec 8)) (m1 : Mem 64),
                                curBs'.length = stride →
                                (∀ q : Fin P.p, decodeAssign P.p curBs' q =
                                  if q.val < j.toNat + 1 then collapseUndecTo0 ν q else ν q) →
                                CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN
                                  { sbN with curAssignBs := curBs' } R m1 →
                                J () m1 := by
                              intro curBs' m1 hcL' hcDec' hm1
                              refine hJ () m1 ?_
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hj1]; omega
                                · tactic =>
                                    exact ⟨by rw [hj1]; omega, curBs', hcL',
                                      fun q => by rw [hj1]; exact hcDec' q,
                                      (cardDfsFullMem_iff_expMem stN hPtN _ m1).mpr hm1⟩
                            clear hJ
                            have hcurG : curBs[j.toNat]'(by omega) = curBs.getD j.toNat 0#8 :=
                              getElem_eq_getD curBs 0#8 (by omega) rfl
                            have hνjEq : decodeNodeState (curBs.getD j.toNat 0#8) =
                                ν ⟨j.toNat, hjLt⟩ := by
                              have := hcurDec ⟨j.toNat, hjLt⟩
                              simp only [Nat.lt_irrefl, ↓reduceIte] at this
                              exact this
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hsNe1 : curBs[j.toNat]'(by omega) ≠ 1#8 := fun h => by
                                    have h1 := (bv8_zext32_eq_iff _ 1 (by omega)).mpr h
                                    have h2 : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32 :=
                                      by assumption
                                    exact h2 h1
                                  have hsNe2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h => by
                                    have h1 := (bv8_zext32_eq_iff _ 2 (by omega)).mpr h
                                    have h2 : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32 :=
                                      by assumption
                                    exact h2 h1
                                  have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                                    rw [← hνjEq, ← hcurG]; unfold decodeNodeState
                                    simp [hsNe1, hsNe2]
                                  let curBs' := curBs.set j.toNat 1#8
                                  refine hJnext curBs' _ (by simp [curBs', hcurL]) (fun q => ?_)
                                    (by unfold CardDfsExpMem; dsimp only [curBs']; framecalc)
                                  unfold decodeAssign; dsimp only [curBs']
                                  rw [list_set_getD_eq curBs 0#8 j.toNat q.val 1#8 (by omega)]
                                  by_cases hqj : q.val = j.toNat
                                  · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj
                                    subst hqf; simp [decodeNodeState, collapseUndecTo0, hνu]
                                  · simp only [hqj, ↓reduceIte]
                                    have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                                    simp only [hlt]; exact hcurDec q
                              · tactic =>
                                  have hs2 : curBs[j.toNat]'(by omega) = 2#8 :=
                                    (bv8_zext32_eq_iff _ 2 (by omega)).mp (by assumption)
                                  have hν1 : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                                    rw [← hνjEq, ← hcurG, hs2]; rfl
                                  refine hJnext curBs mL hcurL (fun q => ?_) hmL
                                  by_cases hqj : q.val = j.toNat
                                  · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj
                                    subst hqf
                                    have := hcurDec ⟨j.toNat, hjLt⟩
                                    simp only [Nat.lt_irrefl, ↓reduceIte] at this
                                    simp [this, collapseUndecTo0, hν1]
                                  · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                                    simp only [hlt]; exact hcurDec q
                              · tactic =>
                                  have hs1 : curBs[j.toNat]'(by omega) = 1#8 :=
                                    (bv8_zext32_eq_iff _ 1 (by omega)).mp (by assumption)
                                  have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
                                    rw [← hνjEq, ← hcurG, hs1]; rfl
                                  refine hJnext curBs mL hcurL (fun q => ?_) hmL
                                  by_cases hqj : q.val = j.toNat
                                  · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj
                                    subst hqf
                                    have := hcurDec ⟨j.toNat, hjLt⟩
                                    simp only [Nat.lt_irrefl, ↓reduceIte] at this
                                    simp [this, collapseUndecTo0, hν0]
                                  · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                                    simp only [hlt]; exact hcurDec q
                        · tactic =>
                            have hjEqP : j.toNat = P.p := by omega
                            have hDecAll : decodeAssign P.p curBs = collapseUndecTo0 ν := by
                              funext q; have := hcurDec q; simp [hjEqP, q.isLt] at this; exact this
                            have hWfL : L0CardBufsWf P.n P.p M sbL :=
                              ⟨hWfN.1, hWfN.2.1, hWfN.2.2.1, hWfN.2.2.2.1, hWfN.2.2.2.2.1,
                                hWfN.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.1,
                                hcurL, hWfN.2.2.2.2.2.2.2.2.2⟩
                            exact hJbIn j k1Val 0#64 zc false sbL mL hWfL rfl rfl rfl
                              (fun h => nomatch h)
                              (fun _ => by
                                dsimp only [sbL]; rw [hDecAll]
                                exact ⟨(nodeUndecCount_collapseUndecTo0 ν).symm, hInvCol0⟩)
                              ((cardDfsFullMem_iff_expMem stN hPtN sbL mL).mpr hmL)
                · -- `k1 ≠ K`: `else if (exact_card && k1 + u == K)`
                  fstep
                  ftactic =>
                    have hJb2 : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool)
                        (sbB : L0CardBufs) (mB : Mem 64),
                        L0CardBufsWf P.n P.p M sbB →
                        sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
                        sbB.stackBs = sbN.stackBs →
                        (prOut = true →
                          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                            (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                            (f64ValRat tol) (decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                        (prOut = false →
                          uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
                          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) M
                            (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                            (f64ValRat tol)
                            (decodeAssign P.p sbB.curAssignBs ::
                              decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0CardStateMem stPtr stN sbB ⋆ R) mB →
                        J (jOut, k1Out, uOut, zcOut, prOut, ()) mB := by
                      intro jOut k1Out uOut zcOut prOut sbB mB hWfB hPhiB hBetaB hStkB hPrB hUnB hmB
                      refine hJ (jOut, k1Out, uOut, zcOut, prOut, ()) mB ?_
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact hJbIn jOut k1Out uOut zcOut prOut sbB mB hWfB hPhiB hBetaB hStkB
                            hPrB hUnB hmB
                    have hKeep2 : J (jVal, k1Val, uVal, zc, false, ()) mN :=
                      hJb2 jVal k1Val uVal zc false sbN mN hWfN rfl rfl rfl
                        (fun h => nomatch h) (fun _ => ⟨huCnt, hInvOpen⟩) hmNFull
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hExTrue : exactCard = true := by assumption
                          have hNe0 : (flags &&& 1#64) ≠ 0#64 :=
                            bne_iff_ne.mp (hExactDef.symm.trans hExTrue)
                          have hMode : decodeCardMode flags st0.cardK.toNat =
                              .exact st0.cardK.toNat := decodeCardMode_eq_exact hNe0
                          have hk1LeP : k1Val.toNat ≤ P.p := by
                            rw [hk1Cnt]; exact finCount_le_card _
                          have huLeP : uVal.toNat ≤ P.p := by
                            rw [huCnt]; exact finCount_le_card _
                          have hSumBV : (k1Val + uVal).toNat = k1Val.toNat + uVal.toNat :=
                            bv64_add_toNat k1Val uVal (by unfold l0CardMaxP at hPpMax; omega)
                          have hSumEqBV : k1Val + uVal = st0.cardK := by assumption
                          have hSumEq : nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) +
                              nodeUndecCount (decodeAssign P.p sbN.curAssignBs) =
                              st0.cardK.toNat := by
                            have := congrArg BitVec.toNat hSumEqBV; omega
                          fsplit_wp (dfs_stepB2_wp hVal hL0Val rfl rfl rfl hZcF hMode hSumEq
                            hWfN hPtN hInvOpen hmNFull hJb2)
                      all_goals (tactic => exact hKeep2)
          · tactic => exact hKeep
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJstepB jVal k1Val uVal zc true sbN mN hWfN rfl rfl rfl
              hInvPr (fun h => nomatch h) hmNFull

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMStepCB
