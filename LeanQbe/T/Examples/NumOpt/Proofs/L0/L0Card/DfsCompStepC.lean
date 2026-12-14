/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompInv
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepE
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepD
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
# `NumOpt.Proofs.L0Card.DfsCompStepC`: Step C & Step CD Completeness WP (`M = 1`)

Proves `dfs_comp_pool_ins_m1_wp`, `dfs_comp_stepC_leaf_wp`, `dfs_comp_stepC_int_wp`, and
`dfs_comp_stepCD_wp` for `bwen_l0_card_dfs_core` (`M = 1`, BOTH `.atMost K` & `.exact K`,
`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepC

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepE
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepD
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `M = 1` Pool Insert Helper (`dfs_comp_pool_ins_m1_wp`) -/

private theorem dfs_comp_pool_ins_m1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV jVal supp sp1 : BitVec 64}
    {exactCard : Bool} {JstepC : Cont [i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st1 : BwenL0CardStateStruct}
    {sb1 : L0CardBufs} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : st0.poolM = 1#64)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hWf1 : L0CardBufsWf P.n P.p 1 sb1) (hPt1 : L0CardPtEq st1 st0)
    (hPoolLe : st1.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs)
    (hPHiF : f64IsFinite st1.cert.P_hi = true)
    (hBetaF : ∀ q : Fin P.p, f64IsFinite (sb1.betaCandWs.getD q.val 0#64) = true)
    (hBox : P.BoxFeas (fun q => f64ValRat (sb1.betaCandWs.getD q.val 0#64)))
    (hObj : unifiedL0Obj P lam0 (fun q => f64ValRat (sb1.betaCandWs.getD q.val 0#64)) ≤
      f64ValRat st1.cert.P_hi)
    (hSuppAll : supp.toNat =
      supportCount (fun q : Fin P.p => f64ValRat (sb1.betaCandWs.getD q.val 0#64)))
    (hMin1 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st1 sb1
      (decodeAssign P.p sb1.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hInv1 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sb1.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat))
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr st1 sb1 ⋆ R) m1)
    (hOut : ∀ (jAfter : BitVec 64) (st2 : BwenL0CardStateStruct) (sb2 : L0CardBufs) (m2 : Mem 64),
      L0CardBufsWf P.n P.p 1 sb2 → L0CardPtEq st2 st0 →
      st2.nodesExplored = st1.nodesExplored → st2.poolLen.toNat ≤ 1 →
      st2.cert = st1.cert → st2.minDLo = st1.minDLo →
      PoolWordsFinite P.p st2.poolLen.toNat sb2.poolPHiWs sb2.poolBetaWs →
      sb2.betaCandWs = sb1.betaCandWs → sb2.thetaCandWs = sb1.thetaCandWs →
      sb2.curAssignBs = sb1.curAssignBs → sb2.stackBs = sb1.stackBs →
      (CardFeas (decodeCardMode flags st0.cardK.toNat)
          (fun q : Fin P.p => f64ValRat (sb1.betaCandWs.getD q.val 0#64)) →
        st2.poolLen = 1#64 ∧
        f64ValRat (sb2.poolPHiWs.getD 0 0#64) ≤ f64ValRat st1.cert.P_hi) →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb2
        (decodeAssign P.p sb2.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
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
          (cOk ≠ 0#32 ↔ CardFeas (decodeCardMode flags st0.cardK.toNat) β) →
          True ∧ J (cOk, ()) m1 := fun cOk hcOk => by
        refine ⟨trivial, hJ (cOk, ()) m1 ?_⟩; clear hJ
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJins : ∀ (st2 : BwenL0CardStateStruct) (sb2 : L0CardBufs) (m2 : Mem 64),
                L0CardBufsWf P.n P.p 1 sb2 → L0CardPtEq st2 st0 →
                st2.nodesExplored = st1.nodesExplored → st2.poolLen.toNat ≤ 1 →
                st2.cert = st1.cert → st2.minDLo = st1.minDLo →
                PoolWordsFinite P.p st2.poolLen.toNat sb2.poolPHiWs sb2.poolBetaWs →
                sb2.betaCandWs = sb1.betaCandWs → sb2.thetaCandWs = sb1.thetaCandWs →
                sb2.curAssignBs = sb1.curAssignBs → sb2.stackBs = sb1.stackBs →
                (CardFeas (decodeCardMode flags st0.cardK.toNat) β →
                  st2.poolLen = 1#64 ∧
                  f64ValRat (sb2.poolPHiWs.getD 0 0#64) ≤ f64ValRat st1.cert.P_hi) →
                DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb2
                  (decodeAssign P.p sb2.curAssignBs ::
                    decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) →
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                  (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st2.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sb2.curAssignBs ::
                    decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) →
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr st2 sb2 ⋆ R) m2 →
                J () m2 := fun st2 sb2 m2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm2 =>
              hJ () m2 (by
                sym => fsteps_nogrp; tactic =>
                  exact hOut jVal st2 sb2 m2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm2)
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hCardFeas := hcOk.mp (by assumption)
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
                    unfold L0CardStateMem at hm1Full; rw [hPt1.2.2.1] at hm1Full
                    exact sep_cast hm1Full (by sep_perm)
                  refine head_wp_call
                    (vs := (stPtr, st0.pBetaCand, st1.cert.P_hi, ps.p, st0.poolM, ())) rfl
                    (hPoolInsC (stPtr, st0.pBetaCand, st1.cert.P_hi, ps.p, st0.poolM, ()) m1 _ X
                      ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, sb1.betaCandWs, _, hmInsCall,
                        by rw [hPp]; exact P.hp.1, by rw [hPp]; exact hPpMax, hM1, hPoolLe,
                        hWf1.1, by rw [hPp]; simpa using hWf1.2.1,
                        by rw [hPp]; exact hWf1.2.2.1, by rw [hPp]; exact hPoolFin, hPHiF,
                        fun q => hBetaF ⟨q.val, by rw [← hPp]; exact q.isLt⟩,
                        fun pHiWs2 pBetaWs2 m2 hpHiL2 hpBetaL2 hFin2 hLeP hLeOld hm2 hPost => ?_⟩)
                  let st2 : BwenL0CardStateStruct := { st1 with poolLen := 1#64 }
                  let sb2 : L0CardBufs :=
                    { sb1 with poolPHiWs := pHiWs2, poolBetaWs := pBetaWs2 }
                  have hFin2' : PoolWordsFinite P.p 1 pHiWs2 pBetaWs2 := by
                    rw [← hPp]; exact hFin2
                  have hMin2 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st2 sb2
                      (decodeAssign P.p sb2.curAssignBs ::
                        decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) :=
                    dfsCompPoolMin_insert_m1 hMin1 rfl rfl hLeOld
                  have hInv2 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                      (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs 1) (f64ValRat tol)
                      (decodeAssign P.p sb2.curAssignBs ::
                        decodeStack P.p (bwenAlign8 P.p) sb2.stackBs sp1.toNat) := by
                    have hTr : ∀ pN : Nat, pN = P.p →
                        (let pool0 := decodePool pN sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat
                         let pool' := decodePool pN pHiWs2 pBetaWs2 1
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
                           (st1.poolLen.toNat < 1 ∨
                             (st1.poolLen.toNat = 1 ∧ cand.pHi ≤ pool0.pHi 0)) ∧
                           pool' = poolInsertDistinct 1 pool0 cand)) →
                        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                          (decodePool P.p pHiWs2 pBetaWs2 1) (f64ValRat tol)
                          (decodeAssign P.p sb1.curAssignBs ::
                            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat) := by
                      rintro _ rfl hP2
                      exact pool_inv_of_insert_post (M := 1)
                        (pool0 := decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                        (pool' := decodePool P.p pHiWs2 pBetaWs2 1)
                        (cand := ⟨fun j => f64ValRat (sb1.betaCandWs.getD j.val 0#64),
                          f64ValRat st1.cert.P_hi⟩)
                        (by decide) hInv1
                        (decodePool_len P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat)
                        hBox hCardFeas hObj hP2
                    exact hTr ps.p.toNat hPp hPost
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hJins st2 sb2 m2
                        ⟨hpHiL2, by rw [hPp] at hpBetaL2; simpa using hpBetaL2,
                          hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1, hWf1.2.2.2.2.2.1,
                          hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.1,
                          hWf1.2.2.2.2.2.2.2.2.2⟩
                        hPt1 rfl (by change (1#64 : BitVec 64).toNat ≤ 1; decide)
                        rfl rfl hFin2' rfl rfl rfl rfl
                        (fun _ => ⟨rfl, hLeP⟩) hMin2 hInv2 ?_
                      unfold L0CardStateMem; rw [hPt1.2.2.1]
                      exact sep_cast hm2 (by sep_perm)
              · tactic =>
                  have hNotCard : ¬ CardFeas (decodeCardMode flags st0.cardK.toNat) β := fun hc =>
                    (hcOk.mpr hc) (by assumption)
                  exact hJins st1 sb1 m1 hWf1 hPt1 rfl hPoolLe rfl rfl hPoolFin rfl rfl rfl rfl
                    (fun hc => absurd hc hNotCard) hMin1 hInv1 hm1Full
      clear hJ
      cases exactCard
      · sym =>
          fsteps_nogrp
          tactic =>
            have hEq0 : (flags &&& 1#64) = 0#64 :=
              Classical.byContradiction fun hc => by
                have ht := bne_iff_ne.mpr hc; rw [← hExactDef] at ht; cases ht
            refine (hJcard _ ?_).2
            rw [decodeCardMode_eq_atMost hEq0]; unfold CardFeas; dsimp only [β]
            constructor <;> intro h
            · cases hle : supp.ule st0.cardK
              · simp [hle] at h
              · have := BitVec.le_def.mp (BitVec.ule_iff_le.mp hle); omega
            · have hle : supp.ule st0.cardK = true :=
                BitVec.ule_iff_le.mpr (BitVec.le_def.mpr (by omega))
              simp [hle]
      · sym =>
          fsteps_nogrp
          tactic =>
            have hNe0 : (flags &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hExactDef.symm
            refine (hJcard _ ?_).2
            rw [decodeCardMode_eq_exact hNe0]; unfold CardFeas; dsimp only [β]
            constructor <;> intro h
            · have heq : supp = st0.cardK := Classical.byContradiction fun hne => by
                have hf : (supp == st0.cardK) = false := beq_eq_false_iff_ne.mpr hne
                simp [hf] at h
              rw [← hSuppAll, heq]
            · have heq : supp = st0.cardK := BitVec.eq_of_toNat_eq (by omega)
              simp [heq]

/-! ## 2. Step C + Step D for Complete Leaves (`u = 0`) & Internal Nodes (`u > 0`) -/

/-- Generic complete-leaf Step C completeness WP (`M = 1`, `<= std3`): parameterized by arbitrary
primal-upper call discharge (`hPrimalCall`) and Step D leaf closure (`hStepD`), shared verbatim
between S3-B strong-convexity completeness and CR-3 relaxed completeness! -/
public theorem dfs_comp_stepC_leaf_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV jVal k1Val uVal sp1 : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {lam0Ws : List (BitVec 64)} {st0 stP : BwenL0CardStateStruct}
    {sbP : L0CardBufs} {R : Mem 64 → Prop} {mP : Mem 64}
    {PrimalPost : Rat → Prop}
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hVal : ValidatedProb ps pb P) (hM1 : st0.poolM = 1#64)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hPrF : pruned = false) (hu0 : uVal = 0#64)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p sbP.curAssignBs j ≠ .undec)
    (hk1LeK : nodeFixed1Count (decodeAssign P.p sbP.curAssignBs) ≤ st0.cardK.toNat)
    (hExK : exactCard = true → nodeFixed1Count (decodeAssign P.p sbP.curAssignBs) = st0.cardK.toNat)
    (hWfP : L0CardBufsWf P.n P.p 1 sbP) (hPtP : L0CardPtEq stP st0)
    (hPoolLe : stP.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stP.poolLen.toNat sbP.poolPHiWs sbP.poolBetaWs)
    (hMinP : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stP sbP
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hInvP : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbP.poolPHiWs sbP.poolBetaWs stP.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hBetaF : ∀ q : Fin P.p, f64IsFinite (sbP.betaCandWs.getD q.val 0#64) = true)
    (hβ'Box : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p sbP.curAssignBs)).BoxFeas
      (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)))
    (hExNz : exactCard = true → ∀ j : Fin P.p, decodeAssign P.p sbP.curAssignBs j = .fixed1 →
      f64ValRat (sbP.betaCandWs.getD j.val 0#64) ≠ 0)
    (hPrimalCall : ∀ (Q' : Post [.bool]) (R' : Mem 64 → Prop),
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
        (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 st0.pBetaCand sbP.betaCandWs ⋆ array64 st0.pWork2n sbP.w2nWs ⋆
        BwenCertOutMem stPtr stP.cert ⋆ R') mP →
      (∀ (w2n1 : List (BitVec 64)) (cert1 : BwenCertOutStruct) (m1 : Mem 64),
        w2n1.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 st0.pBetaCand sbP.betaCandWs ⋆ array64 st0.pWork2n w2n1 ⋆
          BwenCertOutMem stPtr cert1 ⋆ R') m1 →
        f64IsFinite cert1.P_hi = true →
        P.BoxFeas (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) →
        unifiedL0Obj P lam0 (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) ≤
          f64ValRat cert1.P_hi →
        PrimalPost (f64ValRat cert1.P_hi) →
        f64ValRat cert1.P_hi ≤ pow2Z 890 →
        Q' (true, ()) m1) →
      Γ "bwen_l0_card_primal_upper" [i64, i64, i64, i64, i64] [.bool]
        (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP Q' X)
    (hStepD : ∀ (jAfter : BitVec 64) (stC : BwenL0CardStateStruct) (sbC : L0CardBufs) (mC : Mem 64),
      L0CardBufsWf P.n P.p 1 sbC → L0CardPtEq stC st0 →
      stC.nodesExplored = stP.nodesExplored → stC.poolLen = 1#64 →
      PoolWordsFinite P.p 1 sbC.poolPHiWs sbC.poolBetaWs →
      stC.minDLo = stP.minDLo →
      sbC.betaCandWs = sbP.betaCandWs → sbC.thetaCandWs = sbP.thetaCandWs →
      sbC.curAssignBs = sbP.curAssignBs → sbC.stackBs = sbP.stackBs →
      f64ValRat (sbC.poolPHiWs.getD 0 0#64) ≤ f64ValRat stC.cert.P_hi →
      PrimalPost (f64ValRat stC.cert.P_hi) →
      f64ValRat stC.cert.P_hi ≤ pow2Z 890 →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
        (decodeAssign P.p sbC.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stC sbC ⋆ R) mC →
      wp Γ Q X (dfsStepDSub probPtr lam0Ptr stPtr tol ps.p st0.cardK st0.poolM screenOn
        k1Val 0#64 false (Jcd, ()) jAfter) mC)
    (hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stP sbP ⋆ R) mP) :
    wp Γ Q X (dfsStepCSub probPtr lam0Ptr stPtr tol pBV kBV mBV exactCard screenOn
      jVal k1Val uVal pruned (Jcd, ())) mP := by
  subst hpBV hkBV hmBV hPrF hu0
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let β : RVec P.p := fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)
  let a := decodeAssign P.p sbP.curAssignBs
  have hBBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β := fun q => by
    have hq := hβ'Box q
    dsimp only [BwenProblem.BoxFeas, leafBwenProb, cardToL0Prob] at hq
    by_cases hf0 : a q = .fixed0
    · dsimp only [a] at hf0; simp only [hf0, ↓reduceIte] at hq
      have hz : β q = 0 := by dsimp only [β]; grind
      rw [hz]; have ⟨h1, h2, _⟩ := hl0.2.2.2 q
      rw [hlo q] at h1; rw [hhi q] at h2; exact ⟨h1, h2⟩
    · dsimp only [a] at hf0; simp only [hf0, ↓reduceIte] at hq; exact hq
  have hβCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β := by
    have hZ0 : ∀ q : Fin P.p, a q = .fixed0 → β q = 0 := fun q hf0 => by
      have hq := hβ'Box q
      dsimp only [BwenProblem.BoxFeas, leafBwenProb, cardToL0Prob] at hq
      dsimp only [a] at hf0; simp only [hf0, ↓reduceIte] at hq; dsimp only [β]; grind
    have hSuppLe : supportCount β ≤ nodeFixed1Count a := by
      unfold supportCount nodeFixed1Count
      have hle : ∀ l : List (Fin P.p), ∀ acc1 acc2 : Nat, acc1 ≤ acc2 →
          l.foldl (fun acc q => if (if β q = 0 then false else true) then acc + 1 else acc) acc1 ≤
          l.foldl (fun acc q => if (a q == .fixed1) then acc + 1 else acc) acc2 := fun l => by
        induction l with
        | nil => intro _ _ h; exact h
        | cons x xs ih =>
          intro acc1 acc2 h; simp only [List.foldl_cons]
          cases hax : a x with
          | fixed0 =>
            have hz := hZ0 x hax
            have h1 : (if β x = 0 then false else true) = false := by simp [hz]
            have h2 : (NodeState.fixed0 == NodeState.fixed1) = false := rfl
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ h
          | fixed1 =>
            have h2 : (NodeState.fixed1 == NodeState.fixed1) = true := rfl
            simp only [h2, ↓reduceIte]
            by_cases hbx : β x = 0
            · have h1 : (if β x = 0 then false else true) = false := by simp [hbx]
              simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ (by omega)
            · have h1 : (if β x = 0 then false else true) = true := by simp [hbx]
              simp only [h1, ↓reduceIte]; exact ih _ _ (by omega)
          | undec => exact absurd hax (hLeaf x)
      exact hle (List.finRange P.p) 0 0 (Nat.le_refl 0)
    cases hEx : exactCard
    · have hEq0 : (flags &&& 1#64) = 0#64 :=
        Classical.byContradiction fun hc => by
          have ht := bne_iff_ne.mpr hc; rw [← hExactDef, hEx] at ht; cases ht
      rw [decodeCardMode_eq_atMost hEq0]; unfold CardFeas; dsimp only [a] at hSuppLe; omega
    · have hNe0 : (flags &&& 1#64) ≠ 0#64 := bne_iff_ne.mp (hExactDef.symm.trans hEx)
      rw [decodeCardMode_eq_exact hNe0]; unfold CardFeas
      have hSuppEq : supportCount β = nodeFixed1Count a := by
        unfold supportCount nodeFixed1Count
        refine finCount_congr fun q => ?_
        cases haq : a q with
        | fixed0 => have hz := hZ0 q haq; simp [hz]
        | fixed1 =>
          have hnz := hExNz hEx q haq
          dsimp only [β]; simp only [hnz, ↓reduceIte, beq_self_eq_true]
        | undec => exact absurd haq (hLeaf q)
      rw [hSuppEq, hExK hEx]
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
          L0CardBufsWf P.n P.p 1 sbC → L0CardPtEq stC st0 →
          stC.nodesExplored = stP.nodesExplored → stC.poolLen = 1#64 →
          PoolWordsFinite P.p 1 sbC.poolPHiWs sbC.poolBetaWs →
          stC.minDLo = stP.minDLo →
          sbC.betaCandWs = sbP.betaCandWs → sbC.thetaCandWs = sbP.thetaCandWs →
          sbC.curAssignBs = sbP.curAssignBs → sbC.stackBs = sbP.stackBs →
          f64ValRat (sbC.poolPHiWs.getD 0 0#64) ≤ f64ValRat stC.cert.P_hi →
          PrimalPost (f64ValRat stC.cert.P_hi) →
          f64ValRat stC.cert.P_hi ≤ pow2Z 890 →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
            (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
            (decodeAssign P.p sbC.curAssignBs ::
              decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stC sbC ⋆ R) mC →
          J (jAfter, ()) mC :=
        fun jAfter stC sbC mC hWfC hPtC hNodC hLen1 hFinC hMinEq hBe hTh hCur hStk
          hU1 hPub hP890 hInvC hmC => by
        refine hJ (jAfter, ()) mC ?_; clear hJ
        fsplit_wp (hStepD jAfter stC sbC mC hWfC hPtC hNodC hLen1 hFinC hMinEq hBe hTh hCur hStk
          hU1 hPub hP890 hInvC hmC)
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
            exact sep_cast h1 (by sep_perm)
          refine head_wp_call
            (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
            (hPrimalCall _ _ hBBox hmPrCall
              fun w2n1 cert1 m1 hw2nL hm1 hPHiF hBoxP hObjLo hObjHi hP890 => ?_)
          let st1 : BwenL0CardStateStruct := { stP with cert := cert1 }
          let sb1 : L0CardBufs := { sbP with w2nWs := w2n1 }
          have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
            ⟨hWfP.1, hWfP.2.1, hWfP.2.2.1, hWfP.2.2.2.1, hWfP.2.2.2.2.1, hw2nL,
              hWfP.2.2.2.2.2.2.1, hWfP.2.2.2.2.2.2.2.1, hWfP.2.2.2.2.2.2.2.2.1,
              hWfP.2.2.2.2.2.2.2.2.2⟩
          have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
            unfold L0CardStateMem; rw [cardStateMem_split_cert]
            obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtP
            rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtP.2.2.2.2.2.2.2.2.2.2.1,
              hPtP.2.2.2.2.2.2.2.2.2.2.2]
            exact sep_cast hm1 (by sep_perm)
          clear hm1 hmPExp hmPrCall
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
                (fun Js hJs => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, rfl⟩)
                (fun Js (j, supp, ()) ⟨hjLe, hsupp⟩ ihS => ?_)
              sym =>
                fsteps_nogrp
                · fstep
                  ftactic =>
                    have hjLt : j.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                    have hsuppLe : supp.toNat ≤ j.toNat := by
                      rw [hsupp]; exact prefixCount_le _ _ hjLe
                    have hJsupp : ∀ sn : BitVec 64,
                        sn.toNat =
                          prefixCount (fun q => if β q = 0 then false else true) (j.toNat + 1) →
                        J (sn, ()) m1 := fun sn hsn =>
                      hJ (sn, ()) m1 (by
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hj1]; omega
                          · tactic => rw [hj1]; exact ⟨by omega, hsn⟩)
                    clear hJ
                    have hbG := getElem_eq_getD sb1.betaCandWs 0#64
                      (show j.toNat < sb1.betaCandWs.length by omega) rfl
                    have hbFin := hBetaF ⟨j.toNat, hjLt⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 :=
                            (fcmpLeaf_ne_zero_iff hbFin).mp (by rw [← hbG]; assumption)
                          have hs1 := bv64_add1_toNat supp (by unfold l0CardMaxP at hPpMax; omega)
                          rw [hs1, hsupp, prefixCount_succ _ hjLt]; simp [hnz]
                      · tactic =>
                          have heqF : fcmpLeaf .ne .d (sb1.betaCandWs.getD j.toNat 0#64) 0#64 =
                              false := by rw [← hbG]; assumption
                          have hz : β ⟨j.toNat, hjLt⟩ = 0 := Classical.byContradiction fun hnz =>
                            Bool.noConfusion
                              (((fcmpLeaf_ne_zero_iff hbFin).mpr hnz).symm.trans heqF)
                          rw [hsupp, prefixCount_succ _ hjLt]; simp [hz]
                · ftactic =>
                    have hjEqP : j.toNat = P.p := by omega
                    have hSuppAll : supp.toNat = supportCount β := by
                      rw [hsupp, hjEqP, prefixCount_full]; rfl
                    have hCall := dfs_comp_pool_ins_m1_wp (Q := Q) (X := X) (st1 := st1)
                      (sb1 := sb1) (jVal := j) hPoolInsC hVal hl0 hM1 rfl rfl rfl hExactDef
                      hWf1 hPtP hPoolLe hPoolFin hPHiF hBetaF hBoxP hObjLo hSuppAll hMinP hInvP
                      hm1Full
                      (fun jA st2 sb2 m2 h1 h2 h3 _ h5 h6 h7 h8 h9 h10 h11 h12 _ h14 hm2 => by
                        obtain ⟨hLen2, hU1Le⟩ := h12 hβCard
                        have hLen2N : st2.poolLen.toNat = 1 := by rw [hLen2]; rfl
                        rw [hLen2N] at h7 h14
                        exact hJstepC jA st2 sb2 m2 h1 h2 h3 hLen2 h7 h6 h8 h9 h10 h11
                          (by rw [h5]; exact hU1Le) (by rw [h5]; exact hObjHi)
                          (by rw [h5]; exact hP890) h14 hm2)
                    fsplit_wp hCall

private theorem dfs_comp_stepC_leaf_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV jVal k1Val uVal sp1 : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 stP : BwenL0CardStateStruct}
    {sbP : L0CardBufs} {R : Mem 64 → Prop} {mP : Mem 64} {sweeps : Nat} {β_ccd : RVec P.p}
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hSweeps : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ sweeps)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hPrF : pruned = false) (hu0 : uVal = 0#64)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p sbP.curAssignBs j ≠ .undec)
    (hk1LeK : nodeFixed1Count (decodeAssign P.p sbP.curAssignBs) ≤ st0.cardK.toNat)
    (hExK : exactCard = true → nodeFixed1Count (decodeAssign P.p sbP.curAssignBs) = st0.cardK.toNat)
    (hWfP : L0CardBufsWf P.n P.p 1 sbP) (hPtP : L0CardPtEq stP st0)
    (hPoolLe : stP.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stP.poolLen.toNat sbP.poolPHiWs sbP.poolBetaWs)
    (hMinP : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stP sbP
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hInvP : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbP.poolPHiWs sbP.poolBetaWs stP.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hBetaF : ∀ q : Fin P.p, f64IsFinite (sbP.betaCandWs.getD q.val 0#64) = true)
    (hThetaF : ∀ i : Fin P.n, f64IsFinite (sbP.thetaCandWs.getD i.val 0#64) = true)
    (hβ'Box : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p sbP.curAssignBs)).BoxFeas
      (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)))
    (hExNz : exactCard = true → ∀ j : Fin P.p, decodeAssign P.p sbP.curAssignBs j = .fixed1 →
      f64ValRat (sbP.betaCandWs.getD j.val 0#64) ≠ 0)
    (hβccdBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p sbP.curAssignBs)).BoxFeas β_ccd)
    (hθClose : ∀ i : Fin P.n,
      (f64ValRat (sbP.thetaCandWs.getD i.val 0#64) -
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbP.curAssignBs)).res β_ccd i).abs ≤ l0LeafDeltaR0 Rg)
    (hCcdOrStop :
      (∀ γ : RVec P.p,
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbP.curAssignBs)).BoxFeas γ →
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbP.curAssignBs)).obj β_ccd -
          (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
            (decodeAssign P.p sbP.curAssignBs)).obj γ ≤
          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) sweeps * l0LeafH0 Rg +
            l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p sbP.curAssignBs)).obj β_ccd -
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbP.curAssignBs)).dualObj
          ((leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
            (decodeAssign P.p sbP.curAssignBs)).res β_ccd) ≤
        l0CardLeafStopGapEff Rg)
    (hNudge :
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p sbP.curAssignBs)).obj
        (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p sbP.curAssignBs)).obj β_ccd ≤
      if exactCard then (3 / 8) * f64ValRat tol + l0CardNudgeErr Rg else 0)
    (hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stP sbP ⋆ R) mP)
    (hOut : ∀ (jOut : BitVec 64) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stP.nodesExplored → stA.poolLen = 1#64 →
      f64IsFinite stA.minDLo = true →
      PoolWordsFinite P.p 1 sbA.poolPHiWs sbA.poolBetaWs →
      sbA.stackBs = sbP.stackBs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs 1) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jcd (jOut, true, ()) mA) :
    wp Γ Q X (dfsStepCSub probPtr lam0Ptr stPtr tol pBV kBV mBV exactCard screenOn
      jVal k1Val uVal pruned (Jcd, ())) mP :=
  dfs_comp_stepC_leaf_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
    (PrimalPost := fun pHi =>
      pHi ≤ unifiedL0Obj P lam0 (fun q => f64ValRat (sbP.betaCandWs.getD q.val 0#64)) +
        l0CardPrimalFpErr Rg M_lam0)
    hPoolInsC hVal hM1 hpBV hkBV hmBV hExactDef hPrF hu0 hLeaf hk1LeK hExK
    hWfP hPtP hPoolLe hPoolFin hMinP hInvP hBetaF hβ'Box hExNz
    (fun Q' R' hBBox hmCall hPost =>
      hPrimalC (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP Q' X
        ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
          lam0Ws, sbP.betaCandWs, sbP.w2nWs, stP.cert, R', hmCall,
          hVal, hl0, hReg, hlamLen, hWfP.2.2.1, hWfP.2.2.2.2.2.1, hlamVal, hBetaF, hBBox, hPost⟩)
    (fun jAfter stC sbC mC hWfC hPtC hNodC hLen1 hFinC hMinEq hBe hTh hCur hStk
        hU1 hPub hP890 hInvC hmC =>
      dfs_comp_stepD_leaf_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
        (Rg := Rg) (M_lam0 := M_lam0) (exactCard := exactCard) (sweeps := sweeps) (β_ccd := β_ccd)
        hSubHiC hConjC hDualLeafC hVal hReg hM1 hkLeP hlamLen hlamVal htolF hFloor hSweeps
        rfl rfl rfl rfl rfl (by rw [hCur]; exact hLeaf) (by rw [hCur]; exact hk1LeK)
        hWfC hPtC hLen1 hFinC (hMinEq ▸ hMinP.1) hInvC
        (by rw [hTh]; exact hThetaF) (by rw [hCur, hBe]; exact hβ'Box)
        (by rw [hCur]; exact hβccdBox) (by rw [hCur, hTh]; exact hθClose)
        (by rw [hCur]; exact hCcdOrStop) (by rw [hCur, hBe]; exact hNudge)
        hU1 (by rw [hBe]; exact hPub) hP890 hmC
        (fun jOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
          hOut jOut stA sbA mA h1 h2 (h3.trans hNodC) h4 h5
            (by rw [h6, h7]; exact hFinC) (h8.trans hStk) h9 hmA))
    hmPFull

private theorem dfs_comp_stepC_int_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV jVal k1Val uVal sp1 : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stP : BwenL0CardStateStruct}
    {sbP : L0CardBufs} {R : Mem 64 → Prop} {mP : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hPrF : pruned = false) (huPos : 0 < uVal.toNat)
    (hWfP : L0CardBufsWf P.n P.p 1 sbP) (hPtP : L0CardPtEq stP st0)
    (hPoolLe : stP.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stP.poolLen.toNat sbP.poolPHiWs sbP.poolBetaWs)
    (hMinP : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stP sbP
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hInvP : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbP.poolPHiWs sbP.poolBetaWs stP.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbP.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbP.stackBs sp1.toNat))
    (hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stP sbP ⋆ R) mP)
    (hOut : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
      (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stP.nodesExplored → stA.poolLen.toNat ≤ 1 →
      PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs →
      sbA.stackBs = sbP.stackBs →
      (prOut = true →
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        (∀ q : Fin P.p, decodeAssign P.p sbP.curAssignBs q = .fixed0 →
          decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
        (∀ q : Fin P.p, decodeAssign P.p sbP.curAssignBs q = .fixed1 →
          decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
          (decodeAssign P.p sbA.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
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
          L0CardBufsWf P.n P.p 1 sbC → L0CardPtEq stC st0 →
          stC.nodesExplored = stP.nodesExplored → stC.poolLen.toNat ≤ 1 →
          PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs →
          sbC.curAssignBs = sbP.curAssignBs → sbC.stackBs = sbP.stackBs →
          DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stC sbC
            (decodeAssign P.p sbC.curAssignBs ::
              decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
            (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat) (f64ValRat tol)
            (decodeAssign P.p sbC.curAssignBs ::
              decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stC sbC ⋆ R) mC →
          J (jAfter, ()) mC :=
        fun jAfter stC sbC mC hWfC hPtC hNodC hLenC hFinC hCurC hStkC hMinC hInvC hmC => by
        refine hJ (jAfter, ()) mC ?_; clear hJ
        fsplit_wp (dfs_comp_stepD_internal_wp hSubHi hConj hSelMu hDual hScreen hVal hL0Val
          hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl huPos hWfC hPtC hLenC hFinC
          hMinC hInvC hmC (fun jOut prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
            hOut jOut prOut stA sbA mA h1 h2 (h3.trans hNodC) (by rw [h4]; exact hLenC)
              (by rw [h4, h5, h6]; exact hFinC) (h7.trans hStkC) h8
              (fun hf => by
                obtain ⟨s0, s1, m0, i0⟩ := h9 hf
                exact ⟨fun q hq => s0 q (by rw [hCurC]; exact hq),
                  fun q hq => s1 q (by rw [hCurC]; exact hq), m0, i0⟩) hmA))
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
            exact sep_cast h1 (by sep_perm)
          refine head_wp_call
            (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
            (hPrimal (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP _ X
              ⟨ps, pb, P, lam0, lam0Ws, sbP.betaCandWs, sbP.w2nWs, stP.cert, _, hmPrCall,
                hVal, hL0Val, hlamLen, hWfP.2.2.1, hWfP.2.2.2.2.2.1, hlamVal,
                fun okPr w2n1 cert1 m1 hw2nL hm1 hokPr => ?_⟩)
          let st1 : BwenL0CardStateStruct := { stP with cert := cert1 }
          let sb1 : L0CardBufs := { sbP with w2nWs := w2n1 }
          have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
            ⟨hWfP.1, hWfP.2.1, hWfP.2.2.1, hWfP.2.2.2.1, hWfP.2.2.2.2.1, hw2nL,
              hWfP.2.2.2.2.2.2.1, hWfP.2.2.2.2.2.2.2.1, hWfP.2.2.2.2.2.2.2.2.1,
              hWfP.2.2.2.2.2.2.2.2.2⟩
          have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
            unfold L0CardStateMem; rw [cardStateMem_split_cert]
            obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtP
            rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtP.2.2.2.2.2.2.2.2.2.2.1,
              hPtP.2.2.2.2.2.2.2.2.2.2.2]
            exact sep_cast hm1 (by sep_perm)
          clear hm1 hmPExp hmPrCall
          cases okPr
          · sym =>
              fsteps_nogrp
              tactic =>
                exact hJstepC jVal st1 sb1 m1 hWf1 hPtP rfl hPoolLe hPoolFin rfl rfl
                  hMinP hInvP hm1Full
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
                  (fun Js hJs => by sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, rfl⟩)
                  (fun Js (j, supp, ()) ⟨hjLe, hsupp⟩ ihS => ?_)
                sym =>
                  fsteps_nogrp
                  · fstep
                    ftactic =>
                      have hjLt : j.toNat < P.p := by omega
                      have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                      have hsuppLe : supp.toNat ≤ j.toNat := by
                        rw [hsupp]; exact prefixCount_le _ _ hjLe
                      have hJsupp : ∀ sn : BitVec 64,
                          sn.toNat =
                            prefixCount (fun q => if β q = 0 then false else true) (j.toNat + 1) →
                          J (sn, ()) m1 := fun sn hsn =>
                        hJ (sn, ()) m1 (by
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [hj1]; omega
                            · tactic => rw [hj1]; exact ⟨by omega, hsn⟩)
                      clear hJ
                      have hbG := getElem_eq_getD sb1.betaCandWs 0#64
                        (show j.toNat < sb1.betaCandWs.length by omega) rfl
                      have hbFin := hBetaF ⟨j.toNat, hjLt⟩
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 :=
                              (fcmpLeaf_ne_zero_iff hbFin).mp (by rw [← hbG]; assumption)
                            have hs1 := bv64_add1_toNat supp (by unfold l0CardMaxP at hPpMax; omega)
                            rw [hs1, hsupp, prefixCount_succ _ hjLt]; simp [hnz]
                        · tactic =>
                            have heqF : fcmpLeaf .ne .d (sb1.betaCandWs.getD j.toNat 0#64) 0#64 =
                                false := by rw [← hbG]; assumption
                            have hz : β ⟨j.toNat, hjLt⟩ = 0 := Classical.byContradiction fun hnz =>
                              Bool.noConfusion
                                (((fcmpLeaf_ne_zero_iff hbFin).mpr hnz).symm.trans heqF)
                            rw [hsupp, prefixCount_succ _ hjLt]; simp [hz]
                  · ftactic =>
                      have hjEqP : j.toNat = P.p := by omega
                      have hSuppAll : supp.toNat = supportCount β := by
                        rw [hsupp, hjEqP, prefixCount_full]; rfl
                      have hCall := dfs_comp_pool_ins_m1_wp (Q := Q) (X := X) (st1 := st1)
                        (sb1 := sb1) (jVal := j) hPoolInsC hVal hL0Val hM1 rfl rfl rfl hExactDef
                        hWf1 hPtP hPoolLe hPoolFin hPHiF hBetaF hBox hObj hSuppAll hMinP hInvP
                        hm1Full
                        (fun jA st2 sb2 m2 h1 h2 h3 h4 _ _ h7 _ _ h10 h11 _ h13 h14 hm2 =>
                          hJstepC jA st2 sb2 m2 h1 h2 h3 h4 h7 h10 h11 h13 h14 hm2)
                      fsplit_wp hCall

/-! ## 3. Master Step CD Completeness Dispatcher (`dfs_comp_stepCD_wp`) -/

/-- Abstract complete-leaf closure obligation (`u = 0`) for `dfs_comp_stepCD_gen_wp` (`M = 1`):
shared verbatim between S3-B strong-convexity completeness and CR-3 relaxed completeness! -/
@[expose] public def DfsLeafCloser (Γ : Env) (probPtr lam0Ptr stPtr tol flags leafIters : BitVec 64)
    (exactCard screenOn : Bool) (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
    (lam0 : RVec P.p) (loVal hiVal : RVec P.p) (lam0Ws : List (BitVec 64))
    (st0 : BwenL0CardStateStruct) (R : Mem 64 → Prop) : Prop :=
  ∀ (Q : Post [.bool]) (X : XPost) (sp1 jVal k1Val : BitVec 64) (Jcd : Cont [i64, .bool])
    (stN : BwenL0CardStateStruct) (sbN : L0CardBufs) (mN : Mem 64),
    L0CardBufsWf P.n P.p 1 sbN → L0CardPtEq stN st0 →
    stN.poolLen.toNat ≤ 1 →
    PoolWordsFinite P.p stN.poolLen.toNat sbN.poolPHiWs sbN.poolBetaWs →
    (∀ j : Fin P.p, decodeAssign P.p sbN.curAssignBs j ≠ .undec) →
    nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) ≤ st0.cardK.toNat →
    (∀ q : Fin P.p, decodeAssign P.p sbN.curAssignBs q = .fixed1 → ¬(loVal q = 0 ∧ hiVal q = 0)) →
    (exactCard = true → nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) = st0.cardK.toNat) →
    DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
      (decodeAssign P.p sbN.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) →
    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbN.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) →
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN →
    (∀ (jOut : BitVec 64) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stN.nodesExplored → stA.poolLen = 1#64 →
      f64IsFinite stA.minDLo = true →
      PoolWordsFinite P.p 1 sbA.poolPHiWs sbA.poolBetaWs →
      sbA.stackBs = sbN.stackBs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs 1) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jcd (jOut, true, ()) mA) →
    ∃ (PropPost : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop),
      (∀ (Q' : Post []) (R' : Mem 64 → Prop),
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stN ⋆
          array64 stN.pBetaCand sbN.betaCandWs ⋆ array64 stN.pThetaCand sbN.thetaCandWs ⋆
          array64 stN.pRCand sbN.rCandWs ⋆ array (t := i8) stN.pCurAssign sbN.curAssignBs ⋆ R') mN →
        (∀ (bC1 tC1 rC1 : List (BitVec 64)) (mP : Mem 64),
          bC1.length = P.p → tC1.length = P.n → rC1.length = P.n →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stN ⋆
            array64 stN.pBetaCand bC1 ⋆ array64 stN.pThetaCand tC1 ⋆
            array64 stN.pRCand rC1 ⋆ array (t := i8) stN.pCurAssign sbN.curAssignBs ⋆ R') mP →
          PropPost bC1 tC1 rC1 → Q' () mP) →
        Γ "bwen_l0_card_node_propose" [i64, i64, i64, i64, i64, f64] []
          (probPtr, lam0Ptr, stPtr, 0#64, leafIters, tol, ()) mN Q' X) ∧
      (∀ (bC1 tC1 rC1 : List (BitVec 64)) (mP : Mem 64),
        bC1.length = P.p → tC1.length = P.n → rC1.length = P.n →
        PropPost bC1 tC1 rC1 →
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stN
            { sbN with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 } ⋆ R) mP →
        wp Γ Q X (dfsStepCSub probPtr lam0Ptr stPtr tol ps.p st0.cardK st0.poolM exactCard screenOn
          jVal k1Val 0#64 false (Jcd, ())) mP)

/-- Generic completeness Step CD WP (`M = 1`, `<= std3`): parameterized by `{budgetCap : Nat}`
and `hLeafClose : DfsLeafCloser ...` (shared verbatim by S3-B & CR-3!). -/
public theorem dfs_comp_stepCD_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 jVal k1Val uVal : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {aOrig : Fin P.p → NodeState} {R : Mem 64 → Prop} {mN : Mem 64}
    {budgetCap : Nat}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConj : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjSpec)
    (hSelMu : Γ.Has "bwen_l0_card_select_mu" bwenL0CardSelectMuSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeSpec)
    (hLeafClose : DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags leafIters exactCard screenOn
      ps pb P lam0 loVal hiVal lam0Ws st0 R)
    (hVal : ValidatedProb ps pb P)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hDepthS : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN.stackBs) sp1.toNat)
    (hBudgOrig : stN.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (aOrig :: decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ≤
      budgetCap + 1)
    (hWfN : L0CardBufsWf P.n P.p 1 sbN) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbN.poolPHiWs sbN.poolBetaWs)
    (hPrInv : pruned = true →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
        (decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hUnInv : pruned = false →
      uVal.toNat = nodeUndecCount (decodeAssign P.p sbN.curAssignBs) ∧
      nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) ≤ st0.cardK.toNat ∧
      (∀ q : Fin P.p, decodeAssign P.p sbN.curAssignBs q = .fixed1 →
        ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
      (uVal = 0#64 → exactCard = true →
        nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) = st0.cardK.toNat) ∧
      (0 < uVal.toNat →
        decodeAssign P.p sbN.curAssignBs = aOrig ∧
        undecCount aOrig + sp1.toNat ≤ P.p ∧
        1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat) ∧
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
      (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
      stN'.nodesExplored = stN.nodesExplored → L0CardPtEq stN' st0 →
      stN'.poolLen.toNat ≤ 1 →
      PoolWordsFinite P.p stN'.poolLen.toNat sbN'.poolPHiWs sbN'.poolBetaWs →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        budgetCap →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN' sbN'
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stN'.poolLen.toNat) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsStepCDSub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 jVal k1Val uVal pruned) mN := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  have hBudgPr : stN.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeStack P.p stride sbN.stackBs sp1.toNat) ≤
      budgetCap := by
    have hpot := cardStackPotential_prune_le st0.cardK.toNat aOrig
      (decodeStack P.p stride sbN.stackBs sp1.toNat)
    dsimp only [stride] at hpot ⊢; omega
  unfold dfsStepCDSub
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJcd : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
          (sbA : L0CardBufs) (mA : Mem 64),
          L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
          stA.nodesExplored = stN.nodesExplored → stA.poolLen.toNat ≤ 1 →
          PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs →
          sbA.stackBs = sbN.stackBs →
          (prOut = true →
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
              (decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
              (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
          (prOut = false →
            (uVal == 0#64) = false ∧
            undecCount aOrig + sp1.toNat ≤ P.p ∧
            1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat ∧
            (∀ q : Fin P.p, aOrig q = .fixed0 → decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
            (∀ q : Fin P.p, aOrig q = .fixed1 → decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
              (decodeAssign P.p sbA.curAssignBs ::
                decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
              (decodeAssign P.p sbA.curAssignBs ::
                decodeStack P.p stride sbA.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbA ⋆ R) mA →
          J (jOut, prOut, ()) mA :=
        fun jOut prOut stA sbA mA hWfA hPtA hNodA hLenA hFinA hStkA hPrA hUnA hmA => by
        refine hJ (jOut, prOut, ()) mA ?_; clear hJ
        fsplit_wp (dfs_comp_stepE_wp (aOrig := aOrig) (budgetCap := budgetCap) hVal hl0
          rfl rfl rfl rfl hExactDef hsp1Le hWfA hPtA
          (fun hpt => let ⟨m0, i0⟩ := hPrA hpt
            ⟨by rw [hStkA]; exact hDepthS, by rw [hNodA, hStkA]; exact hBudgPr, m0, i0⟩)
          (fun hpf => let ⟨wl, hd, hu, hk, s0, s1, m0, i0⟩ := hUnA hpf
            ⟨wl, by rw [hStkA]; exact hDepthS, hd, hu, hk, s0, s1,
              by rw [hNodA, hStkA]; exact hBudgOrig, m0, i0⟩)
          hmA (fun jN spN sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 hmN' =>
            hLoopBack jN spN stA sbN' mN' h1 h2 hNodA hPtA hLenA
              (by rw [h3, h4]; exact hFinA) h5 h6 h7 h8 hmN'))
      clear hJ
      cases pruned
      · obtain ⟨huCnt, hk1LeK, hNoZc, hExK, hIntInfo, hMinOpen, hInvOpen⟩ := hUnInv rfl
        have hmPropCall :
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stN ⋆
              array64 stN.pBetaCand sbN.betaCandWs ⋆ array64 stN.pThetaCand sbN.thetaCandWs ⋆
              array64 stN.pRCand sbN.rCandWs ⋆ array (t := i8) stN.pCurAssign sbN.curAssignBs ⋆
              (array64 stN.pPoolPHi sbN.poolPHiWs ⋆ array64 stN.pPoolBeta sbN.poolBetaWs ⋆
                array64 stN.pWork2n sbN.w2nWs ⋆ array64 stN.pCjBuf sbN.cjWs ⋆
                array64 stN.pGBuf sbN.gWs ⋆
                array (t := i8) stN.pStackBuf sbN.stackBs ⋆ R)) mN := by
          unfold L0CardStateMem at hmNFull; exact sep_cast hmNFull (by sep_perm)
        by_cases hu0 : uVal = 0#64
        · have hLeaf : ∀ j : Fin P.p, decodeAssign P.p sbN.curAssignBs j ≠ .undec :=
            nodeUndecCount_zero_imp (by rw [← huCnt, hu0]; rfl)
          subst hu0
          obtain ⟨PropPost, hPropCall, hStepCCall⟩ :=
            hLeafClose Q X sp1 jVal k1Val J stN sbN mN hWfN hPtN hPoolLe hPoolFin hLeaf
              hk1LeK hNoZc (hExK rfl) hMinOpen hInvOpen hmNFull
              (fun jOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 hmA =>
                have hLen1N : stA.poolLen.toNat = 1 := by rw [h4]; rfl
                hJcd jOut true stA sbA mA h1 h2 h3 (by omega) (by rw [hLen1N]; exact h6) h7
                  (fun _ => ⟨dfsCompPoolMin_prune_finite h4 h5, by rw [hLen1N]; exact h8⟩)
                  (fun h => nomatch h) hmA)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call
                (vs := (probPtr, lam0Ptr, stPtr, 0#64, leafIters, tol, ())) rfl
                (hPropCall _ _ hmPropCall fun bC1 tC1 rC1 mP hbCL htCL hrCL hmP hPP => ?_)
              let sbP : L0CardBufs :=
                { sbN with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
              have hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr stN sbP ⋆ R) mP := by
                unfold L0CardStateMem; exact sep_cast hmP (by sep_perm)
              clear hmP hmNFull hmPropCall
              fsplit_wp (hStepCCall bC1 tC1 rC1 mP hbCL htCL hrCL hPP hmPFull)
        · have huPos : 0 < uVal.toNat :=
            Classical.byContradiction fun h0 =>
              hu0 (BitVec.eq_of_toNat_eq (by change uVal.toNat = 0; omega))
          have hwlF : (uVal == 0#64) = false := beq_eq_false_iff_ne.mpr hu0
          obtain ⟨hCurOrig, hDepthA, huOrig, hkOrig⟩ := hIntInfo huPos
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call
                (vs := (probPtr, lam0Ptr, stPtr, uVal, leafIters, tol, ())) rfl
                (hPropose (probPtr, lam0Ptr, stPtr, uVal, leafIters, tol, ()) mN _ X
                  ⟨ps, pb, P, lam0, lam0Ws, sbN.betaCandWs, sbN.thetaCandWs, sbN.rCandWs,
                    sbN.curAssignBs, stN, _, hmPropCall, hVal, hl0, hlamLen,
                    hWfN.2.2.1, hWfN.2.2.2.1, hWfN.2.2.2.2.1,
                    by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
                    by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hStrLt,
                    fun bC1 tC1 rC1 mP hbCL htCL hrCL hmP => ?_⟩)
              let sbP : L0CardBufs :=
                { sbN with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
              have hWfP : L0CardBufsWf P.n P.p 1 sbP :=
                ⟨hWfN.1, hWfN.2.1, hbCL, htCL, hrCL, hWfN.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.1,
                  hWfN.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.2⟩
              have hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr stN sbP ⋆ R) mP := by
                unfold L0CardStateMem; exact sep_cast hmP (by sep_perm)
              clear hmP hmNFull hmPropCall
              have hCall := dfs_comp_stepC_int_wp (Q := Q) (X := X) (sbP := sbP)
                (jVal := jVal) (k1Val := k1Val) (screenOn := screenOn) hSubHi hPrimal hPoolInsC
                hConj hSelMu hDual hScreen hVal hl0 hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl
                rfl hExactDef rfl huPos hWfP hPtN hPoolLe hPoolFin hMinOpen hInvOpen hmPFull
                (fun jOut prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 hmA =>
                  hJcd jOut prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7
                    (fun hpf => let ⟨s0, s1, m0, i0⟩ := h8 hpf
                      ⟨hwlF, hDepthA, huOrig, hkOrig,
                        fun q hq => s0 q (by dsimp only [sbP]; rw [hCurOrig]; exact hq),
                        fun q hq => s1 q (by dsimp only [sbP]; rw [hCurOrig]; exact hq), m0, i0⟩)
                    hmA)
              fsplit_wp hCall
      · obtain ⟨hMinPr, hInvPr⟩ := hPrInv rfl
        sym =>
          fsteps_nogrp
          tactic =>
            exact hJcd jVal true stN sbN mN hWfN hPtN rfl hPoolLe hPoolFin rfl
              (fun _ => ⟨hMinPr, hInvPr⟩) (fun h => nomatch h) hmNFull

/-- S3-B strong-convexity `DfsLeafCloser` instance (`<= std3`). -/
public theorem dfs_comp_leaf_closer {Γ : Env}
    {probPtr lam0Ptr stPtr tol flags leafIters : BitVec 64} {exactCard screenOn : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop}
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hPrimalC : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperCompSpec)
    (hPoolInsC : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertM1CompSpec)
    (hConjC : Γ.Has "bwen_l0_card_compute_conj" bwenL0CardComputeConjCompSpec)
    (hDualLeafC : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerLeafCompSpec)
    (hProposeC : Γ.Has "bwen_l0_card_node_propose" bwenL0CardNodeProposeCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hSw1 : 1 ≤ (leafIters &&& l0CardSweepMask).toNat)
    (hSwMax : (leafIters &&& l0CardSweepMask).toNat ≤ l0CardMaxLeafIt)
    (hSwGe : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤
      (leafIters &&& l0CardSweepMask).toNat)
    (hSwEx : ((leafIters &&& l0CardSweepExact) != 0#64) = exactCard)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64)) :
    DfsLeafCloser Γ probPtr lam0Ptr stPtr tol flags leafIters exactCard screenOn
      ps pb P lam0 loVal hiVal lam0Ws st0 R := by
  intro Q X sp1 jVal k1Val Jcd stN sbN mN hWfN hPtN hPoolLe hPoolFin hLeaf hk1LeK hNoZc hExK
    hMinOpen hInvOpen hmNFull hOut
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 (decodeAssign P.p sbN.curAssignBs)
  let sweeps := (leafIters &&& l0CardSweepMask).toNat
  refine ⟨fun bC1 tC1 _ =>
    let β' : RVec P.p := fun q => f64ValRat (bC1.getD q.val 0#64)
    let θ' : RVec P.n := fun i => f64ValRat (tC1.getD i.val 0#64)
    (∀ q : Fin P.p, f64IsFinite (bC1.getD q.val 0#64) = true) ∧
    (∀ i : Fin P.n, f64IsFinite (tC1.getD i.val 0#64) = true) ∧
    B_a.BoxFeas β' ∧
    (exactCard = true → ∀ j : Fin P.p, decodeAssign P.p sbN.curAssignBs j = .fixed1 → β' j ≠ 0) ∧
    (∃ β_ccd : RVec P.p,
      B_a.BoxFeas β_ccd ∧
      (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0 Rg) ∧
      ((∀ γ : RVec P.p, B_a.BoxFeas γ →
        B_a.obj β_ccd - B_a.obj γ ≤
          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) sweeps * l0LeafH0 Rg +
            l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
        B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤ l0CardLeafStopGapEff Rg) ∧
      B_a.obj β' - B_a.obj β_ccd ≤
        if exactCard then (3 / 8) * f64ValRat tol + l0CardNudgeErr Rg else 0),
    ?_, ?_⟩
  · intro Q' R' hmCall hPost
    exact hProposeC (probPtr, lam0Ptr, stPtr, 0#64, leafIters, tol, ()) mN Q' X
      ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
        lam0Ws, sbN.betaCandWs, sbN.thetaCandWs, sbN.rCandWs, sbN.curAssignBs,
        stN, R', hmCall, hVal, hReg, rfl, hPtN.2.2.2.2.2.2.2.2.2.2.2.trans hM1,
        hSw1, hSwMax, htolF, hFloor, hlamLen, hWfN.2.2.1, hWfN.2.2.2.1,
        hWfN.2.2.2.2.1, by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
        by rw [hWfN.2.2.2.2.2.2.2.2.1]; exact hStrLt, hLeaf, hNoZc,
        fun bC1 tC1 rC1 mP hbCL htCL hrCL hmP h1 h2 h3 h4 h5 =>
          hPost bC1 tC1 rC1 mP hbCL htCL hrCL hmP ⟨h1, h2, h3, hSwEx ▸ h4, by
            rcases h5 with ⟨β_ccd, ha, hb, hc, hd⟩
            rw [hSwEx] at hd; exact ⟨β_ccd, ha, hb, hc, hd⟩⟩⟩
  · rintro bC1 tC1 rC1 mP hbCL htCL hrCL ⟨hBetaF, hThetaF, hβ'Box, hExNz,
      ⟨β_ccd, hβccdBox, hθClose, hCcdOrStop, hNudge⟩⟩ hmPFull
    let sbP : L0CardBufs := { sbN with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
    have hWfP : L0CardBufsWf P.n P.p 1 sbP :=
      ⟨hWfN.1, hWfN.2.1, hbCL, htCL, hrCL, hWfN.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.1,
        hWfN.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.2.2⟩
    exact dfs_comp_stepC_leaf_wp (Q := Q) (X := X) (hl0 := hl0) (hlo := hlo) (hhi := hhi)
      (hcurv := hcurv) (Rg := Rg) (M_lam0 := M_lam0) (sbP := sbP) (sweeps := sweeps)
      (β_ccd := β_ccd) (jVal := jVal) (k1Val := k1Val) (screenOn := screenOn)
      hSubHiC hPrimalC hPoolInsC hConjC hDualLeafC hVal hReg hM1 hkLeP hlamLen hlamVal htolF
      hFloor hSwGe rfl rfl rfl hExactDef rfl rfl hLeaf hk1LeK hExK hWfP hPtN hPoolLe hPoolFin
      hMinOpen hInvOpen hBetaF hThetaF hβ'Box hExNz hβccdBox hθClose hCcdOrStop hNudge hmPFull hOut

/-- Master completeness Step CD WP (`M = 1`, `<= std3`): dispatches complete leaves to the
completeness specs (`Or.inr`) and internal nodes to soundness + `M = 1` pool insert, then hands off
to `dfs_comp_stepE_wp` with zero failure paths! -/
public theorem dfs_comp_stepCD_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 jVal k1Val uVal : BitVec 64}
    {exactCard screenOn pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {aOrig : Fin P.p → NodeState} {R : Mem 64 → Prop} {mN : Mem 64}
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
    (hSw1 : 1 ≤ (leafIters &&& l0CardSweepMask).toNat)
    (hSwMax : (leafIters &&& l0CardSweepMask).toNat ≤ l0CardMaxLeafIt)
    (hSwGe : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤
      (leafIters &&& l0CardSweepMask).toNat)
    (hSwEx : ((leafIters &&& l0CardSweepExact) != 0#64) = exactCard)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hDepthS : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN.stackBs) sp1.toNat)
    (hBudgOrig : stN.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (aOrig :: decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ≤
      cardTreeBound P.p st0.cardK.toNat + 1)
    (hWfN : L0CardBufsWf P.n P.p 1 sbN) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbN.poolPHiWs sbN.poolBetaWs)
    (hPrInv : pruned = true →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
        (decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hUnInv : pruned = false →
      uVal.toNat = nodeUndecCount (decodeAssign P.p sbN.curAssignBs) ∧
      nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) ≤ st0.cardK.toNat ∧
      (∀ q : Fin P.p, decodeAssign P.p sbN.curAssignBs q = .fixed1 →
        ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
      (uVal = 0#64 → exactCard = true →
        nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) = st0.cardK.toNat) ∧
      (0 < uVal.toNat →
        decodeAssign P.p sbN.curAssignBs = aOrig ∧
        undecCount aOrig + sp1.toNat ≤ P.p ∧
        1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat) ∧
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0CardStateStruct)
      (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
      stN'.nodesExplored = stN.nodesExplored → L0CardPtEq stN' st0 →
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
    wp Γ Q X (dfsStepCDSub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 jVal k1Val uVal pruned) mN :=
  dfs_comp_stepCD_gen_wp (hl0 := hl0) (loVal := loVal) (hiVal := hiVal) (aOrig := aOrig)
    (budgetCap := cardTreeBound P.p st0.cardK.toNat)
    hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose
    (dfs_comp_leaf_closer (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (Rg := Rg) (M_lam0 := M_lam0) hSubHiC hPrimalC hPoolInsC hConjC hDualLeafC hProposeC
      hVal hReg hM1 hkLeP hlamLen hlamVal htolF hFloor hSw1 hSwMax hSwGe hSwEx hExactDef)
    hVal hM1 hkLeP hlamLen hlamVal htolF htolNN hpBV hkBV hmBV hStrDef hCapDef hExactDef
    hsp1Le hDepthS hBudgOrig hWfN hPtN hPoolLe hPoolFin hPrInv hUnInv hmNFull hLoopBack

#assert_std3 dfs_comp_stepC_leaf_gen_wp
#assert_std3 dfs_comp_stepCD_gen_wp
#assert_std3 dfs_comp_stepCD_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepC
