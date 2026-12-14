/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompInv
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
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
# `NumOpt.Proofs.L0Card.DfsCompStepD`: Step D Completeness WP Proofs (Complete Leaf & Internal)

Proves the two modular Step D completeness WP lemmas (`M = 1`, `<= std3`, zero `sorry`, zero
`maxHeartbeats`, zero `ac_rfl`):
1. `dfs_comp_stepD_leaf_wp`: at any complete leaf (`u = 0`), uses `bwenL0CardComputeConjCompSpec`,
   `bwenL0CardNodeDualLowerLeafCompSpec`, `f64SubHiCompSpec`, and `l0_card_leaf_gap_closes` to
   **unconditionally close `gap_hi ≤ tol`, set `pruned = true`, and make `st.minDLo` finite**!
2. `dfs_comp_stepD_internal_wp`: at any internal node (`u > 0`), preserves `DfsCompPoolMin`,
   `UnifiedL0TopMPoolInv`, and fixed-coordinate screening monotonicity!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepD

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Complete-Leaf Step D (`u = 0`): Unconditional Closure (`prOut = true`, finite `minDLo`) -/

/-- Generic complete-leaf Step D completeness WP (`M = 1`, `<= std3`): parameterized by arbitrary
conjugate/dual call discharges (`hConjCall`, `hDualCall`) and gap-closure lemma (`hGapClose`),
shared verbatim between S3-B strong-convexity completeness and CR-3 relaxed completeness! -/
public theorem dfs_comp_stepD_leaf_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV k1Val uVal jVal sp1 : BitVec 64}
    {screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mC : Mem 64}
    {ConjPost : List (BitVec 64) → Prop} {DualPost : Rat → Prop}
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hM1 : st0.poolM = 1#64) (htolF : f64IsFinite tol = true)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hPrF : pruned = false) (hu0 : uVal = 0#64)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtC : L0CardPtEq stC st0)
    (hLen1 : stC.poolLen = 1#64)
    (hPoolFin : PoolWordsFinite P.p 1 sbC.poolPHiWs sbC.poolBetaWs)
    (hMinOr : stC.minDLo = ivPInfBits ∨ f64IsFinite stC.minDLo = true)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hU1Le : f64ValRat (sbC.poolPHiWs.getD 0 0#64) ≤ f64ValRat stC.cert.P_hi)
    (hPHi890 : f64ValRat stC.cert.P_hi ≤ pow2Z 890)
    (hConjCall : ∀ (Q' : Post [.bool]) (R' : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
        array64 st0.pThetaCand sbC.thetaCandWs ⋆ array64 st0.pCjBuf sbC.cjWs ⋆
        BwenCertOutMem stPtr stC.cert ⋆ R') mC →
      (∀ (cjWs1 : List (BitVec 64)) (cert1 : BwenCertOutStruct) (m1 : Mem 64),
        cjWs1.length = P.p →
        (ProbMem probPtr ps pb ⋆ array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
          array64 st0.pThetaCand sbC.thetaCandWs ⋆ array64 st0.pCjBuf cjWs1 ⋆
          BwenCertOutMem stPtr cert1 ⋆ R') m1 →
        ConjBounds P (decodeAssign P.p sbC.curAssignBs)
          (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)) cjWs1 →
        ConjPost cjWs1 → Q' (true, ()) m1) →
      Γ "bwen_l0_card_compute_conj" [i64, i64, i64, i64, i64] [.bool]
        (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ()) mC Q' X)
    (hDualCall : ∀ (st1 : BwenL0CardStateStruct) (cjWs1 : List (BitVec 64)) (m1 : Mem 64)
        (Q' : Post [.bool]) (R' : Mem 64 → Prop),
      L0CardPtEq st1 st0 → cjWs1.length = P.p →
      ConjBounds P (decodeAssign P.p sbC.curAssignBs)
        (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)) cjWs1 →
      ConjPost cjWs1 →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr st1 ⋆
        array64 st1.pThetaCand sbC.thetaCandWs ⋆ array64 st1.pCjBuf cjWs1 ⋆
        array (t := i8) st1.pCurAssign sbC.curAssignBs ⋆ R') m1 →
      (∀ (certD : BwenCertOutStruct) (mD : Mem 64),
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          BwenL0CardStateMem stPtr { st1 with cert := certD } ⋆
          array64 st1.pThetaCand sbC.thetaCandWs ⋆ array64 st1.pCjBuf cjWs1 ⋆
          array (t := i8) st1.pCurAssign sbC.curAssignBs ⋆ R') mD →
        f64IsFinite certD.D_lo = true →
        L0CardNodeDualCert P lam0 (decodeAssign P.p sbC.curAssignBs) st0.cardK.toNat
          (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)) 0 (f64ValRat certD.D_lo)
          (fun j => f64ValRat (cjWs1.getD j.val 0#64)) →
        (f64ValRat certD.D_lo).abs ≤ pow2Z 900 →
        DualPost (f64ValRat certD.D_lo) → Q' (true, ()) mD) →
      Γ "bwen_l0_card_node_dual_lower" [i64, i64, i64, i64, f64] [.bool]
        (probPtr, lam0Ptr, stPtr, st0.cardK, 0#64, ()) m1 Q' X)
    (hGapClose : ∀ D_lo gap_hi : Rat, DualPost D_lo →
      gap_hi ≤ f64ValRat (sbC.poolPHiWs.getD 0 0#64) - D_lo +
        4 * u64 * (f64ValRat (sbC.poolPHiWs.getD 0 0#64) - D_lo).abs + 4 * eta64 →
      gap_hi ≤ f64ValRat tol)
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (jOut : BitVec 64) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = 1#64 →
      f64IsFinite stA.minDLo = true →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs 1) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jcd (jOut, true, ()) mA) :
    wp Γ Q X (dfsStepDSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn k1Val uVal pruned
      (Jcd, ()) jVal) mC := by
  subst hpBV hkBV hmBV hPrF hu0
  let stride := bwenAlign8 P.p
  have hPtRW := l0CardPtEq_fields st0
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
        exact sep_cast h1 (by sep_perm)
      refine head_wp_call
        (vs := (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ())) rfl
        (hConjCall _ _ hmConjCall fun cjWs1 cert1 m1 hcjL hm1 hConj1 hConjTight => ?_)
      let st1 : BwenL0CardStateStruct := { stC with cert := cert1 }
      let sb1 : L0CardBufs := { sbC with cjWs := cjWs1 }
      have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
        ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hWfC.2.2.2.2.2.1, hcjL,
          hWfC.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.2⟩
      have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
        unfold L0CardStateMem; rw [cardStateMem_split_cert]
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtC.2.2.2.2.2.2.2.2.2.2.1,
          hPtC.2.2.2.2.2.2.2.2.2.2.2]
        exact sep_cast hm1 (by sep_perm)
      clear hm1 hmCExp hmConjCall
      sym =>
        fstep
        ftactic =>
          have hJdualOut : ∀ (stA : BwenL0CardStateStruct) (mA : Mem 64),
              L0CardPtEq stA st0 → stA.nodesExplored = stC.nodesExplored →
              stA.poolLen = 1#64 → f64IsFinite stA.minDLo = true →
              UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
                (decodeStack P.p stride sb1.stackBs sp1.toNat) →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0CardStateMem stPtr stA sb1 ⋆ R) mA →
              True ∧ J (true, ()) mA := fun stA mA hPtA hNodA hLenA hMinFA hInvA hmA =>
            ⟨trivial, hJ (true, ()) mA (by
              sym => fsteps_nogrp; tactic =>
                exact hOut jVal stA sb1 mA hWf1 hPtA hNodA hLenA hMinFA rfl rfl rfl hInvA hmA)⟩
          clear hJ
          sym =>
            fsteps_nogrp
            fstep
            ftactic =>
              have hJmu : True ∧ J (0#64, ()) m1 := by
                refine ⟨trivial, hJ (0#64, ()) m1 ?_⟩; clear hJ
                sym =>
                  fstep
                  ftactic =>
                    have hJdl : ∀ (stA : BwenL0CardStateStruct) (mA : Mem 64),
                        L0CardPtEq stA st0 → stA.nodesExplored = stC.nodesExplored →
                        stA.poolLen = 1#64 → f64IsFinite stA.minDLo = true →
                        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
                          (decodeStack P.p stride sb1.stackBs sp1.toNat) →
                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0CardStateMem stPtr stA sb1 ⋆ R) mA →
                        True ∧ J (true, ()) mA := fun stA mA h1 h2 h3 h4 h5 hmA =>
                      ⟨trivial, hJ (true, ()) mA (by
                        sym => fsteps_nogrp; tactic =>
                          exact (hJdualOut stA mA h1 h2 h3 h4 h5 hmA).2)⟩
                    clear hJ
                    have hmDualCall :
                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          BwenL0CardStateMem stPtr st1 ⋆
                          array64 st1.pThetaCand sb1.thetaCandWs ⋆
                          array64 st1.pCjBuf sb1.cjWs ⋆
                          array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                          (array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                            array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                            array64 st1.pBetaCand sb1.betaCandWs ⋆
                            array64 st1.pRCand sb1.rCandWs ⋆
                            array64 st1.pWork2n sb1.w2nWs ⋆
                            array64 st1.pGBuf sb1.gWs ⋆
                            array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) m1 := by
                      unfold L0CardStateMem at hm1Full; exact sep_cast hm1Full (by sep_perm)
                    refine head_wp_call (vs := (probPtr, lam0Ptr, stPtr, st0.cardK, 0#64, ())) rfl
                      (hDualCall st1 cjWs1 m1 _ _ hPtC hcjL hConj1 hConjTight hmDualCall
                        fun certD mD hmD hDloF hDualCert hDlo900 hDloLb => ?_)
                    let stD : BwenL0CardStateStruct := { st1 with cert := certD }
                    have hmDFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0CardStateMem stPtr stD sb1 ⋆ R) mD := by
                      unfold L0CardStateMem; exact sep_cast hmD (by sep_perm)
                    clear hmD hm1Full hmDualCall
                    have hmDExp := (cardDfsFullMem_iff_expMem stD hPtC sb1 mD).mp hmDFull
                    clear hmDFull; unfold CardDfsExpMem at hmDExp
                    have hPhiLen : sb1.poolPHiWs.length = 1 := hWf1.1
                    have hPhiE : sb1.poolPHiWs[0]'(by omega) = sb1.poolPHiWs.getD 0 0#64 :=
                      getElem_eq_getD sb1.poolPHiWs 0#64 (by omega) rfl
                    have hU1F : f64IsFinite (sb1.poolPHiWs[0]'(by omega)) = true :=
                      hPhiE ▸ (hPoolFin 0 (by omega)).1
                    have hU1NN : 0 ≤ f64ValRat (sb1.poolPHiWs.getD 0 0#64) := by
                      have h0lt : 0 < (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1).len := by
                        rw [decodePool_len]; decide
                      have hObj0 := (hInvC.1.2.1 0 h0lt).2.2
                      have hNN := unifiedL0Obj_nonneg hl0
                        ((decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1).beta 0)
                      rw [decodePool_pHi (by decide)] at hObj0; grind
                    have hDiff950 : (f64ValRat (sb1.poolPHiWs[0]'(by omega)) -
                        f64ValRat certD.D_lo).abs ≤ pow2Z 950 := by
                      rw [hPhiE]
                      have hU1Abs : (f64ValRat (sb1.poolPHiWs.getD 0 0#64)).abs ≤ pow2Z 890 := by
                        rw [rat_abs_eq, ite_eq_left hU1NN]; grind
                      have h890 : pow2Z 890 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
                      have h901 : pow2Z 901 = 2 * pow2Z 900 := pow2Z_add_one 900
                      have h950 : pow2Z 901 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
                      have htri := rat_abs_add_le (f64ValRat (sb1.poolPHiWs.getD 0 0#64))
                        (-f64ValRat certD.D_lo)
                      rw [rat_abs_neg] at htri
                      have heq : f64ValRat (sb1.poolPHiWs.getD 0 0#64) + -f64ValRat certD.D_lo =
                          f64ValRat (sb1.poolPHiWs.getD 0 0#64) - f64ValRat certD.D_lo := by grind
                      rw [heq] at htri; grind
                    sym =>
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hJmid : ∀ (stA : BwenL0CardStateStruct) (mA : Mem 64),
                            L0CardPtEq stA st0 → stA.nodesExplored = stC.nodesExplored →
                            stA.poolLen = 1#64 → f64IsFinite stA.minDLo = true →
                            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
                              (decodeStack P.p stride sb1.stackBs sp1.toNat) →
                            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                              L0CardStateMem stPtr stA sb1 ⋆ R) mA →
                            True ∧ J (true, ()) mA := fun stA mA h1 h2 h3 h4 h5 hmA =>
                          ⟨trivial, hJ (true, ()) mA (by
                            sym => fsteps; tactic =>
                              exact (hJdl stA mA h1 h2 h3 h4 h5 hmA).2)⟩
                        clear hJ
                        have hPoolEqM : stD.poolLen = st0.poolM := hLen1.trans hM1.symm
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hM1N : st0.poolM.toNat - 1 = 0 := by rw [hM1]; rfl
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine head_wp_call
                                  (vs := (sb1.poolPHiWs[0]'(by omega), certD.D_lo, ()))
                                  (by simp only [hM1N]; rfl)
                                  (hSubHiC (sb1.poolPHiWs[0]'(by omega), certD.D_lo, ()) mD _ X
                                    ⟨hU1F, hDloF, hDiff950,
                                      fun gapHi hgapF hgapGe hgapLe => ?_⟩)
                                rw [hPhiE] at hgapGe hgapLe
                                have hGapClose' : f64ValRat gapHi ≤ f64ValRat tol :=
                                  hGapClose (f64ValRat certD.D_lo) (f64ValRat gapHi) hDloLb hgapLe
                                have hGapNotBad := (f64IsFinite_iff_expMask gapHi).mp hgapF
                                have hGapLeBV : fcmpLeaf .le .d gapHi tol = true :=
                                  (fcmpLeaf_eq_rat_le hgapF htolF).mpr hGapClose'
                                have hPruneInv : UnifiedL0TopMPoolInv P lam0
                                    (decodeCardMode flags st0.cardK.toNat) 1
                                    (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1)
                                    (f64ValRat tol)
                                    (decodeStack P.p stride sb1.stackBs sp1.toNat) :=
                                  unifiedL0_topm_prune hInvC (by decide)
                                    (decodePool_len P.p sb1.poolPHiWs sb1.poolBetaWs 1)
                                    (by rw [decodeCardMode_cap]; exact hDualCert)
                                    (by rw [decodePool_pHi (by decide)]; grind)
                                sym =>
                                  fstep
                                  ftactic =>
                                    have hJpr : ∀ (stA : BwenL0CardStateStruct) (mA : Mem 64),
                                        L0CardPtEq stA st0 →
                                        stA.nodesExplored = stC.nodesExplored →
                                        stA.poolLen = 1#64 → f64IsFinite stA.minDLo = true →
                                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                          L0CardStateMem stPtr stA sb1 ⋆ R) mA →
                                        True ∧ J (true, ()) mA := fun stA mA h1 h2 h3 h4 hmA =>
                                      ⟨trivial, hJ (true, ()) mA (by
                                        sym => fsteps_nogrp; tactic =>
                                          exact (hJmid stA mA h1 h2 h3 h4 hPruneInv hmA).2)⟩
                                    clear hJ
                                    sym =>
                                      fstep
                                      ftactic =>
                                        clear hJ
                                        sym =>
                                          fsteps_nogrp
                                          fstep
                                          ftactic =>
                                            have hJmin : ∀ (minD : BitVec 64) (mMin : Mem 64),
                                                minD = (if fcmpLeaf .lt .d certD.D_lo stD.minDLo
                                                  then certD.D_lo else stD.minDLo) →
                                                CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws
                                                  st0 { stD with minDLo := minD } sb1 R mMin →
                                                True ∧ J () mMin := fun minD mMin hUpd hmMin =>
                                              ⟨trivial, hJ () mMin (by
                                                sym => fsteps_nogrp; tactic =>
                                                  let stMin : BwenL0CardStateStruct :=
                                                    { stD with minDLo := minD }
                                                  have hMinF := dfsCompPoolMin_min_upd_finite
                                                    hMinOr hDloF hUpd
                                                  exact (hJpr stMin mMin hPtC rfl hLen1 hMinF
                                                    ((cardDfsFullMem_iff_expMem stMin hPtC sb1
                                                      mMin).mpr hmMin)).2)⟩
                                            clear hJ
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  refine (hJmin certD.D_lo _ ?_ (by
                                                    unfold CardDfsExpMem; dsimp only
                                                    framecalc)).2
                                                  rw [show fcmpLeaf .lt .d certD.D_lo
                                                    stD.minDLo = true from by assumption]; rfl
                                              · tactic =>
                                                  refine (hJmin stD.minDLo mD ?_ hmDExp).2
                                                  rw [show fcmpLeaf .lt .d certD.D_lo
                                                    stD.minDLo = false from by assumption]; rfl
              clear hJ
              sym =>
                fsteps_nogrp
                tactic => exact hJmu.2

/-- Complete-leaf Step D completeness WP: closes `gap_hi ≤ tol`, sets `pruned = true`, and
guarantees `f64IsFinite stA.minDLo = true` (`<= std3`). -/
public theorem dfs_comp_stepD_leaf_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV k1Val uVal jVal sp1 : BitVec 64}
    {screenOn pruned exactCard : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mC : Mem 64} {sweeps : Nat} {β_ccd : RVec P.p}
    (hSubHiC : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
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
    (hPrF : pruned = false) (hu0 : uVal = 0#64)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p sbC.curAssignBs j ≠ .undec)
    (hk1LeK : nodeFixed1Count (decodeAssign P.p sbC.curAssignBs) ≤ st0.cardK.toNat)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtC : L0CardPtEq stC st0)
    (hLen1 : stC.poolLen = 1#64)
    (hPoolFin : PoolWordsFinite P.p 1 sbC.poolPHiWs sbC.poolBetaWs)
    (hMinOr : stC.minDLo = ivPInfBits ∨ f64IsFinite stC.minDLo = true)
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hThetaF : ∀ i : Fin P.n, f64IsFinite (sbC.thetaCandWs.getD i.val 0#64) = true)
    (hβ'Box : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p sbC.curAssignBs)).BoxFeas
      (fun q => f64ValRat (sbC.betaCandWs.getD q.val 0#64)))
    (hβccdBox : (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
      (decodeAssign P.p sbC.curAssignBs)).BoxFeas β_ccd)
    (hθClose : ∀ i : Fin P.n,
      (f64ValRat (sbC.thetaCandWs.getD i.val 0#64) -
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbC.curAssignBs)).res β_ccd i).abs ≤ l0LeafDeltaR0 Rg)
    (hCcdOrStop :
      (∀ γ : RVec P.p,
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbC.curAssignBs)).BoxFeas γ →
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbC.curAssignBs)).obj β_ccd -
          (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
            (decodeAssign P.p sbC.curAssignBs)).obj γ ≤
          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) sweeps * l0LeafH0 Rg +
            l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p sbC.curAssignBs)).obj β_ccd -
        (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
          (decodeAssign P.p sbC.curAssignBs)).dualObj
          ((leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
            (decodeAssign P.p sbC.curAssignBs)).res β_ccd) ≤
        l0CardLeafStopGapEff Rg)
    (hNudge :
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p sbC.curAssignBs)).obj
        (fun q => f64ValRat (sbC.betaCandWs.getD q.val 0#64)) -
      (leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv)
        (decodeAssign P.p sbC.curAssignBs)).obj β_ccd ≤
      if exactCard then (3 / 8) * f64ValRat tol + l0CardNudgeErr Rg else 0)
    (hU1Le : f64ValRat (sbC.poolPHiWs.getD 0 0#64) ≤ f64ValRat stC.cert.P_hi)
    (hPHiUb : f64ValRat stC.cert.P_hi ≤
      unifiedL0Obj P lam0 (fun q => f64ValRat (sbC.betaCandWs.getD q.val 0#64)) +
        l0CardPrimalFpErr Rg M_lam0)
    (hPHi890 : f64ValRat stC.cert.P_hi ≤ pow2Z 890)
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (jOut : BitVec 64) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = 1#64 →
      f64IsFinite stA.minDLo = true →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs 1) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbA ⋆ R) mA →
      Jcd (jOut, true, ()) mA) :
    wp Γ Q X (dfsStepDSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn k1Val uVal pruned
      (Jcd, ()) jVal) mC := by
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let a := decodeAssign P.p sbC.curAssignBs
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  let θ : RVec P.n := fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)
  have hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (sbC.thetaCandWs.getD i.val 0#64) = true ∧
      (f64ValRat (sbC.thetaCandWs.getD i.val 0#64)).abs ≤ Rg.M_rHat := fun i => by
    refine ⟨hThetaF i, ?_⟩
    have h1 := hθClose i
    have h2 : (B_a.res β_ccd i).abs ≤ Rg.M_r := (regime_res_abs_le_Mr R_a hβccdBox i).2
    have htri := rat_abs_add_le
      (f64ValRat (sbC.thetaCandWs.getD i.val 0#64) - B_a.res β_ccd i) (B_a.res β_ccd i)
    rw [show f64ValRat (sbC.thetaCandWs.getD i.val 0#64) - B_a.res β_ccd i + B_a.res β_ccd i =
      f64ValRat (sbC.thetaCandWs.getD i.val 0#64) by grind] at htri
    have hδLe : l0LeafDeltaR0 Rg ≤ Rg.δ_rMax := by
      unfold l0LeafDeltaR0 BwenBoxRegime.δ_rMax
      have ha := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
        (Rat.le_of_lt u64_pos)) Rg.M_r_nonneg
      have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      grind
    unfold BwenBoxRegime.M_rHat; grind
  exact dfs_comp_stepD_leaf_gen_wp (hl0 := hl0)
    (ConjPost := fun cjWs1 =>
      ∀ j : Fin P.p, a j ≠ .fixed0 →
        Pl0.conjCoord j (Pl0.xtVec θ j) ≤ f64ValRat (cjWs1.getD j.val 0#64) ∧
        f64ValRat (cjWs1.getD j.val 0#64) ≤ Pl0.conjCoord j (Pl0.xtVec θ j) + Rg.δ_conj)
    (DualPost := fun D_lo => Pl0.nodeDualObj a θ - l0CardDualFpErr Rg M_lam0 ≤ D_lo)
    hSubHiC hM1 htolF hpBV hkBV hmBV hPrF hu0 hWfC hPtC hLen1 hPoolFin hMinOr hInvC
    hU1Le hPHi890
    (fun Q' R' hmCall hPost =>
      hConjC (probPtr, st0.pCurAssign, st0.pThetaCand, st0.pCjBuf, stPtr, ()) mC Q' X
        ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
          sbC.thetaCandWs, sbC.cjWs, sbC.curAssignBs, stC.cert, R', hmCall,
          hVal, hl0, hReg, by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
          by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
          hWfC.2.2.2.1, hWfC.2.2.2.2.2.2.1, hThetaBd, hPost⟩)
    (fun st1 cjWs1 m1 Q' R' _ hcjL hConj1 hConjTight hmCall hPost =>
      hDualLeafC (probPtr, lam0Ptr, stPtr, st0.cardK, 0#64, ()) m1 Q' X
        ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
          lam0Ws, sbC.thetaCandWs, cjWs1, sbC.curAssignBs, st1, R', hmCall,
          hVal, hReg, rfl, hlamLen, hWfC.2.2.2.1, hcjL,
          by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hpLeStr,
          by rw [hWfC.2.2.2.2.2.2.2.2.1]; exact hStrLt,
          hkLeP, hlamVal, hThetaBd, hLeaf, hk1LeK, hConj1,
          fun j hf1 => hConjTight j (by dsimp only [a]; rw [hf1]; decide), hPost⟩)
    (fun D_lo gap_hi hDloLb hgapLe =>
      l0_card_leaf_gap_closes hl0 hReg hLeaf hFloor hSweeps hβ'Box hβccdBox hθClose
        hCcdOrStop hNudge hU1Le hPHiUb hDloLb hgapLe)
    hmCFull hOut

/-! ## 2. Internal-Node Step D (`u > 0`): Soundness + `DfsCompPoolMin` + Screening Monotonicity -/

private theorem dfs_comp_prune_screen_int_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV uVal sp1 muBit dLoBit gapHi uM : BitVec 64}
    {screenOn pruned : Bool} {Jmid : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stD : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hPrF : pruned = false) (hDloF : f64IsFinite dLoBit = true)
    (hLen1 : stD.poolLen = 1#64)
    (huM_val : f64ValRat uM = f64ValRat (sbC.poolPHiWs.getD 0 0#64))
    (hGapSub : f64IsFinite gapHi = true →
      f64IsFinite uM = true ∧ f64IsFinite dLoBit = true ∧
      f64ValRat uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtC : L0CardPtEq stD st0)
    (hDualCert : L0CardNodeDualCert P lam0 (decodeAssign P.p sbC.curAssignBs) st0.cardK.toNat
      (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64))
      (f64ValRat muBit) (f64ValRat dLoBit)
      (fun j => f64ValRat (sbC.cjWs.getD j.val 0#64)))
    (hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stD sbC
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmDFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stD sbC ⋆ R) mD)
    (hOut : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p 1 sb1 → L0CardPtEq st1 st0 →
      st1.nodesExplored = stD.nodesExplored → st1.poolLen = 1#64 →
      sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
      sb1.stackBs = sbC.stackBs →
      (pr1 = true →
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st1 sb1
          (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
          (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat)) →
      (pr1 = false →
        (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
          decodeAssign P.p sb1.curAssignBs q = .fixed0) ∧
        (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
          decodeAssign P.p sb1.curAssignBs q = .fixed1) ∧
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st1 sb1
          (decodeAssign P.p sb1.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sb1.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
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
  have hPtRW := l0CardPtEq_fields st0 stD hPtC
  have hmDExp := (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mp hmDFull
  clear hmDFull; unfold CardDfsExpMem at hmDExp
  unfold dfsPruneScreenSub
  sym =>
    fstep
    ftactic =>
      have hJpr : ∀ (pr1 : Bool) (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
          L0CardBufsWf P.n P.p 1 sb1 → L0CardPtEq st1 st0 →
          st1.nodesExplored = stD.nodesExplored → st1.poolLen = 1#64 →
          sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
          sb1.stackBs = sbC.stackBs →
          (pr1 = true →
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st1 sb1
              (decodeStack P.p stride sb1.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
              (decodeStack P.p stride sb1.stackBs sp1.toNat)) →
          (pr1 = false →
            (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
              decodeAssign P.p sb1.curAssignBs q = .fixed0) ∧
            (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
              decodeAssign P.p sb1.curAssignBs q = .fixed1) ∧
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) st1 sb1
              (decodeAssign P.p sb1.curAssignBs ::
                decodeStack P.p stride sb1.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
              (decodeAssign P.p sb1.curAssignBs ::
                decodeStack P.p stride sb1.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr st1 sb1 ⋆ R) m1 →
          J (pr1, ()) m1 := fun pr1 st1 sb1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 hm1 =>
        hJ (pr1, ()) m1 (by
          sym => fsteps_nogrp; tactic => exact hOut pr1 st1 sb1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 hm1)
      clear hJ
      sym =>
        fstep
        ftactic =>
          have hJscr : J () mD := by
            refine hJ () mD ?_; clear hJ
            sym =>
              fstep
              ftactic =>
                have hJscrDone : ∀ (sb1 : L0CardBufs) (m1 : Mem 64),
                    L0CardBufsWf P.n P.p 1 sb1 →
                    sb1.poolPHiWs = sbC.poolPHiWs → sb1.poolBetaWs = sbC.poolBetaWs →
                    sb1.stackBs = sbC.stackBs →
                    (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
                      decodeAssign P.p sb1.curAssignBs q = .fixed0) →
                    (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
                      decodeAssign P.p sb1.curAssignBs q = .fixed1) →
                    DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stD sb1
                      (decodeAssign P.p sb1.curAssignBs ::
                        decodeStack P.p stride sb1.stackBs sp1.toNat) →
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                      (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs 1) (f64ValRat tol)
                      (decodeAssign P.p sb1.curAssignBs ::
                        decodeStack P.p stride sb1.stackBs sp1.toNat) →
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      L0CardStateMem stPtr stD sb1 ⋆ R) m1 →
                    J () m1 := fun sb1 m1 h1 h2 h3 h4 h5 h6 h7 h8 hm1 =>
                  hJ () m1 (by
                    sym => fsteps_nogrp; tactic =>
                      exact hJpr false stD sb1 m1 h1 hPtC rfl hLen1 h2 h3 h4
                        (fun h => nomatch h) (fun _ => ⟨h5, h6, h7, h8⟩) hm1)
                have hJscrSkip : J () mD :=
                  hJscrDone sbC mD hWfC rfl rfl rfl (fun _ h => h) (fun _ h => h) hMinC hInvC
                    ((cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp)
                clear hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hGapF : f64IsFinite gapHi = true :=
                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                      obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
                      rw [huM_val] at hGapLe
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
                        exact sep_cast h1 (by sep_perm)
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
                      have hScrRel : ∀ j : Fin P.p,
                          decodeAssign P.p curBsS j = decodeAssign P.p sbC.curAssignBs j ∨
                          (decodeAssign P.p sbC.curAssignBs j = .undec ∧
                            decodeAssign P.p curBsS j = .fixed0 ∧
                            f64ValRat (sbC.cjWs.getD j.val 0#64) + f64ValRat gapHi <
                              lam0 j + f64ValRat muBit) ∨
                          (decodeAssign P.p sbC.curAssignBs j = .undec ∧
                            decodeAssign P.p curBsS j = .fixed1 ∧
                            lam0 j + f64ValRat muBit + f64ValRat gapHi <
                              f64ValRat (sbC.cjWs.getD j.val 0#64)) := fun j => by
                        have hstep := hScrSound ⟨j.val, by rw [hPp]; exact j.isLt⟩
                        have hlamEq := (hlamVal j).2
                        rcases hstep with h1 | ⟨hu, hf0, _, _, _, _, _, hlt⟩ |
                          ⟨hu, hf1, _, _, _, _, _, hlt⟩
                        · exact Or.inl h1
                        · rw [hlamEq] at hlt; exact Or.inr (Or.inl ⟨hu, hf0, hlt⟩)
                        · rw [hlamEq] at hlt; exact Or.inr (Or.inr ⟨hu, hf1, hlt⟩)
                      have hS0 : ∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
                          decodeAssign P.p curBsS q = .fixed0 := fun q hq => by
                        rcases hScrRel q with h | ⟨hu, _⟩ | ⟨hu, _⟩
                        · rw [h, hq]
                        · rw [hq] at hu; cases hu
                        · rw [hq] at hu; cases hu
                      have hS1 : ∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
                          decodeAssign P.p curBsS q = .fixed1 := fun q hq => by
                        rcases hScrRel q with h | ⟨hu, _⟩ | ⟨hu, _⟩
                        · rw [h, hq]
                        · rw [hq] at hu; cases hu
                        · rw [hq] at hu; cases hu
                      have hMinS : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat)
                          stD sbS (decodeAssign P.p sbS.curAssignBs ::
                            decodeStack P.p stride sbS.stackBs sp1.toNat) :=
                        dfsCompPoolMin_screen hMinC hLen1 rfl
                          (by rw [decodeCardMode_cap]; exact hDualCert) hGapLe hScrRel
                      have hInvS : UnifiedL0TopMPoolInv P lam0
                          (decodeCardMode flags st0.cardK.toNat) 1
                          (decodePool P.p sbS.poolPHiWs sbS.poolBetaWs 1) (f64ValRat tol)
                          (decodeAssign P.p sbS.curAssignBs ::
                            decodeStack P.p stride sbS.stackBs sp1.toNat) :=
                        unifiedL0_topm_screen_partial hInvC (by decide)
                          (decodePool_len P.p sbC.poolPHiWs sbC.poolBetaWs 1) htolNN
                          (by rw [decodeCardMode_cap]; exact hDualCert)
                          (by rw [decodePool_pHi (by decide)]; exact hGapLe) hScrRel
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          refine hJscrDone sbS mS
                            ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1,
                              hWfC.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.1,
                              by rw [hcurSL]; exact hWfC.2.2.2.2.2.2.2.2.1,
                              hWfC.2.2.2.2.2.2.2.2.2⟩
                            rfl rfl rfl hS0 hS1 hMinS hInvS ?_
                          unfold L0CardStateMem
                          obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW
                          rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
                          exact sep_cast hmS (by sep_perm)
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
                    (decodeCardMode flags st0.cardK.toNat) 1
                    (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
                    (decodeStack P.p stride sbC.stackBs sp1.toNat) :=
                  unifiedL0_topm_prune hInvC (by decide)
                    (decodePool_len P.p sbC.poolPHiWs sbC.poolBetaWs 1)
                    (by rw [decodeCardMode_cap]; exact hDualCert)
                    (by rw [decodePool_pHi (by decide), ← huM_val]
                        exact Rat.le_trans hGapLe hLeTol)
                sym =>
                  fstep
                  ftactic =>
                    have hJmin : ∀ (minD : BitVec 64) (mMin : Mem 64),
                        minD = (if fcmpLeaf .lt .d dLoBit stD.minDLo then dLoBit else stD.minDLo) →
                        CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                          { stD with minDLo := minD } sbC R mMin →
                        True ∧ J () mMin := fun minD mMin hUpd hmMin =>
                      ⟨trivial, hJ () mMin (by
                        sym => fsteps_nogrp; tactic =>
                          let stMin : BwenL0CardStateStruct := { stD with minDLo := minD }
                          have hMinF := dfsCompPoolMin_min_upd_finite hMinC.1 hDloF hUpd
                          exact hJpr true stMin sbC mMin hWfC hPtC rfl hLen1 rfl rfl rfl
                            (fun _ => ⟨dfsCompPoolMin_prune_finite hLen1 hMinF, hPruneInv⟩)
                            (fun h => nomatch h)
                            ((cardDfsFullMem_iff_expMem stMin hPtC sbC mMin).mpr hmMin))⟩
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          refine (hJmin dLoBit _ ?_
                            (by unfold CardDfsExpMem; dsimp only; framecalc)).2
                          rw [show fcmpLeaf .lt .d dLoBit stD.minDLo = true from by assumption]; rfl
                      · tactic =>
                          refine (hJmin stD.minDLo mD ?_ hmDExp).2
                          rw [show fcmpLeaf .lt .d dLoBit stD.minDLo = false from by assumption]
                          rfl
            all_goals (tactic => exact hJscr)

private theorem dfs_comp_dual_lower_int_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV uVal sp1 muBit : BitVec 64}
    {screenOn pruned : Bool} {JdualOut : Cont [.bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mC : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDual : Γ.Has "bwen_l0_card_node_dual_lower" bwenL0CardNodeDualLowerSpec)
    (hScreen : Γ.Has "bwen_l0_card_screen_node" bwenL0CardScreenNodeSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hM1 : st0.poolM = 1#64) (hkLeP : st0.cardK.toNat ≤ P.p)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK) (hmBV : mBV = st0.poolM)
    (hPrF : pruned = false) (huPos : 0 < uVal.toNat)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtC : L0CardPtEq stC st0)
    (hThetaF : ∀ i : Fin P.n, f64IsFinite (sbC.thetaCandWs.getD i.val 0#64) = true)
    (hConj : ConjBounds P (decodeAssign P.p sbC.curAssignBs)
      (fun i => f64ValRat (sbC.thetaCandWs.getD i.val 0#64)) sbC.cjWs)
    (hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stC sbC
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
          decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
        (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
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
      JdualOut (prOut, ()) mA) :
    wp Γ Q X (dfsDualLowerSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn uVal pruned
      (JdualOut, ()) muBit) mC := by
  subst hpBV hkBV hmBV hPrF
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  have huNe0 : uVal ≠ 0#64 := fun h => by rw [h] at huPos; simp at huPos
  unfold dfsDualLowerSub
  sym =>
    fstep
    ftactic =>
      have hJdl : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs) (mA : Mem 64),
          L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
          stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
          sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
          sbA.stackBs = sbC.stackBs →
          (prOut = true →
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
              (decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
              (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
          (prOut = false →
            (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
              decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
            (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
              decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
              (decodeAssign P.p sbA.curAssignBs ::
                decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
              (decodeAssign P.p sbA.curAssignBs ::
                decodeStack P.p stride sbA.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbA ⋆ R) mA →
          J (prOut, ()) mA := fun prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
        hJ (prOut, ()) mA (by
          sym => fsteps_nogrp; tactic => exact hOut prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA)
      clear hJ
      have hmDualCall :
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0CardStateMem stPtr stC ⋆
            array64 stC.pThetaCand sbC.thetaCandWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
            array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
            (array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
              array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pRCand sbC.rCandWs ⋆
              array64 stC.pWork2n sbC.w2nWs ⋆ array64 stC.pGBuf sbC.gWs ⋆
              array (t := i8) stC.pStackBuf sbC.stackBs ⋆ R)) mC := by
        unfold L0CardStateMem at hmCFull; exact sep_cast hmCFull (by sep_perm)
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
        unfold L0CardStateMem; exact sep_cast hmD (by sep_perm)
      clear hmD hmCFull hmDualCall
      cases okD
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJdl false stD sbC mD hWfC hPtC rfl rfl rfl rfl rfl
              (fun h => nomatch h) (fun _ => ⟨fun _ h => h, fun _ h => h, hMinC, hInvC⟩) hmDFull
      · obtain ⟨hDloF, _, _, hDualCert⟩ := hokD rfl
        have hmDExp := (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mp hmDFull
        clear hmDFull; unfold CardDfsExpMem at hmDExp
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJmid : ∀ (pr1 : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs)
                (mA : Mem 64),
                L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
                stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
                sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
                sbA.stackBs = sbC.stackBs →
                (pr1 = true →
                  DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
                    (decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
                  UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                    (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                    (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
                (pr1 = false →
                  (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
                    decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
                  (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
                    decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
                  DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
                    (decodeAssign P.p sbA.curAssignBs ::
                      decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
                  UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                    (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                    (f64ValRat tol)
                    (decodeAssign P.p sbA.curAssignBs ::
                      decodeStack P.p stride sbA.stackBs sp1.toNat)) →
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0CardStateMem stPtr stA sbA ⋆ R) mA →
                J (pr1, ()) mA := fun pr1 stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
              hJ (pr1, ()) mA (by
                cases pr1
                · sym =>
                    fsteps
                    tactic => exact hJdl false stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA
                · sym =>
                    fsteps
                    tactic => exact hJdl true stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA)
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hLen1D : stD.poolLen = 1#64 :=
                    (by assumption : stD.poolLen = st0.poolM).trans hM1
                  have hM1N : st0.poolM.toNat - 1 = 0 := by rw [hM1]; rfl
                  have hPhiLen : sbC.poolPHiWs.length = 1 := hWfC.1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call
                        (vs := (sbC.poolPHiWs[0]'(by omega), certD.D_lo, ()))
                        (by simp only [hM1N]; rfl)
                        (hSubHi (sbC.poolPHiWs[0]'(by omega), certD.D_lo, ()) mD _ X
                          fun gapHi hGapSub => ?_)
                      have hPhiE : sbC.poolPHiWs[0]'(by omega) = sbC.poolPHiWs.getD 0 0#64 :=
                        getElem_eq_getD sbC.poolPHiWs 0#64 (by omega) rfl
                      have hDfull := (cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp
                      have hInvD1 : UnifiedL0TopMPoolInv P lam0
                          (decodeCardMode flags st0.cardK.toNat) 1
                          (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs 1) (f64ValRat tol)
                          (decodeAssign P.p sbC.curAssignBs ::
                            decodeStack P.p stride sbC.stackBs sp1.toNat) := by
                        have h1 : stD.poolLen.toNat = 1 := by rw [hLen1D]; rfl
                        rw [h1] at hInvC; exact hInvC
                      have hCall := dfs_comp_prune_screen_int_wp (Q := Q) (X := X) (uVal := uVal)
                        (screenOn := screenOn) (uM := sbC.poolPHiWs[0]'(by omega))
                        hScreen hVal hL0Val hlamLen hlamVal
                        htolF htolNN rfl rfl hDloF hLen1D (congrArg f64ValRat hPhiE) hGapSub
                        hWfC hPtC hDualCert hMinC hInvD1 hDfull
                        (fun pr1 stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
                          hJmid pr1 stA sbA mA h1 h2 h3 (h4.trans hLen1D.symm) h5 h6 h7
                            (fun ht => by
                              have h1' : stA.poolLen.toNat = 1 := by rw [h4]; rfl
                              rw [h1']; exact h8 ht)
                            (fun hf => by
                              have h1' : stA.poolLen.toNat = 1 := by rw [h4]; rfl
                              rw [h1']; exact h9 hf) hmA)
                      fsplit_wp hCall
              · tactic =>
                  exact hJmid false stD sbC mD hWfC hPtC rfl rfl rfl rfl rfl
                    (fun h => nomatch h) (fun _ => ⟨fun _ h => h, fun _ h => h, hMinC, hInvC⟩)
                    ((cardDfsFullMem_iff_expMem stD hPtC sbC mD).mpr hmDExp)

/-- Internal-node Step D completeness WP (`u > 0`, `<= std3`). -/
public theorem dfs_comp_stepD_internal_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV k1Val uVal jVal sp1 : BitVec 64}
    {screenOn pruned : Bool} {Jcd : Cont [i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stC : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mC : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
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
    (hPrF : pruned = false) (huPos : 0 < uVal.toNat)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtC : L0CardPtEq stC st0)
    (_hPoolLe : stC.poolLen.toNat ≤ 1)
    (_hPoolFin : PoolWordsFinite P.p stC.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stC sbC
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stC.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmCFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stC sbC ⋆ R) mC)
    (hOut : ∀ (jOut : BitVec 64) (prOut : Bool) (stA : BwenL0CardStateStruct)
      (sbA : L0CardBufs) (mA : Mem 64),
      L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
      stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
      sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
      sbA.stackBs = sbC.stackBs →
      (prOut = true →
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat)) →
      (prOut = false →
        (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
          decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
        (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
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
    wp Γ Q X (dfsStepDSub probPtr lam0Ptr stPtr tol pBV kBV mBV screenOn k1Val uVal pruned
      (Jcd, ()) jVal) mC := by
  subst hpBV hkBV hmBV hPrF
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hStrLt : stride < 2 ^ 58 := by
    dsimp only [stride]; unfold l0CardMaxP at hPpMax; unfold bwenAlign8; omega
  have huNe0 : uVal ≠ 0#64 := fun h => by rw [h] at huPos; simp at huPos
  have hPtRW := l0CardPtEq_fields st0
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
        exact sep_cast h1 (by sep_perm)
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
      have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
        ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hWfC.2.2.2.2.2.1, hcjL,
          hWfC.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.2⟩
      have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr st1 sb1 ⋆ R) m1 := by
        unfold L0CardStateMem; rw [cardStateMem_split_cert]
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hPtC.2.2.2.2.2.2.2.2.2.2.1,
          hPtC.2.2.2.2.2.2.2.2.2.2.2]
        exact sep_cast hm1 (by sep_perm)
      clear hm1 hmCExp hmConjCall
      sym =>
        fstep
        ftactic =>
          have hJdualOut : ∀ (prOut : Bool) (stA : BwenL0CardStateStruct) (sbA : L0CardBufs)
              (mA : Mem 64),
              L0CardBufsWf P.n P.p 1 sbA → L0CardPtEq stA st0 →
              stA.nodesExplored = stC.nodesExplored → stA.poolLen = stC.poolLen →
              sbA.poolPHiWs = sbC.poolPHiWs → sbA.poolBetaWs = sbC.poolBetaWs →
              sbA.stackBs = sbC.stackBs →
              (prOut = true →
                DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
                  (decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                  (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                  (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat)) →
              (prOut = false →
                (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed0 →
                  decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
                (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
                  decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
                DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
                  (decodeAssign P.p sbA.curAssignBs ::
                    decodeStack P.p stride sbA.stackBs sp1.toNat) ∧
                UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                  (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                  (f64ValRat tol)
                  (decodeAssign P.p sbA.curAssignBs ::
                    decodeStack P.p stride sbA.stackBs sp1.toNat)) →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0CardStateMem stPtr stA sbA ⋆ R) mA →
              J (prOut, ()) mA := fun prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
            hJ (prOut, ()) mA (by
              sym => fsteps_nogrp; tactic =>
                exact hOut jVal prOut stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA)
          clear hJ
          cases okCj
          · sym =>
              fsteps_nogrp
              tactic =>
                exact hJdualOut false st1 sb1 m1 hWf1 hPtC rfl rfl rfl rfl rfl
                  (fun h => nomatch h) (fun _ => ⟨fun _ h => h, fun _ h => h, hMinC, hInvC⟩) hm1Full
          · obtain ⟨hThetaF, hConj1⟩ := hokCj rfl
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJmu : ∀ (muBit : BitVec 64) (sb2 : L0CardBufs) (m2 : Mem 64),
                    L0CardBufsWf P.n P.p 1 sb2 →
                    sb2.poolPHiWs = sbC.poolPHiWs → sb2.poolBetaWs = sbC.poolBetaWs →
                    sb2.thetaCandWs = sbC.thetaCandWs → sb2.cjWs = cjWs1 →
                    sb2.curAssignBs = sbC.curAssignBs → sb2.stackBs = sbC.stackBs →
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      L0CardStateMem stPtr st1 sb2 ⋆ R) m2 →
                    True ∧ J (muBit, ()) m2 := fun muBit sb2 m2 hWf2 hPhi2 hBeta2 hTh2 hCj2 hCur2
                      hStk2 hm2 => by
                  refine ⟨trivial, hJ (muBit, ()) m2 ?_⟩; clear hJ
                  have hMin2 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat)
                      st1 sb2 (decodeAssign P.p sb2.curAssignBs ::
                        decodeStack P.p stride sb2.stackBs sp1.toNat) := by
                    rw [hCur2, hStk2]
                    exact ⟨hMinC.1, hMinC.2.1, fun hnf => by rw [hPhi2]; exact hMinC.2.2 hnf⟩
                  have hInv2 : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                      (decodePool P.p sb2.poolPHiWs sb2.poolBetaWs st1.poolLen.toNat)
                      (f64ValRat tol) (decodeAssign P.p sb2.curAssignBs ::
                        decodeStack P.p stride sb2.stackBs sp1.toNat) := by
                    rw [hPhi2, hBeta2, hCur2, hStk2]; exact hInvC
                  fsplit_wp (dfs_comp_dual_lower_int_wp (stC := st1) hSubHi hDual hScreen hVal
                    hL0Val hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl huPos hWf2 hPtC
                    (by rw [hTh2]; exact hThetaF) (by rw [hCur2, hTh2, hCj2]; exact hConj1)
                    hMin2 hInv2 hm2 (fun prO stA sbA mA h1 h2 h3 h4 h5 h6 h7 h8 h9 hmA =>
                      hJdualOut prO stA sbA mA h1 h2 h3 h4 (h5.trans hPhi2) (h6.trans hBeta2)
                        (h7.trans hStk2) h8
                        (fun hf => by
                          obtain ⟨s0, s1, m0, i0⟩ := h9 hf
                          exact ⟨fun q hq => s0 q (by rw [hCur2]; exact hq),
                            fun q hq => s1 q (by rw [hCur2]; exact hq), m0, i0⟩) hmA))
                clear hJ
                have hm1Exp := (cardDfsFullMem_iff_expMem st1 hPtC sb1 m1).mp hm1Full
                unfold CardDfsExpMem at hm1Exp
                sym =>
                  fsteps_nogrp
                  · ftactic =>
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
                        exact sep_cast hm1Full (by sep_perm)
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
                      have hWf2 : L0CardBufsWf P.n P.p 1 sb2 :=
                        ⟨hWf1.1, hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                          hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1, by rw [← hPp]; exact hgL,
                          hWf1.2.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.2⟩
                      have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0CardStateMem stPtr st1 sb2 ⋆ R) m2 := by
                        unfold L0CardStateMem
                        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hPtRW st1 hPtC
                        rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
                        exact sep_cast hm2 (by sep_perm)
                      sym =>
                        fstep
                        ftactic =>
                          have hJsan : ∀ muOut : BitVec 64, J (muOut, ()) m2 := fun muOut =>
                            hJ (muOut, ()) m2 (by
                              sym => fsteps_nogrp; tactic =>
                                exact (hJmu muOut sb2 m2 hWf2 rfl rfl rfl rfl rfl rfl hm2Full).2)
                          clear hJ
                          sym => fsteps_nogrp

#assert_std3 dfs_comp_stepD_leaf_wp
#assert_std3 dfs_comp_stepD_internal_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepD
