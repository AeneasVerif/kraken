/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompInv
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
# `NumOpt.Proofs.L0Card.DfsCompStepE`: Pure DFS Completeness Invariants & Step E WP (`M = 1`)

Shared pure completeness invariants (`DfsCompPoolMin`, stack-depth & tree-budget preservation) and
failure-free completeness WP proofs for Step E (`dfs_comp_push_wp`, `dfs_comp_stepE_leaf_wp`,
`dfs_comp_stepE_wp`) of `bwen_l0_card_dfs_core` (`M = 1`, BOTH `.atMost K` & `.exact K`,
`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepE

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompInv
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## Failure-Free Completeness Step E WP Proofs (`dfs_comp_stepE_wp`, `<= std3`) -/

private theorem dfs_comp_push_finish {P : UnifiedProb} {lam0 : RVec P.p}
    {flags tol : BitVec 64} {st0 stA : BwenL0CardStateStruct} {sbA : L0CardBufs}
    {aOrig : Fin P.p → NodeState} {spCur bestJ : BitVec 64}
    {ca cb : List (BitVec 8)} {va vb : BitVec 8} {sa sb : NodeState}
    (hPpMax : P.p ≤ l0CardMaxP)
    (hStrBv : ((BitVec.ofNat 64 P.p + 7#64) &&& ~~~7#64).toNat = bwenAlign8 P.p)
    (hWfA : L0CardBufsWf P.n P.p 1 sbA)
    (hspNext : (spCur + 2#64).toNat = spCur.toNat + 2)
    (hsp2Le2 : spCur.toNat + 2 ≤ P.p + 2)
    (hcaL : ca.length = bwenAlign8 P.p) (hcbL : cb.length = bwenAlign8 P.p)
    (hbjLt : bestJ.toNat < P.p)
    (hcEq : ∀ q : Fin P.p, q.val < P.p →
      ca.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8 ∧
      cb.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8)
    (hva : decodeNodeState va = sa) (hvb : decodeNodeState vb = sb)
    (hord : (sa = .fixed0 ∧ sb = .fixed1) ∨ (sa = .fixed1 ∧ sb = .fixed0))
    (hDepthS : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbA.stackBs) spCur.toNat)
    (hDepthA : undecCount aOrig + spCur.toNat ≤ P.p)
    (hScr0 : ∀ q : Fin P.p, aOrig q = .fixed0 → decodeAssign P.p sbA.curAssignBs q = .fixed0)
    (hScr1 : ∀ q : Fin P.p, aOrig q = .fixed1 → decodeAssign P.p sbA.curAssignBs q = .fixed1)
    (huOrig : 0 < undecCount aOrig) (hkOrig : nodeFixed1Count aOrig < st0.cardK.toNat)
    (hbjU : decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbjLt⟩ = .undec)
    (hkA' : nodeFixed1Count (decodeAssign P.p sbA.curAssignBs) ≤ st0.cardK.toNat)
    (hBudg : stA.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (aOrig :: decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat) ≤
      cardTreeBound P.p st0.cardK.toNat + 1)
    (hMinOpen : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hInvOpen : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat)) :
    let stride := bwenAlign8 P.p
    let strideBV := (BitVec.ofNat 64 P.p + 7#64) &&& ~~~7#64
    let ca' := ca.set bestJ.toNat va
    let cb' := cb.set bestJ.toNat vb
    let sbs' := sbA.stackBs.take (spCur.toNat * stride) ++ ca' ++ cb' ++
      sbA.stackBs.drop ((spCur.toNat + 2) * stride)
    let sbNext : L0CardBufs := { sbA with stackBs := sbs' }
    L0CardBufsWf P.n P.p 1 sbNext ∧
    StackDepthInv (decodeStackSlot P.p stride sbs') (spCur + 2#64).toNat ∧
    stA.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat (decodeStack P.p stride sbs' (spCur + 2#64).toNat) ≤
      cardTreeBound P.p st0.cardK.toNat ∧
    DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbNext
      (decodeStack P.p stride sbNext.stackBs (spCur + 2#64).toNat) ∧
    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbNext.poolPHiWs sbNext.poolBetaWs stA.poolLen.toNat) (f64ValRat tol)
      (decodeStack P.p stride sbNext.stackBs (spCur + 2#64).toNat) ∧
    array (t := i8) st0.pStackBuf sbs' =
      (array (t := i8) (st0.pStackBuf + spCur * strideBV) ca' ⋆
        array (t := i8) (st0.pStackBuf + (spCur + 1#64) * strideBV) cb' ⋆
        (array (t := i8) st0.pStackBuf (sbA.stackBs.take (spCur.toNat * stride)) ⋆
          array (t := i8)
            (st0.pStackBuf + (spCur + 1#64) * strideBV + BitVec.ofNat 64 stride)
            (sbA.stackBs.drop ((spCur.toNat + 2) * stride)))) := by
  intro stride strideBV ca' cb' sbs' sbNext
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hca'L : ca'.length = stride := by simp [ca', hcaL, stride]
  have hcb'L : cb'.length = stride := by simp [cb', hcbL, stride]
  obtain ⟨hStk'L, hPre, hcas, hcbs, hRej⟩ :=
    array_i8_two_slots_rejoin (base := st0.pStackBuf)
      hWfA.2.2.2.2.2.2.2.2.2 hca'L hcb'L hsp2Le2 rfl hPpMax rfl hStrBv
  have hcaDec : ∀ q : Fin P.p, decodeNodeState (ca'.getD q.val 0#8) =
      setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ sa q := fun q => by
    unfold setAssign; by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
    · subst hq; rw [list_set_getD_eq ca 0#8 bestJ.toNat bestJ.toNat va (by omega)]; simp [hva]
    · have hne : q.val ≠ bestJ.toNat := fun h => hq (Fin.ext h)
      rw [list_set_getD_eq ca 0#8 bestJ.toNat q.val va (by omega)]
      simp only [hne, ↓reduceIte, hq]; rw [(hcEq q q.isLt).1]; rfl
  have hcbDec : ∀ q : Fin P.p, decodeNodeState (cb'.getD q.val 0#8) =
      setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ sb q := fun q => by
    unfold setAssign; by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
    · subst hq; rw [list_set_getD_eq cb 0#8 bestJ.toNat bestJ.toNat vb (by omega)]; simp [hvb]
    · have hne : q.val ≠ bestJ.toNat := fun h => hq (Fin.ext h)
      rw [list_set_getD_eq cb 0#8 bestJ.toNat q.val vb (by omega)]
      simp only [hne, ↓reduceIte, hq]; rw [(hcEq q q.isLt).2]; rfl
  have hDecPush : decodeStack P.p stride sbs' (spCur + 2#64).toNat =
      setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ sb ::
      setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ sa ::
      decodeStack P.p stride sbA.stackBs spCur.toNat := by
    rw [hspNext]; exact decodeStack_push2 hpLeStr hPre hcas hcbs hcaDec hcbDec
  refine ⟨⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
    hWfA.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.2.1,
    hWfA.2.2.2.2.2.2.2.2.1, hStk'L⟩, ?_, ?_, ?_, ?_, hRej⟩
  · rw [hspNext]
    refine stackDepthInv_branch_both hDepthS hDepthA hScr0 hScr1 hbjU hord
      (fun k hk => by
        funext q; unfold decodeStackSlot
        have h1 : k * stride + q.val < spCur.toNat * stride := by
          have h2 : (k + 1) * stride ≤ spCur.toNat * stride := Nat.mul_le_mul_right stride hk
          rw [Nat.succ_mul] at h2; omega
        rw [hPre _ h1])
      (by funext q; unfold decodeStackSlot; rw [hcas q, hcaDec q])
      (by funext q; unfold decodeStackSlot; rw [hcbs q, hcbDec q])
  · rw [hDecPush]
    have hpot := cardStackPotential_branch_comm st0.cardK.toNat
      hScr0 hScr1 huOrig hkOrig hbjU hkA' hord
      (decodeStack P.p stride sbA.stackBs spCur.toNat)
    dsimp only [stride] at hpot ⊢; omega
  · dsimp only [sbNext]; rw [hDecPush]
    exact dfsCompPoolMin_branch ⟨bestJ.toNat, hbjLt⟩ hMinOpen rfl hord
  · dsimp only [sbNext]; rw [hDecPush]
    have hbr := unifiedL0_topm_branch hInvOpen ⟨bestJ.toNat, hbjLt⟩
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbr.2
    · exact hbr.1

private theorem dfs_comp_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap bestJ jVal spCur : BitVec 64}
    {pruned : Bool} {JstepE : Cont [i64, i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {aOrig : Fin P.p → NodeState} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hspLe : spCur.toNat ≤ P.p + 1)
    (hWfA : L0CardBufsWf P.n P.p 1 sbA) (hPtA : L0CardPtEq stA st0)
    (hPrInv : pruned = true →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbA.stackBs) spCur.toNat ∧
      stA.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat ∧
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
        (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hUnInv : pruned = false →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbA.stackBs) spCur.toNat ∧
      undecCount aOrig + spCur.toNat ≤ P.p ∧
      1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat ∧
      (∀ q : Fin P.p, aOrig q = .fixed0 → decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
      (∀ q : Fin P.p, aOrig q = .fixed1 → decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
      nodeFixed1Count (decodeAssign P.p sbA.curAssignBs) ≤ st0.cardK.toNat ∧
      (∃ hbj : bestJ.toNat < P.p,
        decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbj⟩ = .undec) ∧
      stA.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (aOrig :: decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat + 1 ∧
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs spCur.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hStepEOut : ∀ (jN spN : BitVec 64) (prN : Bool) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stA.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbN'
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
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
          spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
          sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
          StackDepthInv (decodeStackSlot P.p stride sbN'.stackBs) spN.toNat →
          stA.nodesExplored.toNat +
            cardStackPotential st0.cardK.toNat (decodeStack P.p stride sbN'.stackBs spN.toNat) ≤
            cardTreeBound P.p st0.cardK.toNat →
          DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbN'
            (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
            (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
            (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
          J (jN, spN, ()) mN' := fun jN spN sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 hmN' =>
        hJ (jN, spN, ()) mN' (by
          sym => fsteps_nogrp; tactic =>
            exact hStepEOut jN spN pruned sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 hmN')
      clear hJ
      cases pruned
      · obtain ⟨hDepthS, hDepthA, huOrig, hkOrig, hScr0, hScr1, hkA', ⟨hbjLt, hbjU⟩,
          hBudg, hMinOpen, hInvOpen⟩ := hUnInv rfl
        have hsp2Le1 : spCur.toNat + 2 ≤ P.p + 1 := by omega
        have hsp2Le2 : spCur.toNat + 2 ≤ P.p + 2 := by omega
        have hspNext : (spCur + 2#64).toNat = spCur.toNat + 2 := by
          have := bv64_add_toNat spCur 2#64
            (by simp only [BitVec.toNat_ofNat]; unfold l0CardMaxP at hPpMax; omega)
          simp only [BitVec.toNat_ofNat] at this; omega
        have hcapToNat : (ps.p + 2#64).toNat = P.p + 2 := by
          have := bv64_add_toNat ps.p 2#64
            (by simp only [BitVec.toNat_ofNat]; unfold l0CardMaxP at hPpMax; omega)
          simp only [BitVec.toNat_ofNat] at this; omega
        have hmAExp := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
        clear hmAFull; unfold CardDfsExpMem at hmAExp
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hNotFail : ¬(ps.p.toNat ≤ bestJ.toNat) ∧
                ¬((ps.p + 2#64).toNat < (spCur + 2#64).toNat) := by omega
            clear hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
                have hbetaLA : sbA.betaCandWs.length = P.p := hWfA.2.2.1
                have hTwo := array_i8_two_slots_split (base := st0.pStackBuf)
                  hWfA.2.2.2.2.2.2.2.2.2 hsp2Le2 rfl hPpMax rfl hStrBv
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
                    Nat.mul_le_mul_right stride hsp2Le2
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
                  rw [hTwo] at hmAExp; exact sep_cast hmAExp (by sep_perm)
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
                  (fun Jp hJp => by
                    sym => fsteps_nogrp; tactic =>
                      exact ⟨Nat.zero_le _, caInit, cbInit, hcaL0, hcbL0,
                        fun _ h => by simp at h, hmATwo⟩)
                  (fun Jp (j2, ()) mP2 ⟨hjLe2, ca, cb, hcaL, hcbL, hcEq, hmP2⟩ ihP2 => ?_)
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
                          True ∧ J () mF := fun va vb sa sb mF hva hvb hord hmF => by
                        refine ⟨trivial, hJ () mF ?_⟩; clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            have hpEqBv : ps.p = BitVec.ofNat 64 P.p :=
                              BitVec.eq_of_toNat_eq (by
                                rw [hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                                unfold l0CardMaxP at hPpMax; omega)
                            have hStrBv' : ((BitVec.ofNat 64 P.p + 7#64) &&& ~~~7#64).toNat =
                                bwenAlign8 P.p := by rw [← hpEqBv]; exact hStrBv
                            obtain ⟨hWfN, hDepthN, hBudgN, hMinN, hInvNext, hRej⟩ :=
                              dfs_comp_push_finish (flags := flags) (tol := tol) (st0 := st0)
                                (stA := stA) (sbA := sbA) (aOrig := aOrig) hPpMax hStrBv' hWfA
                                hspNext hsp2Le2 hcaL hcbL hbjLt
                                (fun q hq => hcEq q (by omega)) hva hvb hord hDepthS hDepthA
                                hScr0 hScr1 huOrig hkOrig hbjU hkA' hBudg hMinOpen hInvOpen
                            let sbs' := sbA.stackBs.take (spCur.toNat * stride) ++
                              ca.set bestJ.toNat va ++ cb.set bestJ.toNat vb ++
                              sbA.stackBs.drop ((spCur.toNat + 2) * stride)
                            let sbNext : L0CardBufs := { sbA with stackBs := sbs' }
                            refine hJif j2 (spCur + 2#64) sbNext mF
                              (by rw [hspNext]; exact hsp2Le1) hWfN rfl rfl
                              hDepthN hBudgN hMinN hInvNext ?_
                            refine (cardDfsFullMem_iff_expMem stA hPtA sbNext mF).mpr ?_
                            unfold CardDfsExpMem; dsimp only [sbNext]
                            rw [← hpEqBv] at hRej; rw [hRej]
                            exact sep_cast hmF (by sep_perm)
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            exact (hJflip 1#8 2#8 .fixed0 .fixed1 _ rfl rfl (Or.inl ⟨rfl, rfl⟩)
                              (by framecalc)).2
                        · tactic =>
                            exact (hJflip 2#8 1#8 .fixed1 .fixed0 _ rfl rfl (Or.inr ⟨rfl, rfl⟩)
                              (by framecalc)).2
      · obtain ⟨hDepthS, hBudg, hMinPr, hInvPr⟩ := hPrInv rfl
        sym =>
          fsteps_nogrp
          tactic =>
            exact hJif jVal spCur sbA mA hspLe hWfA rfl rfl hDepthS hBudg hMinPr hInvPr hmAFull

private theorem dfs_comp_stepE_leaf_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap sp1 jVal up : BitVec 64}
    {pruned : Bool} {Jpost : Cont [i64, i64, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {aOrig : Fin P.p → NodeState} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64) (hPrF : pruned = false)
    (hDepthS : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbA.stackBs) sp1.toNat)
    (hDepthA : undecCount aOrig + sp1.toNat ≤ P.p)
    (huOrig : 1 ≤ undecCount aOrig) (hkOrig : nodeFixed1Count aOrig < st0.cardK.toNat)
    (hupCnt : up.toNat = nodeUndecCount (decodeAssign P.p sbA.curAssignBs))
    (hBudg : stA.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (aOrig :: decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ≤
      cardTreeBound P.p st0.cardK.toNat + 1)
    (hWfA : L0CardBufsWf P.n P.p 1 sbA) (hPtA : L0CardPtEq stA st0)
    (hMinOpen : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hInvOpen : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hOut : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
      spO.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbO →
      sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
      (prO = true →
        StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbO.stackBs) spO.toNat ∧
        stA.nodesExplored.toNat +
          cardStackPotential st0.cardK.toNat
            (decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat) ≤
          cardTreeBound P.p st0.cardK.toNat ∧
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbO
          (decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
          (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbO.stackBs spO.toNat)) →
      (prO = false →
        sbO = sbA ∧ spO = sp1 ∧ 0 < up.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stA sbO ⋆ R) mO →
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
  have hsp1LeP : sp1.toNat ≤ P.p := by omega
  have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
  have hmAExp := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
  clear hmAFull; unfold CardDfsExpMem at hmAExp
  unfold dfsStepELeafSub
  sym =>
    fstep
    ftactic =>
      have hJleaf : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs) (mO : Mem 64),
          spO.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbO →
          sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
          (prO = true →
            StackDepthInv (decodeStackSlot P.p stride sbO.stackBs) spO.toNat ∧
            stA.nodesExplored.toNat +
              cardStackPotential st0.cardK.toNat
                (decodeStack P.p stride sbO.stackBs spO.toNat) ≤
              cardTreeBound P.p st0.cardK.toNat ∧
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbO
              (decodeStack P.p stride sbO.stackBs spO.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
              (f64ValRat tol) (decodeStack P.p stride sbO.stackBs spO.toNat)) →
          (prO = false → sbO = sbA ∧ spO = sp1 ∧ 0 < up.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbO ⋆ R) mO →
          J (jO, spO, prO, ()) mO := fun jO spO prO sbO mO h1 h2 h3 h4 h5 h6 hmO =>
        hJ (jO, spO, prO, ()) mO (by
          sym => fsteps_nogrp; tactic => exact hOut jO spO prO sbO mO h1 h2 h3 h4 h5 h6 hmO)
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hup0 : up.toNat = 0 := by rw [show up = 0#64 from by assumption]; rfl
            have huLeaf : undecCount (decodeAssign P.p sbA.curAssignBs) = 0 := by
              rw [undecCount_eq_nodeUndecCount, ← hupCnt, hup0]
            have hsp1Next : (sp1 + 1#64).toNat = sp1.toNat + 1 :=
              bv64_add1_toNat sp1 (by unfold l0CardMaxP at hPpMax; omega)
            have hcapToNat : (ps.p + 2#64).toNat = P.p + 2 := by
              have := bv64_add_toNat ps.p 2#64
                (by simp only [BitVec.toNat_ofNat]; unfold l0CardMaxP at hPpMax; omega)
              simp only [BitVec.toNat_ofNat] at this; omega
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
              rw [hOne] at hmAExp; exact sep_cast hmAExp (by sep_perm)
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
              (fun Jl hJl => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨Nat.zero_le _, lfInit, hlfL0, fun _ h => by simp at h, hmAOne⟩)
              (fun Jl (jL, ()) mL ⟨hjLLe, lf, hlfL, hlfEq, hmL⟩ ihL => ?_)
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
                    simp [List.getD_eq_getElem?_getD, hqj, show jL.toNat < lf.length by omega]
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
                  have hDec1 : decodeStack P.p stride sbs' (sp1 + 1#64).toNat =
                      decodeAssign P.p sbA.curAssignBs ::
                        decodeStack P.p stride sbA.stackBs sp1.toNat := by
                    rw [hsp1Next]
                    exact decodeStack_push1 hpLeStr hPre hcs
                      (fun q => by rw [hlfEq q (by omega)]; rfl)
                  have hDepthN : StackDepthInv (decodeStackSlot P.p stride sbs')
                      (sp1 + 1#64).toNat := by
                    rw [hsp1Next]
                    refine stackDepthInv_repush_leaf hDepthS hsp1LeP (fun k hk => by
                      funext q; unfold decodeStackSlot
                      have h1 : k * stride + q.val < sp1.toNat * stride := by
                        have h2 : (k + 1) * stride ≤ sp1.toNat * stride :=
                          Nat.mul_le_mul_right stride hk
                        rw [Nat.succ_mul] at h2; omega
                      rw [hPre _ h1]) ?_
                    have hslot : decodeStackSlot P.p stride sbs' sp1.toNat =
                        decodeAssign P.p sbA.curAssignBs := by
                      funext q; unfold decodeStackSlot decodeAssign
                      rw [hcs q, hlfEq q (by omega)]
                    rw [hslot]; exact huLeaf
                  have hBudgN : stA.nodesExplored.toNat +
                      cardStackPotential st0.cardK.toNat
                        (decodeStack P.p stride sbs' (sp1 + 1#64).toNat) ≤
                      cardTreeBound P.p st0.cardK.toNat := by
                    rw [hDec1]
                    have hpot := cardStackPotential_repush_leaf_le st0.cardK.toNat
                      huOrig hkOrig huLeaf (decodeStack P.p stride sbA.stackBs sp1.toNat)
                    dsimp only [stride] at hpot ⊢; omega
                  refine hJleaf jL (sp1 + 1#64) true sbNext mL (by rw [hsp1Next]; omega)
                    ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
                      hWfA.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.1, hWfA.2.2.2.2.2.2.2.1,
                      hWfA.2.2.2.2.2.2.2.2.1, hStk'L⟩
                    rfl rfl
                    (fun _ => ⟨hDepthN, hBudgN,
                      by dsimp only [sbNext]; rw [hDec1]; exact hMinOpen,
                      by dsimp only [sbNext]; rw [hDec1]; exact hInvOpen⟩)
                    (fun h => nomatch h)
                    ((cardDfsFullMem_iff_expMem stA hPtA sbNext mL).mpr (by
                      unfold CardDfsExpMem; dsimp only [sbNext]
                      rw [hRej]; exact sep_cast hmL (by sep_perm)))
        · tactic =>
            have hupNe : up ≠ 0#64 := by assumption
            have hupPos : 0 < up.toNat :=
              Classical.byContradiction fun h0 =>
                hupNe (BitVec.eq_of_toNat_eq (by change up.toNat = 0; omega))
            exact hJleaf jVal sp1 false sbA mA (by omega) hWfA rfl rfl
              (fun h => nomatch h) (fun _ => ⟨rfl, rfl, hupPos⟩)
              ((cardDfsFullMem_iff_expMem stA hPtA sbA mA).mpr hmAExp)

/-- Failure-free completeness Step E WP (`M = 1`, `<= std3`). -/
public theorem dfs_comp_stepE_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV strideBV stackCap sp1 jVal : BitVec 64}
    {exactCard wasLeaf pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0CardStateStruct}
    {sbA : L0CardBufs} {aOrig : Fin P.p → NodeState} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK)
    (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hExactDef : exactCard = ((flags &&& 1#64) != 0#64))
    (hsp1Le : sp1.toNat ≤ P.p + 1)
    (hWfA : L0CardBufsWf P.n P.p 1 sbA) (hPtA : L0CardPtEq stA st0)
    (hPrInv : pruned = true →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbA.stackBs) sp1.toNat ∧
      stA.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat ∧
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
        (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol) (decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hUnInv : pruned = false →
      wasLeaf = false ∧
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbA.stackBs) sp1.toNat ∧
      undecCount aOrig + sp1.toNat ≤ P.p ∧
      1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat ∧
      (∀ q : Fin P.p, aOrig q = .fixed0 → decodeAssign P.p sbA.curAssignBs q = .fixed0) ∧
      (∀ q : Fin P.p, aOrig q = .fixed1 → decodeAssign P.p sbA.curAssignBs q = .fixed1) ∧
      stA.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (aOrig :: decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat + 1 ∧
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat) ∧
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
        (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbA.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stA sbA ⋆ R) mA)
    (hLoopBack : ∀ (jN spN : BitVec 64) (sbN' : L0CardBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
      sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stA.nodesExplored.toNat +
        cardStackPotential st0.cardK.toNat
          (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        cardTreeBound P.p st0.cardK.toNat →
      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbN'
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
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
          spN.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbN' →
          sbN'.poolPHiWs = sbA.poolPHiWs → sbN'.poolBetaWs = sbA.poolBetaWs →
          StackDepthInv (decodeStackSlot P.p stride sbN'.stackBs) spN.toNat →
          stA.nodesExplored.toNat +
            cardStackPotential st0.cardK.toNat (decodeStack P.p stride sbN'.stackBs spN.toNat) ≤
            cardTreeBound P.p st0.cardK.toNat →
          DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbN'
            (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
            (decodePool P.p sbN'.poolPHiWs sbN'.poolBetaWs stA.poolLen.toNat)
            (f64ValRat tol) (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stA sbN' ⋆ R) mN' →
          J (jN, spN, prN, ()) mN' := fun jN spN prN sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 hmN' =>
        hJ (jN, spN, prN, ()) mN' (by
          sym => fsteps_nogrp; tactic =>
            exact hLoopBack jN spN sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 hmN')
      clear hJ
      cases pruned
      · obtain ⟨hNotLeaf, hDepthS, hDepthA, huOrig, hkOrig, hScr0, hScr1, hBudg,
          hMinOpen, hInvOpen⟩ := hUnInv rfl
        subst hNotLeaf
        have hmAExp := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
        clear hmAFull; unfold CardDfsExpMem at hmAExp
        have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.2.2.2.1
        have hbetaLA : sbA.betaCandWs.length = P.p := hWfA.2.2.1
        have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let ν := decodeAssign P.p sbA.curAssignBs
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i64, i64, i64, .bool, i64, f64])
              (fun (j, k1p, up, zcp, bestJ, _, ()) =>
                j.toNat ≤ P.p ∧
                k1p.toNat = prefixCount (fun q => ν q == .fixed1) j.toNat ∧
                up.toNat = prefixCount (fun q => ν q == .undec) j.toNat ∧
                (zcp = true → ∃ q : Fin P.p, ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) ∧
                (up.toNat = 0 → bestJ = ps.p) ∧
                (0 < up.toNat → ∃ h : bestJ.toNat < P.p, ν ⟨bestJ.toNat, h⟩ = .undec))
              (fun (j, _, _, _, _, _, ()) => P.p - j.toNat)
              (fun Jrc hJrc => by
                sym => fsteps_nogrp; tactic =>
                  exact ⟨Nat.zero_le _, rfl, rfl, (fun h => nomatch h), fun _ => rfl,
                    fun h => by change 0 < 0 at h; omega⟩)
              (fun Jrc (j, k1p, up, zcp, bestJ, bestSc, ())
                ⟨hjLe, hk1p, hup, hzcp, hbj0, hbjPos⟩ ihR => ?_)
            sym =>
              fsteps_nogrp
              · fstep
                ftactic =>
                  have hjLt : j.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                  have hJbody : ∀ (k1n un : BitVec 64) (zcn : Bool) (bjn bsn : BitVec 64),
                      k1n.toNat = prefixCount (fun q => ν q == .fixed1) (j.toNat + 1) →
                      un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
                      (zcn = true → ∃ q : Fin P.p,
                        ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
                      (un.toNat = 0 → bjn = ps.p) →
                      (0 < un.toNat → ∃ h : bjn.toNat < P.p, ν ⟨bjn.toNat, h⟩ = .undec) →
                      J (k1n, un, zcn, bjn, bsn, ()) mA :=
                    fun k1n un zcn bjn bsn hk1n hun hzcn hb0 hbp =>
                      hJ (k1n, un, zcn, bjn, bsn, ()) mA (by
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hj1]; omega
                          · tactic => rw [hj1]; exact ⟨by omega, hk1n, hun, hzcn, hb0, hbp⟩)
                  clear hJ
                  have hcurG : sbA.curAssignBs[j.toNat]'(by omega) =
                      sbA.curAssignBs.getD j.toNat 0#8 :=
                    getElem_eq_getD sbA.curAssignBs 0#8 (by omega) rfl
                  have hk1Le : k1p.toNat ≤ j.toNat := by rw [hk1p]; exact prefixCount_le _ _ hjLe
                  have huLe : up.toNat ≤ j.toNat := by rw [hup]; exact prefixCount_le _ _ hjLe
                  sym =>
                    fsteps_nogrp
                    · fstep
                      ftactic =>
                        have hs2 : sbA.curAssignBs[j.toNat]'(by omega) = 2#8 :=
                          (bv8_zext32_eq_iff _ 2 (by omega)).mp (by assumption)
                        have hνj : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                          dsimp only [ν]; unfold decodeAssign; rw [← hcurG, hs2]; rfl
                        have hk1_1 := bv64_add1_toNat k1p (by unfold l0CardMaxP at hPpMax; omega)
                        have hJzc : ∀ zcn : Bool,
                            (zcn = true → ∃ q : Fin P.p,
                              ν q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0) →
                            J (zcn, ()) mA := fun zcn hzcn =>
                          hJ (zcn, ()) mA (by
                            sym =>
                              fsteps_nogrp
                              · tactic => rw [hk1_1, hk1p, prefixCount_succ _ hjLt, hνj]; simp
                              · tactic => rw [hup, prefixCount_succ _ hjLt, hνj]; simp
                              · tactic => exact hzcn
                              · tactic => exact hbj0
                              · tactic => exact hbjPos)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              intro _
                              have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                ⟨j.toNat, hjLt⟩
                              have hloE := getElem_eq_getD pb.loWs 0#64
                                (show j.toNat < pb.loWs.length by omega) rfl
                              have hhiE := getElem_eq_getD pb.hiWs 0#64
                                (show j.toNat < pb.hiWs.length by omega) rfl
                              exact ⟨⟨j.toNat, hjLt⟩, hνj,
                                decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1
                                  (by rw [← hloE]; assumption),
                                decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2
                                  (by rw [← hhiE]; assumption)⟩
                          · tactic => exact hzcp
                          · tactic => exact hzcp
                    · fstep
                      ftactic =>
                        have hsNe2 : sbA.curAssignBs[j.toNat]'(by omega) ≠ 2#8 := fun h =>
                          (by assumption :
                            (sbA.curAssignBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32)
                            ((bv8_zext32_eq_iff _ 2 (by omega)).mpr h)
                        have hJelse : ∀ (un bjn bsn : BitVec 64),
                            un.toNat = prefixCount (fun q => ν q == .undec) (j.toNat + 1) →
                            (un.toNat = 0 → bjn = ps.p) →
                            (0 < un.toNat → ∃ h : bjn.toNat < P.p, ν ⟨bjn.toNat, h⟩ = .undec) →
                            J (un, bjn, bsn, ()) mA := fun un bjn bsn hun hb0 hbp =>
                          hJ (un, bjn, bsn, ()) mA (by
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
                              · tactic => exact hb0
                              · tactic => exact hbp)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · fstep
                            ftactic =>
                              have hsNe1 : sbA.curAssignBs[j.toNat]'(by omega) ≠ 1#8 := fun h =>
                                (by assumption :
                                    (sbA.curAssignBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32)
                                  ((bv8_zext32_eq_iff _ 1 (by omega)).mpr h)
                              have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                                dsimp only [ν]; unfold decodeAssign; rw [← hcurG]
                                unfold decodeNodeState; simp [hsNe1, hsNe2]
                              have hu_1 := bv64_add1_toNat up
                                (by unfold l0CardMaxP at hPpMax; omega)
                              have huEq : (up + 1).toNat =
                                  prefixCount (fun q => ν q == .undec) (j.toNat + 1) := by
                                rw [hu_1, hup, prefixCount_succ _ hjLt, hνu]; simp
                              have hJsc : ∀ sc : BitVec 64, J (sc, ()) mA := fun sc =>
                                hJ (sc, ()) mA (by
                                  sym =>
                                    fstep
                                    ftactic =>
                                      have hJbest : ∀ (bjn bsn : BitVec 64),
                                          (∃ h : bjn.toNat < P.p, ν ⟨bjn.toNat, h⟩ = .undec) →
                                          J (bjn, bsn, ()) mA := fun bjn bsn hbp =>
                                        hJ (bjn, bsn, ()) mA (by
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => exact huEq
                                            · tactic => intro h; rw [hu_1] at h; omega
                                            · tactic => intro _; exact hbp)
                                      clear hJ
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact ⟨hjLt, hνu⟩
                                        · tactic => exact ⟨hjLt, hνu⟩
                                        · tactic =>
                                            have hneP : bestJ ≠ ps.p := by assumption
                                            have hupPos : 0 < up.toNat :=
                                              Classical.byContradiction fun h0 =>
                                                hneP (hbj0 (by omega))
                                            exact hbjPos hupPos)
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                all_goals (tactic => exact hJsc _)
                          · tactic =>
                              have hs1 : sbA.curAssignBs[j.toNat]'(by omega) = 1#8 :=
                                (bv8_zext32_eq_iff _ 1 (by omega)).mp (by assumption)
                              have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by
                                dsimp only [ν]; unfold decodeAssign; rw [← hcurG, hs1]; rfl
                              rw [hup, prefixCount_succ _ hjLt, hν0]; simp
                          · tactic => exact hbj0
                          · tactic => exact hbjPos
              · fstep
                ftactic =>
                  have hjEqP : j.toNat = P.p := by omega
                  have hk1All : k1p.toNat = nodeFixed1Count ν := by
                    rw [hk1p, hjEqP, prefixCount_full]; rfl
                  have huAll : up.toNat = nodeUndecCount ν := by
                    rw [hup, hjEqP, prefixCount_full]; rfl
                  have hBudgPr : stA.nodesExplored.toNat +
                      cardStackPotential st0.cardK.toNat
                        (decodeStack P.p stride sbA.stackBs sp1.toNat) ≤
                      cardTreeBound P.p st0.cardK.toNat := by
                    have hpot := cardStackPotential_prune_le st0.cardK.toNat aOrig
                      (decodeStack P.p stride sbA.stackBs sp1.toNat)
                    dsimp only [stride] at hpot ⊢; omega
                  have hJpost : ∀ (jO spO : BitVec 64) (prO : Bool) (sbO : L0CardBufs)
                      (mO : Mem 64),
                      spO.toNat ≤ P.p + 1 → L0CardBufsWf P.n P.p 1 sbO →
                      sbO.poolPHiWs = sbA.poolPHiWs → sbO.poolBetaWs = sbA.poolBetaWs →
                      (prO = true →
                        StackDepthInv (decodeStackSlot P.p stride sbO.stackBs) spO.toNat ∧
                        stA.nodesExplored.toNat +
                          cardStackPotential st0.cardK.toNat
                            (decodeStack P.p stride sbO.stackBs spO.toNat) ≤
                          cardTreeBound P.p st0.cardK.toNat ∧
                        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbO
                          (decodeStack P.p stride sbO.stackBs spO.toNat) ∧
                        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                          (decodePool P.p sbO.poolPHiWs sbO.poolBetaWs stA.poolLen.toNat)
                          (f64ValRat tol) (decodeStack P.p stride sbO.stackBs spO.toNat)) →
                      (prO = false → sbO = sbA ∧ spO = sp1 ∧ 0 < up.toNat ∧
                        nodeFixed1Count ν ≤ st0.cardK.toNat) →
                      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0CardStateMem stPtr stA sbO ⋆ R) mO →
                      J (jO, spO, prO, ()) mO :=
                    fun jO spO prO sbO mO hspO hWfO hPhiO hBetaO hPrO hUnO hmO =>
                      hJ (jO, spO, prO, ()) mO (by
                        fsplit_wp (dfs_comp_push_wp (aOrig := aOrig) hVal hL0Val rfl rfl rfl
                          hspO hWfO hPtA hPrO (fun hpf => by
                            obtain ⟨rfl, rfl, hupPos, hkLeK⟩ := hUnO hpf
                            exact ⟨hDepthS, hDepthA, huOrig, hkOrig, hScr0, hScr1, hkLeK,
                              hbjPos hupPos, hBudg, hMinOpen, hInvOpen⟩)
                          hmO
                          (fun jN spN prN sbN' mN' h1 h2 h3 h4 h5 h6 h7 h8 hmN' =>
                            hStepEOut jN spN prN sbN' mN' h1 h2 (h3.trans hPhiO) (h4.trans hBetaO)
                              h5 h6 h7 h8 hmN')))
                  clear hJ
                  have hJpostA_pr :
                      DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stA sbA
                        (decodeStack P.p stride sbA.stackBs sp1.toNat) →
                      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                        (f64ValRat tol) (decodeStack P.p stride sbA.stackBs sp1.toNat) →
                      J (j, sp1, true, ()) mA := fun hMinPr hInvPr =>
                    hJpost j sp1 true sbA mA hsp1Le hWfA rfl rfl
                      (fun _ => ⟨hDepthS, hBudgPr, hMinPr, hInvPr⟩) (fun h => nomatch h)
                      ((cardDfsFullMem_iff_expMem stA hPtA sbA mA).mpr hmAExp)
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzcp (by assumption)
                        exact hJpostA_pr
                          (dfsCompPoolMin_infeasible_zero_box hMinOpen q hqf1 hqlo hqhi)
                          (unifiedL0_topm_infeasible_zero_box hInvOpen q hqf1 hqlo hqhi)
                    · tactic =>
                        have hgt : st0.cardK.toNat < k1p.toNat := by assumption
                        have hgt' : (decodeCardMode flags st0.cardK.toNat).cap <
                            nodeFixed1Count ν := by rw [decodeCardMode_cap, ← hk1All]; exact hgt
                        exact hJpostA_pr
                          (dfsCompPoolMin_infeasible_gt hMinOpen hgt')
                          (unifiedL0_topm_infeasible_gt hInvOpen hgt')
                    · fstep
                      ftactic =>
                        have hk1LeK : nodeFixed1Count ν ≤ st0.cardK.toNat := by
                          have : ¬(st0.cardK.toNat < k1p.toNat) := by assumption
                          omega
                        have hJnotInf : J () mA := hJ () mA (by
                          have hmAFull' := (cardDfsFullMem_iff_expMem stA hPtA sbA mA).mpr hmAExp
                          fsplit_wp (dfs_comp_stepE_leaf_wp (aOrig := aOrig) hVal hL0Val rfl rfl rfl
                            rfl hDepthS hDepthA huOrig hkOrig huAll hBudg hWfA hPtA hMinOpen
                            hInvOpen hmAFull' (fun jO spO prO sbO mO h1 h2 h3 h4 h5 h6 hmO =>
                              hJpost jO spO prO sbO mO h1 h2 h3 h4 h5
                                (fun hpf => let ⟨a, b, c⟩ := h6 hpf; ⟨a, b, c, hk1LeK⟩) hmO)))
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
                                bv64_add_toNat k1p up (by unfold l0CardMaxP at hPpMax; omega)
                              have hLt : (k1p + up).toNat < st0.cardK.toNat := by assumption
                              rw [hMode] at hMinOpen hInvOpen hJpostA_pr
                              dsimp only [ν] at hk1All huAll
                              exact hJpostA_pr
                                (dfsCompPoolMin_exact_infeasible_lt hMinOpen (by omega))
                                (unifiedL0_topm_exact_infeasible_lt hInvOpen (by omega))
      · obtain ⟨hDepthS, hBudg, hMinPr, hInvPr⟩ := hPrInv rfl
        sym =>
          fsteps_nogrp
          tactic =>
            exact hStepEOut jVal sp1 true sbA mA hsp1Le hWfA rfl rfl
              hDepthS hBudg hMinPr hInvPr hmAFull

#assert_std3 dfs_comp_stepE_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepE
