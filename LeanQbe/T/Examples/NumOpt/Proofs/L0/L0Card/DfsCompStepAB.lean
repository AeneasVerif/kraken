/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompInv
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsCompStepC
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
# `NumOpt.Proofs.L0Card.DfsCompStepAB`: Step B (Leaf Collapse) & Step A (Pruning) Completeness WP

Proves `dfs_comp_stepB2_wp`, `dfs_comp_stepB_wp`, and `dfs_comp_stepA_wp` for
`bwen_l0_card_dfs_core` (`M = 1`, BOTH `.atMost K` & `.exact K`, `<= std3`, zero `sorry`,
zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepAB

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepC
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Helper for Finite-Box Zero-Conflict Negation -/

public theorem not_zero_box_of_lo_ne_zero {w : BitVec 64} {v hi : Rat}
    (hdec : decodeLoBound w = some (some v)) (hne : fcmpLeaf .eq .d w 0#64 = false) :
    ¬(v = 0 ∧ hi = 0) := by
  intro ⟨hv0, _⟩
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    have h1 := (fcmpLeaf_eq_zero_iff hf).mpr (by rw [hdec, hv0])
    rw [h1] at hne; cases hne
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec <;> cases hdec

public theorem not_zero_box_of_hi_ne_zero {w : BitVec 64} {lo v : Rat}
    (hdec : decodeHiBound w = some (some v)) (hne : fcmpLeaf .eq .d w 0#64 = false) :
    ¬(lo = 0 ∧ v = 0) := by
  intro ⟨_, hv0⟩
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    have h1 := (fcmpLeaf_eq_zero_iff hf).mpr (by rw [hdec, hv0])
    rw [h1] at hne; cases hne
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec <;> cases hdec

/-! ## 2. Step B2 (`exact_card && k1 + u == K` Collapse to `FIXED1`) -/

private theorem dfs_comp_stepB2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV sp1 : BitVec 64}
    {zc pruned : Bool} {JstepB : Cont [i64, i64, i64, .bool, .bool]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p} {hlo : ∀ j, P.lo j = some (loVal j)}
    {hhi : ∀ j, P.hi j = some (hiVal j)}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {R : Mem 64 → Prop} {mN : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hpBV : pBV = ps.p) (hkBV : kBV = st0.cardK)
    (hPrF : pruned = false) (hZcF : zc = false)
    (hMode : decodeCardMode flags st0.cardK.toNat = .exact st0.cardK.toNat)
    (hSumEq : nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) +
        nodeUndecCount (decodeAssign P.p sbN.curAssignBs) = st0.cardK.toNat)
    (hNoZcPrev : ∀ q : Fin P.p, decodeAssign P.p sbN.curAssignBs q = .fixed1 →
      ¬(loVal q = 0 ∧ hiVal q = 0))
    (hWfN : L0CardBufsWf P.n P.p 1 sbN) (hPtN : L0CardPtEq stN st0)
    (hMinOpen : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
      (decodeAssign P.p sbN.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hInvOpen : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbN.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbN ⋆ R) mN)
    (hOut : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool) (sbB : L0CardBufs) (mB : Mem 64),
      L0CardBufsWf P.n P.p 1 sbB →
      sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
      sbB.stackBs = sbN.stackBs →
      (prOut = true →
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
          (decodeStack P.p (bwenAlign8 P.p) sbB.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
          (decodeStack P.p (bwenAlign8 P.p) sbB.stackBs sp1.toNat)) →
      (prOut = false →
        uOut = 0#64 ∧
        (0#64 : BitVec 64).toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
        nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) = st0.cardK.toNat ∧
        (∀ q : Fin P.p, decodeAssign P.p sbB.curAssignBs q = .fixed1 →
          ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
        DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
          (decodeAssign P.p sbB.curAssignBs ::
            decodeStack P.p (bwenAlign8 P.p) sbB.stackBs sp1.toNat) ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
          (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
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
  have hMinCol : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbN
      (collapseUndecTo1 ν :: decodeStack P.p stride sbN.stackBs sp1.toNat) := by
    rw [hMode] at hMinOpen ⊢
    exact dfsCompPoolMin_collapse1 hMinOpen rfl hSumEq
  have hInvCol : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
      (collapseUndecTo1 ν :: decodeStack P.p stride sbN.stackBs sp1.toNat) := by
    rw [hMode] at hInvOpen ⊢
    exact unifiedL0_topm_exact_collapse_to1 hInvOpen hSumEq
  unfold dfsStepB2Sub
  refine wp_loop_inv (ts := [i64, .bool])
    (fun (j, zc', ()) mL =>
      j.toNat ≤ P.p ∧
      (zc' = true → ∃ q : Fin P.p, collapseUndecTo1 ν q = .fixed1 ∧
        P.lo q = some 0 ∧ P.hi q = some 0) ∧
      (zc' = false → ∀ q : Fin P.p, q.val < j.toNat → collapseUndecTo1 ν q = .fixed1 →
        ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
      ∃ curBs : List (BitVec 8),
        curBs.length = stride ∧
        (∀ q : Fin P.p, decodeAssign P.p curBs q =
          if q.val < j.toNat then collapseUndecTo1 ν q else ν q) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stN { sbN with curAssignBs := curBs } ⋆ R) mL)
    (fun (j, _, ()) _ => P.p - j.toNat)
    (fun Jb hJb => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.zero_le _, (fun h => nomatch h), (fun _ _ h => by simp at h),
          sbN.curAssignBs, hWfN.2.2.2.2.2.2.2.2.1, fun q => by simp [ν], hmNFull⟩)
    (fun Jb (j, zc', ()) mL ⟨hjLe, hzcT, hzcF, curBs, hcurL, hcurDec, hmLFull⟩ ihL => ?_)
  let sbL : L0CardBufs := { sbN with curAssignBs := curBs }
  have hmL := (cardDfsFullMem_iff_expMem stN hPtN sbL mL).mp hmLFull
  clear hmLFull; unfold CardDfsExpMem at hmL; dsimp only [sbL] at hmL
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        have hJnext : ∀ (zcN : Bool) (curBs' : List (BitVec 8)) (m1 : Mem 64),
            curBs'.length = stride →
            (zcN = true → ∃ q : Fin P.p, collapseUndecTo1 ν q = .fixed1 ∧
              P.lo q = some 0 ∧ P.hi q = some 0) →
            (zcN = false → ∀ q : Fin P.p, q.val < j.toNat + 1 → collapseUndecTo1 ν q = .fixed1 →
              ¬(loVal q = 0 ∧ hiVal q = 0)) →
            (∀ q : Fin P.p, decodeAssign P.p curBs' q =
              if q.val < j.toNat + 1 then collapseUndecTo1 ν q else ν q) →
            CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN
              { sbN with curAssignBs := curBs' } R m1 →
            J (zcN, ()) m1 := fun zcN curBs' m1 hcL' hzcTN hzcFN hcDec' hm1 =>
          hJ (zcN, ()) m1 (by
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  exact ⟨by rw [hj1]; omega, hzcTN,
                    fun hf q hq => hzcFN hf q (by rw [← hj1]; exact hq),
                    curBs', hcL', fun q => by rw [hj1]; exact hcDec' q,
                    (cardDfsFullMem_iff_expMem stN hPtN _ m1).mpr hm1⟩)
        clear hJ
        have hcurG := getElem_eq_getD curBs 0#8 (show j.toNat < curBs.length by omega) rfl
        have hνjEq : decodeNodeState (curBs.getD j.toNat 0#8) = ν ⟨j.toNat, hjLt⟩ := by
          have := hcurDec ⟨j.toNat, hjLt⟩
          simp only [Nat.lt_irrefl, ↓reduceIte] at this; exact this
        sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have hsNe1 : curBs[j.toNat]'(by omega) ≠ 1#8 := fun h =>
                (by assumption : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32)
                  ((bv8_zext32_eq_iff _ 1 (by omega)).mpr h)
              have hsNe2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h =>
                (by assumption : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32)
                  ((bv8_zext32_eq_iff _ 2 (by omega)).mpr h)
              have hνu : ν ⟨j.toNat, hjLt⟩ = .undec := by
                rw [← hνjEq, ← hcurG]; unfold decodeNodeState; simp [hsNe1, hsNe2]
              have hcol1 : collapseUndecTo1 ν ⟨j.toNat, hjLt⟩ = .fixed1 := by
                unfold collapseUndecTo1; rw [hνu]
              let curBs' := curBs.set j.toNat 2#8
              have hcL' : curBs'.length = stride := by simp [curBs', hcurL]
              have hcDec' : ∀ q : Fin P.p, decodeAssign P.p curBs' q =
                  if q.val < j.toNat + 1 then collapseUndecTo1 ν q else ν q := fun q => by
                unfold decodeAssign; dsimp only [curBs']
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
                  (zcN = false → ∀ q : Fin P.p, q.val < j.toNat + 1 →
                    collapseUndecTo1 ν q = .fixed1 → ¬(loVal q = 0 ∧ hiVal q = 0)) →
                  J (zcN, ()) m1 := fun zcN m1 hm1 hzcTN hzcFN =>
                hJ (zcN, ()) m1 (by
                  sym => fsteps_nogrp; tactic =>
                    exact hJnext zcN curBs' m1 hcL' hzcTN hzcFN hcDec' hm1)
              clear hJ
              have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
              have hloE := getElem_eq_getD pb.loWs 0#64 (show j.toNat < pb.loWs.length by omega) rfl
              have hhiE := getElem_eq_getD pb.hiWs 0#64 (show j.toNat < pb.hiWs.length by omega) rfl
              sym =>
                fsteps_nogrp
                · tactic => unfold CardDfsExpMem; dsimp only [curBs']; framecalc
                · tactic =>
                    intro _
                    exact ⟨⟨j.toNat, hjLt⟩, hcol1,
                      decodeLoBound_eq_some_zero hC.2.2.2.2.2.2.1 (by rw [← hloE]; assumption),
                      decodeHiBound_eq_some_zero hC.2.2.2.2.2.2.2 (by rw [← hhiE]; assumption)⟩
                · tactic => intro h; cases h
                · tactic => unfold CardDfsExpMem; dsimp only [curBs']; framecalc
                · tactic => exact hzcT
                · tactic =>
                    intro hf q hq hqf1
                    by_cases hqj : q.val = j.toNat
                    · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                      have hd := hC.2.2.2.2.2.2.2; rw [hhi ⟨j.toNat, hjLt⟩] at hd
                      exact not_zero_box_of_hi_ne_zero hd (by rw [← hhiE]; assumption)
                    · exact hzcF hf q (by omega) hqf1
                · tactic => unfold CardDfsExpMem; dsimp only [curBs']; framecalc
                · tactic => exact hzcT
                · tactic =>
                    intro hf q hq hqf1
                    by_cases hqj : q.val = j.toNat
                    · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                      have hd := hC.2.2.2.2.2.2.1; rw [hlo ⟨j.toNat, hjLt⟩] at hd
                      exact not_zero_box_of_lo_ne_zero hd (by rw [← hloE]; assumption)
                    · exact hzcF hf q (by omega) hqf1
          · tactic =>
              have hs2 : curBs[j.toNat]'(by omega) = 2#8 :=
                (bv8_zext32_eq_iff _ 2 (by omega)).mp (by assumption)
              have hν1 : ν ⟨j.toNat, hjLt⟩ = .fixed1 := by rw [← hνjEq, ← hcurG, hs2]; rfl
              refine hJnext zc' curBs mL hcurL hzcT (fun hf q hq hqf1 => ?_) (fun q => ?_) hmL
              · by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                  exact hNoZcPrev ⟨j.toNat, hjLt⟩ hν1
                · exact hzcF hf q (by omega) hqf1
              · by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                  have := hcurDec ⟨j.toNat, hjLt⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at this
                  simp [this, collapseUndecTo1, hν1]
                · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                  simp only [hlt]; exact hcurDec q
          · tactic =>
              have hs1 : curBs[j.toNat]'(by omega) = 1#8 :=
                (bv8_zext32_eq_iff _ 1 (by omega)).mp (by assumption)
              have hν0 : ν ⟨j.toNat, hjLt⟩ = .fixed0 := by rw [← hνjEq, ← hcurG, hs1]; rfl
              refine hJnext zc' curBs mL hcurL hzcT (fun hf q hq hqf1 => ?_) (fun q => ?_) hmL
              · by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                  unfold collapseUndecTo1 at hqf1; rw [hν0] at hqf1; cases hqf1
                · exact hzcF hf q (by omega) hqf1
              · by_cases hqj : q.val = j.toNat
                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                  have := hcurDec ⟨j.toNat, hjLt⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at this
                  simp [this, collapseUndecTo1, hν0]
                · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                  simp only [hlt]; exact hcurDec q
    · fstep
      ftactic =>
        have hjEqP : j.toNat = P.p := by omega
        have hDecAll : decodeAssign P.p curBs = collapseUndecTo1 ν := by
          funext q; have := hcurDec q; simp [hjEqP, q.isLt] at this; exact this
        have hWfL : L0CardBufsWf P.n P.p 1 sbL :=
          ⟨hWfN.1, hWfN.2.1, hWfN.2.2.1, hWfN.2.2.2.1, hWfN.2.2.2.2.1, hWfN.2.2.2.2.2.1,
            hWfN.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.1, hcurL, hWfN.2.2.2.2.2.2.2.2.2⟩
        have hJpr : ∀ prOut : Bool,
            (prOut = true →
              DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbL
                (decodeStack P.p stride sbL.stackBs sp1.toNat) ∧
              UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
                (decodeStack P.p stride sbL.stackBs sp1.toNat)) →
            (prOut = false →
              (0#64 : BitVec 64).toNat = nodeUndecCount (decodeAssign P.p sbL.curAssignBs) ∧
              nodeFixed1Count (decodeAssign P.p sbL.curAssignBs) = st0.cardK.toNat ∧
              (∀ q : Fin P.p, decodeAssign P.p sbL.curAssignBs q = .fixed1 →
                ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
              DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbL
                (decodeAssign P.p sbL.curAssignBs ::
                  decodeStack P.p stride sbL.stackBs sp1.toNat) ∧
              UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                (decodePool P.p sbL.poolPHiWs sbL.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
                (decodeAssign P.p sbL.curAssignBs ::
                  decodeStack P.p stride sbL.stackBs sp1.toNat)) →
            J (prOut, ()) mL := fun prOut hPrO hUnO =>
          hJ (prOut, ()) mL (by
            sym => fsteps_nogrp; tactic =>
              exact hOut j st0.cardK 0#64 zc' prOut sbL mL hWfL rfl rfl rfl hPrO
                (fun hpf => ⟨rfl, hUnO hpf⟩) ((cardDfsFullMem_iff_expMem stN hPtN sbL mL).mpr hmL))
        clear hJ
        cases zc'
        · sym =>
            fsteps_nogrp
            · tactic => intro h; cases h
            · tactic =>
                intro _; dsimp only [sbL]; rw [hDecAll]
                exact ⟨(nodeUndecCount_collapseUndecTo1 ν).symm,
                  (nodeFixed1Count_collapseUndecTo1 ν).trans hSumEq,
                  fun q hq => hzcF rfl q (by omega) hq, hMinCol, hInvCol⟩
        · sym =>
            fsteps_nogrp
            · tactic =>
                intro _
                obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzcT rfl
                exact ⟨dfsCompPoolMin_infeasible_zero_box hMinCol q hqf1 hqlo hqhi,
                  unifiedL0_topm_infeasible_zero_box hInvCol q hqf1 hqlo hqhi⟩
            · tactic => intro h; cases h

/-! ## 3. Step B (`dfs_comp_stepB_wp`) & Step A (`dfs_comp_stepA_wp`) -/

private theorem dfs_comp_stepB_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 jVal k1Val uVal : BitVec 64}
    {exactCard screenOn zc pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbN : L0CardBufs} {R : Mem 64 → Prop} {mN : Mem 64} {budgetCap : Nat}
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
    (hDepthA : undecCount (decodeAssign P.p sbN.curAssignBs) + sp1.toNat ≤ P.p)
    (hBudgOrig : stN.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeAssign P.p sbN.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbN.stackBs sp1.toNat) ≤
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
      zc = false ∧
      k1Val.toNat = nodeFixed1Count (decodeAssign P.p sbN.curAssignBs) ∧
      uVal.toNat = nodeUndecCount (decodeAssign P.p sbN.curAssignBs) ∧
      k1Val.toNat ≤ st0.cardK.toNat ∧
      (exactCard = true → st0.cardK.toNat ≤ k1Val.toNat + uVal.toNat) ∧
      (∀ q : Fin P.p, decodeAssign P.p sbN.curAssignBs q = .fixed1 →
        ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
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
    wp Γ Q X (dfsStepBSub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 jVal k1Val uVal zc pruned) mN := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let aOrig := decodeAssign P.p sbN.curAssignBs
  unfold dfsStepBSub
  sym =>
    fstep
    ftactic =>
      have hJstepB : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool)
          (sbB : L0CardBufs) (mB : Mem 64),
          L0CardBufsWf P.n P.p 1 sbB →
          sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
          sbB.stackBs = sbN.stackBs →
          (prOut = true →
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
              (decodeStack P.p stride sbB.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
              (decodeStack P.p stride sbB.stackBs sp1.toNat)) →
          (prOut = false →
            uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
            nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) ≤ st0.cardK.toNat ∧
            (∀ q : Fin P.p, decodeAssign P.p sbB.curAssignBs q = .fixed1 →
              ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
            (uOut = 0#64 → exactCard = true →
              nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) = st0.cardK.toNat) ∧
            (0 < uOut.toNat →
              decodeAssign P.p sbB.curAssignBs = aOrig ∧
              undecCount aOrig + sp1.toNat ≤ P.p ∧
              1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat) ∧
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
              (decodeAssign P.p sbB.curAssignBs ::
                decodeStack P.p stride sbB.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
              (decodeAssign P.p sbB.curAssignBs ::
                decodeStack P.p stride sbB.stackBs sp1.toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0CardStateMem stPtr stN sbB ⋆ R) mB →
          J (jOut, k1Out, uOut, zcOut, prOut, ()) mB :=
        fun jOut k1Out uOut zcOut prOut sbB mB hWfB hPhiB hBetaB hStkB hPrB hUnB hmB => by
        refine hJ (jOut, k1Out, uOut, zcOut, prOut, ()) mB ?_; clear hJ
        have hPoolFinB : PoolWordsFinite P.p stN.poolLen.toNat sbB.poolPHiWs sbB.poolBetaWs := by
          rw [hPhiB, hBetaB]; exact hPoolFin
        fsplit_wp (dfs_comp_stepCD_gen_wp (hl0 := hl0) (loVal := loVal) (hiVal := hiVal)
          (aOrig := aOrig) (budgetCap := budgetCap) hSubHi hPrimal hPoolInsC hConj hSelMu hDual
          hScreen hPropose hLeafClose hVal hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl
          rfl rfl hExactDef hsp1Le (by rw [hStkB]; exact hDepthS)
          (by rw [hStkB]; exact hBudgOrig) hWfB hPtN hPoolLe hPoolFinB hPrB hUnB hmB hLoopBack)
      clear hJ
      cases pruned
      · obtain ⟨hZcF, hk1Cnt, huCnt, hk1LeK, hExGeK, hNoZc, hMinOpen, hInvOpen⟩ := hUnInv rfl
        sym =>
          fsteps_nogrp
          · fstep
            ftactic =>
              have huPos : 0 < uVal.toNat := by assumption
              have huOrig : 1 ≤ undecCount aOrig := by
                rw [undecCount_eq_nodeUndecCount, ← huCnt]; exact huPos
              have hJbIn : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool)
                  (sbB : L0CardBufs) (mB : Mem 64),
                  L0CardBufsWf P.n P.p 1 sbB →
                  sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
                  sbB.stackBs = sbN.stackBs →
                  (prOut = true →
                    DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
                      (decodeStack P.p stride sbB.stackBs sp1.toNat) ∧
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                      (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                      (f64ValRat tol) (decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                  (prOut = false →
                    uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
                    nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) ≤ st0.cardK.toNat ∧
                    (∀ q : Fin P.p, decodeAssign P.p sbB.curAssignBs q = .fixed1 →
                      ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
                    (uOut = 0#64 → exactCard = true →
                      nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) = st0.cardK.toNat) ∧
                    (0 < uOut.toNat →
                      decodeAssign P.p sbB.curAssignBs = aOrig ∧
                      undecCount aOrig + sp1.toNat ≤ P.p ∧
                      1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat) ∧
                    DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
                      (decodeAssign P.p sbB.curAssignBs ::
                        decodeStack P.p stride sbB.stackBs sp1.toNat) ∧
                    UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                      (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                      (f64ValRat tol)
                      (decodeAssign P.p sbB.curAssignBs ::
                        decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0CardStateMem stPtr stN sbB ⋆ R) mB →
                  J (jOut, k1Out, uOut, zcOut, prOut, ()) mB :=
                fun jO k1O uO zcO prO sbB mB h1 h2 h3 h4 h5 h6 hmB =>
                  hJ (jO, k1O, uO, zcO, prO, ()) mB (by
                    sym => fsteps_nogrp; tactic =>
                      exact hJstepB jO k1O uO zcO prO sbB mB h1 h2 h3 h4 h5 h6 hmB)
              clear hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk1EqK : k1Val = st0.cardK := by assumption
                    have hk1EqNat : nodeFixed1Count aOrig = st0.cardK.toNat := by
                      rw [← hk1Cnt, hk1EqK]
                    have hMinCol0 : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat)
                        stN sbN (collapseUndecTo0 aOrig ::
                          decodeStack P.p stride sbN.stackBs sp1.toNat) :=
                      dfsCompPoolMin_collapse0 hMinOpen rfl
                        (by rw [decodeCardMode_cap]; exact hk1EqNat)
                    have hInvCol0 : UnifiedL0TopMPoolInv P lam0
                        (decodeCardMode flags st0.cardK.toNat) 1
                        (decodePool P.p sbN.poolPHiWs sbN.poolBetaWs stN.poolLen.toNat)
                        (f64ValRat tol)
                        (collapseUndecTo0 aOrig :: decodeStack P.p stride sbN.stackBs sp1.toNat) :=
                      unifiedL0_topm_collapse hInvOpen (by rw [decodeCardMode_cap]; exact hk1EqNat)
                    refine wp_loop_inv (ts := [i64])
                      (fun (j, ()) mL =>
                        j.toNat ≤ P.p ∧
                        ∃ curBs : List (BitVec 8),
                          curBs.length = stride ∧
                          (∀ q : Fin P.p, decodeAssign P.p curBs q =
                            if q.val < j.toNat then collapseUndecTo0 aOrig q else aOrig q) ∧
                          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                            L0CardStateMem stPtr stN { sbN with curAssignBs := curBs } ⋆ R) mL)
                      (fun (j, ()) _ => P.p - j.toNat)
                      (fun Jc hJc => by
                        sym => fsteps_nogrp; tactic =>
                          exact ⟨Nat.zero_le _, sbN.curAssignBs, hWfN.2.2.2.2.2.2.2.2.1,
                            fun q => by simp [aOrig], hmNFull⟩)
                      (fun Jc (j, ()) mL ⟨hjLe, curBs, hcurL, hcurDec, hmLFull⟩ ihL => ?_)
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
                                if q.val < j.toNat + 1 then collapseUndecTo0 aOrig q
                                else aOrig q) →
                              CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stN
                                { sbN with curAssignBs := curBs' } R m1 →
                              J () m1 := fun curBs' m1 hcL' hcDec' hm1 =>
                            hJ () m1 (by
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hj1]; omega
                                · tactic =>
                                    exact ⟨by rw [hj1]; omega, curBs', hcL',
                                      fun q => by rw [hj1]; exact hcDec' q,
                                      (cardDfsFullMem_iff_expMem stN hPtN _ m1).mpr hm1⟩)
                          clear hJ
                          have hcurG := getElem_eq_getD curBs 0#8
                            (show j.toNat < curBs.length by omega) rfl
                          have hνjEq : decodeNodeState (curBs.getD j.toNat 0#8) =
                              aOrig ⟨j.toNat, hjLt⟩ := by
                            have := hcurDec ⟨j.toNat, hjLt⟩
                            simp only [Nat.lt_irrefl, ↓reduceIte] at this; exact this
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hsNe1 : curBs[j.toNat]'(by omega) ≠ 1#8 := fun h =>
                                  (by assumption :
                                      (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32)
                                    ((bv8_zext32_eq_iff _ 1 (by omega)).mpr h)
                                have hsNe2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h =>
                                  (by assumption :
                                      (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 2#32)
                                    ((bv8_zext32_eq_iff _ 2 (by omega)).mpr h)
                                have hνu : aOrig ⟨j.toNat, hjLt⟩ = .undec := by
                                  rw [← hνjEq, ← hcurG]; unfold decodeNodeState; simp [hsNe1, hsNe2]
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
                                have hν1 : aOrig ⟨j.toNat, hjLt⟩ = .fixed1 := by
                                  rw [← hνjEq, ← hcurG, hs2]; rfl
                                refine hJnext curBs mL hcurL (fun q => ?_) hmL
                                by_cases hqj : q.val = j.toNat
                                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                                  have := hcurDec ⟨j.toNat, hjLt⟩
                                  simp only [Nat.lt_irrefl, ↓reduceIte] at this
                                  simp [this, collapseUndecTo0, hν1]
                                · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                                  simp only [hlt]; exact hcurDec q
                            · tactic =>
                                have hs1 : curBs[j.toNat]'(by omega) = 1#8 :=
                                  (bv8_zext32_eq_iff _ 1 (by omega)).mp (by assumption)
                                have hν0 : aOrig ⟨j.toNat, hjLt⟩ = .fixed0 := by
                                  rw [← hνjEq, ← hcurG, hs1]; rfl
                                refine hJnext curBs mL hcurL (fun q => ?_) hmL
                                by_cases hqj : q.val = j.toNat
                                · have hqf : q = ⟨j.toNat, hjLt⟩ := Fin.ext hqj; subst hqf
                                  have := hcurDec ⟨j.toNat, hjLt⟩
                                  simp only [Nat.lt_irrefl, ↓reduceIte] at this
                                  simp [this, collapseUndecTo0, hν0]
                                · have hlt : (q.val < j.toNat + 1) ↔ (q.val < j.toNat) := by omega
                                  simp only [hlt]; exact hcurDec q
                      · tactic =>
                          have hjEqP : j.toNat = P.p := by omega
                          have hDecAll : decodeAssign P.p curBs = collapseUndecTo0 aOrig := by
                            funext q; have := hcurDec q; simp [hjEqP, q.isLt] at this; exact this
                          have hWfL : L0CardBufsWf P.n P.p 1 sbL :=
                            ⟨hWfN.1, hWfN.2.1, hWfN.2.2.1, hWfN.2.2.2.1, hWfN.2.2.2.2.1,
                              hWfN.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.1, hWfN.2.2.2.2.2.2.2.1,
                              hcurL, hWfN.2.2.2.2.2.2.2.2.2⟩
                          exact hJbIn j k1Val 0#64 zc false sbL mL hWfL rfl rfl rfl
                            (fun h => nomatch h)
                            (fun _ => by
                              dsimp only [sbL]; rw [hDecAll]
                              refine ⟨(nodeUndecCount_collapseUndecTo0 aOrig).symm,
                                by rw [nodeFixed1Count_collapseUndecTo0, hk1EqNat]
                                   exact Nat.le_refl _,
                                fun q hq => hNoZc q (by
                                  unfold collapseUndecTo0 at hq
                                  cases ha : aOrig q <;> simp [ha] at hq; exact ha),
                                fun _ _ => (nodeFixed1Count_collapseUndecTo0 aOrig).trans hk1EqNat,
                                fun h => by simp at h, hMinCol0, hInvCol0⟩)
                            ((cardDfsFullMem_iff_expMem stN hPtN sbL mL).mpr hmL)
                · fstep
                  ftactic =>
                    have hk1LtK : nodeFixed1Count aOrig < st0.cardK.toNat := by
                      have hne : k1Val ≠ st0.cardK := by assumption
                      have : k1Val.toNat ≠ st0.cardK.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
                      dsimp only [aOrig]; omega
                    have hJb2 : ∀ (jOut k1Out uOut : BitVec 64) (zcOut prOut : Bool)
                        (sbB : L0CardBufs) (mB : Mem 64),
                        L0CardBufsWf P.n P.p 1 sbB →
                        sbB.poolPHiWs = sbN.poolPHiWs → sbB.poolBetaWs = sbN.poolBetaWs →
                        sbB.stackBs = sbN.stackBs →
                        (prOut = true →
                          DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
                            (decodeStack P.p stride sbB.stackBs sp1.toNat) ∧
                          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                            (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                            (f64ValRat tol) (decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                        (prOut = false →
                          uOut.toNat = nodeUndecCount (decodeAssign P.p sbB.curAssignBs) ∧
                          nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) ≤ st0.cardK.toNat ∧
                          (∀ q : Fin P.p, decodeAssign P.p sbB.curAssignBs q = .fixed1 →
                            ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
                          (uOut = 0#64 → exactCard = true →
                            nodeFixed1Count (decodeAssign P.p sbB.curAssignBs) = st0.cardK.toNat) ∧
                          (0 < uOut.toNat →
                            decodeAssign P.p sbB.curAssignBs = aOrig ∧
                            undecCount aOrig + sp1.toNat ≤ P.p ∧
                            1 ≤ undecCount aOrig ∧ nodeFixed1Count aOrig < st0.cardK.toNat) ∧
                          DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbB
                            (decodeAssign P.p sbB.curAssignBs ::
                              decodeStack P.p stride sbB.stackBs sp1.toNat) ∧
                          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
                            (decodePool P.p sbB.poolPHiWs sbB.poolBetaWs stN.poolLen.toNat)
                            (f64ValRat tol)
                            (decodeAssign P.p sbB.curAssignBs ::
                              decodeStack P.p stride sbB.stackBs sp1.toNat)) →
                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0CardStateMem stPtr stN sbB ⋆ R) mB →
                        J (jOut, k1Out, uOut, zcOut, prOut, ()) mB :=
                      fun jO k1O uO zcO prO sbB mB h1 h2 h3 h4 h5 h6 hmB =>
                        hJ (jO, k1O, uO, zcO, prO, ()) mB (by
                          sym => fsteps_nogrp; tactic =>
                            exact hJbIn jO k1O uO zcO prO sbB mB h1 h2 h3 h4 h5 h6 hmB)
                    have hKeep2 : J (jVal, k1Val, uVal, zc, false, ()) mN :=
                      hJb2 jVal k1Val uVal zc false sbN mN hWfN rfl rfl rfl (fun h => nomatch h)
                        (fun _ => ⟨huCnt, by omega, hNoZc,
                          fun hu0 => by rw [hu0] at huPos; simp at huPos,
                          fun _ => ⟨rfl, hDepthA, huOrig, hk1LtK⟩, hMinOpen, hInvOpen⟩) hmNFull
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
                          have hSumEq : nodeFixed1Count aOrig + nodeUndecCount aOrig =
                              st0.cardK.toNat := by
                            have := congrArg BitVec.toNat hSumEqBV; dsimp only [aOrig]; omega
                          have hCall := dfs_comp_stepB2_wp (Γ := Γ) (Q := Q) (X := X)
                            (hlo := hlo) (hhi := hhi) hVal hl0
                            rfl rfl rfl hZcF hMode hSumEq hNoZc hWfN hPtN hMinOpen hInvOpen
                            hmNFull (fun jO k1O uO zcO prO sbB mB h1 h2 h3 h4 h5 h6 hmB =>
                              hJb2 jO k1O uO zcO prO sbB mB h1 h2 h3 h4 h5
                                (fun hpf => let ⟨hu0, huc, hkEq, hnz, m0, i0⟩ := h6 hpf
                                  ⟨by rw [hu0]; exact huc, by rw [hkEq]; exact Nat.le_refl _,
                                   hnz, fun _ _ => hkEq,
                                   fun hp => by rw [hu0] at hp; simp at hp, m0, i0⟩) hmB)
                          fsplit_wp hCall
                      all_goals (tactic => exact hKeep2)
          · tactic =>
              have hu0N : uVal.toNat = 0 := by
                have : ¬(0 < uVal.toNat) := by assumption
                omega
              exact hJstepB jVal k1Val uVal zc false sbN mN hWfN rfl rfl rfl (fun h => nomatch h)
                (fun _ => ⟨huCnt, by omega, hNoZc, fun _ hex => by have := hExGeK hex; omega,
                  fun h => by omega, hMinOpen, hInvOpen⟩) hmNFull
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJstepB jVal k1Val uVal zc true sbN mN hWfN rfl rfl rfl
              (fun _ => hPrInv rfl) (fun h => nomatch h) hmNFull

/-- Generic Step A infeasibility pruning completeness WP (`M = 1`, `<= std3`): parameterized by
`{budgetCap : Nat}` and `hLeafClose : DfsLeafCloser ...` (shared verbatim by S3-B & CR-3!). -/
public theorem dfs_comp_stepA_gen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 j k1 u : BitVec 64}
    {exactCard screenOn zc : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mN : Mem 64} {budgetCap : Nat}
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
    (hDepthS : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbC.stackBs) sp1.toNat)
    (hDepthA : undecCount (decodeAssign P.p sbC.curAssignBs) + sp1.toNat ≤ P.p)
    (hBudgOrig : stN.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeAssign P.p sbC.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) ≤
      budgetCap + 1)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hk1All : k1.toNat = nodeFixed1Count (decodeAssign P.p sbC.curAssignBs))
    (huAll : u.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hzcT : zc = true → ∃ q : Fin P.p,
      decodeAssign P.p sbC.curAssignBs q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0)
    (hzcF : zc = false → ∀ q : Fin P.p,
      decodeAssign P.p sbC.curAssignBs q = .fixed1 → ¬(loVal q = 0 ∧ hiVal q = 0))
    (hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbC
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbC ⋆ R) mN)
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
    wp Γ Q X (dfsStepASub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 j k1 u zc) mN := by
  subst hpBV hkBV hmBV hStrDef hCapDef
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  let stride := bwenAlign8 P.p
  have hk1LeP : k1.toNat ≤ P.p := by rw [hk1All]; exact finCount_le_card _
  have huLeP : u.toNat ≤ P.p := by rw [huAll]; exact finCount_le_card _
  have hSumBV : (k1 + u).toNat = k1.toNat + u.toNat :=
    bv64_add_toNat k1 u (by unfold l0CardMaxP at hPpMax; omega)
  unfold dfsStepASub
  sym =>
    fstep
    ftactic =>
      have hJstepA : ∀ (prA : Bool),
          (prA = true →
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbC
              (decodeStack P.p stride sbC.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
              (decodeStack P.p stride sbC.stackBs sp1.toNat)) →
          (prA = false →
            zc = false ∧
            k1.toNat = nodeFixed1Count (decodeAssign P.p sbC.curAssignBs) ∧
            u.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs) ∧
            k1.toNat ≤ st0.cardK.toNat ∧
            (exactCard = true → st0.cardK.toNat ≤ k1.toNat + u.toNat) ∧
            (∀ q : Fin P.p, decodeAssign P.p sbC.curAssignBs q = .fixed1 →
              ¬(loVal q = 0 ∧ hiVal q = 0)) ∧
            DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbC
              (decodeAssign P.p sbC.curAssignBs ::
                decodeStack P.p stride sbC.stackBs sp1.toNat) ∧
            UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
              (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
              (decodeAssign P.p sbC.curAssignBs ::
                decodeStack P.p stride sbC.stackBs sp1.toNat)) →
          J (prA, ()) mN := fun prA hPrA hUnA =>
        hJ (prA, ()) mN (by
          fsplit_wp (dfs_comp_stepB_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
            (budgetCap := budgetCap) hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose
            hLeafClose hVal hM1 hkLeP hlamLen hlamVal htolF htolNN rfl rfl rfl rfl rfl hExactDef
            hsp1Le hDepthS hDepthA hBudgOrig hWfC hPtN hPoolLe hPoolFin hPrA hUnA hmNFull
            hLoopBack))
      clear hJ
      sym =>
        fsteps_nogrp
        · tactic =>
            intro _
            obtain ⟨q, hqf1, hqlo, hqhi⟩ := hzcT (by assumption)
            exact ⟨dfsCompPoolMin_infeasible_zero_box hMinC q hqf1 hqlo hqhi,
              unifiedL0_topm_infeasible_zero_box hInvC q hqf1 hqlo hqhi⟩
        · tactic => intro h; cases h
        · tactic =>
            intro _
            have hgt : (decodeCardMode flags st0.cardK.toNat).cap <
                nodeFixed1Count (decodeAssign P.p sbC.curAssignBs) := by
              rw [decodeCardMode_cap, ← hk1All]; assumption
            exact ⟨dfsCompPoolMin_infeasible_gt hMinC hgt,
              unifiedL0_topm_infeasible_gt hInvC hgt⟩
        · tactic => intro h; cases h
        · tactic =>
            intro _
            have hExTrue : exactCard = true := by assumption
            have hNe0 : (flags &&& 1#64) ≠ 0#64 := bne_iff_ne.mp (hExactDef.symm.trans hExTrue)
            have hMode : decodeCardMode flags st0.cardK.toNat = .exact st0.cardK.toNat :=
              decodeCardMode_eq_exact hNe0
            have hLt : k1.toNat + u.toNat < st0.cardK.toNat := by assumption
            rw [hMode] at hMinC hInvC ⊢
            exact ⟨dfsCompPoolMin_exact_infeasible_lt hMinC (by omega),
              unifiedL0_topm_exact_infeasible_lt hInvC (by omega)⟩
        · tactic => intro h; cases h
        · tactic => intro h; cases h
        · tactic =>
            intro _
            have hzf : zc = false := by assumption
            have hle : k1.toNat ≤ st0.cardK.toNat := by
              have : ¬(st0.cardK.toNat < k1.toNat) := by assumption
              omega
            have hge : st0.cardK.toNat ≤ k1.toNat + u.toNat := by assumption
            exact ⟨hzf, hk1All, huAll, hle, fun _ => hge, hzcF hzf, hMinC, hInvC⟩
        · tactic => intro h; cases h
        · tactic =>
            intro _
            have hzf : zc = false := by assumption
            have hle : k1.toNat ≤ st0.cardK.toNat := by
              have : ¬(st0.cardK.toNat < k1.toNat) := by assumption
              omega
            have hExF : exactCard = false := by assumption
            exact ⟨hzf, hk1All, huAll, hle, (fun h => by rw [hExF] at h; cases h),
              hzcF hzf, hMinC, hInvC⟩

/-- Step A infeasibility pruning completeness WP (`M = 1`, `<= std3`). -/
public theorem dfs_comp_stepA_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV kBV mBV strideBV stackCap
      leafIters sp1 j k1 u : BitVec 64}
    {exactCard screenOn zc : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws : List (BitVec 64)} {st0 stN : BwenL0CardStateStruct}
    {sbC : L0CardBufs} {R : Mem 64 → Prop} {mN : Mem 64}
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
    (hDepthS : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbC.stackBs) sp1.toNat)
    (hDepthA : undecCount (decodeAssign P.p sbC.curAssignBs) + sp1.toNat ≤ P.p)
    (hBudgOrig : stN.nodesExplored.toNat +
      cardStackPotential st0.cardK.toNat
        (decodeAssign P.p sbC.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat) ≤
      cardTreeBound P.p st0.cardK.toNat + 1)
    (hWfC : L0CardBufsWf P.n P.p 1 sbC) (hPtN : L0CardPtEq stN st0)
    (hPoolLe : stN.poolLen.toNat ≤ 1)
    (hPoolFin : PoolWordsFinite P.p stN.poolLen.toNat sbC.poolPHiWs sbC.poolBetaWs)
    (hk1All : k1.toNat = nodeFixed1Count (decodeAssign P.p sbC.curAssignBs))
    (huAll : u.toNat = nodeUndecCount (decodeAssign P.p sbC.curAssignBs))
    (hzcT : zc = true → ∃ q : Fin P.p,
      decodeAssign P.p sbC.curAssignBs q = .fixed1 ∧ P.lo q = some 0 ∧ P.hi q = some 0)
    (hzcF : zc = false → ∀ q : Fin P.p,
      decodeAssign P.p sbC.curAssignBs q = .fixed1 → ¬(loVal q = 0 ∧ hiVal q = 0))
    (hMinC : DfsCompPoolMin P lam0 (decodeCardMode flags st0.cardK.toNat) stN sbC
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hInvC : UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sbC.poolPHiWs sbC.poolBetaWs stN.poolLen.toNat) (f64ValRat tol)
      (decodeAssign P.p sbC.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbC.stackBs sp1.toNat))
    (hmNFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr stN sbC ⋆ R) mN)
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
    wp Γ Q X (dfsStepASub probPtr lam0Ptr stPtr tol pBV kBV mBV strideBV stackCap
      exactCard screenOn leafIters (Jtop, ()) sp1 j k1 u zc) mN :=
  dfs_comp_stepA_gen_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
    (budgetCap := cardTreeBound P.p st0.cardK.toNat)
    hSubHi hPrimal hPoolInsC hConj hSelMu hDual hScreen hPropose
    (dfs_comp_leaf_closer (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (Rg := Rg) (M_lam0 := M_lam0) hSubHiC hPrimalC hPoolInsC hConjC hDualLeafC hProposeC
      hVal hReg hM1 hkLeP hlamLen hlamVal htolF hFloor hSw1 hSwMax hSwGe hSwEx hExactDef)
    hVal hM1 hkLeP hlamLen hlamVal htolF htolNN hpBV hkBV hmBV hStrDef hCapDef hExactDef
    hsp1Le hDepthS hDepthA hBudgOrig hWfC hPtN hPoolLe hPoolFin hk1All huAll hzcT hzcF hMinC
    hInvC hmNFull hLoopBack

#assert_std3 dfs_comp_stepA_gen_wp
#assert_std3 dfs_comp_stepA_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompStepAB
