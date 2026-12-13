/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafNudgeMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeTailComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafProposeCoordComp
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
# `NumOpt.Proofs.L0Card.LeafProposeComp`: Complete-Leaf WP Proof for `bwen_l0_card_node_propose`

Proves `bwen_l0_card_node_propose_comp_wp` against `bwenL0CardNodeProposeCompSpec` at complete
leaves (`u = 0`, `M = 1`, `zc = false`, BOTH `.atMost K` AND `.exact K`, `<= std3`, zero `sorry`,
zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 2. Single-Phase Complete-Leaf Sweep Loop (`propC_phase_wp`) & Main Entry -/

private theorem propC_phase_init_bounds {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {bW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hbZero : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64)
    (hrY : ∀ k : Fin P.n, rW.getD k.val 0#64 = pb.yWs.getD k.val 0#64) :
    let a := decodeAssign P.p curBs
    let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
    (∀ q : Fin P.p, f64IsFinite (bW.getD q.val 0#64) = true) ∧
    B_a.BoxFeas (fun q => f64ValRat (bW.getD q.val 0#64)) ∧
    (∀ k : Fin P.n, f64IsFinite (rW.getD k.val 0#64) = true) ∧
    (∀ k : Fin P.n, (f64ValRat (rW.getD k.val 0#64) -
      B_a.res (fun q => f64ValRat (bW.getD q.val 0#64)) k).abs ≤ l0CardDriftBound Rg 0) ∧
    (∀ γ : RVec P.p, B_a.BoxFeas γ →
      B_a.obj (fun q => f64ValRat (bW.getD q.val 0#64)) - B_a.obj γ ≤
        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) 0 * l0LeafH0 Rg +
          l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) := by
  intro a B_a
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  have hyVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0Eq : (fun q : Fin P.p => f64ValRat (bW.getD q.val 0#64)) = fun _ => 0 := by
    funext q; rw [hbZero q, f64ValRat_zero]
  refine ⟨fun q => by rw [hbZero q]; exact f64IsFinite_zero, ?_,
    fun k => by rw [hrY k]; exact (hyVal k).1, ?_, ?_⟩
  · rw [hb0Eq]; intro q; dsimp only [B_a, leafBwenProb]; split; exact ⟨Rat.le_refl, Rat.le_refl⟩
    exact Pl0.hzero q
  · intro k; rw [hrY k, (hyVal k).2, hb0Eq, l0CardDriftBound_zero]
    have hres0 : B_a.res (fun _ => 0) k = P.y k := by
      unfold BwenProblem.res vecSub BwenProblem.matVec
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
      change P.y k - 0 = P.y k; grind
    rw [hres0, show P.y k - P.y k = 0 by grind, show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
  · intro γ hγ; rw [hb0Eq, ratPow_zero]
    have h1 := l0Leaf_init_subopt_le Pl0 Rg a hγ
    have hflNN := l0CardCcdDualFloor_nonneg Rg hReg.1
    have h0le : 0 ≤ l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L) := by
      unfold l0CardCcdDualFloor at hflNN
      have hcMaxPos := l0CardCompleteRegime_cMax_pos hReg
      have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_pos.mpr P.hp.1
      have hcoefPos : 0 < 4 * (P.p : Rat) * Rg.c_max / Rg.ρMin :=
        rat_div_pos (rat_mul_pos (by grind) hcMaxPos) hReg.1
      exact Classical.byContradiction fun hneg => by
        have := rat_mul_pos hcoefPos (by grind :
          0 < -(l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)))
        grind
    have h1m : (1 : Rat) * l0LeafH0 Rg = l0LeafH0 Rg := by grind
    change B_a.obj (fun _ => 0) - B_a.obj γ ≤ l0LeafH0 Rg at h1; grind

private theorem propC_phase_wp {Γ : Env} {Q : Post []} {X : XPost}
    {probPtr lam0Ptr stPtr uBV nBV pBV kBV x1 x2 maxSw0BV nPhasesBV tolBV : BitVec 64}
    {exactCard : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {hl0 : L0CardValidProb P lam0} {loVal hiVal : RVec P.p}
    {hlo : ∀ q, P.lo q = some (loVal q)} {hhi : ∀ q, P.hi q = some (hiVal q)}
    {hcurv : ∀ q : Fin P.p, 0 < finSum (fun k => ratSq (P.X k q)) + P.rho q}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {lam0Ws bW tW rW : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 : BwenL0CardStateStruct} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hu0 : uBV = 0#64) (hM1 : st0.poolM = 1#64)
    (hNp1 : nPhasesBV = 1#64) (hMaxSw0 : maxSw0BV.toNat ≤ l0CardMaxLeafIt)
    (htolF : f64IsFinite tolBV = true) (htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV)
    (hVal : ValidatedProb ps pb P)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hassLen : P.p ≤ curBs.length)
    (hleaf : ∀ j : Fin P.p, decodeAssign P.p curBs j ≠ .undec)
    (hnotZ : ∀ j : Fin P.p, decodeAssign P.p curBs j = .fixed1 → ¬(loVal j = 0 ∧ hiVal j = 0))
    (hbL : bW.length = P.p) (htL : tW.length = P.n) (hrL : rW.length = P.n)
    (hbZero : ∀ q : Fin P.p, bW.getD q.val 0#64 = 0#64)
    (hrY : ∀ k : Fin P.n, rW.getD k.val 0#64 = pb.yWs.getD k.val 0#64)
    (hm0 : PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R m0)
    (hQ : ∀ (b' t' r' : List (BitVec 64)) (m' : Mem 64),
      let a := decodeAssign P.p curBs
      let B_a := leafBwenProb (cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv) a
      let β' : RVec P.p := fun j => f64ValRat (b'.getD j.val 0#64)
      let θ' : RVec P.n := fun i => f64ValRat (t'.getD i.val 0#64)
      b'.length = P.p → t'.length = P.n → r'.length = P.n →
      (∀ j : Fin P.p, f64IsFinite (b'.getD j.val 0#64) = true) →
      (∀ i : Fin P.n, f64IsFinite (t'.getD i.val 0#64) = true) →
      B_a.BoxFeas β' →
      (exactCard = true → ∀ j : Fin P.p, a j = .fixed1 → β' j ≠ 0) →
      (∃ β_ccd : RVec P.p, B_a.BoxFeas β_ccd ∧
        (∀ i : Fin P.n, (θ' i - B_a.res β_ccd i).abs ≤ l0LeafDeltaR0 Rg) ∧
        ((∀ γ : RVec P.p, B_a.BoxFeas γ → B_a.obj β_ccd - B_a.obj γ ≤
            ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxSw0BV.toNat * l0LeafH0 Rg +
              l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
          B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd) ≤ l0CardLeafStopGapEff Rg) ∧
        B_a.obj β' - B_a.obj β_ccd ≤
          (if exactCard then (3 / 8) * f64ValRat tolBV + l0CardNudgeErr Rg else 0)) →
      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b' t' r' R m' → Q () m') :
    wp Γ Q X (propCPhaseSub probPtr lam0Ptr stPtr uBV tolBV nBV pBV kBV exactCard x1 x2 maxSw0BV
      nPhasesBV) m0 := by
  subst hnBV hpBV hu0 hNp1
  let a := decodeAssign P.p curBs
  let Pl0 := cardToL0Prob P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  obtain ⟨hb0Fin, hb0Box, hr0Fin, hr0Dr, hb0Sub⟩ :=
    propC_phase_init_bounds (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (curBs := curBs) hVal hReg hbZero hrY
  unfold propCPhaseSub
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (_, _, phaseBV, ()) mP =>
      (phaseBV = 0#64 ∧ PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bW tW rW R mP) ∨
      (phaseBV = 1#64 ∧ ∃ (bP rP : List (BitVec 64)), bP.length = P.p ∧ rP.length = P.n ∧
        (∀ q : Fin P.p, f64IsFinite (bP.getD q.val 0#64) = true) ∧
        B_a.BoxFeas (fun q => f64ValRat (bP.getD q.val 0#64)) ∧
        ((∀ γ : RVec P.p, B_a.BoxFeas γ →
            B_a.obj (fun q => f64ValRat (bP.getD q.val 0#64)) - B_a.obj γ ≤
              ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxSw0BV.toNat * l0LeafH0 Rg +
                l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
          B_a.obj (fun q => f64ValRat (bP.getD q.val 0#64)) -
            B_a.dualObj (B_a.res (fun q => f64ValRat (bP.getD q.val 0#64))) ≤
              l0CardLeafStopGapEff Rg) ∧
        PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bP tW rP R mP))
    (fun (_, _, phaseBV, ()) _ => 1 - phaseBV.toNat)
    (fun Jph hJph => ?_) (fun Jph (_jPh, _iPh, phaseBV, ()) mP hinvP ihP => ?_)
  · sym => fsteps; tactic => exact Or.inl ⟨rfl, hm0⟩
  · rcases hinvP with ⟨rfl, hmP⟩ | ⟨rfl, bP, rP, hbPL, hrPL, hbPF, hbPBox, hbPGap, hmP⟩
    · -- `phase = 0 < 1`: run `sw < maxSw0BV` sweeps, skip prune (`u = 0`), advance to `phase = 1`
      sym =>
        fsteps_nogrp; fstep
        ftactic =>
          have hAfterMaxSw : ∀ (maxSwBV : BitVec 64), maxSwBV = maxSw0BV → J (maxSwBV, ()) mP := by
            intro maxSwBV hmeq; rw [hmeq]; refine hJ (maxSw0BV, ()) mP ?_; clear hJ
            dsimp only [Blocks.get]
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (_, _, swBV, ()) mSw =>
                swBV.toNat ≤ maxSw0BV.toNat ∧
                ∃ (bS rS : List (BitVec 64)) (tS : Nat),
                  bS.length = P.p ∧ rS.length = P.n ∧ tS ≤ swBV.toNat * P.p ∧
                  (∀ q : Fin P.p, f64IsFinite (bS.getD q.val 0#64) = true) ∧
                  B_a.BoxFeas (fun q => f64ValRat (bS.getD q.val 0#64)) ∧
                  (∀ k : Fin P.n, f64IsFinite (rS.getD k.val 0#64) = true ∧
                    (f64ValRat (rS.getD k.val 0#64) -
                      B_a.res (fun q => f64ValRat (bS.getD q.val 0#64)) k).abs ≤
                      l0CardDriftBound Rg tS) ∧
                  ((∀ γ : RVec P.p, B_a.BoxFeas γ →
                      B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) - B_a.obj γ ≤
                        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) swBV.toNat * l0LeafH0 Rg +
                          l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
                    (swBV = maxSw0BV ∧
                      B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) -
                        B_a.dualObj (B_a.res (fun q => f64ValRat (bS.getD q.val 0#64))) ≤
                          l0CardLeafStopGapEff Rg)) ∧
                  PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bS tW rS R mSw)
              (fun (_, _, swBV, ()) _ => maxSw0BV.toNat - swBV.toNat)
              (fun Jsw hJsw => ?_) (fun Jsw (jSw, iSw, swBV, ()) mSw hinvSw ihSw => ?_)
            · sym =>
                fsteps
                tactic =>
                  exact ⟨Nat.zero_le _, bW, rW, 0, hbL, hrL, Nat.zero_le _, hb0Fin, hb0Box,
                    fun k => ⟨hr0Fin k, hr0Dr k⟩, Or.inl hb0Sub, hmP⟩
            · rcases hinvSw with ⟨hswLe, bS, rS, tS, hbSL, hrSL, htSLe, hbSF, hbSBox, hrSOk,
                hbSGap, hmSw⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hswLt : swBV.toNat < maxSw0BV.toNat := by omega
                    have hsw1 := bv64_add1_toNat swBV (by unfold l0CardMaxLeafIt at hMaxSw0; omega)
                    have hGapIn : ∀ γ : RVec P.p, B_a.BoxFeas γ →
                        B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) - B_a.obj γ ≤
                          ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) swBV.toNat * l0LeafH0 Rg +
                            l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L) := by
                      rcases hbSGap with h | ⟨heq, _⟩
                      · exact h
                      · subst heq; omega
                    let βSw0 : RVec P.p := fun q => f64ValRat (bS.getD q.val 0#64)
                    refine wp_loop_inv (ts := [i64, i64, f64])
                      (fun (jBV, _, maxDBV, ()) mJ =>
                        jBV.toNat ≤ P.p ∧ f64IsFinite maxDBV = true ∧ 0 ≤ f64ValRat maxDBV ∧
                        ∃ (bJ rJ : List (BitVec 64)) (steps : List (ApproxStep P.p)),
                          bJ.length = P.p ∧ rJ.length = P.n ∧
                          steps.map ApproxStep.coord = (List.finRange P.p).take jBV.toNat ∧
                          (∀ st ∈ steps, st.accepted = true) ∧
                          (∀ st ∈ steps, B_a.lo st.coord ≤ st.value ∧ st.value ≤ B_a.hi st.coord) ∧
                          (∀ pre st suf, steps = pre ++ st :: suf →
                            (st.value - B_a.coordTarget (approxCycle pre βSw0) st.coord).abs ≤
                              l0CardEpsCoord Rg ∧
                            (1 - u64) * (st.value - approxCycle pre βSw0 st.coord).abs ≤
                              f64ValRat maxDBV) ∧
                          (∀ q : Fin P.p, f64IsFinite (bJ.getD q.val 0#64) = true) ∧
                          (fun q : Fin P.p => f64ValRat (bJ.getD q.val 0#64)) =
                            approxCycle steps βSw0 ∧
                          (∀ k : Fin P.n, f64IsFinite (rJ.getD k.val 0#64) = true ∧
                            (f64ValRat (rJ.getD k.val 0#64) -
                              B_a.res (approxCycle steps βSw0) k).abs ≤
                              l0CardDriftBound Rg (tS + jBV.toNat)) ∧
                          PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bJ tW rJ R mJ)
                      (fun (jBV, _, _, ()) _ => P.p - jBV.toNat)
                      (fun Jj hJj => ?_) (fun Jj (jBV, iJ, maxDBV, ()) mJ hinvJ ihJ => ?_)
                    · sym =>
                        fsteps
                        tactic =>
                          have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                          refine ⟨Nat.zero_le _, f64IsFinite_zero,
                            by rw [hz0]; exact Rat.le_refl,
                            bS, rS, [], hbSL, hrSL, rfl, (fun _ h => by cases h),
                            (fun _ h => by cases h), (fun _ _ _ h => by simp at h), hbSF, rfl,
                            fun k => ⟨(hrSOk k).1, by
                              rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                              exact (hrSOk k).2⟩, hmSw⟩
                    · rcases hinvJ with ⟨hjLe, hmdF, hmdNN, bJ, rJ, steps, hbJL, hrJL, hCoords,
                        hAcc, hSBox, hSErr, hbJF, hβEq, hrJOk, hmJ⟩
                      have hbJBox : B_a.BoxFeas (fun q => f64ValRat (bJ.getD q.val 0#64)) := by
                        rw [hβEq]
                        exact leaf_approxCycle_boxFeas steps hbSBox (fun s hs _ => hSBox s hs)
                      unfold PropMem at hmJ
                      sym =>
                        fsteps_nogrp
                        · fstep
                          ftactic =>
                            have hjLt : jBV.toNat < P.p := by omega
                            have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hPpMax; omega)
                            let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
                            have htJLe : tS + jBV.toNat ≤ l0CardMaxLeafIt * P.p := by
                              have h1 : (swBV.toNat + 1) * P.p ≤ maxSw0BV.toNat * P.p :=
                                Nat.mul_le_mul_right P.p hswLt
                              have h2 : maxSw0BV.toNat * P.p ≤ l0CardMaxLeafIt * P.p :=
                                Nat.mul_le_mul_right P.p hMaxSw0
                              rw [Nat.succ_mul] at h1; omega
                            have hAfterActive : ∀ (act : BitVec 32),
                                (act ≠ 0#32 ↔ curBs[jBV.toNat]'(by omega) ≠ 1#8) →
                                True ∧ J (act, ()) mJ := by
                              intro act hact; refine ⟨trivial, hJ (act, ()) mJ ?_⟩; clear hJ
                              sym =>
                                fsteps_nogrp; fstep
                                ftactic =>
                                  have hJiter : ∀ (iN mdN : BitVec 64) (bU rU : List (BitVec 64))
                                      (vNew : Rat) (mU : Mem 64),
                                      bU.length = P.p → rU.length = P.n →
                                      (∀ q : Fin P.p, f64IsFinite (bU.getD q.val 0#64) = true) →
                                      (fun q : Fin P.p => f64ValRat (bU.getD q.val 0#64)) =
                                        setCoord (approxCycle steps βSw0) jF vNew →
                                      B_a.lo jF ≤ vNew → vNew ≤ B_a.hi jF →
                                      (vNew - B_a.coordTarget (approxCycle steps βSw0) jF).abs ≤
                                        l0CardEpsCoord Rg →
                                      f64IsFinite mdN = true → f64ValRat maxDBV ≤ f64ValRat mdN →
                                      (1 - u64) * (vNew - approxCycle steps βSw0 jF).abs ≤
                                        f64ValRat mdN →
                                      (∀ k : Fin P.n, f64IsFinite (rU.getD k.val 0#64) = true ∧
                                        (f64ValRat (rU.getD k.val 0#64) -
                                          B_a.res (setCoord (approxCycle steps βSw0) jF vNew)
                                            k).abs ≤
                                          l0CardDriftBound Rg (tS + jBV.toNat + 1)) →
                                      PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs bU tW rU
                                        R mU →
                                      J (iN, mdN, ()) mU := by
                                    intro iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                                    intro hmU
                                    refine hJ (iN, mdN, ()) mU ?_; clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => rw [hj1]; omega
                                      · tactic =>
                                          rw [hj1]
                                          refine ⟨by omega, h8, Rat.le_trans hmdNN h9,
                                            bU, rU, steps ++ [⟨jF, vNew, true⟩], h1, h2, ?_, ?_, ?_,
                                            ?_, h3, ?_, ?_, hmU⟩
                                          · rw [List.map_append, hCoords,
                                              leaf_finRange_take_succ hjLt]; rfl
                                          · intro st hst
                                            rcases List.mem_append.mp hst with hs1 | hs2
                                            · exact hAcc st hs1
                                            · simp at hs2; subst hs2; rfl
                                          · intro st hst
                                            rcases List.mem_append.mp hst with hs1 | hs2
                                            · exact hSBox st hs1
                                            · simp at hs2; subst hs2; exact ⟨h5, h6⟩
                                          · intro pre st suf hsp
                                            rcases leaf_list_split_of_snoc hsp with
                                              ⟨rfl, rfl, rfl⟩ | ⟨suf', _, hsuf⟩
                                            · exact ⟨h7, h10⟩
                                            · have ⟨he1, he2⟩ := hSErr pre st suf' hsuf
                                              exact ⟨he1, Rat.le_trans he2 h9⟩
                                          · rw [leaf_approxCycle_snoc_accepted]; exact h4
                                          · intro k; rw [leaf_approxCycle_snoc_accepted]
                                            simpa [Nat.add_assoc] using h11 k
                                  clear hJ
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hne1 : curBs[jBV.toNat]'(by omega) ≠ 1#8 :=
                                          hact.mp (by assumption)
                                        have hf1 : a jF = .fixed1 := by
                                          have hnu := hleaf jF
                                          have hne0 : a jF ≠ .fixed0 := by
                                            dsimp only [a, decodeAssign, jF]
                                            rw [← getElem_eq_getD curBs 0#8 (by omega) rfl]
                                            unfold decodeNodeState; simp [hne1]
                                            split <;> decide
                                          cases ha : a jF
                                          · exact absurd ha hnu
                                          · exact absurd ha hne0
                                          · rfl
                                        have hs2 : curBs[jBV.toNat]'(by omega) = 2#8 := by
                                          dsimp only [a, decodeAssign, jF] at hf1
                                          rw [← getElem_eq_getD curBs 0#8 (by omega) rfl] at hf1
                                          unfold decodeNodeState at hf1
                                          simp only [hne1, ↓reduceIte] at hf1
                                          split at hf1; assumption; cases hf1
                                        exact propC_coord_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi)
                                          (hcurv := hcurv) (Rg := Rg) (M_lam0 := M_lam0) rfl rfl
                                          hVal hReg hjLt htJLe hs2 hf1 hbJL hrJL hbJF hbJBox
                                          (fun k => (hrJOk k).1)
                                          (fun k => by rw [hβEq]; exact (hrJOk k).2)
                                          hmdF hmdNN hmJ
                                          (fun iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
                                            h11 hmU => by
                                              rw [hβEq] at h4 h7 h10 h11
                                              exact hJiter iN mdN bU rU vNew mU h1 h2 h3 h4 h5 h6
                                                h7 h8 h9 h10 h11 hmU)
                                    · tactic =>
                                        have hs1 : curBs[jBV.toNat]'(by omega) = 1#8 :=
                                          Classical.byContradiction fun hc =>
                                            (by assumption : act = 0#32) |> fun h0 =>
                                              hact.mpr hc h0
                                        have hf0 : a jF = .fixed0 := by
                                          dsimp only [a, decodeAssign, jF]
                                          rw [← getElem_eq_getD curBs 0#8 (by omega) rfl, hs1]; rfl
                                        have hcur0 : approxCycle steps βSw0 jF = 0 := by
                                          have hb := hbJBox jF; rw [hβEq] at hb
                                          dsimp only [B_a, leafBwenProb] at hb
                                          simp only [hf0, ↓reduceIte] at hb; grind
                                        have hset0 : setCoord (approxCycle steps βSw0) jF 0 =
                                            approxCycle steps βSw0 := by
                                          funext q; unfold setCoord
                                          by_cases hqj : q = jF
                                          · subst hqj; simp [hcur0]
                                          · simp [hqj]
                                        have htarg0 : B_a.coordTarget (approxCycle steps βSw0) jF =
                                            0 := leaf_ccd_fixed0_target Pl0 a jF hf0 _
                                        exact hJiter iJ maxDBV bJ rJ 0 mJ hbJL hrJL hbJF
                                          (by rw [hset0]; exact hβEq)
                                          (by dsimp only [B_a, leafBwenProb]; simp [hf0])
                                          (by dsimp only [B_a, leafBwenProb]; simp [hf0])
                                          (by rw [htarg0, show (0 : Rat) - 0 = 0 by grind,
                                            show (0 : Rat).abs = 0 by decide]
                                              exact l0CardEpsCoord_nonneg Rg hReg.1)
                                          hmdF Rat.le_refl
                                          (by rw [hcur0, show (0 : Rat) - 0 = 0 by grind,
                                            show (0 : Rat).abs = 0 by decide]; grind)
                                          (fun k => ⟨(hrJOk k).1, by
                                            rw [hset0]; exact Rat.le_trans (hrJOk k).2
                                              (l0CardDriftBound_mono Rg (Nat.le_succ _))⟩)
                                          hmJ
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                refine (hAfterActive _ ?_).2
                                have h1z : (curBs[jBV.toNat]'(by omega)).setWidth 32 = 1#32 ↔
                                    curBs[jBV.toNat]'(by omega) = 1#8 :=
                                  bv8_zext32_eq_iff _ 1 (by decide)
                                constructor <;> intro h
                                · intro h1; apply h; rw [h1z.mpr h1]; decide
                                · intro h0; apply h; refine h1z.mp ?_
                                  by_cases he :
                                      (curBs[jBV.toNat]'(by omega)).setWidth 32 = 1#32
                                  · exact he
                                  · exfalso
                                    have hb :
                                        ((curBs[jBV.toNat]'(by omega)).setWidth 32 !=
                                          (1 : BitVec 32)) = true := bne_iff_ne.mpr he
                                    rw [hb] at h0; exact absurd h0 (by decide)
                        · -- Exit `j < p` loop: `sw = sw + 1; if (max_delta < 1e-13) sw = max_sw;`
                          fstep
                          ftactic =>
                            have hjEq : jBV.toNat = P.p := by omega
                            rw [hjEq, List.take_of_length_le (by simp)] at hCoords
                            have hCyc := l0_card_cycle_contraction R_a hReg.1 hReg.2.1 hCoords
                              hAcc hbSBox hSBox (fun pre st suf hsp => (hSErr pre st suf hsp).1)
                            have hGeom : ∀ γ : RVec P.p, B_a.BoxFeas γ →
                                B_a.obj (fun q => f64ValRat (bJ.getD q.val 0#64)) - B_a.obj γ ≤
                                  ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) (swBV.toNat + 1) *
                                    l0LeafH0 Rg +
                                    l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L) :=
                              fun γ hγ => by
                                rw [hβEq]
                                exact leaf_ccd_geom_step hReg.1 (hGapIn γ hγ) (hCyc.2 γ hγ)
                            have hSwNext : ∀ swN : BitVec 64, swN.toNat ≤ maxSw0BV.toNat →
                                maxSw0BV.toNat - swN.toNat < maxSw0BV.toNat - swBV.toNat →
                                ((∀ γ : RVec P.p, B_a.BoxFeas γ →
                                    B_a.obj (fun q => f64ValRat (bJ.getD q.val 0#64)) - B_a.obj γ ≤
                                      ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) swN.toNat *
                                        l0LeafH0 Rg +
                                        l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
                                  (swN = maxSw0BV ∧
                                    B_a.obj (fun q => f64ValRat (bJ.getD q.val 0#64)) -
                                      B_a.dualObj
                                        (B_a.res (fun q => f64ValRat (bJ.getD q.val 0#64))) ≤
                                        l0CardLeafStopGapEff Rg)) →
                                tS + P.p ≤ swN.toNat * P.p →
                                True ∧ J (swN, ()) mJ := by
                              intro swN hle hlt hG htN
                              refine ⟨trivial, hJ (swN, ()) mJ ?_⟩; clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hlt
                                · tactic =>
                                    exact ⟨hle, bJ, rJ, tS + P.p, hbJL, hrJL, htN, hbJF, hbJBox,
                                      fun k => ⟨(hrJOk k).1, by
                                        have h2 := (hrJOk k).2; rw [hjEq] at h2
                                        rw [hβEq]; exact h2⟩,
                                      hG, hmJ⟩
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hlt13 := (fcmpLeaf_eq_rat_lt hmdF f64IsFinite_1e13).mp
                                    (by assumption)
                                  have hMove : ∀ pre st suf, steps = pre ++ st :: suf →
                                      (st.value - approxCycle pre βSw0 st.coord).abs ≤
                                        l0CardStopDeltaEff := fun pre st suf hsp => by
                                    have h1 := (hSErr pre st suf hsp).2
                                    have h2 := f64ValRat_1e13_le
                                    have h1uPos : (0 : Rat) < 1 - u64 := by
                                      have := u64_le_half; grind
                                    exact Classical.byContradiction fun hgt => by
                                      have := rat_mul_pos h1uPos (by grind :
                                        0 < (st.value - approxCycle pre βSw0 st.coord).abs -
                                          l0CardStopDeltaEff)
                                      grind
                                  have hStop := l0_card_early_stop_dual_gap R_a hReg.1 hCoords hAcc
                                    hbSBox hSBox (fun pre st suf hsp => (hSErr pre st suf hsp).1)
                                    hMove
                                  have htM : tS + P.p ≤ maxSw0BV.toNat * P.p := by
                                    have h1 : (swBV.toNat + 1) * P.p ≤ maxSw0BV.toNat * P.p :=
                                      Nat.mul_le_mul_right P.p hswLt
                                    rw [Nat.succ_mul] at h1; omega
                                  exact (hSwNext maxSw0BV (Nat.le_refl _) (by omega)
                                    (Or.inr ⟨rfl, by rw [hβEq]; exact hStop⟩) htM).2
                              · tactic =>
                                  have ht1 : tS + P.p ≤ (swBV + 1).toNat * P.p := by
                                    rw [hsw1, Nat.succ_mul]; omega
                                  exact (hSwNext (swBV + 1) (by rw [hsw1]; omega)
                                    (by rw [hsw1]; omega)
                                    (Or.inl (fun γ hγ => by rw [hsw1]; exact hGeom γ hγ)) ht1).2
                · -- Exit `sw < maxSw0BV` loop: `u = 0` skips prune!
                  ftactic =>
                    have hswEq : swBV.toNat = maxSw0BV.toNat := by omega
                    have hGapOut :
                        (∀ γ : RVec P.p, B_a.BoxFeas γ →
                            B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) - B_a.obj γ ≤
                              ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) maxSw0BV.toNat *
                                l0LeafH0 Rg +
                                l0CardECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∨
                          B_a.obj (fun q => f64ValRat (bS.getD q.val 0#64)) -
                            B_a.dualObj (B_a.res (fun q => f64ValRat (bS.getD q.val 0#64))) ≤
                              l0CardLeafStopGapEff Rg := by
                      rcases hbSGap with h | ⟨_, h⟩
                      · rw [hswEq] at h; exact Or.inl h
                      · exact Or.inr h
                    sym =>
                      fstep
                      ftactic =>
                        have hEndP : True ∧ J (jSw, iSw, ()) mSw := by
                          refine ⟨trivial, hJ (jSw, iSw, ()) mSw ?_⟩; clear hJ
                          sym =>
                            fsteps_nogrp
                            · tactic => decide
                            · tactic =>
                                exact Or.inr ⟨rfl, bS, rS, hbSL, hrSL, hbSF, hbSBox, hGapOut, hmSw⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic => exact hEndP.2
          clear hJ
          sym =>
            fsteps_nogrp
            tactic => rfl
    · -- `phase = 1` exits phase loop -> `propC_tail_wp`!
      sym =>
        fsteps_nogrp
        tactic =>
          exact propC_tail_wp (hl0 := hl0) (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
            rfl rfl rfl hM1 htolF htolMin hVal hassLen hnotZ hbPL htL hrPL hbPF hbPBox hmP
            fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' =>
              hQ b' t' r' m' h1 h2 h3 h4 h5 h6 h7
                ⟨fun q => f64ValRat (bP.getD q.val 0#64), hbPBox, h8, hbPGap, h9⟩ hm'

/-- **Completeness WP Proof for `bwen_l0_card_node_propose` at Complete Leaves (`<= std3`):** -/
public theorem bwen_l0_card_node_propose_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardNodeProposeCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_node_propose_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, uBV, sweepsBV, tolBV, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, hl0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
      lam0Ws, betaCandWs, thetaCandWs, rCandWs, curBs, st0, R,
      hm, hVal, hReg, hu0, hM1, hSw1, hSwMax, htolF, htolFloor,
      hlamLen, hbLen, htLen, hrLen, hassLen, _hassLt, hleaf, hnotZ, hQ⟩
  subst hu0
  unfold Func.wp bwen_l0_card_node_propose_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htolMin : l0CardNudgeMinTol Rg < f64ValRat tolBV := by
    unfold l0CardCompleteFpFloor at htolFloor
    have hm' : l0CardNudgeMinTol Rg ≤
        max (2 * l0CardCompleteBase Rg M_lam0) (l0CardNudgeMinTol Rg) := by
      change _ ≤ if 2 * l0CardCompleteBase Rg M_lam0 ≤ l0CardNudgeMinTol Rg
        then l0CardNudgeMinTol Rg else 2 * l0CardCompleteBase Rg M_lam0
      split <;> grind
    grind
  have hmP0 := (propMem_iff_spec betaCandWs thetaCandWs rCandWs mem).mp hm
  clear hm; unfold PropMem at hmP0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) m1 =>
          j.toNat ≤ P.p ∧ ∃ b1 : List (BitVec 64), b1.length = P.p ∧
            (∀ q : Fin P.p, q.val < j.toNat → b1.getD q.val 0#64 = 0#64) ∧
            PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs rCandWs R m1)
        (fun (j, ()) _ => P.p - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.zero_le _, betaCandWs, hbLen, fun _ h => by simp at h, hmP0⟩
      · rcases hinv1 with ⟨hjLe, b1, hb1L, hb1Z, hm1⟩
        unfold PropMem at hm1
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              rw [hj1]; omega
          · tactic =>
              have hjLt : j.toNat < P.p := by omega
              have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
              refine ⟨by rw [hj1]; omega, b1.set j.toNat 0#64, by simp [hb1L], fun q hq => ?_,
                by unfold PropMem; framecalc⟩
              rw [hj1] at hq
              by_cases hqj : q.val = j.toNat
              · rw [hqj, getD_set_self b1 j.toNat 0#64 0#64 (by omega)]
              · rw [getD_set_ne b1 j.toNat q.val 0#64 0#64 hqj]; exact hb1Z q (by omega)
          · ftactic =>
              have hbAll0 : ∀ q : Fin P.p, b1.getD q.val 0#64 = 0#64 := fun q => hb1Z q (by omega)
              refine wp_loop_inv (ts := [i64])
                (fun (i, ()) m2 =>
                  i.toNat ≤ P.n ∧ ∃ r2 : List (BitVec 64), r2.length = P.n ∧
                    (∀ k : Fin P.n, k.val < i.toNat → r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64) ∧
                    PropMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 curBs b1 thetaCandWs r2 R m2)
                (fun (i, ()) _ => P.n - i.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (i, ()) m2 hinv2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨Nat.zero_le _, rCandWs, hrLen, fun _ h => by simp at h, hm1⟩
              · rcases hinv2 with ⟨hiLe, r2, hr2L, hr2Y, hm2⟩
                unfold PropMem at hm2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      rw [hi1]; omega
                  · tactic =>
                      have hiLt : i.toNat < P.n := by omega
                      have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                      refine ⟨by rw [hi1]; omega, r2.set i.toNat (pb.yWs[i.toNat]'(by omega)),
                        by simp [hr2L], fun k hk => ?_, by unfold PropMem; framecalc⟩
                      rw [hi1] at hk
                      by_cases hki : k.val = i.toNat
                      · rw [hki, getD_set_self r2 i.toNat _ 0#64 (by omega),
                          getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
                      · rw [getD_set_ne r2 i.toNat k.val _ 0#64 hki]
                        exact hr2Y k (by omega)
                  · fstep
                    ftactic =>
                      have hrAllY : ∀ k : Fin P.n, r2.getD k.val 0#64 = pb.yWs.getD k.val 0#64 :=
                        fun k => hr2Y k (by omega)
                      let swBV := sweepsBV &&& 65535#64
                      have hSwNe0 : swBV ≠ 0#64 := fun h => by
                        have h0 : swBV.toNat = 0 := by rw [h]; rfl
                        dsimp only [swBV] at h0; omega
                      have hSwLe : ¬((4096 : BitVec 64).toNat < swBV.toNat) := by
                        have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl
                        unfold l0CardMaxLeafIt at hSwMax; dsimp only [swBV]; omega
                      have hSw0 : ∀ sw0 : BitVec 64, sw0 = swBV → J (sw0, ()) m2 := by
                        intro sw0 h0; subst h0; refine hJ (swBV, ()) m2 ?_; clear hJ
                        sym =>
                          fstep
                          ftactic =>
                            have hSw1 : ∀ sw1 : BitVec 64, sw1 = swBV → J (sw1, ()) m2 := by
                              intro sw1 h1; subst h1; refine hJ (swBV, ()) m2 ?_; clear hJ
                              sym =>
                                fstep
                                ftactic =>
                                  have hSw2 : ∀ sw2 : BitVec 64, sw2 = swBV → J (sw2, ()) m2 := by
                                    intro sw2 h2; subst h2; refine hJ (swBV, ()) m2 ?_; clear hJ
                                    sym =>
                                      fstep
                                      ftactic =>
                                        have hNp : ∀ np : BitVec 64, np = 1#64 → J (np, ()) m2 := by
                                          intro np hnp; subst hnp
                                          exact hJ (1#64, ()) m2 (propC_phase_wp (hl0 := hl0)
                                            (hlo := hlo) (hhi := hhi) (hcurv := hcurv) (Rg := Rg)
                                            (M_lam0 := M_lam0) rfl rfl rfl hM1 rfl hSwMax htolF
                                            htolMin hVal hReg hassLen hleaf hnotZ hb1L htLen hr2L
                                            hbAll0 hrAllY hm2
                                            fun b' t' r' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' =>
                                              hQ b' t' r' m' h1 h2 h3
                                                ((propMem_iff_spec b' t' r' m').mpr hm') h4 h5 h6
                                                h7 h8)
                                        clear hJ
                                        sym => fsteps_nogrp; tactic => rfl
                                  clear hJ
                                  sym => fsteps_nogrp; tactic => rfl
                            clear hJ
                            sym => fsteps_nogrp; tactic => rfl
                      clear hJ
                      sym => fsteps_nogrp; tactic => rfl

#assert_std3 bwen_l0_card_node_propose_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafProposeComp
