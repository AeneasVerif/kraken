/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2ElitIdentWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2SglIdentWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2IdentMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2BlockRate
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2BlockIdentWp`: Full-Cycle Inactive-Zero Identification
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2BlockIdentWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate hiding
  wp_join_same_eb wp_join0_same_eb not_iv_is_nan_of_fin
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2SglIdentWp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 3. Full-Cycle Inactive-Zero Identification WP (`bwen_vsolv_monotone_block_cycle_t2_ident_wp`)
-/

private def T2IdentPres (sb sbL : VsolvBufs) : Prop :=
  sbL.thetaWs = sb.thetaWs ∧ sbL.scrBs = sb.scrBs ∧ sbL.cn2Ws = sb.cn2Ws ∧
  sbL.cnhWs = sb.cnhWs ∧ sbL.gfrobWs = sb.gfrobWs ∧ sbL.w2nWs = sb.w2nWs ∧
  sbL.betaPrevWs = sb.betaPrevWs ∧ sbL.rTmpWs = sb.rTmpWs

private def T2IdentLoopInv (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (T2 : Tier2DualGapRegime P) (st : BwenVsolvStateStruct) (sb : VsolvBufs)
    (R : Mem 64 → Prop) (ε0 : Rat) (g : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ hgLe : g.toNat ≤ P.effNg,
    ∃ sbL : VsolvBufs,
      T2IdentPres sb sbL ∧ VsolvBufsWf P.n P.p P.ng st sbL ∧
      (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL ⋆ R) ml ∧
      let βL : RVec P.p := fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (sbL.betaWs.getD c.val 0#64) = true) ∧
      (∀ i : Fin P.n, f64IsFinite (sbL.rWs.getD i.val 0#64) = true) ∧
      (∀ i : Fin P.n, (f64ValRat (sbL.rWs.getD i.val 0#64) - P.res βL i).abs ≤
        tier2DriftBound T2.R (P.gPtr ⟨g.toNat, Nat.lt_succ_of_le hgLe⟩)) ∧
      (∀ g' : Fin P.effNg, g'.val < g.toNat →
        (P.gKind g' = .elitist → 0 < P.gWeight g' →
          ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → T2.βstar j = 0 → βL j = 0) ∧
        (P.gKind g' = .groupSgl → 0 < P.gWeight g' → T2.sStar g' = 0 →
          ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → βL j = 0)) ∧
      ∃ sL : Fin P.effNg → Rat,
        Tier2Headroom T2.R (P.p - P.gPtr ⟨g.toNat,
          Nat.lt_succ_of_le hgLe⟩) (P.effNg - g.toNat) βL sL ∧
        P.unifiedObj βL sL - P.unifiedObj T2.βstar T2.sStar ≤
          ε0 + (P.gPtr ⟨g.toNat, Nat.lt_succ_of_le hgLe⟩ : Rat) * T2.R.E_step_blk +
            (g.toNat : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100))

private theorem t2_ident_gPtr_mono (P : UnifiedProb) (a b : Fin (P.effNg + 1)) (hab : a.val ≤
  b.val) :
    P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i, (hi : i + d < P.effNg + 1) →
      P.gPtr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ P.gPtr ⟨i + d, hi⟩ := fun d => by
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      exact Nat.le_trans (ih i (Nat.lt_of_succ_lt hi)) (Nat.le_of_lt (P.hgPtrMono ⟨i + d,
        Nat.lt_of_succ_lt_succ hi⟩))
  have hb := b.isLt
  have h1 : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h := aux (b.val - a.val) a.val (h1.symm ▸ hb)
  have h2 : (⟨a.val + (b.val - a.val), h1.symm ▸ hb⟩ : Fin (P.effNg + 1)) = b := Fin.ext h1
  rwa [h2] at h

private theorem t2_ident_loop_step {probPtr stPtr g : BitVec 64} {ps : BwenProbStruct}
  {pb : ProbBufs}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P) {st : BwenVsolvStateStruct}
      {sb sbL sbL' : VsolvBufs}
    {R : Mem 64 → Prop} {ε0 : Rat} {ml' : Mem 64}
    (hgLt : g.toNat < P.effNg) (hg1 : (g + 1).toNat = g.toNat + 1)
    {sL : Fin P.effNg → Rat}
    (hIdL : ∀ g' : Fin P.effNg, g'.val < g.toNat →
      (P.gKind g' = .elitist → 0 < P.gWeight g' →
        ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → T2.βstar j = 0 →
          f64ValRat (sbL.betaWs.getD j.val 0#64) = 0) ∧
      (P.gKind g' = .groupSgl → 0 < P.gWeight g' → T2.sStar g' = 0 →
        ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' →
          f64ValRat (sbL.betaWs.getD j.val 0#64) = 0))
    (hHeadL : Tier2Headroom T2.R (P.p - P.g0 ⟨g.toNat, hgLt⟩) (P.effNg - g.toNat)
      (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL)
    (hObjL : P.unifiedObj (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL -
      P.unifiedObj T2.βstar T2.sStar ≤
      ε0 + (P.g0 ⟨g.toNat, hgLt⟩ : Rat) * T2.R.E_step_blk +
        (g.toNat : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100)))
    (hPres' : T2IdentPres sb sbL') (hWf' : VsolvBufsWf P.n P.p P.ng st sbL')
    (hml' : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL' ⋆ R) ml')
    (hLoc' : ∀ c : Fin P.p, ¬(P.g0 ⟨g.toNat, hgLt⟩ ≤ c.val ∧ c.val < P.g1 ⟨g.toNat, hgLt⟩) →
      sbL'.betaWs.getD c.val 0#64 = sbL.betaWs.getD c.val 0#64)
    (hβF' : ∀ c : Fin P.p, f64IsFinite (sbL'.betaWs.getD c.val 0#64) = true)
    (hBox' : P.BoxFeas (fun c => f64ValRat (sbL'.betaWs.getD c.val 0#64)))
    (hrF' : ∀ i : Fin P.n, f64IsFinite (sbL'.rWs.getD i.val 0#64) = true)
    (hrD' : ∀ i : Fin P.n, (f64ValRat (sbL'.rWs.getD i.val 0#64) -
      P.res (fun c =>
        f64ValRat (sbL'.betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound T2.R (P.g1 ⟨g.toNat,
        hgLt⟩))
    (hIdNow : (P.gKind ⟨g.toNat, hgLt⟩ = .elitist → 0 < P.gWeight ⟨g.toNat, hgLt⟩ →
        ∀ j : Fin P.p, P.g0 ⟨g.toNat, hgLt⟩ ≤ j.val → j.val < P.g1 ⟨g.toNat, hgLt⟩ →
          T2.βstar j = 0 → f64ValRat (sbL'.betaWs.getD j.val 0#64) = 0) ∧
      (P.gKind ⟨g.toNat, hgLt⟩ = .groupSgl → 0 < P.gWeight ⟨g.toNat, hgLt⟩ → T2.sStar ⟨g.toNat,
        hgLt⟩ = 0 →
        ∀ j : Fin P.p, P.g0 ⟨g.toNat, hgLt⟩ ≤ j.val → j.val < P.g1 ⟨g.toNat, hgLt⟩ →
          f64ValRat (sbL'.betaWs.getD j.val 0#64) = 0))
    {s' : Fin P.effNg → Rat}
    (hsNB' : P.NormBounds (fun c => f64ValRat (sbL'.betaWs.getD c.val 0#64)) s')
    (hObjUpd : P.unifiedObj (fun c => f64ValRat (sbL'.betaWs.getD c.val 0#64)) s' ≤
      P.unifiedObj (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL +
        ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) * T2.R.E_step_blk +
        2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100)) :
    T2IdentLoopInv probPtr stPtr ps pb P T2 st sb R ε0 (g + 1) ml' := by
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hgLe' : (g + 1).toNat ≤ P.effNg := by omega
  have hpeq : P.gPtr ⟨(g + 1).toNat, Nat.lt_succ_of_le hgLe'⟩ = P.g1 gF := by
    unfold UnifiedProb.g1; congr 1; exact Fin.ext (show (g + 1).toNat = gF.val + 1 from hg1)
  refine ⟨hgLe', sbL', hPres', hWf', hml', hβF', hrF', ?_, ?_, s', ?_, ?_⟩
  · rw [hpeq]; exact hrD'
  · intro g' hg'Lt; rw [hg1] at hg'Lt
    by_cases heq : g'.val = g.toNat
    · have hge : g' = gF := Fin.ext heq; rw [hge]; exact hIdNow
    · have hprev := hIdL g' (by omega)
      have hdisj : ∀ j : Fin P.p,
        P.g0 g' ≤ j.val → j.val < P.g1 g' → ¬(P.g0 gF ≤ j.val ∧ j.val < P.g1 gF) :=
        fun j hj0 hj1 hIn => by
        have hle := t2_ident_gPtr_mono P g'.succ gF.castSucc (by simp [gF]; omega)
        change P.g1 g' ≤ P.g0 gF at hle; omega
      exact ⟨fun hk hgw j hj0 hj1 hZ => by
        dsimp only; rw [hLoc' j (hdisj j hj0 hj1)];
        exact hprev.1 hk hgw j hj0 hj1 hZ,
             fun hk hgw hs j hj0 hj1 => by
               dsimp only; rw [hLoc' j (hdisj j hj0 hj1)];
               exact hprev.2 hk hgw hs j hj0 hj1⟩
  · rw [hpeq, hg1]
    refine ⟨hBox', hsNB', ?_⟩
    have h1 : ((P.p - P.g0 gF : Nat) : Rat) = ((P.p - P.g1 gF : Nat) : Rat) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
      rw [← Rat.natCast_add]; congr 1; omega
    have h2 : ((P.effNg - g.toNat : Nat) : Rat) = ((P.effNg - (g.toNat + 1) : Nat) : Rat) + 1 := by
      rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]; congr 1; omega
    have hPrevHead := hHeadL.2.2
    rw [h1, h2] at hPrevHead; grind
  · have hcastSz : (P.g1 gF : Rat) = (P.g0 gF : Rat) + ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
      rw [← Rat.natCast_add, Nat.add_sub_of_le (Nat.le_of_lt hg01)]
    have hcastG : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 := Rat.natCast_add _ _
    rw [hpeq, hg1, hcastSz, hcastG]; grind

/-- **Full-Cycle Inactive-Zero Identification WP (`<= std3`, zero `maxHeartbeats` overrides):**
Sweeps all `g < P.effNg`, dispatching `hElitIdent` (Elitist `gw > 0`), `hSglZero` (inactive SGL),
`hSglRate` (active / `gw = 0` SGL), and `hElitRate` (BWEN / `gw = 0`) to guarantee
`Tier2InactiveIdentified P T2.βstar T2.sStar β'` AND `P.unifiedObj β' s' - P.unifiedObj β* s* ≤ ε0 +
T2.E_final_cyc`! -/
public theorem bwen_vsolv_monotone_block_cycle_t2_ident_wp (Γ : Env)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hElitRate : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistRateSpec)
    (hElitIdent : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistIdentSpec)
    (hSglRate : Γ.Has "bwen_vsolv_update_group_sgl" bwenVsolvUpdateGroupSglRateSpec)
    (hSglZero : Γ.Has "bwen_vsolv_update_group_sgl" bwenVsolvUpdateGroupSglZeroSpec) :
    ∀ xs m Q X, bwenVsolvMonotoneBlockCycleT2IdentSpec xs m Q X →
      Func.wp Γ bwen_vsolv_monotone_block_cycle_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, st, sb, R, s0, ε0, hm, hVal, hWf, hcn2, hgfrob,
      hβ0Fin, hHead0, hε0NN, hObj0, hBudget, hIdentFp, hQ⟩
  unfold Func.wp bwen_vsolv_monotone_block_cycle_body
  have hPng := hVal.2.2.1; have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hPpos := T2.hngPos; have hPngLe := P.hng
  have hNgNe : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := (by rw [h]; rfl);
    omega
  have hEffEq : ps.nGroups.toNat = P.effNg := by
    unfold UnifiedProb.effNg; simp [beq_false_of_ne (by omega : P.ng ≠ 0), hPng]
  have hEffNgP : P.effNg = P.ng := hEffEq.symm.trans hPng
  have hKindLen : pb.gKindWs.length = P.ng := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2.1
  have hmHdr : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenCertOutMem stPtr st.cert ⋆ array64 st.pBeta sb.betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR sb.rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp sb.betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R)) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm
    rw [bwenVsolvStateMem_split_cert] at hm
    unfold Shield; exact sep_cast hm (by sep_perm)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, ())) rfl
        (hRefr (probPtr, st.pBeta, st.pR, ()) mem _ X
          ⟨ps, pb, P, sb.betaWs, sb.rWs, _, by
            unfold VsolvStateMem at hm;
            exact sep_cast hm (by sep_perm),
            hVal, hWf.1, hWf.2.2.2.2.2.2.1, fun rWs1 m1 hrL1 hm1 hRefrAcc => ?_⟩)
      let sb1 : VsolvBufs := { sb with rWs := rWs1 }
      have hWf1 : VsolvBufsWf P.n P.p P.ng st sb1 := by
        rcases hWf with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
        exact ⟨h1, h2, h3, h4, h5, h6, hrL1, h8, h9, h10, h11⟩
      have hm1Pack : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb1 ⋆ R) m1 := by
        unfold VsolvStateMem; exact sep_cast hm1 (by sep_perm)
      have hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β :=
        fun c => tier2Headroom_abs_le hHead0 c
      have htr := tier2_refresh_residual_drift T2.R hβ0Bd
      have hr1Drift := htr.2.2.2 rWs1 (hRefrAcc T2.R.M_r htr.1 hβ0Fin htr.2.1 htr.2.2.1)
      have hm1Hdr : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
            st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
          Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
            array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
            array64 ps.pHi pb.hiWs ⋆
            (if ps.nGroups = 0#64 then emp
             else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                  array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                  array64 ps.pGroupW pb.gWws) ⋆
            BwenCertOutMem stPtr st.cert ⋆ array64 st.pBeta sb1.betaWs ⋆
              array64 st.pTheta sb1.thetaWs ⋆
            array (t := i8) st.pScreen sb1.scrBs ⋆ array64 st.pColNorm2 sb1.cn2Ws ⋆
            array64 st.pColNormHi sb1.cnhWs ⋆ array64 st.pGrpFrob sb1.gfrobWs ⋆
            array64 st.pR sb1.rWs ⋆ array64 st.pWork2n sb1.w2nWs ⋆
            array64 st.pBetaPrev sb1.betaPrevWs ⋆ array64 st.pBetaTmp sb1.betaTmpWs ⋆
            array64 st.pRTmp sb1.rTmpWs ⋆ R)) m1 := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm1Pack
        rw [bwenVsolvStateMem_split_cert] at hm1Pack
        unfold Shield; exact sep_cast hm1Pack (by sep_perm)
      clear hm hmHdr hm1 hRefrAcc
      have hTailNN : 0 ≤ 2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100) := by
        have hT0 : 0 ≤ T2.R.T0_sgl := by
          unfold Tier2BlockRegime.T0_sgl
          have :=
            Rat.mul_nonneg (Rat.natCast_nonneg (a :=
            P.p)) (Rat.add_nonneg (rat_div_nonneg T2.R.M_z_nonneg T2.R.hρMinPos) T2.R.hMβ); grind
        exact Rat.mul_nonneg (by have := T2.R.hMw; grind) (rat_div_nonneg hT0 (pow2Nat_pos 100))
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJng : ∀ (ng : BitVec 64), ng.toNat = P.effNg → J (ng, ()) m1 := by
            intro ng hngEq; apply hJ (ng, ()) m1
            refine wp_loop_inv (ts := [f64, i64])
              (fun (_, g, ()) ml => T2IdentLoopInv probPtr stPtr ps pb P T2 st sb R ε0 g ml)
              (fun (_, g, ()) _ => ng.toNat - g.toNat)
              (fun Jg hJg => by
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have h0bv : (0 : BitVec 64).toNat = 0 := rfl
                    refine ⟨Nat.zero_le _, sb1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf1,
                      hm1Pack,
                      hβ0Fin, fun i => (hr1Drift i).1, fun i => by
                        simp only [h0bv, P.hgPtr0];
                        exact (hr1Drift i).2,
                      fun _ h => by simp at h, s0, ?_, ?_⟩
                    · simp only [h0bv, P.hgPtr0, Nat.sub_zero]; exact hHead0
                    · simp only [h0bv, P.hgPtr0, show ((0 : Nat) : Rat) = 0 from rfl]; grind)
              (fun Jg (maxDiff, g, ()) ml hinvG ihG => ?_)
            rcases hinvG with ⟨hgLe, sbL, hPres, hWfL, hml, hβLFin, hrLFin, hrLDrift, hIdL, sL,
              hHeadL, hObjL⟩
            sym =>
              fsteps_nogrp
              · fstep
                ftactic =>
                  have hgLtNg : g.toNat < ng.toNat := by assumption
                  have hgLt : g.toNat < P.effNg := by
                    change g.toNat < if (P.ng == 0) = true then 1 else P.ng
                    rw [← hngEq]; exact hgLtNg
                  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                  have hg1 : (g + 1).toNat = g.toNat + 1 := bv64_add1_toNat g (by omega)
                  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF;
                    have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
                  have hHeadLg0 : Tier2Headroom T2.R (P.p - P.g0 gF) (P.effNg - g.toNat)
                      (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL := hHeadL
                  have hObjLg0 : P.unifiedObj (fun c => f64ValRat (sbL.betaWs.getD c.val 0#64)) sL -
                      P.unifiedObj T2.βstar T2.sStar ≤
                      ε0 + (P.g0 gF : Rat) * T2.R.E_step_blk +
                        (g.toNat : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100)) := hObjL
                  have hHeadStep : Tier2Headroom T2.R (P.g1 gF - P.g0 gF) 1 (fun c =>
                    f64ValRat (sbL.betaWs.getD c.val 0#64)) sL := by
                    refine ⟨hHeadLg0.1, hHeadLg0.2.1, ?_⟩
                    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ((P.p - P.g0 gF : Nat) : Rat) :=
                      Rat.natCast_le_natCast.mpr (by omega)
                    have h2 : (1 : Rat) ≤ ((P.effNg - g.toNat : Nat) : Rat) :=
                      (show ((1 : Nat) : Rat) = 1 from rfl) ▸ Rat.natCast_le_natCast.mpr (show 1 ≤
                        P.effNg - g.toNat by omega)
                    have hm1 := Rat.mul_le_mul_of_nonneg_right h1 T2.R.E_step_blk_nonneg
                    have hm2 := Rat.mul_le_mul_of_nonneg_right h2 hTailNN
                    have hPrevHead := hHeadLg0.2.2; grind
                  have hεCurLe : ε0 + (P.g0 gF : Rat) * T2.R.E_step_blk +
                    (g.toNat : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100)) +
                      ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk ≤ T2.ε_ident := by
                    have hcast : (P.g0 gF : Rat) + ((P.g1 gF - P.g0 gF : Nat) : Rat) =
                      (P.g1 gF : Rat) := by
                      rw [← Rat.natCast_add, Nat.add_sub_of_le (Nat.le_of_lt hg01)]
                    have hdist : (P.g0 gF : Rat) * T2.R.E_step_blk +
                      ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk =
                        (P.g1 gF : Rat) * T2.R.E_step_blk := by
                      rw [← Rat.add_mul, hcast]
                    have h1 : (P.g1 gF : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hg1p
                    have h2 : (g.toNat : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
                    have hm1 := Rat.mul_le_mul_of_nonneg_right h1 T2.R.E_step_blk_nonneg
                    have hm2 := Rat.mul_le_mul_of_nonneg_right h2 hTailNN
                    unfold Tier2DualGapRegime.E_final_cyc at hBudget; grind
                  have hJk : ∀ kd : BitVec 32, decodeBlockKind kd.toNat = some (P.gKind gF) → J (kd,
                    ()) ml := by
                    intro kd hkd; apply hJ (kd, ()) ml
                    sym =>
                      fstep
                      ftactic =>
                        have hJd : ∀ (d : BitVec 64) (sbL' : VsolvBufs) (ml' : Mem 64),
                            T2IdentPres sb sbL' → VsolvBufsWf P.n P.p P.ng st sbL' →
                            (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sbL' ⋆ R) ml' →
                            let β' : RVec P.p := fun c => f64ValRat (sbL'.betaWs.getD c.val 0#64)
                            (∀ c : Fin P.p,
                              ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
                              sbL'.betaWs.getD c.val 0#64 = sbL.betaWs.getD c.val 0#64) →
                            (∀ c : Fin P.p, f64IsFinite (sbL'.betaWs.getD c.val 0#64) = true) →
                              P.BoxFeas β' →
                            (∀ i : Fin P.n, f64IsFinite (sbL'.rWs.getD i.val 0#64) = true) →
                            (∀ i : Fin P.n,
                              (f64ValRat (sbL'.rWs.getD i.val 0#64) - P.res β' i).abs ≤
                              tier2DriftBound T2.R (P.g1 gF)) →
                            ((P.gKind gF = .elitist → 0 < P.gWeight gF → ∀ j : Fin P.p,
                              P.g0 gF ≤ j.val → j.val < P.g1 gF → T2.βstar j = 0 → β' j = 0) ∧
                             (P.gKind gF = .groupSgl → 0 < P.gWeight gF → T2.sStar gF = 0 →
                               ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = 0)) →
                            (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧
                              P.unifiedObj β' s' ≤ P.unifiedObj (fun c =>
                                f64ValRat (sbL.betaWs.getD c.val 0#64)) sL +
                                ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk +
                                2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100)) →
                            J (d, ()) ml' := by
                          intro d sbL' ml' hPres' hWf' hml' _ hLoc' hβF' hBox' hrF' hrD' hIdNow ⟨s',
                            hsNB', hObjUpd⟩
                          apply hJ (d, ()) ml'
                          have hNextInv : T2IdentLoopInv probPtr stPtr ps pb P T2 st sb R ε0 (g +
                            1) ml' :=
                            t2_ident_loop_step T2 hgLt hg1 hIdL hHeadLg0 hObjLg0 hPres' hWf' hml'
                              hLoc' hβF' hBox' hrF' hrD' hIdNow hsNB' hObjUpd
                          sym =>
                            fsteps
                            · tactic => rw [hg1]; omega
                            · tactic => exact hNextInv
                            · tactic => rw [hg1]; omega
                            · tactic => exact hNextInv
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · -- `kd == 2`: `GROUP_SGL`
                            ftactic =>
                              have hkd2 : kd = 2#32 := by assumption
                              have hkindS : P.gKind gF = .groupSgl := by
                                rw [hkd2] at hkd; unfold decodeBlockKind at hkd;
                                  exact (Option.some.inj hkd).symm
                              by_cases hZeroSgl : 0 < P.gWeight gF ∧ T2.sStar gF = 0
                              · refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                  (hSglZero (probPtr, stPtr, g, ()) ml _ X
                                    ⟨ps, pb, P, T2, st, sbL, R, hgLt, sL, hml, hVal, hWfL, hkindS,
                                      hZeroSgl.1, hZeroSgl.2,
                                      hPres.2.2.1.symm ▸ hcn2, hPres.2.2.2.2.1.symm ▸ hgfrob,
                                        hβLFin, hHeadLg0.1, hHeadLg0.2.1,
                                      hrLFin, hrLDrift, by
                                        have :=
                                        Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                                        P.g1 gF - P.g0 gF)) T2.R.E_step_blk_nonneg; grind,
                                      hIdentFp,
                                        fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hml' hLoc' hβF'
                                        hBox' hrF' hrD' hZ' ⟨s', hsNB', _, hObj'⟩ => ?_⟩)
                                have hPres' : T2IdentPres sb sbL' :=
                                  ⟨h1.trans hPres.1, h2.trans hPres.2.1, h3.trans hPres.2.2.1,
                                  h4.trans hPres.2.2.2.1,
                                  h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                    h7.trans hPres.2.2.2.2.2.2.1, h8.trans hPres.2.2.2.2.2.2.2⟩
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    refine hJd d sbL' ml' hPres' hWf' hml' hLoc' hβF' hBox' hrF'
                                      hrD'
                                      ⟨fun hk => False.elim (by
                                        rw [hkindS] at hk;
                                        cases hk), fun _ _ _ => hZ'⟩
                                      ⟨s', hsNB', by
                                        have :=
                                        Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                                        P.g1 gF - P.g0 gF)) T2.R.E_step_blk_nonneg; grind⟩
                              · refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                  (hSglRate (probPtr, stPtr, g, ()) ml _ X
                                    ⟨ps, pb, P, st, sbL, R, hml, hVal, hWfL, hgLt,
                                      fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 h8 hWf' hml' hSt => ?_⟩)
                                have hPres' : T2IdentPres sb sbL' :=
                                  ⟨h1.trans hPres.1, h2.trans hPres.2.1, h3.trans hPres.2.2.1,
                                  h4.trans hPres.2.2.2.1,
                                  h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                    h7.trans hPres.2.2.2.2.2.2.1, h8.trans hPres.2.2.2.2.2.2.2⟩
                                have hStep :=
                                  (hSt hkindS).2 T2.R sL (hPres.2.2.1.symm ▸ hcn2) (fun _ _ =>
                                  hPres.2.2.2.2.1.symm ▸ hgfrob) hβLFin hrLFin hrLDrift hHeadStep
                                rcases hStep with ⟨hβF', hBox', hrF', hrD', s', _, _, hsNB', _, _,
                                  _, _, hObj', _, _⟩
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    exact hJd d sbL' ml' hPres' hWf' hml' (hSt hkindS).1 hβF' hBox'
                                      hrF' hrD'
                                      ⟨fun hk => False.elim (by
                                        rw [hkindS] at hk;
                                        cases hk), fun _ hgw hs => False.elim (hZeroSgl ⟨hgw, hs⟩)⟩
                                      ⟨s', hsNB', hObj'⟩
                          · -- `kd != 2`: `BWEN` or `ELITIST`
                            ftactic =>
                              have hkdNe2 : kd ≠ 2#32 := by assumption
                              have hkindBE : P.gKind gF = .bwen ∨ P.gKind gF = .elitist := by
                                unfold decodeBlockKind at hkd
                                cases hk0 : kd.toNat with
                                | zero => rw [hk0] at hkd; simp at hkd; exact Or.inl hkd.symm
                                | succ m => cases m with
                                  | zero => rw [hk0] at hkd; simp at hkd; exact Or.inr hkd.symm
                                  | succ m2 => cases m2 with
                                    | zero => exact absurd (BitVec.eq_of_toNat_eq hk0) hkdNe2
                                    | succ _ => rw [hk0] at hkd; simp at hkd
                              by_cases hElitPos : P.gKind gF = .elitist ∧ 0 < P.gWeight gF
                              · let εCur : Rat :=
                                  ε0 + (P.g0 gF : Rat) * T2.R.E_step_blk +
                                  (g.toNat : Rat) * (2 * T2.R.M_w * (T2.R.T0_sgl / pow2Nat 100))
                                have hεCurNN : 0 ≤ εCur := by
                                  have :=
                                    Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                                    P.g0 gF)) T2.R.E_step_blk_nonneg
                                  have :=
                                    Rat.mul_nonneg (Rat.natCast_nonneg (a := g.toNat)) hTailNN;
                                    dsimp only [εCur]; grind
                                refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                  (hElitIdent (probPtr, stPtr, g, ()) ml _ X
                                    ⟨ps, pb, P, T2, st, sbL, R, hgLt, sL, εCur, hml, hVal, hWfL,
                                      hElitPos.1, hElitPos.2,
                                      hPres.2.2.1.symm ▸ hcn2, hβLFin, hrLFin, hrLDrift, hHeadStep,
                                        hεCurNN, hObjLg0, hεCurLe, hIdentFp,
                                      fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 _ h8 hWf' hml' hLoc' hβF'
                                        hBox' hrF' hrD' hZ' ⟨s', hsNB', _, hObj'⟩ => ?_⟩)
                                have hPres' : T2IdentPres sb sbL' :=
                                  ⟨h1.trans hPres.1, h2.trans hPres.2.1, h3.trans hPres.2.2.1,
                                  h4.trans hPres.2.2.2.1,
                                  h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                    h7.trans hPres.2.2.2.2.2.2.1, h8.trans hPres.2.2.2.2.2.2.2⟩
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    exact hJd d sbL' ml' hPres' hWf' hml' hLoc' hβF' hBox' hrF' hrD'
                                      ⟨fun _ _ => hZ', fun hk =>
                                        False.elim (by rw [hElitPos.1] at hk; cases hk)⟩
                                      ⟨s', hsNB', by grind⟩
                              · refine head_wp_call (vs := (probPtr, stPtr, g, ())) rfl
                                  (hElitRate (probPtr, stPtr, g, ()) ml _ X
                                    ⟨ps, pb, P, st, sbL, R, hml, hVal, hWfL, hgLt,
                                      fun d sbL' ml' h1 h2 h3 h4 h5 h6 h7 _ h8 hWf' hml' hSt => ?_⟩)
                                have hPres' : T2IdentPres sb sbL' :=
                                  ⟨h1.trans hPres.1, h2.trans hPres.2.1, h3.trans hPres.2.2.1,
                                  h4.trans hPres.2.2.2.1,
                                  h5.trans hPres.2.2.2.2.1, h6.trans hPres.2.2.2.2.2.1,
                                    h7.trans hPres.2.2.2.2.2.2.1, h8.trans hPres.2.2.2.2.2.2.2⟩
                                have hStep := (hSt (hkindBE.elim Or.inl (fun h =>
                                  Or.inr (Or.inl h)))).2 T2.R sL (hPres.2.2.1.symm ▸ hcn2)
                                  (fun _ _ =>
                                  hPres.2.2.2.2.1.symm ▸ hgfrob) hβLFin hrLFin hrLDrift hHeadStep
                                rcases hStep with ⟨hβF', hBox', hrF', hrD', s', _, _, hsNB', _, _,
                                  _, _, hObj', _, _⟩
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    exact hJd d sbL' ml' hPres' hWf' hml'
                                      (hSt (hkindBE.elim Or.inl (fun h =>
                                      Or.inr (Or.inl h)))).1 hβF' hBox' hrF' hrD'
                                      ⟨fun hk hgw => False.elim (hElitPos ⟨hk, hgw⟩), fun hk =>
                                        False.elim (by
                                        rcases hkindBE with hb | he;
                                        (rw [hb] at hk; cases hk); (rw [he] at hk; cases hk))⟩
                                      ⟨s', hsNB', hObj'⟩
                  clear hJ
                  have hmlKind : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                    ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                        array64 ps.pLamPos pb.lpWs ⋆
                        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
                          array64 ps.pLo pb.loWs ⋆
                        array64 ps.pHi pb.hiWs ⋆ array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                        array64 ps.pGroupW pb.gWws ⋆ VsolvStateMem stPtr st sbL ⋆ R)) ml := by
                    unfold ProbMem BwenProbMem BwenProbStruct.toWords at hml;
                      simp only [hNgNe, ↓reduceIte] at hml
                    unfold Shield; exact sep_cast hml (by sep_perm)
                  have hgLtK : g.toNat < pb.gKindWs.length := by
                    rw [hKindLen, ← hEffNgP];
                    exact hgLt
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      rw [getElem_eq_getD pb.gKindWs 0#32 (i := g.toNat) (j := g.toNat) hgLtK rfl]
                      exact ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2 gF).1
              · -- Exit Loop (`g = P.effNg`)
                tactic =>
                  have hgNot : ¬g.toNat < ng.toNat := by assumption
                  have hgEq : g.toNat = P.effNg := by
                    have hng' : ng.toNat = P.effNg := hngEq
                    omega
                  have hPtrLast : P.gPtr ⟨g.toNat, Nat.lt_succ_of_le hgLe⟩ = P.p := by
                    have he : (⟨g.toNat, Nat.lt_succ_of_le hgLe⟩ : Fin (P.effNg + 1)) = ⟨P.effNg,
                      Nat.lt_succ_self _⟩ := Fin.ext hgEq
                    rw [he]; exact P.hgPtrLast
                  have hEffLeP : (g.toNat : Rat) ≤ (P.p : Rat) :=
                    Rat.natCast_le_natCast.mpr (by omega)
                  have hm := Rat.mul_le_mul_of_nonneg_right hEffLeP hTailNN
                  rw [hPtrLast] at hObjL
                  exact hQ maxDiff sbL ml hPres.1 hPres.2.1 hPres.2.2.1 hPres.2.2.2.1
                    hPres.2.2.2.2.1 hPres.2.2.2.2.2.1 hPres.2.2.2.2.2.2.1 hPres.2.2.2.2.2.2.2
                    hWfL hml hβLFin hHeadL.1 (fun g' => hIdL g' (hgEq ▸ g'.isLt))
                    ⟨sL, hHeadL.2.1, by unfold Tier2DualGapRegime.E_final_cyc; grind⟩
          clear hJ
          sym => fsteps_nogrp; tactic => exact hEffEq

#assert_std3 bwen_vsolv_monotone_block_cycle_t2_ident_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2BlockIdentWp
