/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2BlockRate
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2SolveCore`: Tier-2 Safeguarded-Start & Solve-Core WP (`<= std3`)

Verifies:
1. `bwen_vsolv_safeguarded_start_tier2_wp`: refines `bwen_vsolv_safeguarded_start` to deliver
   `Tier2StartOk` (`P.unifiedObj β0 sβ ≤ P.unifiedObj (optZeroClamp P) s0`).
2. `bwen_vsolv_solve_core_tier2_wp`: proves `Tier2SolveConverges` directly on `Func.wp` of
   `bwen_vsolv_solve_core_body` across Group LASSO, Sparse-Group LASSO, and Elitist LASSO
   (`P.ng > 0`) for BOTH early certification (`return true`) AND hitting-time exit
   (`R.codeIterBound H0 tol ≤ K`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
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
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit (bv64_addr_idx bv64_addr_idx1
  eq_of_le_of_not_ult list_lt lt_pow64_sub1_of_lt_dim nat_sub_succ_lt r_add_le r_le_add_r r_tr
  store_array64_f64 validatedProb_unique_t2 wp_full_ld_betaPrev wp_full_ld_cfg_checkFreq
  wp_full_ld_cfg_maxIters wp_full_ld_cfg_tol wp_full_ld_cfg_warmStart wp_full_ld_hi wp_full_ld_lo
  wp_full_ld_prob wp_full_ld_st_f64 wp_full_ld_st_i64 wp_full_st_beta wp_full_st_betaPrev
  wp_full_st_errCode wp_full_st_iters wp_full_st_screen wp_jnz_f wp_jnz_split wp_jnz_t)

/-! ## 1. Shared Tier-2 Micro-Helpers & `bwen_vsolv_safeguarded_start_tier2_wp` (`<= std3`) -/

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem fullMem_noCfg {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆ (BwenVsolvCfgMem cfgPtr cfg ⋆ R)) m := by
  unfold FullMem at hm; simp only [sep_assoc] at hm ⊢
  rwa [sep_lc (BwenVsolvCfgMem cfgPtr cfg)] at hm

private theorem fullMem_of_noCfg {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st sb ⋆
      (BwenVsolvCfgMem cfgPtr cfg ⋆ R)) m) :
    FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m := by
  unfold FullMem; simp only [sep_assoc] at hm ⊢
  rwa [sep_lc (VsolvStateMem stPtr st sb)] at hm

private theorem fullMem_prob_front {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m) :
    (ProbMem probPtr ps pb ⋆ (BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R)) m := by
  unfold FullMem at hm; simp only [sep_assoc] at hm ⊢; exact hm

private theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by
  have h1 : a + (-a) < b + (-a) := Rat.add_lt_add_right.mpr h
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1; exact h1

private theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact Rat.add_le_add_right.mpr h

private theorem rat_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := Rat.add_le_add_right (c := b) |>.mpr h
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h1
  exact h1

private theorem lo_hi_elem_info {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : Nat} (hVal : ValidatedProb ps pb P) (hjLt : j < P.p) :
    ∃ (hjLo : j < pb.loWs.length) (hjHi : j < pb.hiWs.length),
      pb.loWs[j]'hjLo = pb.loWs.getD j 0#64 ∧
      pb.hiWs[j]'hjHi = pb.hiWs.getD j 0#64 ∧
      decide ((9218868437227405312#64 : BitVec 64).toNat <
        (pb.loWs[j]'hjLo &&& 9223372036854775807#64).toNat) = false ∧
      decide ((9218868437227405312#64 : BitVec 64).toNat <
        (pb.hiWs[j]'hjHi &&& 9223372036854775807#64).toNat) = false := by
  have hjLo : j < pb.loWs.length := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hjLt
  have hjHi : j < pb.hiWs.length := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hjLt
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hjLt⟩
  have hloG := getElem_eq_getD pb.loWs 0#64 hjLo rfl
  have hhiG := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
  exact ⟨hjLo, hjHi, hloG, hhiG,
    decide_eq_false_iff_not.mpr (hloG ▸ decodeLoBound_not_nan hC.2.2.2.2.2.2.1),
    decide_eq_false_iff_not.mpr (hhiG ▸ decodeHiBound_not_nan hC.2.2.2.2.2.2.2)⟩

private theorem ivClamp0_eq_lo {loE loD hiD : BitVec 64} (hloG : loE = loD)
    (hltT : fcmpLeaf .lt .d 0#64 loE = true) : loE = ivClamp0 loD hiD := by
  have hltT' : fcmpLeaf .lt .d 0#64 loD = true := hloG ▸ hltT
  dsimp only [ivClamp0]; rw [hltT']; simp only [↓reduceIte]; exact hloG

private theorem ivClamp0_eq_hi {loE loD hiE hiD : BitVec 64} (hloG : loE = loD) (hhiG : hiE = hiD)
    (hltF : fcmpLeaf .lt .d 0#64 loE = false) (hgtT : fcmpLeaf .gt .d 0#64 hiE = true) :
    hiE = ivClamp0 loD hiD := by
  have hltF' : fcmpLeaf .lt .d 0#64 loD = false := hloG ▸ hltF
  have hgtT' : fcmpLeaf .gt .d 0#64 hiD = true := hhiG ▸ hgtT
  dsimp only [ivClamp0]; rw [hltF', hgtT']; simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG

private theorem ivClamp0_eq_zero {loE loD hiE hiD : BitVec 64} (hloG : loE = loD) (hhiG : hiE = hiD)
    (hltF : fcmpLeaf .lt .d 0#64 loE = false) (hgtF : fcmpLeaf .gt .d 0#64 hiE = false) :
    0#64 = ivClamp0 loD hiD := by
  have hltF' : fcmpLeaf .lt .d 0#64 loD = false := hloG ▸ hltF
  have hgtF' : fcmpLeaf .gt .d 0#64 hiD = false := hhiG ▸ hgtF
  dsimp only [ivClamp0]; rw [hltF', hgtF']; rfl

private theorem list_set_prefix_eq {p j : Nat} {ws : List (BitVec 64)} {v w : BitVec 64}
    {f : Fin p → BitVec 64} (hj : j < ws.length) (hvw : v = w)
    (hprev : ∀ k : Fin p, k.val < j → ws.getD k.val 0#64 = f k)
    (hjw : ∀ (k : Fin p), k.val = j → w = f k) :
    ∀ k : Fin p, k.val < j + 1 → (ws.set j v).getD k.val 0#64 = f k := by
  intro k hk
  by_cases hkj : k.val = j
  · rw [hkj, getD_set_self ws j v 0#64 hj, hvw, hjw k hkj]
  · rw [getD_set_ne ws j k.val v 0#64 hkj]
    exact hprev k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)

private c0_subexpr_slice! ssHeadSlice from bwen_vsolv_safeguarded_start_body at [] cut
  [kZero at [to_call "bwen_vsolv_refresh_residual", callSkip 1, to_group 1, body 0]]

private c0_subexpr_slice! ssZeroSlice from bwen_vsolv_safeguarded_start_body at
  [to_call "bwen_vsolv_refresh_residual", callSkip 1, to_group 1, body 0] cut
  [kGate at [to_group 1, body 0, to_jnz 1, jnzF, to_call "bwen_primal_upper", callSkip 1]]

private c0_subexpr_slice! ssGateSlice from bwen_vsolv_safeguarded_start_body at
  [to_call "bwen_vsolv_refresh_residual", callSkip 1, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF, to_call "bwen_primal_upper", callSkip 1] cut []

private theorem ss_decomp (probPtr cfgPtr stPtr : BitVec 64) :
    bwen_vsolv_safeguarded_start_body Val Cont (probPtr, cfgPtr, stPtr, ()) =
      ssHeadSlice probPtr cfgPtr stPtr
        (ssZeroSlice probPtr stPtr fun p j pLo okHi =>
          ssGateSlice stPtr p j pLo okHi) :=
  rfl

private theorem ss_gate_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr cfgPtr stPtr j pLo : BitVec 64} {okHi : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {cfg : BwenVsolvCfgStruct}
    {st st4 : BwenVsolvStateStruct} {sb sb4 : VsolvBufs} {prevWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hVal : ValidatedProb ps pb P)
    (hKeep4 : VsolvPtrsEq st4 st ∧ st4.iters = st.iters ∧
      sb4.scrBs = sb.scrBs ∧ sb4.cn2Ws = sb.cn2Ws ∧ sb4.cnhWs = sb.cnhWs ∧
      sb4.gfrobWs = sb.gfrobWs ∧ sb4.betaTmpWs = sb.betaTmpWs ∧ sb4.rTmpWs = sb.rTmpWs)
    (hWf4 : VsolvBufsWf P.n P.p P.ng st4 sb4)
    (hprevL : prevWs.length = P.p) (hprevS : sb4.betaPrevWs = prevWs)
    (hprevAll : ∀ k : Fin P.p, prevWs.getD k.val 0#64 =
      ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64))
    (hpLo : f64IsFinite pLo = true →
      (∀ k : Fin P.p, f64IsFinite (prevWs.getD k.val 0#64) = true) ∧
      P.BoxFeas (fun k => f64ValRat (prevWs.getD k.val 0#64)) ∧
      ∀ sβ : Fin P.effNg → Rat, P.NormBounds (fun k => f64ValRat (prevWs.getD k.val 0#64)) sβ →
        f64ValRat pLo ≤ P.unifiedObj (fun k => f64ValRat (prevWs.getD k.val 0#64)) sβ)
    (hokHi : okHi = true →
      f64IsFinite st4.cert.P_hi = true ∧
      (∀ k : Fin P.p, f64IsFinite (sb4.betaWs.getD k.val 0#64) = true) ∧
      P.BoxFeas (fun k => f64ValRat (sb4.betaWs.getD k.val 0#64)) ∧
      ∃ sβ : Fin P.effNg → Rat, P.NormBounds (fun k => f64ValRat (sb4.betaWs.getD k.val 0#64)) sβ ∧
        P.unifiedObj (fun k => f64ValRat (sb4.betaWs.getD k.val 0#64)) sβ ≤
          f64ValRat st4.cert.P_hi)
    (hm3 : FullMem probPtr ps pb cfgPtr cfg stPtr st4 sb4 R m3)
    (hQ : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
      st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
      st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
      st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp → st'.pRTmp = st.pRTmp →
      st'.iters = st.iters → sb'.scrBs = sb.scrBs → sb'.cn2Ws = sb.cn2Ws →
      sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs →
      sb'.betaTmpWs = sb.betaTmpWs → sb'.rTmpWs = sb.rTmpWs →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → False) →
      (ok = false → Tier1StartOk P sb'.betaWs ∧ Tier2StartOk P sb'.betaWs) → Q (ok, ()) m') :
    wp Γ Q X (ssGateSlice stPtr ps.p j pLo okHi) m3 := by
  dsimp only [ssGateSlice]
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  fsteps_straight
  refine wp_join_group (ts := [i64])
    (fun _ mF => ∃ (stF : BwenVsolvStateStruct) (sbF : VsolvBufs),
      (VsolvPtrsEq stF st ∧ stF.iters = st.iters ∧
        sbF.scrBs = sb.scrBs ∧ sbF.cn2Ws = sb.cn2Ws ∧ sbF.cnhWs = sb.cnhWs ∧
        sbF.gfrobWs = sb.gfrobWs ∧ sbF.betaTmpWs = sb.betaTmpWs ∧ sbF.rTmpWs = sb.rTmpWs) ∧
      VsolvBufsWf P.n P.p P.ng stF sbF ∧
      FullMem probPtr ps pb cfgPtr cfg stPtr stF sbF R mF ∧
      Tier1StartOk P sbF.betaWs ∧ Tier2StartOk P sbF.betaWs)
    (fun _ _ mF ⟨stF, sbF, hKeepF, hWfF, hmF, hStart1, hStart2⟩ => ?_)
    (fun Jret hJret => ?_)
  · fsteps_straight
    rcases hKeepF with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
      hit, hs1, hs2, hs3, hs4, hs5, hs6⟩
    exact hQ false stF sbF mF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
      hs1 hs2 hs3 hs4 hs5 hs6 hWfF hmF (fun h => nomatch h) (fun _ => ⟨hStart1, hStart2⟩)
  · refine wp_join0_same_unit (fun _ => ?_) (fun Jrb hJrb => ?_)
    · fsteps_straight
      refine wp_loop_inv_mu (ts := [i64])
        (fun (j2, ()) ml2 => j2.toNat ≤ P.p ∧
          ∃ betaWs' : List (BitVec 64),
            betaWs'.length = P.p ∧
            (∀ k : Fin P.p, k.val < j2.toNat →
              betaWs'.getD k.val 0#64 = prevWs.getD k.val 0#64) ∧
            FullMem probPtr ps pb cfgPtr cfg stPtr st4
              { sb4 with betaWs := betaWs', betaPrevWs := prevWs } R ml2)
        (fun (j2, ()) => P.p - j2.toNat)
        (fun J2 hJ2 => ?_)
        (fun J2 (j2, ()) ml2 ⟨hj2Le, betaWs', hbL', hbEq, hml2⟩ ih2 => ?_)
      · fsteps_straight
        exact hJ2 (0#64, ()) m3 ⟨Nat.zero_le _, sb4.betaWs, hWf4.1,
          fun _ h => absurd h (Nat.not_lt_zero _), hprevS ▸ hm3⟩
      · clear hm3
        fsteps_straight
        refine wp_jnz_split (fun hLt2B => ?_) (fun hGe2B => ?_)
        · have hlt2 : j2.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hLt2B)
          have hjPrev2 : j2.toNat < prevWs.length := hprevL.symm ▸ hlt2
          have hjBeta2 : j2.toNat < betaWs'.length := hbL'.symm ▸ hlt2
          fsteps_straight
          refine wp_full_ld_st_i64 9 st4.pBeta hml2 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_full_ld_st_i64 17 st4.pBetaPrev hml2 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_full_ld_betaPrev j2 hml2 rfl hjPrev2 ?_
          fsteps_straight
          refine wp_full_st_beta j2 hml2 rfl hjBeta2 fun ml2' hml2' => ?_
          fsteps_straight
          have hj1 : (j2 + 1#64).toNat = j2.toNat + 1 :=
            bv64_add1_toNat j2 (lt_pow64_sub1_of_lt_dim hlt2 hPpMax)
          have hget : prevWs[j2.toNat]'hjPrev2 = prevWs.getD j2.toNat 0#64 :=
            getElem_eq_getD prevWs 0#64 hjPrev2 rfl
          exact ih2 (j2 + 1#64, ()) ml2'
            (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hlt2)
            ⟨hj1 ▸ hlt2,
            betaWs'.set j2.toNat (prevWs[j2.toNat]'hjPrev2), (List.length_set).trans hbL',
            fun k hk => list_set_prefix_eq hjBeta2 hget hbEq (fun _ hkj => hkj ▸ rfl) k
              (hj1 ▸ hk), hml2'⟩
        · have hj2Eq : j2.toNat = P.p := eq_of_le_of_not_ult hPp hj2Le hGe2B
          have hbAll : ∀ k : Fin P.p,
              betaWs'.getD k.val 0#64 =
                ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) := fun k => by
            rw [hbEq k (by rw [hj2Eq]; exact k.isLt), hprevAll k]
          fsteps_straight
          exact hJret (j2, ()) ml2 ⟨st4, { sb4 with betaWs := betaWs' }, hKeep4,
            ⟨hbL', hWf4.2⟩, hprevS.symm ▸ hml2,
            tier1StartOk_of_zeroClamp hVal hbAll, tier2StartOk_of_zeroClamp hVal hbAll⟩
    · fsteps_straight
      refine wp_jnz_split (fun hFinB => ?_) (fun _ => ?_)
      · fsteps_straight
        cases okHi
        · refine wp_jnz_f rfl ?_; fsteps_straight; exact hJrb
        · refine wp_jnz_t rfl ?_
          fsteps_straight
          refine wp_full_ld_st_f64 1 st4.cert.P_hi hm3 rfl (by decide) rfl ?_
          fsteps_straight
          refine wp_jnz_split (fun hLeB => ?_) (fun _ => ?_)
          · fsteps_straight
            have hPloF : f64IsFinite pLo = true :=
              (f64IsFinite_iff_expMask pLo).mpr (bne_iff_ne.mp hFinB)
            obtain ⟨_, _, hPloBd⟩ := hpLo hPloF
            obtain ⟨hPhiF, hBetaFin, hBox, hPhiEx⟩ := hokHi rfl
            exact hJret (j, ()) m3 ⟨st4, sb4, hKeep4, hWf4, hm3,
              tier1StartOk_of_primal_gate hVal hprevAll hPloF hPloBd
                hPhiF hBetaFin hBox hPhiEx hLeB,
              tier2StartOk_of_primal_gate hVal hprevAll hPloF hPloBd
                hPhiF hBetaFin hBox hPhiEx hLeB⟩
          · fsteps_straight; exact hJrb
      · fsteps_straight; exact hJrb

private theorem ss_zero_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hPrimLo : Γ.Has "bwen_vsolv_primal_lower" bwenVsolvPrimalLowerSpec)
    {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {cfg : BwenVsolvCfgStruct}
    {st st1 : BwenVsolvStateStruct} {sb sb1 : VsolvBufs} {R : Mem 64 → Prop} {mJ : Mem 64}
    {kGate : Val i64 → Val i64 → Val f64 → Val .bool → Expr Val Cont [.bool]}
    (hVal : ValidatedProb ps pb P)
    (hKeep1 : VsolvPtrsEq st1 st ∧ st1.iters = st.iters ∧
      sb1.scrBs = sb.scrBs ∧ sb1.cn2Ws = sb.cn2Ws ∧ sb1.cnhWs = sb.cnhWs ∧
      sb1.gfrobWs = sb.gfrobWs ∧ sb1.betaTmpWs = sb.betaTmpWs ∧ sb1.rTmpWs = sb.rTmpWs)
    (hWf1 : VsolvBufsWf P.n P.p P.ng st1 sb1)
    (hm1 : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R mJ)
    (hK : ∀ (j pLo : BitVec 64) (okHi : Bool) (st4 : BwenVsolvStateStruct) (sb4 : VsolvBufs)
      (prevWs : List (BitVec 64)) (m3 : Mem 64),
      (VsolvPtrsEq st4 st ∧ st4.iters = st.iters ∧
        sb4.scrBs = sb.scrBs ∧ sb4.cn2Ws = sb.cn2Ws ∧ sb4.cnhWs = sb.cnhWs ∧
        sb4.gfrobWs = sb.gfrobWs ∧ sb4.betaTmpWs = sb.betaTmpWs ∧ sb4.rTmpWs = sb.rTmpWs) →
      VsolvBufsWf P.n P.p P.ng st4 sb4 →
      prevWs.length = P.p → sb4.betaPrevWs = prevWs →
      (∀ k : Fin P.p, prevWs.getD k.val 0#64 =
        ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) →
      (f64IsFinite pLo = true →
        (∀ k : Fin P.p, f64IsFinite (prevWs.getD k.val 0#64) = true) ∧
        P.BoxFeas (fun k => f64ValRat (prevWs.getD k.val 0#64)) ∧
        ∀ sβ : Fin P.effNg → Rat, P.NormBounds (fun k => f64ValRat (prevWs.getD k.val 0#64)) sβ →
          f64ValRat pLo ≤ P.unifiedObj (fun k => f64ValRat (prevWs.getD k.val 0#64)) sβ) →
      (okHi = true →
        f64IsFinite st4.cert.P_hi = true ∧
        (∀ k : Fin P.p, f64IsFinite (sb4.betaWs.getD k.val 0#64) = true) ∧
        P.BoxFeas (fun k => f64ValRat (sb4.betaWs.getD k.val 0#64)) ∧
        ∃ sβ : Fin P.effNg → Rat,
          P.NormBounds (fun k => f64ValRat (sb4.betaWs.getD k.val 0#64)) sβ ∧
          P.unifiedObj (fun k => f64ValRat (sb4.betaWs.getD k.val 0#64)) sβ ≤
            f64ValRat st4.cert.P_hi) →
      FullMem probPtr ps pb cfgPtr cfg stPtr st4 sb4 R m3 →
      wp Γ Q X (kGate ps.p j pLo okHi) m3) :
    wp Γ Q X (ssZeroSlice probPtr stPtr kGate) mJ := by
  dsimp only [ssZeroSlice]
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  fsteps_straight
  refine wp_full_ld_prob 1 ps.p hm1 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (j, ()) ml => j.toNat ≤ P.p ∧
      ∃ prevWs : List (BitVec 64),
        prevWs.length = P.p ∧
        (∀ k : Fin P.p, k.val < j.toNat →
          prevWs.getD k.val 0#64 =
            ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr st1 { sb1 with betaPrevWs := prevWs } R ml)
    (fun (j, ()) => P.p - j.toNat)
    (fun J1 hJ1 => ?_)
    (fun J1 (j, ()) ml ⟨hjLe, prevWs, hprevL, hprevEq, hml⟩ ih1 => ?_)
  · fsteps_straight
    exact hJ1 (0#64, ()) mJ ⟨Nat.zero_le _, sb1.betaPrevWs, hWf1.2.2.2.2.2.2.2.2.1,
      fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩
  · clear hm1
    fsteps_straight
    refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
    · have hjLt : j.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hLtB)
      obtain ⟨hjLo, hjHi, hloG, hhiG, hloNF, hhiNF⟩ := lo_hi_elem_info hVal hjLt
      fsteps_straight
      refine wp_full_ld_st_i64 17 st1.pBetaPrev hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_prob 8 ps.pLo hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_lo j hml rfl hjLo ?_
      fsteps_straight
      refine wp_full_ld_prob 9 ps.pHi hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_hi j hml rfl hjHi ?_
      fsteps_straight
      refine wp_join_same (ts := [f64])
        (fun (v, ()) =>
          v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
        (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
      · fsteps_straight
        have hjPrev : j.toNat < prevWs.length := hprevL.symm ▸ hjLt
        refine wp_full_st_betaPrev j hml rfl hjPrev fun ml' hml' => ?_
        fsteps_straight
        have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
          bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim hjLt hPpMax)
        exact ih1 (j + 1#64, ()) ml' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
          ⟨hj1 ▸ hjLt, prevWs.set j.toNat v, (List.length_set).trans hprevL,
            fun k hk => list_set_prefix_eq hjPrev hv hprevEq (fun _ hkj => hkj ▸ rfl) k
              (hj1 ▸ hk), hml'⟩
      · refine wp_join0_same False (fun _ hFalse => False.elim hFalse) (fun _ _ => ?_)
        fsteps_straight; refine wp_jnz_f (by decide) ?_
        fsteps_straight; refine wp_jnz_f hloNF ?_
        fsteps_straight; refine wp_jnz_f hhiNF ?_
        fsteps_straight
        refine wp_jnz_split (fun hltT => ?_) (fun hltF => ?_)
        · fsteps_straight; exact hJcl _ (ivClamp0_eq_lo hloG hltT)
        · fsteps_straight
          refine wp_jnz_split (fun hgtT => ?_) (fun hgtF => ?_)
          · fsteps_straight; exact hJcl _ (ivClamp0_eq_hi hloG hhiG hltF hgtT)
          · fsteps_straight; exact hJcl _ (ivClamp0_eq_zero hloG hhiG hltF hgtF)
    · have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe hGeB
      have hprevAll : ∀ k : Fin P.p,
          prevWs.getD k.val 0#64 =
            ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
        fun k => hprevEq k (by rw [hjEq]; exact k.isLt)
      let sb2 : VsolvBufs := { sb1 with betaPrevWs := prevWs }
      have hWf2 : VsolvBufsWf P.n P.p P.ng st1 sb2 :=
        ⟨hWf1.1, hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
         hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1,
         hprevL, hWf1.2.2.2.2.2.2.2.2.2⟩
      fsteps_straight
      refine wp_full_ld_st_i64 17 st1.pBetaPrev hml rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 16 st1.pWork2n hml rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (probPtr, st1.pBetaPrev, st1.pWork2n, ())) rfl
        (hPrimLo _ _ _ X (mk_primLo_spec hVal hWf2 hml
          fun pLo w2nWs2 m2 hWf3 hm2 hpLo => ?_))
      clear hml
      let sb3 : VsolvBufs := { sb2 with w2nWs := w2nWs2 }
      fsteps_straight
      refine wp_full_ld_st_i64 9 st1.pBeta hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 16 st1.pWork2n hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pWork2n, stPtr, ())) rfl
        (hPrimal _ _ _ X (mk_primalUpper_spec hVal hWf3 hm2
          fun okHi w2nWs3 cert3 m3 hWf4 hm3 hokHi => ?_))
      clear hm2
      exact hK j pLo okHi { st1 with cert := cert3 } { sb3 with w2nWs := w2nWs3 } prevWs m3
        hKeep1 hWf4 hprevL rfl hprevAll hpLo hokHi hm3

/-- `bwen_vsolv_safeguarded_start` satisfies `bwenVsolvSafeguardedStartTier2Spec` (`<= std3`),
delivering `Tier1StartOk ∧ Tier2StartOk` on `return false`. -/
public theorem bwen_vsolv_safeguarded_start_tier2_wp (Γ : Env)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPrimLo : Γ.Has "bwen_vsolv_primal_lower" bwenVsolvPrimalLowerSpec) :
    ∀ xs m Q X, bwenVsolvSafeguardedStartTier2Spec xs m Q X →
      Func.wp Γ bwen_vsolv_safeguarded_start_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, cfg, st, sb, R, hm, hVal, hWf, hQ⟩
  refine func_wp_eq (ss_decomp probPtr cfgPtr stPtr) ?_
  dsimp only [ssHeadSlice]
  let SafeKeep : BwenVsolvStateStruct → VsolvBufs → Prop := fun st' sb' =>
    VsolvPtrsEq st' st ∧ st'.iters = st.iters ∧
    sb'.scrBs = sb.scrBs ∧ sb'.cn2Ws = sb.cn2Ws ∧ sb'.cnhWs = sb.cnhWs ∧
    sb'.gfrobWs = sb.gfrobWs ∧ sb'.betaTmpWs = sb.betaTmpWs ∧ sb'.rTmpWs = sb.rTmpWs
  fsteps_straight
  refine wp_full_ld_st_i64 9 st.pBeta hm rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 15 st.pR hm rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, ())) rfl
    (hRefr _ _ _ X (mk_refresh_spec hVal hWf hm fun rWs1 m0 hWf0 hm0 => ?_))
  clear hm
  let sb0 : VsolvBufs := { sb with rWs := rWs1 }
  fsteps_straight
  refine wp_join0
    (fun mJ => ∃ (st1 : BwenVsolvStateStruct) (sb1 : VsolvBufs),
      SafeKeep st1 sb1 ∧ VsolvBufsWf P.n P.p P.ng st1 sb1 ∧
      FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R mJ)
    (fun _ mJ ⟨st1, sb1, hKeep1, hWf1, hm1⟩ =>
      wp_blocks_get_here _ _ _ <|
        ss_zero_wp hPrimal hPrimLo hVal hKeep1 hWf1 hm1
          fun j pLo okHi st4 sb4 prevWs m3 hKeep4 hWf4 hprevL hprevS hprevAll hpLo hokHi hm3 =>
            ss_gate_wp hVal hKeep4 hWf4 hprevL hprevS hprevAll hpLo hokHi hm3
              (fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                  hs1 hs2 hs3 hs4 hs5 hs6 hwf' hm' hT hF =>
                hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                  hs1 hs2 hs3 hs4 hs5 hs6 hwf' hm' (fun h => False.elim (hT h)) hF))
    (fun J hJ => ?_)
  fsteps_straight
  refine wp_full_ld_st_i64 9 st.pBeta hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 15 st.pR hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 10 st.pTheta hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, st.pTheta, stPtr, ())) rfl
    (hRescale _ _ _ X (mk_rescale_spec hVal hWf0 hm0
      fun okR thWs2 cert2 m2 hWf2 hm2 => ?_))
  clear hm0
  let st2 : BwenVsolvStateStruct := { st with cert := cert2 }
  let sb2 : VsolvBufs := { sb0 with thetaWs := thWs2 }
  fsteps_straight
  cases okR
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hJ m2 ⟨st2, sb2, ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hWf2, hm2⟩
  · refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_full_ld_st_i64 9 st.pBeta hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 10 st.pTheta hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_cfg_tol hm2 rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 16 st.pWork2n hm2 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call
      (vs := (probPtr, st.pBeta, st.pTheta, cfg.tol, st.pWork2n, stPtr, ())) rfl
      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf2 hm2
        fun okC w2nWs3 cert3 m3 hWf3 hm3 hokC => ?_))
    clear hm2
    let st3 : BwenVsolvStateStruct := { st2 with cert := cert3 }
    let sb3 : VsolvBufs := { sb2 with w2nWs := w2nWs3 }
    fsteps_straight
    cases okC
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hJ m3 ⟨st3, sb3, ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hWf3, hm3⟩
    · refine wp_jnz_t rfl ?_; fsteps_straight
      exact hQ true st3 sb3 m3
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl hWf3 hm3
        (fun _ => hokC rfl) (fun h => nomatch h)

/-! ## 2. Tier-2 Convergence Predicate & `bwenVsolvSolveCoreTier2Spec` -/

/-- **Code-Level Tier-2 Disjoint-Block Strongly-Convex Convergence (`<= std3`):**
Covers Group LASSO, Sparse-Group LASSO, Elitist LASSO, and heterogeneous block mixes (`P.ng > 0`)
under arbitrary finite, half-infinite, or unconstrained box bounds! -/
@[expose] public def Tier2SolveConverges (P : UnifiedProb) (tolBits : BitVec 64) (K : Nat)
    (betaWs : List (BitVec 64)) : Prop :=
  P.ng > 0 →
  f64IsFinite tolBits = true →
  0 ≤ f64ValRat tolBits →
  K < 2 ^ 63 →
  ∀ (R : Tier2BlockRegime P) (s0 : Fin P.effNg → Rat) (βstar : RVec P.p)
    (sStar : Fin P.effNg → Rat) (H0 : Rat),
    P.NormBounds (optZeroClamp P) s0 →
    P.BoxFeas βstar → P.NormBounds βstar sStar →
    P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0 →
    0 ≤ H0 →
    P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β →
    R.E_cyc / (1 - R.q_blk) < f64ValRat tolBits →
    R.codeIterBound H0 (f64ValRat tolBits) ≤ K →
    let βOut : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    P.BoxFeas βOut ∧
    ∃ sOut : Fin P.effNg → Rat,
      P.NormBounds βOut sOut ∧
      P.unifiedObj βOut sOut - P.unifiedObj βstar sStar ≤ f64ValRat tolBits

public theorem tier2SolveConverges_of_cert {P : UnifiedProb} {tolBits Dlo Phi ghi : BitVec 64}
    {K : Nat} {betaWs : List (BitVec 64)}
    (hw : UnifiedCertWitness P betaWs tolBits Dlo Phi ghi) :
    Tier2SolveConverges P tolBits K betaWs := by
  intro _ _ _ _ _ _ βstar sStar _ _ hstar hsStar _ _ _ _ _
  obtain ⟨sOut, hBox, hsOut, hgap⟩ := hw.unified_opt_gap
  have ⟨h1, h2⟩ := hgap βstar sStar hstar hsStar
  obtain ⟨_, _, _, _, _, _, _, _, _, hfin, _⟩ := hw
  exact ⟨hfin, hBox, sOut, hsOut, Rat.le_trans h1 h2⟩

private theorem tier1SolveConverges_of_cert_t2 {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {tolBits Dlo Phi ghi : BitVec 64} {K : Nat} {betaWs : List (BitVec 64)}
    (hVal : ValidatedProb ps pb P) (hw : UnifiedCertWitness P betaWs tolBits Dlo Phi ghi) :
    Tier1SolveConverges P tolBits K betaWs := by
  intro hng0 _ _ _ loVal hiVal hlo hhi hcurv _ βstar _ _ _ hstar _ _ _
  exact tier1_obj_sub_le_of_cert_validated hVal hng0 hw loVal hiVal hlo hhi hcurv hstar

/-- Rate-refined contract for `bwen_vsolv_solve_core` delivering `Tier2SolveConverges`. -/
@[expose] public def bwenVsolvSolveCoreTier2Spec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R) m ∧
      probPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
        pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
        pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
        pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
        pb.hiWs.length = ps.p.toNat ∧
        (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
          pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
          pb.gKindWs.length = ps.nGroups.toNat ∧
          pb.gWws.length = ps.nGroups.toNat)) ∧
      VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st sb ∧
      ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp →
        VsolvBufsWf ps.n.toNat ps.p.toNat ps.nGroups.toNat st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ R) m' →
        (ok = true →
          ∃ P : UnifiedProb, ValidatedProb ps pb P ∧
            st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
            ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
            (f64IsFinite st'.cert.rad_hi = true →
              0 ≤ f64ValRat st'.cert.rad_hi ∧
              2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
            (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
            (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
             ∃ C : Fin P.effNg → Rat,
               f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
               ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
            UnifiedCertWitness P sb'.betaWs cfg.tol
              st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) →
        (cfgPtr ≠ 0#64 → ∀ P : UnifiedProb, ValidatedProb ps pb P →
          Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
          Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
        Q (ok, ()) m'

#assert_std3 bwen_vsolv_safeguarded_start_tier2_wp

/-! ## 3. `bwen_vsolv_solve_core_tier2_wp` (`<= std3`) -/

private def ColNorm2AllOkT2 (P : UnifiedProb) (cn2Ws : List (BitVec 64)) : Prop :=
  (∀ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j),
    (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) →
    ColNorm2Ok (P.toBwenProblem loVal hiVal hlo hhi hcurv) cn2Ws) ∧
  ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → ColNorm2Tier2Ok P cn2Ws)

private def GrpFrobAllOkT2 (P : UnifiedProb) (gfrobWs : List (BitVec 64)) : Prop :=
  ∀ M_X : Rat, 0 ≤ M_X → M_X ≤ pow2Z 100 →
    (∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ M_X) →
    GrpFrobOk P M_X gfrobWs

private def StartInfoT2 (P : UnifiedProb) (cfg : BwenVsolvCfgStruct)
    (betaWs0 : List (BitVec 64)) : Prop :=
  betaWs0.length = P.p ∧ Tier1StartOk P betaWs0 ∧ Tier2StartOk P betaWs0 ∧
  (cfg.warmStart = 0#32 →
    (fun j : Fin P.p => f64ValRat (betaWs0.getD j.val 0#64)) = unifiedZeroClamp P)

private def CertifiedExitOkT2 (P : UnifiedProb) (cfg : BwenVsolvCfgStruct)
    (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) : Prop :=
  st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
  ((cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs) ∧
  (f64IsFinite st'.cert.rad_hi = true →
    0 ≤ f64ValRat st'.cert.rad_hi ∧
    2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
  (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
  (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
   ∃ C : Fin P.effNg → Rat,
     f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
     ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
  UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi

/-- Per-iteration Tier-2 hitting-time loop invariant (`k` completed block cycles). -/
private def Tier2LoopInv (P : UnifiedProb) (tolBits : BitVec 64) (K : Nat)
    (k : Nat) (betaWs : List (BitVec 64)) : Prop :=
  P.ng > 0 → f64IsFinite tolBits = true → 0 ≤ f64ValRat tolBits → K < 2 ^ 63 →
  ∀ (R : Tier2BlockRegime P) (s0 : Fin P.effNg → Rat) (βstar : RVec P.p)
    (sStar : Fin P.effNg → Rat) (H0 : Rat),
    P.NormBounds (optZeroClamp P) s0 →
    P.BoxFeas βstar → P.NormBounds βstar sStar →
    P.unifiedObj (optZeroClamp P) s0 - P.unifiedObj βstar sStar ≤ H0 →
    0 ≤ H0 →
    P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) +
      (P.p : Rat) * R.E_step_blk + R.E_virt ≤ (R.ρMin / 2) * ratSq R.M_β →
    R.E_cyc / (1 - R.q_blk) < f64ValRat tolBits →
    R.codeIterBound H0 (f64ValRat tolBits) ≤ K →
    let βk : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    P.BoxFeas βk ∧
    ∃ sk : Fin P.effNg → Rat,
      P.NormBounds βk sk ∧
      P.unifiedObj βk sk - P.unifiedObj βstar sStar ≤
        ratPow R.q_blk k * H0 + R.E_cyc / (1 - R.q_blk)

private theorem tier2LoopInv_init {P : UnifiedProb} {tolBits : BitVec 64} {K : Nat}
    {betaWs0 : List (BitVec 64)} (hStart : Tier2StartOk P betaWs0) :
    Tier2LoopInv P tolBits K 0 betaWs0 := by
  intro _ _ _ _ R s0 βstar sStar H0 hs0 _ _ hH0 _ _ _ _
  obtain ⟨sβ0, hsβ0, hle⟩ := hStart.2.2 s0 hs0
  have hFlNN : 0 ≤ R.E_cyc / (1 - R.q_blk) :=
    rat_div_nonneg R.E_cyc_nonneg (rat_sub_pos_of_lt R.q_blk_bounds.2)
  refine ⟨hStart.1, hStart.2.1, sβ0, hsβ0, ?_⟩
  rw [ratPow_zero, Rat.one_mul]
  exact r_tr (r_tr (rat_sub_le_sub_right hle) hH0) (r_le_add_r hFlNN)

private theorem tier2LoopInv_step {P : UnifiedProb} {tolBits : BitVec 64} {K k : Nat}
    {cn2Ws gfrobWs betaWs betaWs' : List (BitVec 64)}
    (hCn2 : ColNorm2AllOkT2 P cn2Ws) (hGf : GrpFrobAllOkT2 P gfrobWs)
    (hInv : Tier2LoopInv P tolBits K k betaWs)
    (hStep : P.ng > 0 → Tier2CycleProgress P cn2Ws gfrobWs betaWs betaWs') :
    Tier2LoopInv P tolBits K (k + 1) betaWs' := by
  intro hng htolF htolNN hK R s0 βstar sStar H0 hs0 hstar hsStar hH0 hH0nn hHead hFloor hBud
  obtain ⟨hβkFin, hBoxK, sk, hsk, hGapK⟩ :=
    hInv hng htolF htolNN hK R s0 βstar sStar H0 hs0 hstar hsStar hH0 hH0nn hHead hFloor hBud
  have hX200 : ∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 := fun i j =>
    Rat.le_trans (R.hX i j) (Rat.le_trans R.hNoOverflow.1 (pow2Z_le_of_le (by decide)))
  have hcn2 := hCn2.2 hX200
  have hgfrob := hGf R.M_X R.hMX R.hNoOverflow.1 R.hX
  have ⟨hq0, hq1⟩ := R.q_blk_bounds
  have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) k
  have hObjK : P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sk ≤
      P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hqLe1 hH0nn
    rw [Rat.one_mul] at hm
    have h1 := rat_le_add_of_sub_le (r_tr hGapK (Rat.add_le_add_right.mpr hm))
    rwa [← Rat.add_assoc] at h1
  have hHeadK : Tier2Headroom R P.p P.effNg (fun j => f64ValRat (betaWs.getD j.val 0#64)) sk := by
    refine ⟨hBoxK, hsk, ?_⟩
    have hEffLe : (P.effNg : Rat) ≤ (P.p : Rat) := by
      apply Rat.natCast_le_natCast.mpr; unfold UnifiedProb.effNg
      by_cases h0 : (P.ng == 0) = true
      · simp only [h0, ↓reduceIte]; exact P.hp.1
      · simp only [h0]; exact P.hng
    have hvNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
        (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
    have hEffVirt : (P.effNg : Rat) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ≤ R.E_virt := by
      unfold Tier2BlockRegime.E_virt; exact Rat.mul_le_mul_of_nonneg_right hEffLe hvNN
    exact r_tr (r_add_le (Rat.add_le_add_right.mpr hObjK) hEffVirt) hHead
  obtain ⟨hβ'Fin, hBox', s', hs', hContract⟩ := hStep hng R sk hcn2 hgfrob hβkFin hHeadK
  refine ⟨hβ'Fin, hBox', s', hs', ?_⟩
  have hc := hContract βstar sStar hstar hsStar
  exact contractive_floor_step hq0 hq1 hGapK hc

private theorem tier2LoopInv_exit {P : UnifiedProb} {tolBits : BitVec 64} {K : Nat}
    {betaWs : List (BitVec 64)} (hInv : Tier2LoopInv P tolBits K K betaWs) :
    Tier2SolveConverges P tolBits K betaWs := by
  intro hng htolF htolNN hK R s0 βstar sStar H0 hs0 hstar hsStar hH0 hH0nn hHead hFloor hBud
  obtain ⟨hFin, hBox, sK, hsK, hGapK⟩ :=
    hInv hng htolF htolNN hK R s0 βstar sStar H0 hs0 hstar hsStar hH0 hH0nn hHead hFloor hBud
  exact ⟨hFin, hBox, sK, hsK, Rat.le_trans hGapK (R.codeIterBound_hit hH0nn hFloor hBud)⟩

private theorem mk_monoBlk_tier2_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [f64]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (md : BitVec 64) (sb' : VsolvBufs) (m' : Mem 64),
      sb'.cn2Ws = sb.cn2Ws → sb'.cnhWs = sb.cnhWs → sb'.gfrobWs = sb.gfrobWs →
      VsolvBufsWf P.n P.p P.ng st sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st sb' R m' →
      (P.ng = 0 → Tier1CycleProgress P sb.cn2Ws sb.betaWs sb'.betaWs) →
      (P.ng > 0 → Tier2CycleProgress P sb.cn2Ws sb.gfrobWs sb.betaWs sb'.betaWs) →
      Q (md, ()) m') :
    bwenVsolvMonotoneBlockCycleTier2Spec (probPtr, stPtr, ()) m Q X :=
  ⟨ps, pb, P, st, sb, BwenVsolvCfgMem cfgPtr cfg ⋆ R, fullMem_noCfg hm, hVal, hWf,
    fun md sb' m' _ _ hCn2 hCnh hGf _ _ _ hWf' hm' hT1 hT2 =>
      hCont md sb' m' hCn2 hCnh hGf hWf' (fullMem_of_noCfg hm') hT1 hT2⟩

private theorem mk_preNorm_tier2_spec {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hm : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R m)
    (hCont : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → st'.iters = st.iters → sb'.betaWs = sb.betaWs →
      VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      ((∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200) → ok = true) →
      (ok = true →
        ColNormHiOk P sb'.cnhWs ∧ ColNorm2AllOkT2 P sb'.cn2Ws ∧ GrpFrobAllOkT2 P sb'.gfrobWs) →
      Q (ok, ()) m') :
    bwenVsolvPrecomputeNormsTier2Spec (probPtr, stPtr, ()) m Q X :=
  ⟨ps, pb, P, st, sb, BwenVsolvCfgMem cfgPtr cfg ⋆ R, fullMem_noCfg hm, hVal, hWf,
    fun ok st' sb' m' p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 hit _ _ _ _ hB _ _ _ _ _ _ _
        hWf' hm' hComp hSound =>
      hCont ok st' sb' m' ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ hit hB hWf'
        (fullMem_of_noCfg hm') hComp
        (fun hT => let ⟨h1, h2, h3, h4⟩ := hSound hT; ⟨h1, ⟨h2, h3⟩, h4⟩)⟩

private theorem finish_cert_exit_t2 {Q : Post [.bool]}
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {cfg : BwenVsolvCfgStruct} {st st' : BwenVsolvStateStruct}
    {sb' : VsolvBufs} {R : Mem 64 → Prop} {m' : Mem 64}
    (hVal : ValidatedProb ps pb P)
    (hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOkT2 P cfg st' sb') →
      (cfgPtr ≠ 0#64 →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
      Q (ok, ()) m')
    (hm' : FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m')
    (hPtrs : VsolvPtrsEq st' st) (hWf : VsolvBufsWf P.n P.p P.ng st' sb')
    (hCnh : (cfg.warmStart ≠ 2#32 ∨ st'.iters ≠ 0#64) → ColNormHiOk P sb'.cnhWs)
    (hokC : st'.cert.certified = 1#64 ∧ st'.cert.errCode = bwenErrOk ∧
      (f64IsFinite st'.cert.rad_hi = true →
        0 ≤ f64ValRat st'.cert.rad_hi ∧
        2 * f64ValRat st'.cert.gap_hi ≤ ratSq (f64ValRat st'.cert.rad_hi)) ∧
      (∀ i : Fin P.n, f64IsFinite (sb'.thetaWs.getD i.val 0#64) = true) ∧
      (let θ : RVec P.n := fun i => f64ValRat (sb'.thetaWs.getD i.val 0#64)
       ∃ C : Fin P.effNg → Rat,
         f64ValRat st'.cert.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
         ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) ∧
      UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi) :
    Q (true, ()) m' := by
  obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC
  exact hQP true st' sb' m' hPtrs hWf hm'
    (fun _ => ⟨h1, h2, hCnh, h3, h4, h5, hw⟩)
    (fun _ => ⟨tier1SolveConverges_of_cert_t2 hVal hw, tier2SolveConverges_of_cert hw⟩)

private c0_subexpr_slice! scHeadSlice from bwen_vsolv_solve_core_body at [] cut
  [kInit at [to_group 1, entry,
    to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
    to_jnz 2, jnzF,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT,
    to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! scInitSlice from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0] cut
  [kPostPre at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
    to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT]]

private c0_subexpr_slice! scWarmSlice from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT] cut
  [kLoop at [to_group 1, body 0]]

private c0_subexpr_slice! scLoopSlice from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0] cut
  [kIterCert at [to_group 1, body 0, to_jnz 1, jnzT,
     to_call "bwen_vsolv_monotone_block_cycle", callSkip 1,
     to_group 1, entry, to_group 1, body 0],
   kFinCert at [to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr_slice! scIterCertSlice from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzT,
   to_call "bwen_vsolv_monotone_block_cycle", callSkip 1,
   to_group 1, entry, to_group 1, body 0] cut []

private c0_subexpr_slice! scFinalCertSlice from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF] cut []

private theorem sc_decomp (probPtr cfgPtr stPtr : BitVec 64) :
    bwen_vsolv_solve_core_body Val Cont (probPtr, cfgPtr, stPtr, ()) =
      scHeadSlice probPtr cfgPtr stPtr (fun p maxIters checkEvery =>
        scInitSlice probPtr cfgPtr stPtr p
          (scWarmSlice probPtr cfgPtr stPtr
            (scLoopSlice probPtr stPtr maxIters checkEvery
              (fun Jnx => scIterCertSlice probPtr cfgPtr stPtr Jnx)
              (scFinalCertSlice probPtr cfgPtr stPtr)))) :=
  rfl

private theorem sc_final_cert_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st stL : BwenVsolvStateStruct} {sbL : VsolvBufs}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hVal : ValidatedProb ps pb P)
    (hPtrsL : VsolvPtrsEq stL st) (hWfL : VsolvBufsWf P.n P.p P.ng stL sbL)
    (hCnhL : ColNormHiOk P sbL.cnhWs)
    (hmL : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL R mL)
    (hGoal : Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sbL.betaWs ∧
      Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sbL.betaWs)
    (hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOkT2 P cfg st' sb') →
      (cfgPtr ≠ 0#64 →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
      Q (ok, ()) m') :
    wp Γ Q X (scFinalCertSlice probPtr cfgPtr stPtr) mL := by
  dsimp only [scFinalCertSlice]
  fsteps_straight
  refine wp_full_ld_st_i64 9 stL.pBeta hmL rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 15 stL.pR hmL rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
    (hRefr _ _ _ X (mk_refresh_spec hVal hWfL hmL fun rWsF mF1 hWfF1 hmF1 => ?_))
  clear hmL
  let sbF1 : VsolvBufs := { sbL with rWs := rWsF }
  fsteps_straight
  refine wp_full_ld_st_i64 9 stL.pBeta hmF1 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 15 stL.pR hmF1 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 10 stL.pTheta hmF1 rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ())) rfl
    (hRescale _ _ _ X (mk_rescale_spec hVal hWfF1 hmF1
      fun okR thWsF certF mF2 hWfF2 hmF2 => ?_))
  clear hmF1
  let stF2 : BwenVsolvStateStruct := { stL with cert := certF }
  let sbF2 : VsolvBufs := { sbF1 with thetaWs := thWsF }
  fsteps_straight
  cases okR
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hQP false stF2 sbF2 mF2 hPtrsL hWfF2 hmF2 (fun h => nomatch h) (fun _ => hGoal)
  · refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_full_ld_st_i64 9 stL.pBeta hmF2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 10 stL.pTheta hmF2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_cfg_tol hmF2 rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 16 stL.pWork2n hmF2 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call
      (vs := (probPtr, stL.pBeta, stL.pTheta, cfg.tol, stL.pWork2n, stPtr, ())) rfl
      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfF2 hmF2
        fun okC w2nF certF3 mF3 hWfF3 hmF3 hokC => ?_))
    clear hmF2
    let stF3 : BwenVsolvStateStruct := { stF2 with cert := certF3 }
    let sbF3 : VsolvBufs := { sbF2 with w2nWs := w2nF }
    fsteps_straight
    refine hQP okC stF3 sbF3 mF3 hPtrsL hWfF3 hmF3 (fun hT => ?_) (fun _ => hGoal)
    obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC hT
    exact ⟨h1, h2, fun _ => hCnhL, h3, h4, h5, hw⟩

private theorem sc_iter_cert_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st stL1 : BwenVsolvStateStruct} {sb1 sbL1 : VsolvBufs}
    {R : Mem 64 → Prop} {mL1' : Mem 64} {Jnx : Cont [i64]}
    (hVal : ValidatedProb ps pb P)
    (hPtrsL : VsolvPtrsEq stL1 st) (hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1)
    (hCn2 : sbL1.cn2Ws = sb1.cn2Ws) (hCnh : sbL1.cnhWs = sb1.cnhWs)
    (hGf : sbL1.gfrobWs = sb1.gfrobWs) (hCnh1 : ColNormHiOk P sb1.cnhWs)
    (hmL1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL1 sbL1 R mL1')
    (hJnx : ∀ (scN : BitVec 64) (stN : BwenVsolvStateStruct) (sbN : VsolvBufs) (mN : Mem 64),
      VsolvPtrsEq stN st → stN.iters = stL1.iters →
      sbN.betaWs = sbL1.betaWs → sbN.cn2Ws = sb1.cn2Ws →
      sbN.cnhWs = sb1.cnhWs → sbN.gfrobWs = sb1.gfrobWs →
      VsolvBufsWf P.n P.p P.ng stN sbN →
      FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN R mN →
      Jnx (scN, ()) mN)
    (hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOkT2 P cfg st' sb') →
      (cfgPtr ≠ 0#64 →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
      Q (ok, ()) m') :
    wp Γ Q X (scIterCertSlice probPtr cfgPtr stPtr (Jnx, ())) mL1' := by
  dsimp only [scIterCertSlice]
  fsteps_straight
  refine wp_full_ld_st_i64 9 stL1.pBeta hmL1' rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 15 stL1.pR hmL1' rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
    (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1' fun rWsC mC hWfC hmC => ?_))
  clear hmL1'
  let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
  fsteps_straight
  refine wp_full_ld_st_i64 9 stL1.pBeta hmC rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 15 stL1.pR hmC rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_full_ld_st_i64 10 stL1.pTheta hmC rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, stL1.pTheta, stPtr, ())) rfl
    (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC
      fun okR thWsC certC mC2 hWfC2 hmC2 => ?_))
  clear hmC
  let stC2 : BwenVsolvStateStruct := { stL1 with cert := certC }
  let sbC2 : VsolvBufs := { sbC1 with thetaWs := thWsC }
  fsteps_straight
  cases okR
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hJnx 0#64 stC2 sbC2 mC2 hPtrsL rfl rfl hCn2 hCnh hGf hWfC2 hmC2
  · refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_full_ld_st_i64 9 stL1.pBeta hmC2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 10 stL1.pTheta hmC2 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_cfg_tol hmC2 rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 16 stL1.pWork2n hmC2 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call
      (vs := (probPtr, stL1.pBeta, stL1.pTheta, cfg.tol, stL1.pWork2n, stPtr, ())) rfl
      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfC2 hmC2
        fun okC w2nC certC3 mC3 hWfC3 hmC3 hokC => ?_))
    clear hmC2
    let stC3 : BwenVsolvStateStruct := { stC2 with cert := certC3 }
    let sbC3 : VsolvBufs := { sbC2 with w2nWs := w2nC }
    fsteps_straight
    cases okC
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hJnx 0#64 stC3 sbC3 mC3 hPtrsL rfl rfl hCn2 hCnh hGf hWfC3 hmC3
    · refine wp_jnz_t rfl ?_; fsteps_straight
      exact finish_cert_exit_t2 hVal hQP hmC3 hPtrsL hWfC3 (fun _ => hCnh ▸ hCnh1) (hokC rfl)

private theorem sc_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleTier2Spec)
    {probPtr cfgPtr stPtr maxIters checkEveryW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st stS : BwenVsolvStateStruct} {sb1 sbS : VsolvBufs}
    {R : Mem 64 → Prop} {mS : Mem 64}
    {kIterCert : Tup Cont [[i64]] → Expr Val Cont [.bool]}
    {kFinCert : Expr Val Cont [.bool]}
    (hVal : ValidatedProb ps pb P)
    (hmaxEffEq : maxIters.toNat = bwenVsolvMaxItersEff cfg)
    (hPtrsS : VsolvPtrsEq stS st) (hItS : stS.iters = 0#64)
    (hCn2S : sbS.cn2Ws = sb1.cn2Ws) (hCnhS : sbS.cnhWs = sb1.cnhWs)
    (hGfS : sbS.gfrobWs = sb1.gfrobWs)
    (hWfS : VsolvBufsWf P.n P.p P.ng stS sbS)
    (hmS : FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS R mS)
    (hStartS : StartInfoT2 P cfg sbS.betaWs)
    (hCn21 : ColNorm2AllOkT2 P sb1.cn2Ws) (hGf1 : GrpFrobAllOkT2 P sb1.gfrobWs)
    (hkIter : ∀ (stL1 : BwenVsolvStateStruct) (sbL1 : VsolvBufs) (mL1' : Mem 64)
      (Jnx : Cont [i64]),
      VsolvPtrsEq stL1 st → VsolvBufsWf P.n P.p P.ng stL1 sbL1 →
      sbL1.cn2Ws = sb1.cn2Ws → sbL1.cnhWs = sb1.cnhWs → sbL1.gfrobWs = sb1.gfrobWs →
      FullMem probPtr ps pb cfgPtr cfg stPtr stL1 sbL1 R mL1' →
      (∀ (scN : BitVec 64) (stN : BwenVsolvStateStruct) (sbN : VsolvBufs) (mN : Mem 64),
        VsolvPtrsEq stN st → stN.iters = stL1.iters →
        sbN.betaWs = sbL1.betaWs → sbN.cn2Ws = sb1.cn2Ws →
        sbN.cnhWs = sb1.cnhWs → sbN.gfrobWs = sb1.gfrobWs →
        VsolvBufsWf P.n P.p P.ng stN sbN →
        FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN R mN →
        Jnx (scN, ()) mN) →
      wp Γ Q X (kIterCert (Jnx, ())) mL1')
    (hkFin : ∀ (stL : BwenVsolvStateStruct) (sbL : VsolvBufs) (mL : Mem 64),
      VsolvPtrsEq stL st → VsolvBufsWf P.n P.p P.ng stL sbL →
      sbL.cnhWs = sb1.cnhWs →
      FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL R mL →
      (Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sbL.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sbL.betaWs) →
      wp Γ Q X kFinCert mL) :
    wp Γ Q X (scLoopSlice probPtr stPtr maxIters checkEveryW kIterCert kFinCert) mS := by
  dsimp only [scLoopSlice]
  let K := bwenVsolvMaxItersEff cfg
  have hT1Init : Tier1LoopInv P cfg.tol K 0 sbS.betaWs := tier1LoopInv_zero hStartS.2.1
  have hT2Init : Tier2LoopInv P cfg.tol K 0 sbS.betaWs := tier2LoopInv_init hStartS.2.2.1
  fsteps_straight
  refine wp_loop_group (ts := [i64])
    (fun n (_, ()) ml =>
      ∃ (stL : BwenVsolvStateStruct) (sbL : VsolvBufs),
        VsolvPtrsEq stL st ∧ stL.iters.toNat ≤ K ∧ n = K - stL.iters.toNat ∧
        sbL.cn2Ws = sb1.cn2Ws ∧ sbL.cnhWs = sb1.cnhWs ∧ sbL.gfrobWs = sb1.gfrobWs ∧
        VsolvBufsWf P.n P.p P.ng stL sbL ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL R ml ∧
        Tier1LoopInv P cfg.tol K stL.iters.toNat sbL.betaWs ∧
        Tier2LoopInv P cfg.tol K stL.iters.toNat sbL.betaWs)
    (fun Jw n (sc, ()) ml ihW
      ⟨stL, sbL, hPtrsL, hItLe, hnEq, hCn2L, hCnhL, hGfL, hWfL, hmL, hInv1L, hInv2L⟩ => ?_)
    (fun Jw hJw => ?_)
  rotate_left 1
  · fsteps_straight
    have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
    exact hJw K (0#64, ()) mS
      ⟨stS, sbS, hPtrsS, h0.symm ▸ Nat.zero_le _, (h0 ▸ Nat.sub_zero _).symm,
        hCn2S, hCnhS, hGfS, hWfS, hmS, h0.symm ▸ hT1Init, h0.symm ▸ hT2Init⟩
  clear hmS
  fsteps_straight
  refine wp_full_ld_st_i64 20 stL.iters hmL rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hItLtMax : stL.iters.toNat < maxIters.toNat := decide_eq_true_iff.mp hLtB
    have hItLt : stL.iters.toNat < K := by dsimp only [K]; exact hmaxEffEq ▸ hItLtMax
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
      (hMonoBlk _ _ _ X (mk_monoBlk_tier2_spec hVal hWfL hmL
        fun md sbL1 mL1 hCn2_1 hCnh_1 hGf_1 hWfL1 hmL1 hT1C hT2C => ?_))
    clear hmL
    have hInv1' : Tier1LoopInv P cfg.tol K (stL.iters.toNat + 1) sbL1.betaWs :=
      tier1LoopInv_step hCn21.1 hInv1L (hCn2L ▸ hT1C)
    have hInv2' : Tier2LoopInv P cfg.tol K (stL.iters.toNat + 1) sbL1.betaWs :=
      tier2LoopInv_step hCn21 hGf1 hInv2L (hCn2L ▸ hGfL ▸ hT2C)
    let stL1 : BwenVsolvStateStruct := { stL with iters := stL.iters + 1#64 }
    have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
      bv64_add1_toNat stL.iters (Nat.lt_of_le_of_lt hItLtMax maxIters.isLt)
    fsteps_straight
    refine wp_full_ld_st_i64 20 stL.iters hmL1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_st_iters hmL1 rfl fun mL1' hmL1' => ?_
    clear hmL1
    have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
    fsteps_straight
    refine wp_join_group (ts := [i64])
      (fun _ mN =>
        ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
          VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
          sbN.betaWs = sbL1.betaWs ∧ sbN.cn2Ws = sb1.cn2Ws ∧
          sbN.cnhWs = sb1.cnhWs ∧ sbN.gfrobWs = sb1.gfrobWs ∧
          VsolvBufsWf P.n P.p P.ng stN sbN ∧
          FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN R mN)
      (fun _ (scN, ()) mN ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hCnhN, hGfN, hWfN, hmN⟩ => ?_)
      (fun Jnx hJnx => ?_)
    · clear hmL1'
      fsteps_straight
      refine ihW (K - stN.iters.toNat) (scN, ()) mN
        (hnEq ▸ hItN ▸ hItAdd ▸ nat_sub_succ_lt hItLt)
        ⟨stN, sbN, hPtrsN, hItN ▸ hItAdd ▸ hItLt, rfl, hCn2N, hCnhN, hGfN, hWfN, hmN,
          hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1'), hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv2')⟩
    refine wp_join0_same_unit (fun _ => ?_) (fun Jck hJck => ?_)
    rotate_left 1
    · fsteps_straight
      refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight; exact hJck
      · fsteps_straight
        refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
        · fsteps_straight; exact hJck
        · fsteps_straight
          exact hJnx (sc + 1#64, ()) mL1' ⟨stL1, sbL1, hPtrsL, rfl, rfl,
            hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hGf_1.trans hGfL, hWfL1', hmL1'⟩
    exact hkIter stL1 sbL1 mL1' Jnx hPtrsL hWfL1' (hCn2_1.trans hCn2L)
      (hCnh_1.trans hCnhL) (hGf_1.trans hGfL) hmL1'
      fun scN stN sbN mN h1 h2 h3 h4 h5 h6 h7 h8 =>
        hJnx (scN, ()) mN ⟨stN, sbN, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · have hItEq : stL.iters.toNat = K := eq_of_le_of_not_ult hmaxEffEq hItLe hGeB
    have hGoal : Tier1SolveConverges P cfg.tol K sbL.betaWs ∧
        Tier2SolveConverges P cfg.tol K sbL.betaWs :=
      ⟨tier1LoopInv_exit (hItEq ▸ hInv1L), tier2LoopInv_exit (hItEq ▸ hInv2L)⟩
    exact hkFin stL sbL ml hPtrsL hWfL hCnhL hmL hGoal

private theorem sc_warm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartTier2Spec)
    {probPtr cfgPtr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st st1 : BwenVsolvStateStruct} {sb1 : VsolvBufs}
    {R : Mem 64 → Prop} {m1 : Mem 64} {kLoop : Expr Val Cont [.bool]}
    (hVal : ValidatedProb ps pb P)
    (hPtrs1 : VsolvPtrsEq st1 st) (hIt1Z : st1.iters = 0#64)
    (hWf1 : VsolvBufsWf P.n P.p P.ng st1 sb1)
    (hm1 : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R m1)
    (hCnh1 : ColNormHiOk P sb1.cnhWs)
    (hColdB : cfg.warmStart = 0#32 →
      ∀ j : Fin P.p, sb1.betaWs.getD j.val 0#64 =
        ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOkT2 P cfg st' sb') →
      (cfgPtr ≠ 0#64 →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
      Q (ok, ()) m')
    (hkLoop : ∀ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs) (mS : Mem 64),
      VsolvPtrsEq stS st → stS.iters = 0#64 →
      sbS.cn2Ws = sb1.cn2Ws → sbS.cnhWs = sb1.cnhWs → sbS.gfrobWs = sb1.gfrobWs →
      VsolvBufsWf P.n P.p P.ng stS sbS →
      FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS R mS →
      StartInfoT2 P cfg sbS.betaWs →
      wp Γ Q X kLoop mS) :
    wp Γ Q X (scWarmSlice probPtr cfgPtr stPtr kLoop) m1 := by
  dsimp only [scWarmSlice]
  fsteps_straight
  refine wp_join0
    (fun mS =>
      ∃ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs),
        VsolvPtrsEq stS st ∧ stS.iters = 0#64 ∧
        sbS.cn2Ws = sb1.cn2Ws ∧ sbS.cnhWs = sb1.cnhWs ∧ sbS.gfrobWs = sb1.gfrobWs ∧
        VsolvBufsWf P.n P.p P.ng stS sbS ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS R mS ∧
        StartInfoT2 P cfg sbS.betaWs)
    (fun _ mS ⟨stS, sbS, hPtrsS, hItS, hCn2S, hCnhS, hGfS, hWfS, hmS, hStartS⟩ =>
      hkLoop stS sbS mS hPtrsS hItS hCn2S hCnhS hGfS hWfS hmS hStartS)
    (fun Jmain hJmain => ?_)
  fsteps_straight
  refine wp_full_ld_cfg_warmStart hm1 rfl ?_
  fsteps_straight
  refine wp_jnz_split (fun hwsT => ?_) (fun hwsF => ?_)
  · have hwsNe : cfg.warmStart ≠ 0#32 := bne_iff_ne.mp hwsT
    fsteps_straight
    refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
      (hSafeStart (probPtr, cfgPtr, stPtr, ()) _ _ X
        ⟨ps, pb, P, cfg, st1, sb1, R, hm1, hVal, hWf1,
          fun okS stS sbS mS p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 hItS
              _ hCn2S hCnhS hGfS _ _ hWfS hmS hT hF => ?_⟩)
    clear hm1
    have hPtrsS : VsolvPtrsEq stS st :=
      vsolvPtrsEq_trans ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ hPtrs1
    fsteps_straight
    cases okS
    · refine wp_jnz_f rfl ?_; fsteps_straight
      have ⟨hS1, hS2⟩ := hF rfl
      exact hJmain mS ⟨stS, sbS, hPtrsS, hItS.trans hIt1Z, hCn2S, hCnhS, hGfS, hWfS, hmS,
        ⟨hWfS.1, hS1, hS2, fun h0 => absurd h0 hwsNe⟩⟩
    · refine wp_jnz_t rfl ?_; fsteps_straight
      exact finish_cert_exit_t2 hVal hQP hmS hPtrsS hWfS (fun _ => hCnhS ▸ hCnh1) (hT rfl)
  · have hwsEq : cfg.warmStart = 0#32 := bne_eq_false_iff_eq.mp hwsF
    have hbAll : ∀ k : Fin P.p, sb1.betaWs.getD k.val 0#64 =
        ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
      fun k => hColdB hwsEq k
    have hStartCold : StartInfoT2 P cfg sb1.betaWs :=
      ⟨hWf1.1, tier1StartOk_of_zeroClamp hVal hbAll, tier2StartOk_of_zeroClamp hVal hbAll,
        fun _ => funext fun k => by
          rw [hbAll k]; exact (ivClamp0_valRat_eq_unifiedZeroClamp hVal k).2⟩
    fsteps_straight
    refine wp_full_ld_st_i64 9 st1.pBeta hm1 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 15 st1.pR hm1 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
      (hRefr _ _ _ X (mk_refresh_spec hVal hWf1 hm1 fun rWs3 m3 hWf3 hm3 => ?_))
    clear hm1
    let sb3 : VsolvBufs := { sb1 with rWs := rWs3 }
    fsteps_straight
    refine wp_full_ld_st_i64 9 st1.pBeta hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 15 st1.pR hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_ld_st_i64 10 st1.pTheta hm3 rfl (by decide) rfl ?_
    fsteps_straight
    refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta, stPtr, ())) rfl
      (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3
        fun okR thWs4 cert4 m4 hWf4 hm4 => ?_))
    clear hm3
    let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
    let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
    fsteps_straight
    cases okR
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hJmain m4 ⟨st4, sb4, hPtrs1, hIt1Z, rfl, rfl, rfl, hWf4, hm4, hStartCold⟩
    · refine wp_jnz_t rfl ?_; fsteps_straight
      refine wp_full_ld_st_i64 9 st1.pBeta hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 10 st1.pTheta hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_cfg_tol hm4 rfl ?_
      fsteps_straight
      refine wp_full_ld_st_i64 16 st1.pWork2n hm4 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call
        (vs := (probPtr, st1.pBeta, st1.pTheta, cfg.tol, st1.pWork2n, stPtr, ())) rfl
        (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4
          fun okC w2n5 cert5 m5 hWf5 hm5 hokC => ?_))
      clear hm4
      let st5 : BwenVsolvStateStruct := { st4 with cert := cert5 }
      let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
      fsteps_straight
      cases okC
      · refine wp_jnz_f rfl ?_; fsteps_straight
        exact hJmain m5 ⟨st5, sb5, hPtrs1, hIt1Z, rfl, rfl, rfl, hWf5, hm5, hStartCold⟩
      · refine wp_jnz_t rfl ?_; fsteps_straight
        exact finish_cert_exit_t2 hVal hQP hm5 hPtrs1 hWf5 (fun _ => hCnh1) (hokC rfl)

private theorem sc_init_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsTier2Spec)
    {probPtr cfgPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {hm : Mem 64} {kPostPre : Expr Val Cont [.bool]}
    (hVal : ValidatedProb ps pb P) (hWfP : VsolvBufsWf P.n P.p P.ng st sb)
    (hmem : FullMem probPtr ps pb cfgPtr cfg stPtr st sb R hm)
    (hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOkT2 P cfg st' sb') →
      (cfgPtr ≠ 0#64 →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
      Q (ok, ()) m')
    (hkPost : ∀ (st1 : BwenVsolvStateStruct) (sb1 : VsolvBufs) (m1 : Mem 64),
      VsolvPtrsEq st1 st → st1.iters = 0#64 → VsolvBufsWf P.n P.p P.ng st1 sb1 →
      FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R m1 →
      ColNormHiOk P sb1.cnhWs → ColNorm2AllOkT2 P sb1.cn2Ws → GrpFrobAllOkT2 P sb1.gfrobWs →
      (cfg.warmStart = 0#32 → ∀ k : Fin P.p, sb1.betaWs.getD k.val 0#64 =
        ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) →
      wp Γ Q X kPostPre m1) :
    wp Γ Q X (scInitSlice probPtr cfgPtr stPtr ps.p kPostPre) hm := by
  dsimp only [scInitSlice]
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  fsteps_straight
  let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
  have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWfP
  refine wp_full_st_iters hmem rfl fun m0 hm0 => ?_
  clear hmem
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (j, ()) ml => j.toNat ≤ P.p ∧
      ∃ (scrBs' : List (BitVec 8)) (betaWs' : List (BitVec 64)),
        scrBs'.length = P.p ∧ betaWs'.length = P.p ∧
        (cfg.warmStart = 0#32 →
          ∀ k : Fin P.p, k.val < j.toNat →
            betaWs'.getD k.val 0#64 =
              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr st0
          { sb with scrBs := scrBs', betaWs := betaWs' } R ml)
    (fun (j, ()) => P.p - j.toNat)
    (fun Ji hJi => ?_)
    (fun Ji (j, ()) ml ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hbetaEq, hml⟩ ihI => ?_)
  · fsteps_straight
    exact hJi (0#64, ()) m0 ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1,
      fun _ _ h => absurd h (Nat.not_lt_zero _), hm0⟩
  clear hm0
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : j.toNat < P.p := hPp ▸ decide_eq_true_iff.mp hLtB
    have hjScr : j.toNat < scrBs'.length := hscrL.symm ▸ hjLt
    fsteps_straight
    refine wp_full_ld_st_i64 11 st0.pScreen hml rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_full_st_screen j hml rfl hjScr fun mls hmls => ?_
    clear hml
    fsteps_straight
    refine wp_join0
      (fun mA => ∃ betaWs'' : List (BitVec 64),
        betaWs''.length = P.p ∧
        (cfg.warmStart = 0#32 →
          ∀ k : Fin P.p, k.val < j.toNat + 1 →
            betaWs''.getD k.val 0#64 =
              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64)) ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr st0
          { sb with scrBs := scrBs'.set j.toNat 0#8, betaWs := betaWs'' } R mA)
      (fun _ mA ⟨betaWs'', hbL'', hbEq'', hmA⟩ => ?_) (fun Jws hJws => ?_)
    · clear hmls
      fsteps_straight
      have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
        bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim hjLt hPpMax)
      exact ihI (j + 1#64, ()) mA (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
        ⟨by rw [hj1]; exact hjLt, scrBs'.set j.toNat 0#8, betaWs'',
         (List.length_set).trans hscrL, hbL'',
         fun h0 k hk => hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩
    fsteps_straight
    refine wp_full_ld_cfg_warmStart hmls rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hwsF => ?_)
    · obtain ⟨hjLo, hjHi, hloG, hhiG, hloNF, hhiNF⟩ := lo_hi_elem_info hVal hjLt
      have hjBeta : j.toNat < betaWs'.length := hbetaL.symm ▸ hjLt
      fsteps_straight
      refine wp_full_ld_st_i64 9 st0.pBeta hmls rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_prob 8 ps.pLo hmls rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_lo j hmls rfl hjLo ?_
      fsteps_straight
      refine wp_full_ld_prob 9 ps.pHi hmls rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_full_ld_hi j hmls rfl hjHi ?_
      fsteps_straight
      refine wp_join_same (ts := [f64])
        (fun (v, ()) => v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
        (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
      · fsteps_straight
        refine wp_full_st_beta j hmls rfl hjBeta fun mls' hmls' => ?_
        fsteps_straight
        exact hJws mls' ⟨betaWs'.set j.toNat v, (List.length_set).trans hbetaL,
          fun h0 => list_set_prefix_eq hjBeta hv (hbetaEq h0) (fun _ hkj => hkj ▸ rfl),
          hmls'⟩
      · refine wp_join0_same False (fun _ hF => False.elim hF) (fun _ _ => ?_)
        fsteps_straight; refine wp_jnz_f (by decide) ?_
        fsteps_straight; refine wp_jnz_f hloNF ?_
        fsteps_straight; refine wp_jnz_f hhiNF ?_
        fsteps_straight
        refine wp_jnz_split (fun hltT => ?_) (fun hltF => ?_)
        · fsteps_straight; exact hJcl _ (ivClamp0_eq_lo hloG hltT)
        · fsteps_straight
          refine wp_jnz_split (fun hgtT => ?_) (fun hgtF => ?_)
          · fsteps_straight; exact hJcl _ (ivClamp0_eq_hi hloG hhiG hltF hgtT)
          · fsteps_straight; exact hJcl _ (ivClamp0_eq_zero hloG hhiG hltF hgtF)
    · fsteps_straight
      exact hJws mls
        ⟨betaWs', hbetaL, fun h0 => absurd h0 (beq_eq_false_iff_ne.mp hwsF), hmls⟩
  · have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe hGeB
    let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
    have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit :=
      ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
    fsteps_straight
    refine wp_join0
      (fun mP =>
        ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
          VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
          sbP.betaWs = betaWs' ∧ sbP.scrBs = scrBs' ∧
          VsolvBufsWf P.n P.p P.ng stP sbP ∧
          FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP R mP)
      (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, _, hWfP2, hmP⟩ => ?_)
      (fun Jpre hJpre => ?_)
    rotate_left 1
    · fsteps_straight
      refine wp_full_ld_cfg_warmStart hml rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun hws2T => ?_) (fun _ => ?_)
      · have hws2 : cfg.warmStart = 2#32 := beq_iff_eq.mp hws2T
        fsteps_straight
        refine wp_full_ld_st_i64 9 st0.pBeta hml rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_full_ld_st_i64 10 st0.pTheta hml rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_full_ld_cfg_tol hml rfl ?_
        fsteps_straight
        refine wp_full_ld_st_i64 16 st0.pWork2n hml rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_call
          (vs := (probPtr, st0.pBeta, st0.pTheta, cfg.tol, st0.pWork2n, stPtr, ())) rfl
          (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml
            fun okC w2nC certC mC hWfC hmC hOkC => ?_))
        clear hml
        let stC : BwenVsolvStateStruct := { st0 with cert := certC }
        let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
        fsteps_straight
        cases okC
        · refine wp_jnz_f rfl ?_; fsteps_straight
          exact hJpre mC ⟨stC, sbC, vsolvPtrsEq_refl st, rfl, rfl, rfl, hWfC, hmC⟩
        · refine wp_jnz_t rfl ?_; fsteps_straight
          exact finish_cert_exit_t2 hVal hQP hmC (vsolvPtrsEq_refl st) hWfC
            (fun hne => hne.elim (absurd hws2) (absurd rfl)) (hOkC rfl)
      · fsteps_straight
        exact hJpre ml ⟨st0, sbInit, vsolvPtrsEq_refl st, rfl, rfl, rfl, hWfInit, hml⟩
    clear hml
    fsteps_straight
    refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
      (hPreNorm _ _ _ X (mk_preNorm_tier2_spec hVal hWfP2 hmP
        fun okPre st1 sb1 m1 hPtrs1' hIt1 hB1 hWf1 hm1 hCompPre hSoundPre => ?_))
    clear hmP
    have hPtrs1 : VsolvPtrsEq st1 st := vsolvPtrsEq_trans hPtrs1' hPtrsP
    fsteps_straight
    cases okPre
    · refine wp_jnz_f rfl ?_; fsteps_straight
      let stErr : BwenVsolvStateStruct :=
        { st1 with cert := { st1.cert with errCode := bwenErrPrimalNonfin } }
      have hNotX : ¬∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 :=
        fun hX => Bool.noConfusion (hCompPre hX)
      refine wp_full_st_errCode hm1 rfl fun mErr hmErr => ?_
      fsteps_straight
      refine hQP false stErr sb1 mErr hPtrs1 hWf1 hmErr (fun h => nomatch h)
        (fun _ => ⟨?_, ?_⟩)
      · intro _ _ _ _ _ _ _ _ _ Reg
        exact absurd (fun i j => Rat.le_trans (Reg.hX i j)
          (Rat.le_trans Reg.hNoOverflow.1 (pow2Z_le_of_le (by decide)))) hNotX
      · intro _ _ _ _ Reg
        exact absurd (fun i j => Rat.le_trans (Reg.hX i j)
          (Rat.le_trans Reg.hNoOverflow.1 (pow2Z_le_of_le (by decide)))) hNotX
    obtain ⟨hCnh1, hCn21, hGf1⟩ := hSoundPre rfl
    refine wp_jnz_t rfl ?_
    exact hkPost st1 sb1 m1 hPtrs1 (hIt1.trans hItPZ) hWf1 hm1 hCnh1 hCn21 hGf1 fun h0 k => by
      rw [hB1, hBwsP]; exact hbetaEq h0 k (hjEq.symm ▸ k.isLt)

/-- **Code-Level Tier-2 Strongly-Convex Convergence Theorem for `bwen_vsolv_solve_core`
(`<= std3`):** delivers BOTH certified Fenchel duality on `return true` AND `Tier1SolveConverges
∧ Tier2SolveConverges` across all `GROUP_SGL`, `ELITIST_L12`, and `BWEN` block problems! -/
public theorem bwen_vsolv_solve_core_tier2_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPreNorm : Γ.Has "bwen_vsolv_precompute_norms" bwenVsolvPrecomputeNormsTier2Spec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleTier2Spec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartTier2Spec) :
    ∀ xs m Q X, bwenVsolvSolveCoreTier2Spec xs m Q X →
      Func.wp Γ bwen_vsolv_solve_core_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, cfg, st, sb, R, hm, hpNe, hsNe, hLens, hWf, hQ⟩
  refine func_wp_eq (sc_decomp probPtr cfgPtr stPtr) ?_
  dsimp only [scHeadSlice]
  refine wp_join0_same (cfgPtr = 0#64 ∨ ∀ P : UnifiedProb, ¬ValidatedProb ps pb P)
    (fun _ hbad1 => ?_) (fun Jbad1 hJbad1 => ?_)
  · let stErr : BwenVsolvStateStruct :=
      { st with cert := { st.cert with errCode := bwenErrBadProb } }
    refine wp_blocks_get_here _ _ _ ?_
    refine wp_join0 (fun mErr => FullMem probPtr ps pb cfgPtr cfg stPtr stErr sb R mErr)
      (fun _ mErr hmErr => ?_) (fun Jret1 hJret1 => ?_)
    · fsteps_straight
      refine hQ false stErr sb mErr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hWf hmErr
        (fun h => nomatch h) fun hne P hV => ?_
      rcases hbad1 with h0 | hno
      · exact absurd h0 hne
      · exact absurd hV (hno P)
    · fsteps_straight
      refine wp_jnz_t (bne_iff_ne.mpr hsNe) ?_
      fsteps_straight
      refine wp_full_st_errCode hm rfl fun mErr hmErr => ?_
      fsteps_straight
      exact hJret1 mErr hmErr
  fsteps_straight
  refine head_wp_call (vs := (probPtr, ())) rfl
    (hValidate (probPtr, ()) _ _ X ⟨fun h0 => absurd h0 hpNe, fun _ =>
      ⟨ps, pb, BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R,
        fullMem_prob_front hm, hLens, fun okV hokV => ?_⟩⟩)
  fsteps_straight
  cases okV
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hJbad1 (Or.inr fun P hV => by have h := hokV.mpr ⟨P, hV⟩; cases h)
  refine wp_jnz_t rfl ?_
  obtain ⟨P, hVal⟩ := hokV.mp rfl
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hWfP : VsolvBufsWf P.n P.p P.ng st sb := hPn ▸ hPp ▸ hPng ▸ hWf
  have hQP : ∀ (ok : Bool) (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
      VsolvPtrsEq st' st → VsolvBufsWf P.n P.p P.ng st' sb' →
      FullMem probPtr ps pb cfgPtr cfg stPtr st' sb' R m' →
      (ok = true → CertifiedExitOkT2 P cfg st' sb') →
      (cfgPtr ≠ 0#64 →
        Tier1SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs ∧
        Tier2SolveConverges P cfg.tol (bwenVsolvMaxItersEff cfg) sb'.betaWs) →
      Q (ok, ()) m' := fun ok st' sb' m' hpt hwf' hm' hok hgp =>
    hQ ok st' sb' m' hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2.1 hpt.2.2.2.2.2.1
      hpt.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2.1 hpt.2.2.2.2.2.2.2.2.2.1
      hpt.2.2.2.2.2.2.2.2.2.2 (hPn.symm ▸ hPp.symm ▸ hPng.symm ▸ hwf') hm'
      (fun hT => ⟨P, hVal, hok hT⟩)
      (fun hne P' hVal' => (validatedProb_unique_t2 hVal hVal') ▸ hgp hne)
  fsteps_straight
  refine wp_jnz_split (fun hcfgEq => ?_) (fun hcfgNeB => ?_)
  · fsteps_straight; exact hJbad1 (Or.inl (beq_iff_eq.mp hcfgEq))
  · fsteps_straight
    refine wp_jnz_f (beq_eq_false_iff_ne.mpr hsNe) ?_
    refine wp_join0_same (f64IsFinite cfg.tol = false ∨ ¬(0 ≤ f64ValRat cfg.tol))
      (fun _ hbad => ?_) (fun Jbad2 hJbad2 => ?_)
    · let stErr : BwenVsolvStateStruct :=
        { st with cert := { st.cert with errCode := bwenErrBadProb } }
      fsteps_straight
      refine wp_full_st_errCode hm rfl fun mErr hmErr => ?_
      fsteps_straight
      refine hQP false stErr sb mErr (vsolvPtrsEq_refl st) hWfP hmErr
        (fun h => nomatch h) (fun _ => ⟨?_, ?_⟩) <;>
        exact fun _ hf hnn =>
          hbad.elim (fun h1 => Bool.noConfusion (h1.symm.trans hf)) (fun h2 => absurd hnn h2)
    fsteps_straight
    refine wp_full_ld_cfg_tol hm rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun hFinT => ?_) (fun hFinF => ?_)
    · have htolF : f64IsFinite cfg.tol = true :=
        (f64IsFinite_iff_expMask cfg.tol).mpr (bne_iff_ne.mp hFinT)
      fsteps_straight
      refine wp_full_ld_cfg_tol hm rfl ?_
      fsteps_straight
      refine wp_jnz_split (fun hGeT => ?_) (fun hGeF => ?_)
      · fsteps_straight
        refine wp_full_ld_prob 1 ps.p hm rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_join_same (ts := [i64])
          (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
          (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
        rotate_left 1
        · fsteps_straight
          refine wp_full_ld_cfg_maxIters hm rfl ?_
          fsteps_straight
          refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
          · fsteps_straight
            exact hJmi (5000#64, ()) (by simp [bwenVsolvMaxItersEff, beq_iff_eq.mp h0B])
          · fsteps_straight
            refine wp_full_ld_cfg_maxIters hm rfl ?_
            fsteps_straight
            have hne : cfg.maxIters ≠ 0#64 := beq_eq_false_iff_ne.mp hneB
            exact hJmi (cfg.maxIters, ()) (by simp [bwenVsolvMaxItersEff, hne])
        refine wp_blocks_get_here _ _ _ ?_
        refine wp_join_same_uncond (ts := [i64]) (fun _ (_chkFreq, ()) => ?_)
          (fun Jcf hJcf => ?_)
        rotate_left 1
        · fsteps_straight
          refine wp_full_ld_cfg_checkFreq hm rfl ?_
          fsteps_straight
          refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
          · fsteps_straight; exact hJcf _
          · fsteps_straight
            refine wp_full_ld_cfg_checkFreq hm rfl ?_
            fsteps_straight; exact hJcf _
        exact sc_init_wp hCheckVal hPreNorm hVal hWfP hm hQP
          fun st1 sb1 m1 hPtrs1 hIt1Z hWf1 hm1 hCnh1 hCn21 hGf1 hCold1 =>
            sc_warm_wp hRescale hCheckVal hRefr hSafeStart hVal hPtrs1 hIt1Z hWf1 hm1 hCnh1 hCold1
              hQP fun stS sbS mS hPtrsS hItS hCn2S hCnhS hGfS hWfS hmS hStartS =>
                sc_loop_wp hMonoBlk hVal hMaxEq hPtrsS hItS hCn2S hCnhS hGfS hWfS hmS hStartS
                  hCn21 hGf1
                  (fun stL1 sbL1 mL1' Jnx hPtrsL hWfL1' hCn2 hCnh hGf hmL1' hJnx =>
                    sc_iter_cert_wp hRescale hCheckVal hRefr hVal hPtrsL hWfL1' hCn2 hCnh hGf
                      hCnh1 hmL1' hJnx hQP)
                  (fun stL sbL mL hPtrsL hWfL hCnhL hmL hGoal =>
                    sc_final_cert_wp hRescale hCheckVal hRefr hVal hPtrsL hWfL (hCnhL ▸ hCnh1)
                      hmL hGoal hQP)
      · fsteps_straight
        refine hJbad2 (Or.inr fun hnn => ?_)
        have hge := (fcmpLeaf_ge_zero_iff htolF).mpr hnn
        exact Bool.noConfusion (hge.symm.trans hGeF)
    · fsteps_straight
      refine hJbad2 (Or.inl ?_)
      by_cases hf : f64IsFinite cfg.tol = true
      · exact absurd (bne_eq_false_iff_eq.mp hFinF) ((f64IsFinite_iff_expMask cfg.tol).mp hf)
      · exact Bool.eq_false_iff.mpr hf

#assert_std3 bwen_vsolv_solve_core_tier2_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
