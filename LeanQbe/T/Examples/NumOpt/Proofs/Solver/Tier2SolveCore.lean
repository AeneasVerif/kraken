/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2BlockRate
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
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
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `bwen_vsolv_safeguarded_start_tier2_wp` (`<= std3`) -/

set_option maxHeartbeats 400000 in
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
  unfold Func.wp bwen_vsolv_safeguarded_start_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let SafeKeep : BwenVsolvStateStruct → VsolvBufs → Prop := fun st' sb' =>
    VsolvPtrsEq st' st ∧ st'.iters = st.iters ∧
    sb'.scrBs = sb.scrBs ∧ sb'.cn2Ws = sb.cn2Ws ∧ sb'.cnhWs = sb.cnhWs ∧
    sb'.gfrobWs = sb.gfrobWs ∧ sb'.betaTmpWs = sb.betaTmpWs ∧ sb'.rTmpWs = sb.rTmpWs
  refine wp_join0
    (fun mJ => ∃ (st1 : BwenVsolvStateStruct) (sb1 : VsolvBufs),
      SafeKeep st1 sb1 ∧ VsolvBufsWf P.n P.p P.ng st1 sb1 ∧
      FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R mJ)
    (fun _ mJ ⟨st1, sb1, hKeep1, hWf1, hm1⟩ => ?_)
    (fun J hJ => ?_)
  · have hm1V := fullMem_view.mp hm1
    sym =>
      fsteps_nogrp
      ftactic =>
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
        · sym =>
            fsteps
            tactic =>
              exact ⟨Nat.zero_le _, sb1.betaPrevWs, hWf1.2.2.2.2.2.2.2.2.1,
                fun _ h => by simp at h, hm1⟩
        · have hmlV := fullMem_view.mp hml
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hjLt : j.toNat < P.p := by omega
                have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                have hloN := decodeLoBound_not_nan hC.2.2.2.2.2.2.1
                have hhiN := decodeHiBound_not_nan hC.2.2.2.2.2.2.2
                have hloG : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                have hhiG : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                  getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                have hloN' :
                    ¬((9218868437227405312#64 : BitVec 64).toNat <
                      (pb.loWs[j.toNat]'(by omega) &&& 9223372036854775807#64).toNat) :=
                  hloG ▸ hloN
                have hhiN' :
                    ¬((9218868437227405312#64 : BitVec 64).toNat <
                      (pb.hiWs[j.toNat]'(by omega) &&& 9223372036854775807#64).toNat) :=
                  hhiG ▸ hhiN
                refine wp_join_same (ts := [f64])
                  (fun (v, ()) =>
                    v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
                  (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                        rw [hj1]; omega
                    · tactic =>
                        have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                        have hidx : (j * 8#64).toNat / 8 = j.toNat :=
                          bv64_mul8_div8 j (by unfold bwenMaxDim at hPpMax; omega)
                        refine ⟨by rw [hj1]; omega, prevWs.set j.toNat v,
                          by simp [hprevL], fun k hk => ?_, ?_⟩
                        · rw [hj1] at hk
                          by_cases hkj : k.val = j.toNat
                          · rw [hkj, getD_set_self prevWs j.toNat v 0#64 (by omega), hv]
                          · rw [getD_set_ne prevWs j.toNat k.val v 0#64 (by omega)]
                            exact hprevEq k (by omega)
                        · apply fullMem_view.mpr; rw [← hidx]; framecalc
                · refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jnan hJnan => ?_)
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hltT : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = true := by
                          rw [← hloG]; exact (by assumption)
                        dsimp only [ivClamp0]; rw [hltT]; simp only [↓reduceIte]; exact hloG
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := by
                          rw [← hloG]; exact (by assumption)
                        have hgtT : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true := by
                          rw [← hhiG]; exact (by assumption)
                        dsimp only [ivClamp0]; rw [hltF, hgtT]
                        simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := by
                          rw [← hloG]; exact (by assumption)
                        have hgtF : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = false := by
                          rw [← hhiG]; exact (by assumption)
                        dsimp only [ivClamp0]; rw [hltF, hgtF]; rfl
            · ftactic =>
                have hprevAll : ∀ k : Fin P.p,
                    prevWs.getD k.val 0#64 =
                      ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
                  fun k => hprevEq k (by omega)
                let sb2 : VsolvBufs := { sb1 with betaPrevWs := prevWs }
                have hWf2 : VsolvBufsWf P.n P.p P.ng st1 sb2 :=
                  ⟨hWf1.1, hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                   hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1,
                   hprevL, hWf1.2.2.2.2.2.2.2.2.2⟩
                refine head_wp_call (vs := (probPtr, st1.pBetaPrev, st1.pWork2n, ())) rfl
                  (hPrimLo _ _ _ X (mk_primLo_spec hVal hWf2 hml
                    fun pLo w2nWs2 m2 hWf3 hm2 hpLo => ?_))
                let sb3 : VsolvBufs := { sb2 with w2nWs := w2nWs2 }
                have hm2V := fullMem_view.mp hm2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pWork2n, stPtr, ())) rfl
                      (hPrimal _ _ _ X (mk_primalUpper_spec hVal hWf3 hm2
                        fun okHi w2nWs3 cert3 m3 hWf4 hm3 hokHi => ?_))
                    let st4 : BwenVsolvStateStruct := { st1 with cert := cert3 }
                    let sb4 : VsolvBufs := { sb3 with w2nWs := w2nWs3 }
                    have hKeep4 : SafeKeep st4 sb4 := hKeep1
                    refine wp_join_group (ts := [i64])
                      (fun _ mF => ∃ (stF : BwenVsolvStateStruct) (sbF : VsolvBufs),
                        SafeKeep stF sbF ∧ VsolvBufsWf P.n P.p P.ng stF sbF ∧
                        FullMem probPtr ps pb cfgPtr cfg stPtr stF sbF R mF ∧
                        Tier1StartOk P sbF.betaWs ∧ Tier2StartOk P sbF.betaWs)
                      (fun _ _ mF ⟨stF, sbF, hKeepF, hWfF, hmF, hStart1, hStart2⟩ => ?_)
                      (fun Jret hJret => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          rcases hKeepF with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
                            hit, hs1, hs2, hs3, hs4, hs5, hs6⟩
                          exact hQ false stF sbF mF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                            hs1 hs2 hs3 hs4 hs5 hs6 hWfF hmF (fun h => nomatch h)
                            (fun _ => ⟨hStart1, hStart2⟩)
                    · have hm3V := fullMem_view.mp hm3
                      refine wp_join0_same_unit (fun _ => ?_) (fun Jrb hJrb => ?_)
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_loop_inv_mu (ts := [i64])
                              (fun (j2, ()) ml2 => j2.toNat ≤ P.p ∧
                                ∃ betaWs' : List (BitVec 64),
                                  betaWs'.length = P.p ∧
                                  (∀ k : Fin P.p, k.val < j2.toNat →
                                    betaWs'.getD k.val 0#64 = prevWs.getD k.val 0#64) ∧
                                  FullMem probPtr ps pb cfgPtr cfg stPtr st4
                                    { sb4 with betaWs := betaWs' } R ml2)
                              (fun (j2, ()) => P.p - j2.toNat)
                              (fun J2 hJ2 => ?_)
                              (fun J2 (j2, ()) ml2 ⟨hj2Le, betaWs', hbL', hbEq, hml2⟩ ih2 => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  exact ⟨Nat.zero_le _, sb4.betaWs, hWf4.1,
                                    fun _ h => by simp at h, hm3⟩
                            · have hml2V := fullMem_view.mp hml2
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hj1 := bv64_add1_toNat j2
                                      (by unfold bwenMaxDim at hPpMax; omega)
                                    rw [hj1]; omega
                                · tactic =>
                                    have hj1 := bv64_add1_toNat j2
                                      (by unfold bwenMaxDim at hPpMax; omega)
                                    have hlt2 : j2.toNat < P.p := by omega
                                    have hget : prevWs[j2.toNat]'(by omega) =
                                        prevWs.getD j2.toNat 0#64 :=
                                      getElem_eq_getD prevWs 0#64 (by omega) rfl
                                    refine ⟨by rw [hj1]; omega,
                                      betaWs'.set j2.toNat (prevWs[j2.toNat]'(by omega)),
                                      by simp [hbL'], fun k hk => ?_, ?_⟩
                                    · rw [hj1] at hk
                                      by_cases hkj : k.val = j2.toNat
                                      · rw [hkj, getD_set_self betaWs' j2.toNat _ 0#64 (by omega),
                                          hget]
                                      · rw [getD_set_ne betaWs' j2.toNat k.val _ 0#64 (by omega)]
                                        exact hbEq k (by omega)
                                    · apply fullMem_view.mpr
                                      change (array64 probPtr _ ⋆ cell64 _ _ ⋆ cell64 _ _ ⋆
                                        cell (t := i32) _ _ ⋆ cell (t := i32) _ _ ⋆
                                        cell (t := i32) _ _ ⋆ cell (t := i32) _ _ ⋆
                                        array64 stPtr _ ⋆ array64 ps.pLo _ ⋆ array64 ps.pHi _ ⋆
                                        array64 st4.pBeta _ ⋆ array64 st4.pBetaPrev sb4.betaPrevWs ⋆
                                        array (t := i8) st4.pScreen sb4.scrBs ⋆
                                        (ProbRest ps pb ⋆
                                          BufRest st4.pTheta st4.pColNorm2 st4.pColNormHi
                                            st4.pGrpFrob st4.pR st4.pWork2n st4.pBetaTmp st4.pRTmp
                                            sb4.thetaWs sb4.cn2Ws sb4.cnhWs sb4.gfrobWs sb4.rWs
                                            sb4.w2nWs sb4.betaTmpWs sb4.rTmpWs ⋆ R)) _
                                      framecalc
                                · tactic =>
                                    have hbAll : ∀ k : Fin P.p,
                                        betaWs'.getD k.val 0#64 =
                                          ivClamp0 (pb.loWs.getD k.val 0#64)
                                            (pb.hiWs.getD k.val 0#64) := fun k => by
                                      rw [hbEq k (by omega), hprevAll k]
                                    exact ⟨st4, { sb4 with betaWs := betaWs' }, hKeep4,
                                      ⟨hbL', hWf4.2⟩, hml2,
                                      tier1StartOk_of_zeroClamp hVal hbAll,
                                      tier2StartOk_of_zeroClamp hVal hbAll⟩
                      · sym =>
                          fsteps_nogrp
                          all_goals tactic =>
                            first
                            | exact hJrb
                            | (have hPloF : f64IsFinite pLo = true :=
                                 (f64IsFinite_iff_expMask pLo).mpr (by assumption)
                               obtain ⟨_, _, hPloBd⟩ := hpLo hPloF
                               obtain ⟨hPhiF, hBetaFin, hBox, hPhiEx⟩ := hokHi (by assumption)
                               exact ⟨st4, sb4, hKeep4, hWf4, hm3,
                                 tier1StartOk_of_primal_gate hVal hprevAll hPloF hPloBd
                                   hPhiF hBetaFin hBox hPhiEx (by assumption),
                                 tier2StartOk_of_primal_gate hVal hprevAll hPloF hPloBd
                                   hPhiF hBetaFin hBox hPhiEx (by assumption)⟩)
  · have hmV := fullMem_view.mp hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine head_wp_call
            (vs := (probPtr, st.pBeta, st.pTheta, cfg.tol, st.pWork2n, stPtr, ())) rfl
            (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf hm
              fun okC w2nWs1 cert1 m1 hWf1 hm1 hokC => ?_))
          cases okC
          · sym =>
              fsteps_nogrp
              tactic =>
                exact ⟨{ st with cert := cert1 }, { sb with w2nWs := w2nWs1 },
                  ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf1, hm1⟩
          · sym =>
              fsteps_nogrp
              tactic =>
                exact hQ true { st with cert := cert1 } { sb with w2nWs := w2nWs1 } m1
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl rfl rfl rfl rfl hWf1 hm1 (fun _ => hokC rfl) (fun h => nomatch h)
      · ftactic =>
          refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, ())) rfl
            (hRefr _ _ _ X (mk_refresh_spec hVal hWf hm fun rWs1 m1 hWf1 hm1 => ?_))
          let sb1 : VsolvBufs := { sb with rWs := rWs1 }
          have hm1V := fullMem_view.mp hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (probPtr, st.pBeta, st.pR, st.pTheta, stPtr, ())) rfl
                (hRescale _ _ _ X (mk_rescale_spec hVal hWf1 hm1
                  fun okR thWs2 cert2 m2 hWf2 hm2 => ?_))
              let st2 : BwenVsolvStateStruct := { st with cert := cert2 }
              let sb2 : VsolvBufs := { sb1 with thetaWs := thWs2 }
              cases okR
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨st2, sb2,
                      ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf2, hm2⟩
              · have hm2V := fullMem_view.mp hm2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call
                      (vs := (probPtr, st.pBeta, st.pTheta, cfg.tol, st.pWork2n, stPtr, ())) rfl
                      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf2 hm2
                        fun okC w2nWs3 cert3 m3 hWf3 hm3 hokC => ?_))
                    let st3 : BwenVsolvStateStruct := { st2 with cert := cert3 }
                    let sb3 : VsolvBufs := { sb2 with w2nWs := w2nWs3 }
                    cases okC
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨st3, sb3,
                            ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hWf3, hm3⟩
                    · sym =>
                        fsteps_nogrp
                        tactic =>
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
    rat_div_nonneg R.E_cyc_nonneg (by have := R.q_blk_bounds.2; grind)
  refine ⟨hStart.1, hStart.2.1, sβ0, hsβ0, ?_⟩
  rw [ratPow_zero]; grind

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
    Rat.le_trans (R.hX i j) (Rat.le_trans R.hNoOverflow.1 (pow2Z_le_of_le (by omega)))
  have hcn2 := hCn2.2 hX200
  have hgfrob := hGf R.M_X R.hMX R.hNoOverflow.1 R.hX
  have ⟨hq0, hq1⟩ := R.q_blk_bounds
  have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) k
  have hObjK : P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sk ≤
      P.unifiedObj βstar sStar + H0 + R.E_cyc / (1 - R.q_blk) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hqLe1 hH0nn; grind
  have hHeadK : Tier2Headroom R P.p P.effNg (fun j => f64ValRat (betaWs.getD j.val 0#64)) sk := by
    refine ⟨hBoxK, hsk, ?_⟩
    have hEffLe : (P.effNg : Rat) ≤ (P.p : Rat) := by
      apply Rat.natCast_le_natCast.mpr; unfold UnifiedProb.effNg
      have := P.hp.1; have := P.hng; split <;> omega
    have hvNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) R.hMw)
        (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
    have hEffVirt : (P.effNg : Rat) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ≤ R.E_virt := by
      unfold Tier2BlockRegime.E_virt; exact Rat.mul_le_mul_of_nonneg_right hEffLe hvNN
    grind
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

private theorem validatedProb_unique_t2 {ps : BwenProbStruct} {pb : ProbBufs} {P P' : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hVal' : ValidatedProb ps pb P') : P' = P := by
  have hn : P'.n = P.n := hVal'.1.symm.trans hVal.1
  have hp : P'.p = P.p := hVal'.2.1.symm.trans hVal.2.1
  have hng : P'.ng = P.ng := hVal'.2.2.1.symm.trans hVal.2.2.1
  refine unifiedProb_eq_of_fields hn hp hng ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
    exact congrArg (fun idx => f64ValRat (pb.xWs.getD idx 0#64))
      (congrArg (fun x => j.val * x + i.val) hn)
  · intro i
    have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).2
    have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, by omega⟩).2
    dsimp only at h1 h2; rw [← h1, ← h2]
  · intro j
    have h1 := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    have h2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.val, by omega⟩
    dsimp only at h1 h2
    exact ⟨h1.2.1.symm.trans h2.2.1, h1.2.2.2.1.symm.trans h2.2.2.2.1,
      h1.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.1,
      Option.some.inj (h1.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.1),
      Option.some.inj (h1.2.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2.2)⟩
  · intro k
    by_cases h0 : P.ng = 0
    · have h0' : P'.ng = 0 := hng.trans h0
      have hkLt : k.val < 2 := by
        have := k.isLt; simp only [h0', beq_self_eq_true, ↓reduceIte] at this; exact this
      rcases (show k.val = 0 ∨ k.val = 1 by omega) with hk0 | hk1
      · have hke1 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        rw [hke2, hke1, P'.hgPtr0, P.hgPtr0]
      · have hke1 : k = ⟨if P'.ng == 0 then 1 else P'.ng, Nat.lt_succ_self _⟩ :=
          Fin.ext (by simp [h0', hk1])
        have hke2 : (⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩ :
            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
            ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := Fin.ext (by simp [h0, hk1])
        rw [hke2, hke1, P'.hgPtrLast, P.hgPtrLast, hp]
    · have hpos : P.ng > 0 := by omega
      have hpos' : P'.ng > 0 := by omega
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').1 k
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).1
        ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (by rw [hng])⟩
      exact h1.symm.trans h2
  · intro g
    by_cases h0 : P.ng = 0
    · have h0' : P'.ng = 0 := hng.trans h0
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0').2.2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0).2.2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hpos : P.ng > 0 := by omega
      have hpos' : P'.ng > 0 := by omega
      have h1 := (hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos').2 g
      have h2 := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpos).2
        ⟨g.val, Nat.lt_of_lt_of_eq g.isLt (by rw [hng])⟩
      exact ⟨Option.some.inj (h1.1.symm.trans h2.1), h1.2.2.symm.trans h2.2.2⟩

private c0_subexpr! solveCorePostPreNormSubT2 from bwen_vsolv_solve_core_body at
  [to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 2, jnzF,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 1, jnzF, to_group 1, body 0,
   to_call "bwen_vsolv_precompute_norms", callSkip 1, to_jnz 1, jnzT]

set_option maxHeartbeats 400000 in
private theorem solve_core_post_prenorm_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hSafeStart : Γ.Has "bwen_vsolv_safeguarded_start" bwenVsolvSafeguardedStartTier2Spec)
    (hMonoBlk : Γ.Has "bwen_vsolv_monotone_block_cycle" bwenVsolvMonotoneBlockCycleTier2Spec)
    {probPtr cfgPtr stPtr maxIters checkEveryW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {cfg : BwenVsolvCfgStruct} {st st1 : BwenVsolvStateStruct} {sb1 : VsolvBufs}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hVal : ValidatedProb ps pb P)
    (_htolF : f64IsFinite cfg.tol = true) (_htolNN : 0 ≤ f64ValRat cfg.tol)
    (hmaxEffEq : maxIters.toNat = bwenVsolvMaxItersEff cfg)
    (hPtrs1 : VsolvPtrsEq st1 st) (hIt1Z : st1.iters = 0#64)
    (hWf1 : VsolvBufsWf P.n P.p P.ng st1 sb1)
    (hm1 : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R m1)
    (hCnh1 : ColNormHiOk P sb1.cnhWs)
    (hCn21 : ColNorm2AllOkT2 P sb1.cn2Ws)
    (hGf1 : GrpFrobAllOkT2 P sb1.gfrobWs)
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
      Q (ok, ()) m') :
    wp Γ Q X (solveCorePostPreNormSubT2 probPtr cfgPtr stPtr maxIters checkEveryW) m1 := by
  unfold solveCorePostPreNormSubT2
  have hmlV1 := fullMem_view.mp hm1
  sym =>
    fsteps_nogrp
    ftactic => {
  refine wp_join0
    (fun mS =>
      ∃ (stS : BwenVsolvStateStruct) (sbS : VsolvBufs),
        VsolvPtrsEq stS st ∧ stS.iters = 0#64 ∧
        sbS.cn2Ws = sb1.cn2Ws ∧ sbS.cnhWs = sb1.cnhWs ∧ sbS.gfrobWs = sb1.gfrobWs ∧
        VsolvBufsWf P.n P.p P.ng stS sbS ∧
        FullMem probPtr ps pb cfgPtr cfg stPtr stS sbS R mS ∧
        StartInfoT2 P cfg sbS.betaWs)
    (fun _ mS ⟨stS, sbS, hPtrsS, hItS, hCn2S, hCnhS, hGfS, hWfS, hmS, hStartS⟩ => ?_)
    (fun Jmain hJmain => ?_)
  rotate_left 1
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hwsNe : cfg.warmStart ≠ 0#32 := by assumption
          refine head_wp_call (vs := (probPtr, cfgPtr, stPtr, ())) rfl
            (hSafeStart (probPtr, cfgPtr, stPtr, ()) _ _ X
              ⟨ps, pb, P, cfg, st1, sb1, R, hm1, hVal, hWf1,
                fun okS stS sbS mS p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 hItS
                    _ hCn2S hCnhS hGfS _ _ hWfS hmS hT hF => ?_⟩)
          have hPtrsS : VsolvPtrsEq stS st :=
            vsolvPtrsEq_trans ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ hPtrs1
          cases okS
          · sym =>
              fsteps_nogrp
              tactic =>
                have ⟨hS1, hS2⟩ := hF rfl
                exact ⟨stS, sbS, hPtrsS, hItS.trans hIt1Z, hCn2S, hCnhS, hGfS, hWfS, hmS,
                  ⟨hWfS.1, hS1, hS2, fun h0 => absurd h0 hwsNe⟩⟩
          · sym =>
              fsteps_nogrp
              tactic =>
                obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hT rfl
                exact hQP true stS sbS mS hPtrsS hWfS hmS
                  (fun _ => ⟨h1, h2, fun _ => hCnhS ▸ hCnh1, h3, h4, h5, hw⟩)
                  (fun _ => ⟨tier1SolveConverges_of_cert_t2 hVal hw,
                    tier2SolveConverges_of_cert hw⟩)
      · ftactic =>
          have hwsEq : cfg.warmStart = 0#32 := by assumption
          have hbAll : ∀ k : Fin P.p, sb1.betaWs.getD k.val 0#64 =
              ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) :=
            fun k => hColdB hwsEq k
          have hStartCold : StartInfoT2 P cfg sb1.betaWs :=
            ⟨hWf1.1, tier1StartOk_of_zeroClamp hVal hbAll, tier2StartOk_of_zeroClamp hVal hbAll,
              fun _ => funext fun k => by
                rw [hbAll k]; exact (ivClamp0_valRat_eq_unifiedZeroClamp hVal k).2⟩
          refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, ())) rfl
            (hRefr _ _ _ X (mk_refresh_spec hVal hWf1 hm1 fun rWs3 m3 hWf3 hm3 => ?_))
          let sb3 : VsolvBufs := { sb1 with rWs := rWs3 }
          have hm3V := fullMem_view.mp hm3
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (probPtr, st1.pBeta, st1.pR, st1.pTheta, stPtr, ())) rfl
                (hRescale _ _ _ X (mk_rescale_spec hVal hWf3 hm3
                  fun okR thWs4 cert4 m4 hWf4 hm4 => ?_))
              let st4 : BwenVsolvStateStruct := { st1 with cert := cert4 }
              let sb4 : VsolvBufs := { sb3 with thetaWs := thWs4 }
              cases okR
              · sym =>
                  fsteps_nogrp
                  tactic => exact ⟨st4, sb4, hPtrs1, hIt1Z, rfl, rfl, rfl, hWf4, hm4, hStartCold⟩
              have hm4V := fullMem_view.mp hm4
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call
                    (vs := (probPtr, st1.pBeta, st1.pTheta, cfg.tol, st1.pWork2n, stPtr, ())) rfl
                    (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWf4 hm4
                      fun okC w2n5 cert5 m5 hWf5 hm5 hokC => ?_))
                  let st5 : BwenVsolvStateStruct := { st4 with cert := cert5 }
                  let sb5 : VsolvBufs := { sb4 with w2nWs := w2n5 }
                  cases okC
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        exact ⟨st5, sb5, hPtrs1, hIt1Z, rfl, rfl, rfl, hWf5, hm5, hStartCold⟩
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC rfl
                        exact hQP true st5 sb5 m5 hPtrs1 hWf5 hm5
                          (fun _ => ⟨h1, h2, fun _ => hCnh1, h3, h4, h5, hw⟩)
                          (fun _ => ⟨tier1SolveConverges_of_cert_t2 hVal hw,
                            tier2SolveConverges_of_cert hw⟩)
  -- Main `while (st->iters < max_iters)` loop + post-loop!
  let K := bwenVsolvMaxItersEff cfg
  have hT1Init : Tier1LoopInv P cfg.tol K 0 sbS.betaWs :=
    tier1LoopInv_zero hStartS.2.1
  have hT2Init : Tier2LoopInv P cfg.tol K 0 sbS.betaWs :=
    tier2LoopInv_init hStartS.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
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
      · sym =>
          fsteps_nogrp
          tactic =>
            have h0 : stS.iters.toNat = 0 := by rw [hItS]; rfl
            exact hJw K (0#64, ()) mS
              ⟨stS, sbS, hPtrsS, by omega, by omega, hCn2S, hCnhS, hGfS, hWfS, hmS,
                h0.symm ▸ hT1Init, h0.symm ▸ hT2Init⟩
      have hmLV := fullMem_view.mp hmL
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hItLt : stL.iters.toNat < K := by
              have : stL.iters.toNat < maxIters.toNat := by assumption
              omega
            refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
              (hMonoBlk _ _ _ X ⟨ps, pb, P, stL, sbL, BwenVsolvCfgMem cfgPtr cfg ⋆ R,
                sep_cast hmL (by unfold FullMem; ac_rfl), hVal, hWfL,
                fun md sbL1 mL1 _ _ hCn2_1 hCnh_1 hGf_1 _ _ _ hWfL1 hmL1 hT1C hT2C => ?_⟩)
            have hmL1' : FullMem probPtr ps pb cfgPtr cfg stPtr stL sbL1 R mL1 :=
              sep_cast hmL1 (by unfold FullMem; ac_rfl)
            have hInv1' : Tier1LoopInv P cfg.tol K (stL.iters.toNat + 1) sbL1.betaWs :=
              tier1LoopInv_step hCn21.1 hInv1L (hCn2L ▸ hT1C)
            have hInv2' : Tier2LoopInv P cfg.tol K (stL.iters.toNat + 1) sbL1.betaWs :=
              tier2LoopInv_step hCn21 hGf1 hInv2L (hCn2L ▸ hGfL ▸ hT2C)
            have hmL1V := fullMem_view.mp hmL1'
            let stL1 : BwenVsolvStateStruct := { stL with iters := stL.iters + 1#64 }
            have hItAdd : stL1.iters.toNat = stL.iters.toNat + 1 :=
              bv64_add1_toNat stL.iters (by have := maxIters.isLt; omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_bind_mem_fresh
                  (P := FullMem probPtr ps pb cfgPtr cfg stPtr stL1 sbL1 R)
                  (by apply fullMem_view.mpr; dsimp only [stL1]; framecalc)
                  fun mL1' hmL1'' => ?_
                have hWfL1' : VsolvBufsWf P.n P.p P.ng stL1 sbL1 := hWfL1
                refine wp_join_group (ts := [i64])
                  (fun _ mN =>
                    ∃ (stN : BwenVsolvStateStruct) (sbN : VsolvBufs),
                      VsolvPtrsEq stN st ∧ stN.iters = stL1.iters ∧
                      sbN.betaWs = sbL1.betaWs ∧ sbN.cn2Ws = sb1.cn2Ws ∧
                      sbN.cnhWs = sb1.cnhWs ∧ sbN.gfrobWs = sb1.gfrobWs ∧
                      VsolvBufsWf P.n P.p P.ng stN sbN ∧
                      FullMem probPtr ps pb cfgPtr cfg stPtr stN sbN R mN)
                  (fun _ (scN, ()) mN
                    ⟨stN, sbN, hPtrsN, hItN, hBN, hCn2N, hCnhN, hGfN, hWfN, hmN⟩ => ?_)
                  (fun Jnx hJnx => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ihW (K - stN.iters.toNat) (scN, ()) mN
                        (by rw [hItN, hItAdd]; omega)
                        ⟨stN, sbN, hPtrsN, by rw [hItN, hItAdd]; omega, rfl,
                          hCn2N, hCnhN, hGfN, hWfN, hmN,
                          hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv1'),
                          hItN ▸ hBN ▸ (hItAdd.symm ▸ hInv2')⟩
                refine wp_join0_same_unit (fun _ => ?_) (fun Jck hJck => ?_)
                rotate_left 1
                · sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | exact hJck
                      | exact ⟨stL1, sbL1, hPtrsL, rfl, rfl,
                          hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hGf_1.trans hGfL,
                          hWfL1', hmL1''⟩
                have hmL1'V := fullMem_view.mp hmL1''
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (probPtr, stL1.pBeta, stL1.pR, ())) rfl
                      (hRefr _ _ _ X (mk_refresh_spec hVal hWfL1' hmL1''
                        fun rWsC mC hWfC hmC => ?_))
                    let sbC1 : VsolvBufs := { sbL1 with rWs := rWsC }
                    have hmCV := fullMem_view.mp hmC
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call
                          (vs := (probPtr, stL1.pBeta, stL1.pR, stL1.pTheta, stPtr, ())) rfl
                          (hRescale _ _ _ X (mk_rescale_spec hVal hWfC hmC
                            fun okR thWsC certC mC2 hWfC2 hmC2 => ?_))
                        let stC2 : BwenVsolvStateStruct := { stL1 with cert := certC }
                        let sbC2 : VsolvBufs := { sbC1 with thetaWs := thWsC }
                        cases okR
                        · sym =>
                            fsteps_nogrp
                            tactic =>
                              exact ⟨stC2, sbC2, hPtrsL, rfl, rfl,
                                hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hGf_1.trans hGfL,
                                hWfC2, hmC2⟩
                        have hmC2V := fullMem_view.mp hmC2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call
                              (vs := (probPtr, stL1.pBeta, stL1.pTheta, cfg.tol,
                                stL1.pWork2n, stPtr, ())) rfl
                              (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfC2 hmC2
                                fun okC w2nC certC3 mC3 hWfC3 hmC3 hokC => ?_))
                            let stC3 : BwenVsolvStateStruct := { stC2 with cert := certC3 }
                            let sbC3 : VsolvBufs := { sbC2 with w2nWs := w2nC }
                            cases okC
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  exact ⟨stC3, sbC3, hPtrsL, rfl, rfl,
                                    hCn2_1.trans hCn2L, hCnh_1.trans hCnhL, hGf_1.trans hGfL,
                                    hWfC3, hmC3⟩
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC rfl
                                  exact hQP true stC3 sbC3 mC3 hPtrsL hWfC3 hmC3
                                    (fun _ => ⟨h1, h2, fun _ => (hCnh_1.trans hCnhL) ▸ hCnh1,
                                      h3, h4, h5, hw⟩)
                                    (fun _ => ⟨tier1SolveConverges_of_cert_t2 hVal hw,
                                      tier2SolveConverges_of_cert hw⟩)
        · ftactic =>
            have hItEq : stL.iters.toNat = K := by
              have hnot : ¬(stL.iters.toNat < maxIters.toNat) := by assumption
              omega
            have hGoal : Tier1SolveConverges P cfg.tol K sbL.betaWs ∧
                Tier2SolveConverges P cfg.tol K sbL.betaWs :=
              ⟨tier1LoopInv_exit (hItEq ▸ hInv1L), tier2LoopInv_exit (hItEq ▸ hInv2L)⟩
            refine head_wp_call (vs := (probPtr, stL.pBeta, stL.pR, ())) rfl
              (hRefr _ _ _ X (mk_refresh_spec hVal hWfL hmL fun rWsF mF1 hWfF1 hmF1 => ?_))
            let sbF1 : VsolvBufs := { sbL with rWs := rWsF }
            have hmF1V := fullMem_view.mp hmF1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call
                  (vs := (probPtr, stL.pBeta, stL.pR, stL.pTheta, stPtr, ())) rfl
                  (hRescale _ _ _ X (mk_rescale_spec hVal hWfF1 hmF1
                    fun okR thWsF certF mF2 hWfF2 hmF2 => ?_))
                let stF2 : BwenVsolvStateStruct := { stL with cert := certF }
                let sbF2 : VsolvBufs := { sbF1 with thetaWs := thWsF }
                cases okR
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      exact hQP false stF2 sbF2 mF2 hPtrsL hWfF2 hmF2
                        (fun h => nomatch h) (fun _ => hGoal)
                have hmF2V := fullMem_view.mp hmF2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call
                      (vs := (probPtr, stL.pBeta, stL.pTheta, cfg.tol,
                        stL.pWork2n, stPtr, ())) rfl
                      (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfF2 hmF2
                        fun okC w2nF certF3 mF3 hWfF3 hmF3 hokC => ?_))
                    let stF3 : BwenVsolvStateStruct := { stF2 with cert := certF3 }
                    let sbF3 : VsolvBufs := { sbF2 with w2nWs := w2nF }
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        refine hQP okC stF3 sbF3 mF3 hPtrsL hWfF3 hmF3
                          (fun hT => ?_) (fun _ => hGoal)
                        obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hokC hT
                        exact ⟨h1, h2, fun _ => hCnhL ▸ hCnh1, h3, h4, h5, hw⟩
    }

set_option maxHeartbeats 400000 in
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
  unfold Func.wp bwen_vsolv_solve_core_body
  refine wp_join0_same (cfgPtr = 0#64 ∨ ∀ P : UnifiedProb, ¬ValidatedProb ps pb P)
    (fun _ hbad1 => ?_) (fun Jbad1 hJbad1 => ?_)
  · let stErr : BwenVsolvStateStruct :=
      { st with cert := { st.cert with errCode := bwenErrBadProb } }
    refine wp_join0 (fun mErr => FullMem probPtr ps pb cfgPtr cfg stPtr stErr sb R mErr)
      (fun _ mErr hmErr => ?_) (fun Jret1 hJret1 => ?_)
    · sym =>
        fsteps_nogrp
        tactic =>
          refine hQ false stErr sb mErr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hWf hmErr
            (fun h => nomatch h) fun hne P hV => ?_
          rcases hbad1 with h0 | hno
          · exact absurd h0 hne
          · exact absurd hV (hno P)
    · have hmV := fullMem_view.mp hm
      sym =>
        fsteps_nogrp
        tactic => apply fullMem_view.mpr; dsimp only [stErr, bwenErrBadProb]; framecalc
  refine head_wp_call (vs := (probPtr, ())) rfl
    (hValidate (probPtr, ()) _ _ X ⟨fun h0 => absurd h0 hpNe, fun _ =>
      ⟨ps, pb, BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ R,
        sep_cast hm (by ac_rfl), hLens, fun okV hokV => ?_⟩⟩)
  cases okV
  · sym =>
      fsteps_nogrp
      tactic => right; intro P hV; have h := hokV.mpr ⟨P, hV⟩; cases h
  obtain ⟨P, hVal⟩ := hokV.mp rfl
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · ftactic =>
        have hcfgNe : cfgPtr ≠ 0#64 := by assumption
        refine wp_join0_same (f64IsFinite cfg.tol = false ∨ ¬(0 ≤ f64ValRat cfg.tol))
          (fun _ hbad => ?_) (fun Jbad2 hJbad2 => ?_)
        · have hmV := fullMem_view.mp hm
          let stErr : BwenVsolvStateStruct :=
            { st with cert := { st.cert with errCode := bwenErrBadProb } }
          sym =>
            fsteps_nogrp
            tactic =>
              refine hQP false stErr sb _ (vsolvPtrsEq_refl st) hWfP ?_
                (fun h => nomatch h) (fun _ => ⟨?_, ?_⟩)
              · apply fullMem_view.mpr; dsimp only [stErr, bwenErrBadProb]; framecalc
              · intro _ hf hnn; rcases hbad with h1 | h2
                · rw [h1] at hf; cases hf
                · exact absurd hnn h2
              · intro _ hf hnn; rcases hbad with h1 | h2
                · rw [h1] at hf; cases hf
                · exact absurd hnn h2
        have hmV := fullMem_view.mp hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              have htolF : f64IsFinite cfg.tol = true :=
                (f64IsFinite_iff_expMask cfg.tol).mpr (by assumption)
              have htolNN : 0 ≤ f64ValRat cfg.tol :=
                (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
              refine wp_join_same (ts := [i64])
                (fun (maxIters, ()) => maxIters.toNat = bwenVsolvMaxItersEff cfg)
                (fun _ (maxIters, ()) hMaxEq => ?_) (fun Jmi hJmi => ?_)
              rotate_left 1
              · sym =>
                  fsteps_nogrp
                  · tactic =>
                      unfold bwenVsolvMaxItersEff
                      have h0 : cfg.maxIters = 0#64 := by assumption
                      simp [h0]
                  · tactic =>
                      unfold bwenVsolvMaxItersEff
                      have hne : cfg.maxIters ≠ 0#64 := by assumption
                      simp [hne]
              refine wp_join_same_uncond (ts := [i64]) (fun _ (chkFreq, ()) => ?_)
                (fun Jcf hJcf => ?_)
              rotate_left 1
              · sym => fsteps_nogrp; all_goals tactic => exact hJcf _
              sym =>
                fsteps_nogrp
                ftactic =>
                  let st0 : BwenVsolvStateStruct := { st with iters := 0#64 }
                  have hWf0 : VsolvBufsWf P.n P.p P.ng st0 sb := hWfP
                  refine wp_bind_mem_fresh
                    (P := FullMem probPtr ps pb cfgPtr cfg stPtr st0 sb R)
                    (by apply fullMem_view.mpr; dsimp only [st0]; framecalc)
                    fun m0 hm0 => ?_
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
                    (fun Ji (j, ()) ml
                      ⟨hjLe, scrBs', betaWs', hscrL, hbetaL, hbetaEq, hml⟩ ihI => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        exact ⟨Nat.zero_le _, sb.scrBs, sb.betaWs, hWf0.2.2.1, hWf0.1,
                          fun _ _ h => by simp at h, hm0⟩
                  have hmlV := fullMem_view.mp hml
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat < P.p := by omega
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
                        · sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hj1 :=
                                  bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                                rw [hj1]; omega
                            · tactic =>
                                have hj1 :=
                                  bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                                exact ⟨by rw [hj1]; omega, scrBs'.set j.toNat 0#8, betaWs'',
                                  by simp [hscrL], hbL'',
                                  fun h0 k hk => hbEq'' h0 k (by rw [hj1] at hk; exact hk), hmA⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hC :=
                                hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                              have hloN := decodeLoBound_not_nan hC.2.2.2.2.2.2.1
                              have hhiN := decodeHiBound_not_nan hC.2.2.2.2.2.2.2
                              have hloG : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                                getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                              have hhiG : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                                getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                              have hloN' :
                                  ¬((9218868437227405312#64 : BitVec 64).toNat <
                                    (pb.loWs[j.toNat]'(by omega) &&&
                                      9223372036854775807#64).toNat) :=
                                hloG ▸ hloN
                              have hhiN' :
                                  ¬((9218868437227405312#64 : BitVec 64).toNat <
                                    (pb.hiWs[j.toNat]'(by omega) &&&
                                      9223372036854775807#64).toNat) :=
                                hhiG ▸ hhiN
                              refine wp_join_same (ts := [f64])
                                (fun (v, ()) => v = ivClamp0 (pb.loWs.getD j.toNat 0#64)
                                  (pb.hiWs.getD j.toNat 0#64))
                                (fun _ (v, ()) hv => ?_) (fun Jcl hJcl => ?_)
                              · sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    have hidx : (j * 8#64).toNat / 8 = j.toNat :=
                                      bv64_mul8_div8 j (by unfold bwenMaxDim at hPpMax; omega)
                                    refine ⟨betaWs'.set j.toNat v, by simp [hbetaL],
                                      fun h0 k hk => ?_, ?_⟩
                                    · by_cases hkj : k.val = j.toNat
                                      · rw [hkj, getD_set_self betaWs' j.toNat v 0#64 (by omega),
                                          hv]
                                      · rw [getD_set_ne betaWs' j.toNat k.val v 0#64 (by omega)]
                                        exact hbetaEq h0 k (by omega)
                                    · apply fullMem_view.mpr; rw [← hidx]; framecalc
                              · refine wp_join0_same False (fun _ hF => False.elim hF)
                                  (fun Jnan hJnan => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hltT : fcmpLeaf .lt .d 0#64
                                          (pb.loWs.getD j.toNat 0#64) = true := by
                                        rw [← hloG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltT]; simp only [↓reduceIte]
                                      exact hloG
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d 0#64
                                          (pb.loWs.getD j.toNat 0#64) = false := by
                                        rw [← hloG]; exact (by assumption)
                                      have hgtT : fcmpLeaf .gt .d 0#64
                                          (pb.hiWs.getD j.toNat 0#64) = true := by
                                        rw [← hhiG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltF, hgtT]
                                      simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
                                  · tactic =>
                                      have hltF : fcmpLeaf .lt .d 0#64
                                          (pb.loWs.getD j.toNat 0#64) = false := by
                                        rw [← hloG]; exact (by assumption)
                                      have hgtF : fcmpLeaf .gt .d 0#64
                                          (pb.hiWs.getD j.toNat 0#64) = false := by
                                        rw [← hhiG]; exact (by assumption)
                                      dsimp only [ivClamp0]; rw [hltF, hgtF]; rfl
                          · tactic =>
                              refine ⟨betaWs', hbetaL, fun h0 => absurd h0 (by assumption), ?_⟩
                              apply fullMem_view.mpr; framecalc
                    · ftactic =>
                        let sbInit : VsolvBufs := { sb with scrBs := scrBs', betaWs := betaWs' }
                        have hWfInit : VsolvBufsWf P.n P.p P.ng st0 sbInit :=
                          ⟨hbetaL, hWf0.2.1, hscrL, hWf0.2.2.2⟩
                        refine wp_join0
                          (fun mP =>
                            ∃ (stP : BwenVsolvStateStruct) (sbP : VsolvBufs),
                              VsolvPtrsEq stP st ∧ stP.iters = 0#64 ∧
                              sbP.betaWs = betaWs' ∧ sbP.scrBs = scrBs' ∧
                              VsolvBufsWf P.n P.p P.ng stP sbP ∧
                              FullMem probPtr ps pb cfgPtr cfg stPtr stP sbP R mP)
                          (fun _ mP ⟨stP, sbP, hPtrsP, hItPZ, hBwsP, hScrP, hWfP2, hmP⟩ => ?_)
                          (fun Jpre hJpre => ?_)
                        rotate_left 1
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hws2 : cfg.warmStart = 2#32 := by assumption
                                refine head_wp_call
                                  (vs := (probPtr, st0.pBeta, st0.pTheta, cfg.tol,
                                    st0.pWork2n, stPtr, ())) rfl
                                  (hCheckVal _ _ _ X (mk_checkVal_spec hVal hWfInit hml
                                    fun okC w2nC certC mC hWfC hmC hOkC => ?_))
                                let stC : BwenVsolvStateStruct := { st0 with cert := certC }
                                let sbC : VsolvBufs := { sbInit with w2nWs := w2nC }
                                cases okC
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      exact ⟨stC, sbC, vsolvPtrsEq_refl st,
                                        rfl, rfl, rfl, hWfC, hmC⟩
                                · sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      obtain ⟨h1, h2, h3, h4, h5, hw⟩ := hOkC rfl
                                      exact hQP true stC sbC mC (vsolvPtrsEq_refl st) hWfC hmC
                                        (fun _ => ⟨h1, h2, fun hne => by
                                          rcases hne with hne | hne
                                          · exact absurd hws2 hne
                                          · exact absurd rfl hne, h3, h4, h5, hw⟩)
                                        (fun _ => ⟨tier1SolveConverges_of_cert_t2 hVal hw,
                                          tier2SolveConverges_of_cert hw⟩)
                            · tactic =>
                                exact ⟨st0, sbInit, vsolvPtrsEq_refl st,
                                  rfl, rfl, rfl, hWfInit, hml⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                              (hPreNorm _ _ _ X
                                ⟨ps, pb, P, stP, sbP, BwenVsolvCfgMem cfgPtr cfg ⋆ R,
                                  sep_cast hmP (by unfold FullMem; ac_rfl), hVal, hWfP2,
                                  fun okPre st1 sb1 m1 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 hIt1
                                      _ _ _ _ hB1 _ _ _ _ _ _ _ hWf1 hm1 hCompPre hSoundPre => ?_⟩)
                            have hPtrs1 : VsolvPtrsEq st1 st :=
                              vsolvPtrsEq_trans
                                ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ hPtrsP
                            have hm1F : FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R m1 :=
                              sep_cast hm1 (by unfold FullMem; ac_rfl)
                            cases okPre
                            · have hm1V := fullMem_view.mp hm1F
                              let stErr : BwenVsolvStateStruct :=
                                { st1 with
                                  cert := { st1.cert with errCode := bwenErrPrimalNonfin } }
                              have hNotX :
                                  ¬∀ (i : Fin P.n) (j : Fin P.p), (P.X i j).abs ≤ pow2Z 200 :=
                                fun hX => by have hT := hCompPre hX; cases hT
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine hQP false stErr sb1 _ hPtrs1 hWf1 ?_ (fun h => nomatch h)
                                    (fun _ => ⟨?_, ?_⟩)
                                  · apply fullMem_view.mpr
                                    dsimp only [stErr, bwenErrPrimalNonfin]; framecalc
                                  · intro _ _ _ _ loV hiV hlo hhi hcurv Reg
                                    exfalso; apply hNotX; intro i j
                                    exact Rat.le_trans (Reg.hX i j)
                                      (Rat.le_trans Reg.hNoOverflow.1 (pow2Z_le_of_le (by omega)))
                                  · intro _ _ _ _ Reg
                                    exfalso; apply hNotX; intro i j
                                    exact Rat.le_trans (Reg.hX i j)
                                      (Rat.le_trans Reg.hNoOverflow.1 (pow2Z_le_of_le (by omega)))
                            obtain ⟨hCnh1, hCn2A, hCn2T2, hGf1⟩ := hSoundPre rfl
                            have hIt1Z : st1.iters = 0#64 := hIt1.trans hItPZ
                            have hCold1 : cfg.warmStart = 0#32 → ∀ k : Fin P.p,
                                sb1.betaWs.getD k.val 0#64 =
                                  ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) := by
                              intro h0 k; rw [hB1, hBwsP]; exact hbetaEq h0 k (by omega)
                            refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
                            fsplit_wp (solve_core_post_prenorm_tier2_wp hRescale hCheckVal hRefr
                              hSafeStart hMonoBlk hVal htolF htolNN hMaxEq hPtrs1 hIt1Z hWf1 hm1F
                              hCnh1 ⟨hCn2A, hCn2T2⟩ hGf1 hCold1 hQP)
          · tactic =>
              have htolF : f64IsFinite cfg.tol = true :=
                (f64IsFinite_iff_expMask cfg.tol).mpr (by assumption)
              right; intro hnn
              have hge := (fcmpLeaf_ge_zero_iff htolF).mpr hnn
              have hne : fcmpLeaf .ge .d cfg.tol 0#64 = false := by assumption
              rw [hge] at hne; cases hne
          · tactic =>
              left
              by_cases hf : f64IsFinite cfg.tol = true
              · exact absurd (by assumption) ((f64IsFinite_iff_expMask cfg.tol).mp hf)
              · exact Bool.eq_false_iff.mpr hf

#assert_std3 bwen_vsolv_solve_core_tier2_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SolveCore
