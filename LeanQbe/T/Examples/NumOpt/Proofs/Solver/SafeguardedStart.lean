/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Solver.CoreMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.SafeguardedStart`: WP Proof for `bwen_vsolv_safeguarded_start` (`<= std3`)

Verifies `bwen_vsolv_safeguarded_start` in `NumOpt.Proofs.Solver.VerifiedSolveCore`
(re-exported by `VerifiedSolveCore.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

set_option maxHeartbeats 400000 in
/-- `bwen_vsolv_safeguarded_start` satisfies `bwenVsolvSafeguardedStartSpec`. -/
public theorem bwen_vsolv_safeguarded_start_wp (Γ : Env)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec)
    (hRefr : Γ.Has "bwen_vsolv_refresh_residual" bwenVsolvRefreshResidualSpec)
    (hPrimLo : Γ.Has "bwen_vsolv_primal_lower" bwenVsolvPrimalLowerSpec) :
    ∀ xs m Q X, bwenVsolvSafeguardedStartSpec xs m Q X →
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
  -- Outer join after `if (cfg->warm_start == 2u) ... else ...`
  refine wp_join0
    (fun mJ => ∃ (st1 : BwenVsolvStateStruct) (sb1 : VsolvBufs),
      SafeKeep st1 sb1 ∧ VsolvBufsWf P.n P.p P.ng st1 sb1 ∧
      FullMem probPtr ps pb cfgPtr cfg stPtr st1 sb1 R mJ)
    (fun _ mJ ⟨st1, sb1, hKeep1, hWf1, hm1⟩ => ?_)
    (fun J hJ => ?_)
  · -- Post-if/else join body: Loop 1 (`beta_prev[j] = iv_clamp(0.0, lo[j], hi[j])`),
    -- `primal_lower`, `primal_upper`, and optional rollback Loop 2!
    have hm1V := fullMem_view.mp hm1
    sym =>
      fsteps_nogrp
      ftactic =>
        -- Loop 1: fill `st1.beta_prev[0..p)` with `ivClamp0 (lo[j]) (hi[j])`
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
            · -- `j < p`: step body of Loop 1 (with `iv_clamp` join!)
              ftactic =>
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
                -- `iv_clamp(0.0, lo[j], hi[j])` inlines into a 1-arg `[f64]` join!
                refine wp_join_same (ts := [f64])
                  (fun (v, ()) =>
                    v = ivClamp0 (pb.loWs.getD j.toNat 0#64) (pb.hiWs.getD j.toNat 0#64))
                  (fun _ (v, ()) hv => ?_)
                  (fun Jcl hJcl => ?_)
                · -- Store `v` into `st1.pBetaPrev[j]` and step `j -> j + 1`
                  sym =>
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
                        · apply fullMem_view.mpr
                          rw [← hidx]
                          framecalc
                · -- Entry of `iv_clamp(0.0, lo[j], hi[j])`: inner NaN join is unreachable (`False`)
                  refine wp_join0_same False
                    (fun _ hFalse => False.elim hFalse)
                    (fun Jnan hJnan => ?_)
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
            · -- Loop 1 exit (`j = p`)
              ftactic =>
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
                    -- Join for `return false` (carries live-out `j : i64`)
                    refine wp_join_group (ts := [i64])
                      (fun _ mF => ∃ (stF : BwenVsolvStateStruct) (sbF : VsolvBufs),
                        SafeKeep stF sbF ∧ VsolvBufsWf P.n P.p P.ng stF sbF ∧
                        FullMem probPtr ps pb cfgPtr cfg stPtr stF sbF R mF ∧
                        Tier1StartOk P sbF.betaWs)
                      (fun _ _ mF ⟨stF, sbF, hKeepF, hWfF, hmF, hStartF⟩ => ?_)
                      (fun Jret hJret => ?_)
                    · sym =>
                        fsteps_nogrp
                        tactic =>
                          rcases hKeepF with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
                            hit, hs1, hs2, hs3, hs4, hs5, hs6⟩
                          exact hQ false stF sbF mF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
                            hs1 hs2 hs3 hs4 hs5 hs6 hWfF hmF (fun h => nomatch h) (fun _ => hStartF)
                    · -- Inner join for rollback Loop 2 (`st->beta[j] = st->beta_prev[j]`)
                      have hm3V := fullMem_view.mp hm3
                      refine wp_join0_same_unit
                        (fun _ => ?_)
                        (fun Jrb hJrb => ?_)
                      · -- Rollback Loop 2 body
                        sym =>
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
                                      tier1StartOk_of_zeroClamp hVal hbAll⟩
                      · -- Condition `!(iv_is_finite(P_lo_0) && ok_hi && st->cert.P_hi <= P_lo_0)`
                        sym =>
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
                                   hPhiF hBetaFin hBox hPhiEx (by assumption)⟩)
  · -- Entry (`if (cfg->warm_start == 2u) ... else ...`)
    have hmV := fullMem_view.mp hm
    sym =>
      fsteps_nogrp
      · -- `cfg.warmStart == 2#32`
        ftactic =>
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
      · -- `cfg.warmStart ≠ 2#32`
        ftactic =>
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


#assert_std3 bwen_vsolv_safeguarded_start_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
