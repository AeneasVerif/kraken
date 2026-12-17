/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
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
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore.Kit (bv64_addr_idx
  eq_of_le_of_not_ult list_lt lt_pow64_sub1_of_lt_dim nat_sub_succ_lt store_array64_f64
  wp_full_ld_betaPrev wp_full_ld_cfg_tol wp_full_ld_hi wp_full_ld_lo wp_full_ld_prob
  wp_full_ld_st_f64 wp_full_ld_st_i64 wp_full_st_beta wp_full_st_betaPrev wp_jnz_f wp_jnz_split
  wp_jnz_t)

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
    (fun _ mJ ⟨st1, sb1, hKeep1, hWf1, hm1⟩ => ?_)
    (fun J hJ => ?_)
  · -- Post-if/else join body: Loop 1, primal_lower, primal_upper, optional rollback Loop 2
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
      · -- `j < p`: Loop 1 body
        have hjLt : j.toNat < P.p := hPp ▸ (decide_eq_true_iff.mp hLtB)
        have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
        have hloN := decodeLoBound_not_nan hC.2.2.2.2.2.2.1
        have hhiN := decodeHiBound_not_nan hC.2.2.2.2.2.2.2
        have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
        have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
        have hloG : pb.loWs[j.toNat]'hjLo = pb.loWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.loWs 0#64 hjLo rfl
        have hhiG : pb.hiWs[j.toNat]'hjHi = pb.hiWs.getD j.toNat 0#64 :=
          getElem_eq_getD pb.hiWs 0#64 hjHi rfl
        have hloN' :
            ¬((9218868437227405312#64 : BitVec 64).toNat <
              (pb.loWs[j.toNat]'hjLo &&& 9223372036854775807#64).toNat) := hloG ▸ hloN
        have hhiN' :
            ¬((9218868437227405312#64 : BitVec 64).toNat <
              (pb.hiWs[j.toNat]'hjHi &&& 9223372036854775807#64).toNat) := hhiG ▸ hhiN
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
          (fun _ (v, ()) hv => ?_)
          (fun Jcl hJcl => ?_)
        · -- Store `v` into `st1.pBetaPrev[j]` and step `j -> j + 1`
          fsteps_straight
          have hjPrev : j.toNat < prevWs.length := hprevL.symm ▸ hjLt
          refine wp_full_st_betaPrev j hml rfl hjPrev fun ml' hml' => ?_
          fsteps_straight
          have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
            bv64_add1_toNat j (lt_pow64_sub1_of_lt_dim hjLt hPpMax)
          refine ih1 (j + 1#64, ()) ml' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
            ⟨by rw [hj1]; exact hjLt,
            prevWs.set j.toNat v, (List.length_set).trans hprevL, fun k hk => ?_, hml'⟩
          rw [hj1] at hk
          by_cases hkj : k.val = j.toNat
          · rw [hkj, getD_set_self prevWs j.toNat v 0#64 hjPrev, hv]
          · rw [getD_set_ne prevWs j.toNat k.val v 0#64 hkj]
            exact hprevEq k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)
        · -- Entry of `iv_clamp(0.0, lo[j], hi[j])`
          refine wp_join0_same False (fun _ hFalse => False.elim hFalse) (fun Jnan hJnan => ?_)
          fsteps_straight
          refine wp_jnz_f (by decide) ?_
          fsteps_straight
          refine wp_jnz_f (decide_eq_false_iff_not.mpr hloN') ?_
          fsteps_straight
          refine wp_jnz_f (decide_eq_false_iff_not.mpr hhiN') ?_
          fsteps_straight
          refine wp_jnz_split (fun hltT => ?_) (fun hltF => ?_)
          · fsteps_straight
            apply hJcl
            have hltT' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = true := hloG ▸ hltT
            dsimp only [ivClamp0]; rw [hltT']; simp only [↓reduceIte]; exact hloG
          · fsteps_straight
            refine wp_jnz_split (fun hgtT => ?_) (fun hgtF => ?_)
            · fsteps_straight
              apply hJcl
              have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := hloG ▸ hltF
              have hgtT' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true := hhiG ▸ hgtT
              dsimp only [ivClamp0]; rw [hltF', hgtT']
              simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
            · fsteps_straight
              apply hJcl
              have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD j.toNat 0#64) = false := hloG ▸ hltF
              have hgtF' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD j.toNat 0#64) = false := hhiG ▸ hgtF
              dsimp only [ivClamp0]; rw [hltF', hgtF']; rfl
      · -- Loop 1 exit (`j = p`)
        have hjEq : j.toNat = P.p := eq_of_le_of_not_ult hPp hjLe hGeB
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
        let st4 : BwenVsolvStateStruct := { st1 with cert := cert3 }
        let sb4 : VsolvBufs := { sb3 with w2nWs := w2nWs3 }
        have hKeep4 : SafeKeep st4 sb4 := hKeep1
        fsteps_straight
        refine wp_join_group (ts := [i64])
          (fun _ mF => ∃ (stF : BwenVsolvStateStruct) (sbF : VsolvBufs),
            SafeKeep stF sbF ∧ VsolvBufsWf P.n P.p P.ng stF sbF ∧
            FullMem probPtr ps pb cfgPtr cfg stPtr stF sbF R mF ∧
            Tier1StartOk P sbF.betaWs)
          (fun _ _ mF ⟨stF, sbF, hKeepF, hWfF, hmF, hStartF⟩ => ?_)
          (fun Jret hJret => ?_)
        · fsteps_straight
          rcases hKeepF with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
            hit, hs1, hs2, hs3, hs4, hs5, hs6⟩
          exact hQ false stF sbF mF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hit
            hs1 hs2 hs3 hs4 hs5 hs6 hWfF hmF (fun h => nomatch h) (fun _ => hStartF)
        · refine wp_join0_same_unit (fun _ => ?_) (fun Jrb hJrb => ?_)
          · -- Rollback Loop 2 body
            fsteps_straight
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
            · fsteps_straight
              exact hJ2 (0#64, ()) m3 ⟨Nat.zero_le _, sb4.betaWs, hWf4.1,
                fun _ h => absurd h (Nat.not_lt_zero _), hm3⟩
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
                refine ih2 (j2 + 1#64, ()) ml2'
                  (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hlt2)
                  ⟨by rw [hj1]; exact hlt2,
                  betaWs'.set j2.toNat (prevWs[j2.toNat]'hjPrev2), (List.length_set).trans hbL',
                  fun k hk => ?_, hml2'⟩
                rw [hj1] at hk
                by_cases hkj : k.val = j2.toNat
                · rw [hkj, getD_set_self betaWs' j2.toNat _ 0#64 hjBeta2, hget]
                · rw [getD_set_ne betaWs' j2.toNat k.val _ 0#64 hkj]
                  exact hbEq k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)
              · have hj2Eq : j2.toNat = P.p := eq_of_le_of_not_ult hPp hj2Le hGe2B
                have hbAll : ∀ k : Fin P.p,
                    betaWs'.getD k.val 0#64 =
                      ivClamp0 (pb.loWs.getD k.val 0#64) (pb.hiWs.getD k.val 0#64) := fun k => by
                  rw [hbEq k (by rw [hj2Eq]; exact k.isLt), hprevAll k]
                fsteps_straight
                exact hJret (j2, ()) ml2 ⟨st4, { sb4 with betaWs := betaWs' }, hKeep4,
                  ⟨hbL', hWf4.2⟩, hml2, tier1StartOk_of_zeroClamp hVal hbAll⟩
          · -- Condition `!(iv_is_finite(P_lo_0) && ok_hi && st->cert.P_hi <= P_lo_0)`
            fsteps_straight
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
                      hPhiF hBetaFin hBox hPhiEx hLeB⟩
                · fsteps_straight; exact hJrb
            · fsteps_straight; exact hJrb
  · -- Entry (`if (rescale && check) { return true; }`)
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
    · refine wp_jnz_f rfl ?_
      fsteps_straight
      exact hJ m2 ⟨st2, sb2, ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hWf2, hm2⟩
    · refine wp_jnz_t rfl ?_
      fsteps_straight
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
      · refine wp_jnz_f rfl ?_
        fsteps_straight
        exact hJ m3 ⟨st3, sb3, ⟨vsolvPtrsEq_refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          hWf3, hm3⟩
      · refine wp_jnz_t rfl ?_
        fsteps_straight
        exact hQ true st3 sb3 m3
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl hWf3 hm3
          (fun _ => hokC rfl) (fun h => nomatch h)

#assert_std3 bwen_vsolv_safeguarded_start_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
