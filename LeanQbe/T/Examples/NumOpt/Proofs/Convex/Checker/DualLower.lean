/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `NumOpt.Proofs.Checker.DualLower`: FrameCalc WP Proof for `bwen_dual_lower` (`<= std3`)

Verifies `bwen_dual_lower` against `bwenDualLowerSpec`:
1. Loop 1 (`while (i < n)`): certifies finiteness of `theta[0..n)`.
2. Calls `iv_dot_f64(prob->y, theta, n, &out->tmp_lo, &out->tmp_hi)` and
   `iv_norm2_sq_f64(theta, n, &out->tmp_lo, &out->tmp_hi)` to bracket `⟨y, θ⟩ - ½‖θ‖₂²`.
3. Loop 2 (`while (g < effNg)`): sums `bwen_group_conj_hi` over all blocks `g < effNg` via
   `f64_add_hi` and produces the per-block witness `C : Fin P.effNg → Rat`.
4. Subtracts `omega_star_hi` from `dual_fit_lo` via `f64_sub_lo` and stores `out->D_lo`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp),
    array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆
        (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [show p + 32#64 + 8#64 = p + 40#64 by wnf_omega, sep_emp]
  fperm

private def setErrDlo (s : BwenCertOutStruct) (e d : BitVec 64) : BwenCertOutStruct :=
  { s with D_lo := d, errCode := e }

private def setDlo (s : BwenCertOutStruct) (d : BitVec 64) : BwenCertOutStruct :=
  { s with D_lo := d }

private theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i)
    {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq
  unfold dot
  exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

/-- `bwen_dual_lower` satisfies `bwenDualLowerSpec`. -/
public theorem bwen_dual_lower_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hGrpConj : Γ.Has "bwen_group_conj_hi" bwenGroupConjHiSpec) :
    ∀ xs m Q X, bwenDualLowerSpec xs m Q X → Func.wp Γ bwen_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, thetaWs, out0, R, hm, hVal, hbetaL, hthetaL, hQ⟩
  unfold Func.wp bwen_dual_lower_body
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hPnMax; omega
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hPngLe : P.ng ≤ P.p := P.hng
  have hEffNgLe : P.effNg ≤ bwenMaxDim := by
    unfold UnifiedProb.effNg; have := P.hp.1; split <;> omega
  have hEffNg58 : P.effNg < 2 ^ 58 := by unfold bwenMaxDim at hEffNgLe; omega
  have hthetaLn : thetaWs.length = ps.n.toNat := by omega
  have hYLen : pb.yWs.length = P.n := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧ f64ValRat (pb.yWs.getD i.val 0#64) = P.y i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  let Rprob : Mem 64 → Prop :=
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws)
  let Rbeta : Mem 64 → Prop :=
    if betaPtr = 0#64 then emp else array64 betaPtr betaWs
  have hProbEq : ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
          outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
        (Rprob ⋆ Rbeta ⋆ R)) m0 := by
    intro outS m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
    dsimp only [Rprob, Rbeta]
    constructor <;> intro h <;> exact sep_cast h (by fperm)
  have hm0 := (hProbEq out0 mem).mp hm
  clear hm
  have hRetErr : ∀ (outS : BwenCertOutStruct) (e d : BitVec 64) (m0 : Mem 64),
      outS.P_hi = out0.P_hi → outS.gap_hi = out0.gap_hi → outS.rad_hi = out0.rad_hi →
      outS.certified = out0.certified → outS.screenedCount = out0.screenedCount →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [d, outS.P_hi, outS.gap_hi, outS.rad_hi,
          outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, e] ⋆
        (Rprob ⋆ Rbeta ⋆ R)) m0 →
      Q (false, ()) m0 := by
    intro outS e d m0 hp hg hr hc hs hmErr
    exact hQ false (setErrDlo outS e d) m0 ⟨hp, hg, hr, hc, hs,
      (hProbEq (setErrDlo outS e d) m0).mpr hmErr⟩ (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: verify finiteness of `theta[0..n)`
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ P.n ∧
          ∀ k : Fin P.n, k.val < i.toNat → f64IsFinite (thetaWs.getD k.val 0#64) = true)
        (fun (i, ()) => P.n - i.toNat)
        (fun Jt hJt => ?_) (fun Jt (i, ()) hinvT ihT => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hinvT with ⟨hiLe, htf⟩
        sym =>
          fsteps_nogrp
          · -- Measure decrease `P.n - (i + 1) < P.n - i`
            tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              rw [hi1]; omega
          · -- Invariant preservation
            tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
              rw [hi1] at hk
              by_cases hki : k.val = i.toNat
              · have hge : thetaWs[i.toNat]'(by omega) = thetaWs.getD k.val 0#64 :=
                  getElem_eq_getD thetaWs 0#64 (by omega) hki.symm
                rw [← hge]
                exact (f64IsFinite_iff_expMask _).mpr (by assumption)
              · exact htf k (by omega)
          · -- Non-finite `theta[i]` -> fail closed
            tactic =>
              refine hRetErr out0 bwenErrDualNonfin ivNInfBits _ rfl rfl rfl rfl rfl ?_
              dsimp only [bwenErrDualNonfin, ivNInfBits]
              framecalc
          · -- Exit Loop 1 (`i = n`)
            ftactic =>
              have hThetaFin : ∀ k : Fin P.n, f64IsFinite (thetaWs.getD k.val 0#64) = true :=
                fun k => htf k (by omega)
              have hmDot :
                  (cell64 (outPtr + 32#64) out0.tmp_lo ⋆
                   cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                   (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R)) mem := by
                have hm := (hProbEq out0 mem).mpr hm0
                rw [bwenCertOutMem_split_tmp] at hm
                exact sep_cast hm (by fperm)
              have hYT : ∀ mR,
                  (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R) mR →
                  (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧
                  (∃ Rb, (array64 thetaPtr thetaWs ⋆ Rb) mR) := by
                intro mR hmR
                refine ⟨?_, ⟨ProbMem probPtr ps pb ⋆ Rbeta ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R,
                  sep_cast hmR (by fperm)⟩⟩
                unfold ProbMem at hmR
                exact ⟨BwenProbMem probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    (if ps.nGroups = 0#64 then emp
                     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                          array64 ps.pGroupW pb.gWws) ⋆
                    Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                    (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi] ⋆
                     array64 (outPtr + 48#64)
                       [out0.certified, out0.screenedCount, out0.errCode]) ⋆ R,
                  sep_cast hmR (by fperm)⟩
              refine head_wp_call
                (vs := (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                  ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, hmDot, hYT,
                    by omega, by omega, by unfold bwenMaxDim at hPnMax; omega,
                    fun okDot lo1 hi1 m1 hm1 hokDot => ?_⟩)
              let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
              have hm1Exp := (hProbEq out1 m1).mp (by
                rw [bwenCertOutMem_split_tmp]
                exact sep_cast hm1 (by fperm))
              clear hm1
              cases okDot
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    refine hRetErr out1 bwenErrDualNonfin ivNInfBits _ rfl rfl rfl rfl rfl ?_
                    dsimp only [bwenErrDualNonfin, ivNInfBits]
                    framecalc
              obtain ⟨hlo1F, _, _, hytLe, _⟩ := hokDot rfl
              rw [dot_eq_prob_y (fun i => (hYVal i).2) hPn] at hytLe
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hmNorm :
                      (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                       cell64 (outPtr + 40#64) out1.tmp_hi ⋆
                       array64 thetaPtr thetaWs ⋆
                       (ProbMem probPtr ps pb ⋆ Rbeta ⋆
                        (array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi] ⋆
                         array64 (outPtr + 48#64)
                           [out1.certified, out1.screenedCount, out1.errCode]) ⋆ R)) m1 := by
                    have hm1' := (hProbEq out1 m1).mpr hm1Exp
                    rw [bwenCertOutMem_split_tmp] at hm1'
                    exact sep_cast hm1' (by fperm)
                  refine head_wp_call
                    (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                    (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                      ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, hmNorm,
                        by omega, by unfold bwenMaxDim at hPnMax; omega,
                        fun okNorm lo2 hi2 m2 hm2 hokNorm => ?_⟩)
                  let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
                  have hm2Exp := (hProbEq out2 m2).mp (by
                    rw [bwenCertOutMem_split_tmp]
                    exact sep_cast hm2 (by fperm))
                  clear hm2
                  cases okNorm
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        refine hRetErr out2 bwenErrDualNonfin ivNInfBits _ rfl rfl rfl rfl rfl ?_
                        dsimp only [bwenErrDualNonfin, ivNInfBits]
                        framecalc
                  obtain ⟨_, hhi2F, _, _, _, httGe⟩ := hokNorm rfl
                  rw [normSq_congr_dim hPn thetaWs] at httGe
                  sym =>
                    fsteps_nogrp
                    fcall hSqrtHi; rename_i tauHi hTauHi
                    fsteps_nogrp
                    fcall hMulHi; rename_i halfTt hHalfTt
                    fsteps_nogrp
                    fcall hSubLo; rename_i dualFitLo hDualFitLo
                    fsteps_nogrp
                    fstep
                    ftactic =>
                      have hJerr : J () m2 := by
                        apply hJ () m2
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            refine hRetErr out2 bwenErrDualNonfin ivNInfBits _
                              rfl rfl rfl rfl rfl ?_
                            dsimp only [bwenErrDualNonfin, ivNInfBits]
                            framecalc
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        -- both finite -> join block for `ng = bwen_eff_n_groups(prob)`
                        fstep
                        ftactic =>
                          have hDualFitF : f64IsFinite dualFitLo = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          have hTauF : f64IsFinite tauHi = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          obtain ⟨_, _, hTauNN, hTauSq0⟩ := hTauHi hTauF
                          have hTauSq : normSq θ ≤ ratSq (f64ValRat tauHi) :=
                            Rat.le_trans httGe hTauSq0
                          obtain ⟨_, hHalfF, hDualFitLe⟩ := hDualFitLo hDualFitF
                          obtain ⟨_, _, hHalfLe⟩ := hHalfTt hHalfF
                          have hHalfEq : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                            f64ValRat_half
                          rw [hHalfEq] at hHalfLe
                          have hDualFitBd :
                              f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ := by
                            have h1 : (1 / 2 : Rat) * normSq θ ≤ (1 / 2) * f64ValRat hi2 :=
                              Rat.mul_le_mul_of_nonneg_left httGe
                                (rat_div_nonneg (by decide) (by decide))
                            have h2 : f64ValRat lo1 ≤ dot P.y θ := hytLe
                            grind
                          have hJng : ∀ (ng : BitVec 64), ng.toNat = P.effNg → J (ng, ()) m2 := by
                            intro ng hngEq
                            apply hJ (ng, ()) m2
                            -- Loop 2: sum `bwen_group_conj_hi` over `g < ng`
                            refine wp_loop_inv (ts := [f64, i64])
                              (fun (omHi, g, ()) ml => g.toNat ≤ P.effNg ∧
                                f64IsFinite omHi = true ∧
                                ∃ (outL : BwenCertOutStruct) (C : Fin P.effNg → Rat),
                                  outL.P_hi = out0.P_hi ∧ outL.gap_hi = out0.gap_hi ∧
                                  outL.rad_hi = out0.rad_hi ∧ outL.certified = out0.certified ∧
                                  outL.screenedCount = out0.screenedCount ∧
                                  (ProbMem probPtr ps pb ⋆ Rbeta ⋆ array64 thetaPtr thetaWs ⋆
                                    BwenCertOutMem outPtr outL ⋆ R) ml ∧
                                  (∀ k : Fin P.effNg, k.val < g.toNat →
                                    P.BlockConjBound k (P.xtVec θ) (C k)) ∧
                                  finSum (fun k : Fin P.effNg =>
                                    if k.val < g.toNat then C k else 0) ≤ f64ValRat omHi)
                              (fun (_, g, ()) _ => P.effNg - g.toNat)
                              (fun Jg hJg => ?_)
                              (fun Jg (omHi, g, ()) ml hinvG ihG => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  refine ⟨Nat.zero_le _, f64IsFinite_zero, out2, fun _ => 0,
                                    rfl, rfl, rfl, rfl, rfl, (hProbEq out2 m2).mpr hm2Exp,
                                    fun _ h => by simp at h, ?_⟩
                                  rw [f64ValRat_zero',
                                    finSum_congr (g := fun _ => (0 : Rat))
                                      (fun _ => by split <;> rfl),
                                    finSum_zero]
                                  exact Rat.le_refl
                            · rcases hinvG with
                                ⟨hgLe, homF, outL, C, hp, hgE, hr, hcert, hs, hml, hCb, hSum⟩
                              have hmlExp := (hProbEq outL ml).mp hml
                              clear hml
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hgLt : g.toNat < P.effNg := by
                                      dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
                                    refine head_wp_call
                                      (vs := (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ())) rfl
                                      (hGrpConj (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ())
                                        ml _ X
                                        ⟨ps, pb, P, betaWs, thetaWs, outL, R,
                                          (hProbEq outL ml).mpr hmlExp, hVal,
                                          hbetaL, hthetaL, hThetaFin, hTauF, hTauNN, hTauSq, hgLt,
                                          fun ogHi outL' ml' hOutEq hOg => ?_⟩)
                                    rcases hOutEq with ⟨_, hp', hgE', hr', hc', hs', _, hml'⟩
                                    have hml'Exp := (hProbEq outL' ml').mp hml'
                                    clear hml'
                                    sym =>
                                      fsteps_nogrp
                                      · fcall hAddHi; rename_i omHi' hAdd
                                        fsteps_nogrp
                                        · tactic =>
                                            have hg1 := bv64_add1_toNat g
                                              (by unfold bwenMaxDim at hEffNgLe; omega)
                                            rw [hg1]; omega
                                        · tactic =>
                                            have hg1 := bv64_add1_toNat g
                                              (by unfold bwenMaxDim at hEffNgLe; omega)
                                            have hogF : f64IsFinite ogHi = true :=
                                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                                            have homF' : f64IsFinite omHi' = true :=
                                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                                            obtain ⟨_, _, hAddLe⟩ := hAdd homF'
                                            have hOgB := hOg hogF
                                            let C' : Fin P.effNg → Rat := fun k =>
                                              if k.val = g.toNat then f64ValRat ogHi else C k
                                            refine ⟨by rw [hg1]; omega, homF', outL', C',
                                              hp'.trans hp, hgE'.trans hgE, hr'.trans hr,
                                              hc'.trans hcert, hs'.trans hs,
                                              (hProbEq outL' ml').mpr hml'Exp, ?_, ?_⟩
                                            · intro k hk; rw [hg1] at hk
                                              dsimp only [C']
                                              by_cases hkg : k.val = g.toNat
                                              · simp only [hkg, ↓reduceIte]
                                                rw [show k = ⟨g.toNat, hgLt⟩ from Fin.ext hkg]
                                                exact hOgB
                                              · simp only [hkg, ↓reduceIte]
                                                exact hCb k (by omega)
                                            · have hstep : finSum (fun k : Fin P.effNg =>
                                                  if k.val < g.toNat + 1 then C' k else 0) =
                                                finSum (fun k : Fin P.effNg =>
                                                  if k.val < g.toNat then C k else 0) +
                                                  f64ValRat ogHi := by
                                                rw [← finSum_ite_eq ⟨g.toNat, hgLt⟩
                                                    (f64ValRat ogHi), ← finSum_add]
                                                refine finSum_congr fun k => ?_
                                                dsimp only [C']
                                                by_cases hkg : k = ⟨g.toNat, hgLt⟩
                                                · subst hkg; simp; grind
                                                · have hne : k.val ≠ g.toNat :=
                                                    fun h => hkg (Fin.ext h)
                                                  by_cases hlt : k.val < g.toNat
                                                  · simp [hlt, show k.val < g.toNat + 1 by omega,
                                                      hne, hkg]; grind
                                                  · simp [hlt, show ¬(k.val < g.toNat + 1) by omega,
                                                      hkg]; grind
                                              rw [hg1, hstep]; grind
                                        · tactic =>
                                            refine hRetErr outL' bwenErrDualNonfin ivNInfBits _
                                              (hp'.trans hp) (hgE'.trans hgE) (hr'.trans hr)
                                              (hc'.trans hcert) (hs'.trans hs) ?_
                                            dsimp only [bwenErrDualNonfin, ivNInfBits]
                                            framecalc
                                      · tactic =>
                                          refine hRetErr outL' bwenErrDualInfeas ivNInfBits _
                                            (hp'.trans hp) (hgE'.trans hgE) (hr'.trans hr)
                                            (hc'.trans hcert) (hs'.trans hs) ?_
                                          dsimp only [bwenErrDualInfeas, ivNInfBits]
                                          framecalc
                                · -- Exit Loop 2 (`g = effNg`)
                                  fcall hSubLo; rename_i dLo hDlo
                                  fsteps_nogrp
                                  · tactic =>
                                      have hDloF : f64IsFinite dLo = true :=
                                        (f64IsFinite_iff_expMask _).mpr (by assumption)
                                      obtain ⟨_, _, hSubLe⟩ := hDlo hDloF
                                      have hgEq : g.toNat = P.effNg := by
                                        dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
                                      have hfull : finSum (fun k : Fin P.effNg =>
                                          if k.val < g.toNat then C k else 0) = finSum C :=
                                        finSum_congr fun k => by
                                          simp [show k.val < g.toNat by omega]
                                      rw [hfull] at hSum
                                      refine hQ true (setDlo outL dLo) _
                                        ⟨hp, hgE, hr, hcert, hs,
                                          (hProbEq (setDlo outL dLo) _).mpr ?_⟩
                                        fun _ => ⟨hDloF, hThetaFin, C,
                                          by dsimp only [setDlo, θ] at hDualFitBd ⊢; grind,
                                          fun k => hCb k (by omega)⟩
                                      dsimp only [setDlo]
                                      framecalc
                                  · tactic =>
                                      refine hRetErr outL bwenErrDualNonfin ivNInfBits _
                                        hp hgE hr hcert hs ?_
                                      dsimp only [bwenErrDualNonfin, ivNInfBits]
                                      framecalc
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hP0 : P.ng = 0 := by
                                  rw [← hPng, show ps.nGroups = 0#64 by assumption]; rfl
                                simp [hP0]
                            · tactic =>
                                have hne : ps.nGroups ≠ 0#64 := by assumption
                                have hPne : P.ng ≠ 0 := fun h =>
                                  hne (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl))
                                simp [beq_false_of_ne hPne, hPng]

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.DualLower
