/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.CheckCert`: WP Proofs for Cert Verification & Work Sizing (`<= std3`)

Verifies the three certification entrypoint functions of `bwen_checker.h`:
1. `bwen_check_cert_validated_wp`: produces certified `UnifiedCertWitness`, explicit `thetaWs`
   finiteness & dual `C` witness, and `rad_hi` dual-sphere bound `2 * gap_hi ≤ rad_hi^2`.
2. `bwen_check_cert_wp`: validates `prob` via `bwen_validate_prob` and delegates to
   `bwen_check_cert_validated`.
3. `bwen_check_work_bytes_wp`: exact scratch sizing `64 + 104 + 72 + 24 * n`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-- `bwen_check_cert_validated` satisfies `bwenCheckCertValidatedSpec`, producing the full
`UnifiedCertWitness`, `rad_hi` dual-sphere inequality, and dual witness whenever it returns
`true`. -/
public theorem bwen_check_cert_validated_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerSpec) :
    ∀ xs m Q X, bwenCheckCertValidatedSpec xs m Q X →
      Func.wp Γ bwen_check_cert_validated_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, thetaWs, w2nWs, out0, R, hm, hVal, hbetaL, hthetaL, hw2nL, hQ⟩
  unfold Func.wp bwen_check_cert_validated_body
  have hmUnfold :
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
          out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) mem := hm
  clear hm
  sym =>
    fsteps
    · tactic =>
        refine hQ false w2nWs
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrBadBuf⟩ _ hw2nL ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivNInfBits, ivPInfBits,
          bwenErrBadBuf]
        framecalc
    · tactic =>
        refine hQ false w2nWs
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrBadBuf⟩ _ hw2nL ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivNInfBits, ivPInfBits,
          bwenErrBadBuf]
        framecalc
    · tactic =>
        refine hQ false w2nWs
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrBadBuf⟩ _ hw2nL ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivNInfBits, ivPInfBits,
          bwenErrBadBuf]
        framecalc
    · ftactic =>
        let outInit : BwenCertOutStruct :=
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrOk⟩
        refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
          (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) _ _ X
            ⟨ps, pb, P, betaWs, w2nWs, outInit, array64 thetaPtr thetaWs ⋆ R,
              ?_, hVal, hbetaL, hw2nL, fun okP w2nWs1 out1 m1 hw2n1 hm1 hokP => ?_⟩)
        · dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, outInit, ivNInfBits,
            ivPInfBits, bwenErrOk]
          framecalc
        · sym =>
            fsteps
            · ftactic =>
                have hbNe : betaPtr ≠ 0#64 := by assumption
                have hmDual : (ProbMem probPtr ps pb ⋆
                    (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                    array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out1 ⋆
                    (array64 work2nPtr w2nWs1 ⋆ R)) m1 := by
                  simp only [hbNe, ↓reduceIte]
                  exact sep_cast hm1 (by ac_rfl)
                refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, outPtr, ())) rfl
                  (hDual (probPtr, betaPtr, thetaPtr, outPtr, ()) m1 _ X
                    ⟨ps, pb, P, betaWs, thetaWs, out1, array64 work2nPtr w2nWs1 ⋆ R,
                      hmDual, hVal, fun _ => hbetaL, hthetaL,
                      fun okD out2 m2 hOutEqs hokD => ?_⟩)
                rcases hOutEqs with ⟨hp2, hg2, hr2, hc2, hs2, hm2⟩
                simp only [hbNe, ↓reduceIte] at hm2
                have hm2' : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                    array64 thetaPtr thetaWs ⋆ array64 work2nPtr w2nWs1 ⋆
                    array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi, out2.tmp_lo,
                      out2.tmp_hi, out2.certified, out2.screenedCount, out2.errCode] ⋆ R) m2 :=
                  sep_cast hm2 (by dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]; ac_rfl)
                sym =>
                  fsteps
                  · ftactic =>
                      refine head_wp_call (vs := (out2.P_hi, out2.D_lo, ())) rfl
                        (hSubHi (out2.P_hi, out2.D_lo, ()) m2 _ X fun gapHi hgapHi => ?_)
                      sym =>
                        fsteps
                        · ftactic =>
                            refine head_wp_call (vs := (0x4000000000000000#64, gapHi, ())) rfl
                              (hMulHi (0x4000000000000000#64, gapHi, ()) _ _ X
                                fun twoGap htwoGap => ?_)
                            sym =>
                              fsteps
                              ftactic =>
                                refine head_wp_call (vs := (twoGap, ())) rfl
                                  (hSqrtHi (twoGap, ()) _ _ X fun radHi hradHi => ?_)
                                sym =>
                                  fsteps
                                  · tactic =>
                                      have htolF : f64IsFinite tol = true :=
                                        (f64IsFinite_iff_expMask tol).mpr (by assumption)
                                      have htolNN : 0 ≤ f64ValRat tol :=
                                        (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                                      have hgapF : f64IsFinite gapHi = true :=
                                        (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
                                      have hgapNN : 0 ≤ f64ValRat gapHi :=
                                        (fcmpLeaf_ge_zero_iff hgapF).mp (by assumption)
                                      have hgapLeTol : f64ValRat gapHi ≤ f64ValRat tol :=
                                        (fcmpLeaf_eq_rat_le hgapF htolF).mp (by assumption)
                                      obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ :=
                                        hokP (by assumption)
                                      obtain ⟨hDloF, hThetaFin, C, hDloBd, hCb⟩ :=
                                        hokD (by assumption)
                                      obtain ⟨_, _, hSubBd⟩ := hgapHi hgapF
                                      have hRad : f64IsFinite radHi = true →
                                          0 ≤ f64ValRat radHi ∧
                                          2 * f64ValRat gapHi ≤ ratSq (f64ValRat radHi) := by
                                        intro hradF
                                        obtain ⟨htgF, _, hradNN, hsqLe⟩ := hradHi hradF
                                        obtain ⟨_, _, hmulLe⟩ := htwoGap htgF
                                        rw [f64ValRat_two] at hmulLe
                                        exact ⟨hradNN, Rat.le_trans hmulLe hsqLe⟩
                                      refine hQ true w2nWs1
                                        ⟨out2.D_lo, out2.P_hi, gapHi, radHi, out2.tmp_lo,
                                          out2.tmp_hi, 1#64, out2.screenedCount, bwenErrOk⟩
                                        _ hw2n1 ?_ fun _ =>
                                        ⟨rfl, rfl, hRad, hThetaFin, ⟨C, hDloBd, hCb⟩,
                                          hbetaL, htolF, htolNN, hDloF, hp2 ▸ hPhiF, hgapF,
                                          hgapNN, hgapLeTol, hSubBd, hBetaFin, sβ,
                                          fun i => f64ValRat (thetaWs.getD i.val 0#64), C,
                                          hBox, hsβ, hp2 ▸ hPhiBd, hDloBd, hCb⟩
                                      dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords,
                                        bwenErrOk]
                                      framecalc
                                  · tactic =>
                                      refine hQ false w2nWs1
                                        ⟨out2.D_lo, out2.P_hi, gapHi, radHi, out2.tmp_lo,
                                          out2.tmp_hi, out2.certified, out2.screenedCount,
                                          bwenErrGapAboveTol⟩
                                        _ hw2n1 ?_ (fun h => nomatch h)
                                      dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords,
                                        bwenErrGapAboveTol]
                                      framecalc
                        · tactic =>
                            refine hQ false w2nWs1
                              ⟨out2.D_lo, out2.P_hi, ivPInfBits, out2.rad_hi, out2.tmp_lo,
                                out2.tmp_hi, out2.certified, out2.screenedCount,
                                bwenErrDualNonfin⟩ _ hw2n1 ?_ (fun h => nomatch h)
                            dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivPInfBits,
                              bwenErrDualNonfin]
                            framecalc
                        · tactic =>
                            refine hQ false w2nWs1
                              ⟨out2.D_lo, out2.P_hi, ivPInfBits, out2.rad_hi, out2.tmp_lo,
                                out2.tmp_hi, out2.certified, out2.screenedCount,
                                bwenErrDualNonfin⟩ _ hw2n1 ?_ (fun h => nomatch h)
                            dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivPInfBits,
                              bwenErrDualNonfin]
                            framecalc
                  · tactic =>
                      exact hQ false w2nWs1 out2 m2 hw2n1 (sep_cast hm2 (by ac_rfl))
                        (fun h => nomatch h)
            · tactic =>
                exact hQ false w2nWs1 out1 m1 hw2n1 (sep_cast hm1 (by ac_rfl)) (fun h => nomatch h)
    · tactic =>
        refine hQ false w2nWs
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrBadProb⟩ _ hw2nL ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivNInfBits, ivPInfBits,
          bwenErrBadProb]
        framecalc
    · tactic =>
        refine hQ false w2nWs
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrBadProb⟩ _ hw2nL ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivNInfBits, ivPInfBits,
          bwenErrBadProb]
        framecalc

/-- `bwen_check_cert` validates `prob` and delegates to `bwen_check_cert_validated`. -/
public theorem bwen_check_cert_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hCheckVal : Γ.Has "bwen_check_cert_validated" bwenCheckCertValidatedSpec) :
    ∀ xs m Q X, bwenCheckCertSpec xs m Q X → Func.wp Γ bwen_check_cert_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, w2nWs, out0, R, hm, hpNe, hLens, hQ⟩
  unfold Func.wp bwen_check_cert_body
  have hmUnfold :
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
          out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) mem := hm
  clear hm
  sym =>
    fsteps
    ftactic =>
      let outScr : BwenCertOutStruct :=
        ⟨out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
          out0.certified, 0#64, out0.errCode⟩
      refine head_wp_call (vs := (probPtr, ())) rfl
        (hValidate (probPtr, ()) _ _ X
          ⟨fun h0 => absurd h0 hpNe,
           fun _ => ⟨ps, pb,
             array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
               array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr outScr ⋆ R,
             ?_,
             fun hn hp =>
               let h := hLens hn hp
               ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
                h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩,
             fun okV hokV => ?_⟩⟩)
      · dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, outScr]
        framecalc
      · sym =>
          fsteps
          · ftactic =>
              obtain ⟨P, hVal⟩ := hokV.mp (by assumption)
              have hL := hLens (hVal.1 ▸ P.hn.2) (hVal.2.1 ▸ P.hp.2)
              have hbetaL : betaWs.length = P.p := hVal.2.1 ▸ hL.2.2.2.2.2.2.2.1
              have hthetaL : thetaWs.length = P.n := hVal.1 ▸ hL.2.2.2.2.2.2.2.2.1
              have hw2nL : w2nWs.length = 2 * P.n := hVal.1 ▸ hL.2.2.2.2.2.2.2.2.2.1
              refine head_wp_call
                (vs := (probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ())) rfl
                (hCheckVal (probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ()) _ _ X
                  ⟨ps, pb, P, betaWs, thetaWs, w2nWs, outScr, R,
                    ?_, hVal, hbetaL, hthetaL, hw2nL,
                    fun okC w2nWs' out' m' hw2n' hm' hokC => ?_⟩)
              · dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, outScr]
                framecalc
              · sym =>
                  fsteps
                  tactic =>
                    refine hQ okC w2nWs' out' m' (hw2n'.trans hw2nL.symm) hm' fun h1 => ?_
                    obtain ⟨hcert, herr, _, _, _, hw⟩ := hokC h1
                    exact ⟨hcert, herr, P, hVal, hw⟩
          · tactic =>
              refine hQ false w2nWs
                ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
                  0#64, 0#64, bwenErrBadProb⟩ _ rfl ?_ (fun h => nomatch h)
              dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivNInfBits, ivPInfBits,
                bwenErrBadProb]
              framecalc

/-- `bwen_check_work_bytes` satisfies `bwenCheckWorkBytesSpec`. -/
public theorem bwen_check_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, bwenCheckWorkBytesSpec xs m Q X →
      Func.wp Γ bwen_check_work_bytes_body xs m Q X := by
  rintro ⟨n, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_check_work_bytes_body
  sym =>
    fsteps
    tactic =>
      unfold bwenCheckWorkBytesSpec at hQ
      have heq :
          (240#64 : BitVec 64) + 3#64 * n * 8#64 =
            BitVec.ofNat 64 (64 + 104 + 72 + 24 * n.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
          Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod_mod]
        congr 1; omega
      simpa [heq] using hQ

/-- `bwen_finalize_gap` satisfies `bwenFinalizeGapSpec`. -/
public theorem bwen_finalize_gap_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenFinalizeGapSpec xs m Q X → Func.wp Γ bwen_finalize_gap_body xs m Q X := by
  rintro ⟨pHi, tol, outPtr, ⟨⟩⟩ mem Q X ⟨out0, R, hm, hQ⟩
  unfold Func.wp bwen_finalize_gap_body
  have hmU : (array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R) mem := hm
  clear hm
  sym =>
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGap
    fsteps_nogrp
    fjoin0_same
    · fsteps_nogrp
      tactic =>
        refine hQ false ⟨out0.D_lo, pHi, ivPInfBits, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
          out0.certified, out0.screenedCount, bwenErrDualNonfin⟩ _ ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, ivPInfBits, bwenErrDualNonfin]
        framecalc
    fsteps_nogrp
    fcall hMulHi; rename_i twoGap _
    fsteps_nogrp
    fcall hSqrtHi; rename_i radHi _
    fsteps_nogrp
    · tactic =>
        have hgapF : f64IsFinite gapHi = true :=
          (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
        have hgapNN : 0 ≤ f64ValRat gapHi :=
          (fcmpLeaf_ge_zero_iff hgapF).mp (by assumption)
        obtain ⟨hPhiF, hDloF, hSubBd⟩ := hGap hgapF
        refine hQ true ⟨out0.D_lo, pHi, gapHi, radHi, out0.tmp_lo, out0.tmp_hi,
          1#64, out0.screenedCount, bwenErrOk⟩ _ ?_ fun _ =>
          ⟨rfl, rfl, rfl, rfl, hgapF, hgapNN, hPhiF, hDloF, hSubBd, fun htolF =>
            (fcmpLeaf_eq_rat_le hgapF htolF).mp (by assumption)⟩
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, bwenErrOk]
        framecalc
    · tactic =>
        refine hQ false ⟨out0.D_lo, pHi, gapHi, radHi, out0.tmp_lo, out0.tmp_hi,
          out0.certified, out0.screenedCount, bwenErrGapAboveTol⟩ _ ?_ (fun h => nomatch h)
        dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, bwenErrGapAboveTol]
        framecalc

#assert_std3 bwen_check_cert_validated_wp
#assert_std3 bwen_check_cert_wp
#assert_std3 bwen_check_work_bytes_wp
#assert_std3 bwen_finalize_gap_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.CheckCert
