/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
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
# `NumOpt.Proofs.L0Card.LeafPoolComp`: WPs for `validate`, `primal_upper`, `pool_insert`

Proves additive `specOr` completeness contracts (`<= std3`, zero `sorry`, zero `maxHeartbeats`,
zero `ac_rfl`) for:
1. `bwen_l0_card_validate_prob_comp_wp` (`bwenL0CardValidateProbCompSpec`),
2. `bwen_l0_card_primal_upper_comp_wp` (`bwenL0CardPrimalUpperCompSpec`),
3. `bwen_l0_card_pool_insert_m1_comp_wp` (`bwenL0CardPoolInsertM1CompSpec`, `M = 1`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPoolComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `bwen_l0_card_validate_prob_comp_wp` -/

public theorem bwen_l0_card_validate_prob_comp_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec) :
    ∀ xs m Q X, bwenL0CardValidateProbCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, R, hm, hProbNe0, hLamNe0, hVal, hl0, hlamLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_card_validate_prob_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hl0.2.2.1
  have hng0 : ps.nGroups = 0#64 := BitVec.eq_of_toNat_eq (by rw [hPng, hl0.1]; rfl)
  have hpLe4096 : ¬((4096 : BitVec 64).toNat < ps.p.toNat) := by
    have : (4096 : BitVec 64).toNat = 4096 := rfl; unfold l0CardMaxP at hPpMax; omega
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, ())) rfl
        (hValidate (probPtr, ()) mem _ X ⟨fun h0 => absurd h0 hProbNe0, fun _ =>
          ⟨ps, pb, array64 lam0Ptr lam0Ws ⋆ R, sep_cast hm (by sep_perm),
            fun _ _ => ⟨by rw [hPn, hPp]; exact hXLen, by rw [hPn]; exact hYLen,
              by rw [hPp]; exact hLpL, by rw [hPp]; exact hLnL, by rw [hPp]; exact hRhL,
              by rw [hPp]; exact hLoL, by rw [hPp]; exact hHiL,
              fun hng => by rw [hng0] at hng; exact absurd hng (by decide)⟩,
            fun ok hok => ?_⟩⟩)
      cases ok
      · exact absurd (hok.mpr ⟨P, hVal⟩) (by decide)
      have hmExp :
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
              ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ array64 lam0Ptr lam0Ws ⋆
            (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
             array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
             (if ps.nGroups = 0#64 then emp
              else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                   array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                   array64 ps.pGroupW pb.gWws) ⋆ R)) mem := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm; exact sep_cast hm (by sep_perm)
      clear hm
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j.toNat ≤ P.p)
            (fun (j, ()) => P.p - j.toNat)
            (fun Jt hJt => by sym => fsteps; tactic => exact Nat.zero_le _)
            (fun Jt (j, ()) hjLe ihT => ?_)
          sym =>
            fsteps_nogrp
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                rw [hj1]; omega
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
                rw [hj1]; omega
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                have hlamE :=
                  getElem_eq_getD lam0Ws 0#64 (show j.toNat < lam0Ws.length by omega) rfl
                have hge := (fcmpLeaf_ge_zero_iff (hlamVal jF).1).mpr
                  (by rw [(hlamVal jF).2]; exact (hl0.2.2.2 jF).2.2)
                rw [← hlamE] at hge
                exact absurd hge (by rw [show fcmpLeaf .ge .d (lam0Ws[j.toNat]'(by omega)) 0#64 =
                  false from by assumption]; decide)
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                have hlamE :=
                  getElem_eq_getD lam0Ws 0#64 (show j.toNat < lam0Ws.length by omega) rfl
                exact absurd (by assumption)
                  ((f64IsFinite_iff_expMask _).mp (hlamE ▸ (hlamVal jF).1))
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                have hhiE :=
                  getElem_eq_getD pb.hiWs 0#64 (show j.toNat < pb.hiWs.length by omega) rfl
                have hle := fcmpLe_zero_of_hiSat (hCoord jF).2.2.2.2.2.2.2 (hl0.2.2.2 jF).2.1
                rw [← hhiE] at hle
                exact absurd hle (by rw [show fcmpLeaf .le .d 0#64 (pb.hiWs[j.toNat]'(by omega)) =
                  false from by assumption]; decide)
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                have hloE :=
                  getElem_eq_getD pb.loWs 0#64 (show j.toNat < pb.loWs.length by omega) rfl
                have hle := fcmpLe_zero_of_loSat (hCoord jF).2.2.2.2.2.2.1 (hl0.2.2.2 jF).1
                rw [← hloE] at hle
                exact absurd hle (by rw [show fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 =
                  false from by assumption]; decide)

/-! ## 2. `bwen_l0_card_primal_upper_comp_wp` -/

public theorem bwen_l0_card_primal_upper_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperCompSpec) :
    ∀ xs m Q X, bwenL0CardPrimalUpperCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
      lam0Ws, betaWs, w2nWs, out0, R, hm, hVal, hl0, hReg, hlamLen, hbetaLen, hw2nLen,
      hlamVal, hBetaFin, hBoxB, hQ⟩
  unfold Func.wp bwen_l0_card_primal_upper_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let fL0 : Fin P.p → Rat := fun k => if β k = 0 then 0 else lam0 k
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hlamLenPs : lam0Ws.length = ps.p.toNat := by omega
  have hbetaLenPs : betaWs.length = ps.p.toNat := by omega
  have ⟨h8pu, hMl0120, hlamE120, hMfit862, hMreg622, hEp864⟩ :=
    regime_primal_pow2 Rg hReg.2.2.1 hReg.2.2.2.1
  have hfNN : ∀ k : Fin P.p, 0 ≤ fL0 k ∧ fL0 k ≤ M_lam0 := fun k => by
    dsimp only [fL0]; split
    · exact ⟨Rat.le_refl, hReg.2.2.1⟩
    · exact ⟨(hl0.2.2.2 k).2.2, hReg.2.2.2.2 k⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
        (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) mem _ X
          ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Rg, betaWs, w2nWs, out0,
            array64 lam0Ptr lam0Ws ⋆ R, sep_cast hm (by sep_perm),
            hVal, hl0.1, hbetaLen, hw2nLen, hBetaFin, hBoxB,
            fun w2nWs' out1 m1 hw2nL1 hm1 hP1F hPBox ⟨sβ, _, hUniObj⟩ hBLe hBUb => ?_⟩)
      have hm1Exp :
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
              ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
            array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi, out1.tmp_lo,
              out1.tmp_hi, out1.certified, out1.screenedCount, out1.errCode] ⋆
            (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
             array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
             array64 ps.pHi pb.hiWs ⋆
             (if ps.nGroups = 0#64 then emp
              else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                   array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                   array64 ps.pGroupW pb.gWws) ⋆
             array64 work2nPtr w2nWs' ⋆ R)) m1 := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
          at hm1
        exact sep_cast hm1 (by sep_perm)
      clear hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv_same (ts := [f64, i64])
            (fun (l0Hi, j, ()) => j.toNat ≤ P.p ∧ f64IsFinite l0Hi = true ∧
              rangeSum 0 j.toNat fL0 ≤ f64ValRat l0Hi ∧
              f64ValRat l0Hi ≤ rangeSum 0 j.toNat fL0 +
                (j.toNat : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64))
            (fun (_, j, ()) => P.p - j.toNat)
            (fun Jt hJt => by
              sym =>
                fsteps
                tactic =>
                  have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                  refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, ?_⟩
                  · rw [hz0, show ((0 : BitVec 64)).toNat = 0 from rfl, rangeSum_zero_eq]
                    exact Rat.le_refl
                  · rw [hz0, show ((0 : BitVec 64)).toNat = 0 from rfl, rangeSum_zero_eq]
                    simp; grind)
            (fun Jt (l0Hi, j, ()) ⟨hjLe, hl0F, hl0Lo, hl0Hi⟩ ihT => ?_)
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hjLt : j.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                have hJstep : ∀ l0N : BitVec 64, f64IsFinite l0N = true →
                    rangeSum 0 (j.toNat + 1) fL0 ≤ f64ValRat l0N →
                    f64ValRat l0N ≤ rangeSum 0 (j.toNat + 1) fL0 +
                      ((j.toNat + 1 : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) →
                    True ∧ J (l0N, ()) m1 := by
                  intro l0N hF hLo hHi; refine ⟨trivial, hJ (l0N, ()) m1 ?_⟩; clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hj1]; omega
                    · tactic => rw [hj1]; exact ⟨by omega, hF, hLo, hHi⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hbetaE :=
                        getElem_eq_getD betaWs 0#64 (show j.toNat < betaWs.length by omega) rfl
                      have hlamE :=
                        getElem_eq_getD lam0Ws 0#64 (show j.toNat < lam0Ws.length by omega) rfl
                      have hbNe0 : β jF ≠ 0 := by
                        dsimp only [β, jF]; rw [← hbetaE]
                        exact (fcmpLeaf_ne_zero_iff (hbetaE ▸ hBetaFin jF)).mp (by assumption)
                      have hlV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = fL0 jF := by
                        dsimp only [fL0]; rw [ite_eq_right hbNe0, hlamE]; exact (hlamVal jF).2
                      have hSt := lam0_sum_hi_step hjLt h8pu hReg.2.2.1 hMl0120 hfNN hlV hl0Lo hl0Hi
                      refine head_wp_call (vs := (l0Hi, lam0Ws[j.toNat]'(by omega), ())) rfl
                        (hAddHi (l0Hi, lam0Ws[j.toNat]'(by omega), ()) m1 _ X
                          ⟨hl0F, hlamE ▸ (hlamVal jF).1, hSt.1, fun l0N hl0NF hGe hLe => ?_⟩)
                      have ⟨hNLo, hNHi⟩ := hSt.2 l0N hGe hLe
                      exact (hJstep l0N hl0NF hNLo hNHi).2
                  · tactic =>
                      have hbetaE :=
                        getElem_eq_getD betaWs 0#64 (show j.toNat < betaWs.length by omega) rfl
                      have hb0 : β jF = 0 := by
                        dsimp only [β, jF]; rw [← hbetaE]
                        exact val_zero_of_not_ne (hbetaE ▸ hBetaFin jF) (by assumption)
                      have hStep := rangeSum_step (p := P.p) (f := fL0) (Nat.zero_le j.toNat) hjLt
                      have hf0 : fL0 jF = 0 := by dsimp only [fL0]; simp [hb0]
                      have hErrNN : 0 ≤ 8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64 := by
                        have ha := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
                          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hReg.2.2.1)
                        have he := eta64_pos; grind
                      have hJ1R := Rat.natCast_add j.toNat 1
                      exact (hJstep l0Hi hl0F (by rw [hStep, hf0]; grind)
                        (by rw [hStep, hf0]; grind)).2
            · ftactic =>
                have hjEq : j.toNat = P.p := by omega
                rw [hjEq, rangeSum_full_eq] at hl0Lo hl0Hi
                have ⟨hObjNN, hObjUb⟩ := bwen_obj_le_Mfit_Mreg Rg hBoxB
                have hFl0NN : 0 ≤ finSum fL0 := finSum_nonneg fun k => (hfNN k).1
                have hFl0Ub : finSum fL0 ≤ (P.p : Rat) * M_lam0 := by
                  rw [← finSum_const (n := P.p)]; exact finSum_le fun k => (hfNN k).2
                have hSumNN : 0 ≤ f64ValRat out1.P_hi + f64ValRat l0Hi := by grind
                have hMtot : f64ValRat out1.P_hi + f64ValRat l0Hi ≤
                    Rg.M_fit + Rg.M_reg + Rg.E_primal_hi + (P.p : Rat) * M_lam0 +
                      (P.p : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) := by grind
                have hSum880 : f64ValRat out1.P_hi + f64ValRat l0Hi ≤ pow2Z 880 := by
                  have h220 : pow2Z 220 ≤ pow2Z 864 := pow2Z_le_of_le (by omega)
                  have h622 : pow2Z 622 ≤ pow2Z 864 := pow2Z_le_of_le (by omega)
                  have h862 : pow2Z 862 ≤ pow2Z 864 := pow2Z_le_of_le (by omega)
                  have h867 : pow2Z 867 = 8 * pow2Z 864 := by
                    rw [show (867 : Int) = ((3 : Nat) : Int) + 864 by omega, pow2Z_add,
                      pow2Z_ofNat_eq 3]; grind
                  have hle := pow2Z_le_of_le (show (867 : Int) ≤ 880 by omega)
                  have hp864 := pow2Z_pos 864; grind
                have hSum950 : (f64ValRat out1.P_hi + f64ValRat l0Hi).abs ≤ pow2Z 950 := by
                  rw [rat_abs_eq, ite_eq_left hSumNN]
                  exact Rat.le_trans hSum880 (pow2Z_le_of_le (by omega))
                refine head_wp_call (vs := (out1.P_hi, l0Hi, ())) rfl
                  (hAddHi (out1.P_hi, l0Hi, ()) m1 _ X
                    ⟨hP1F, hl0F, hSum950, fun pHiNew hpHiF hGe hLe => ?_⟩)
                have hNotBad := (f64IsFinite_iff_expMask pHiNew).mp hpHiF
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hObjEq := unifiedL0_obj_of_unifiedObj hl0 β sβ
                    have hBobjEq : B.obj β = P.unifiedObj β sβ :=
                      P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv
                        (fun g => Or.inl (hl0.2.1 g)) β sβ
                    rw [rat_abs_eq, ite_eq_left hSumNN] at hLe
                    have hm4 := Rat.mul_le_mul_of_nonneg_left hMtot
                      (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
                    have hp890 : f64ValRat pHiNew ≤ pow2Z 890 := by
                      have hm4' := Rat.mul_le_mul_of_nonneg_left hSum880
                        (by have hu := u64_pos; grind : 0 ≤ 4 * u64)
                      have hu4 : 4 * u64 ≤ 1 := by
                        have hq := u64_mul_32_le_quarter; have hu := u64_pos; grind
                      have h4u1 := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.le_of_lt (pow2Z_pos 880))
                      have h4e : 4 * eta64 ≤ pow2Z 880 := by
                        have h : 4 * eta64 = pow2Z (-1073) := by
                          unfold eta64
                          rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega,
                            pow2Z_add, pow2Z_ofNat_eq 2]; grind
                        rw [h]; exact pow2Z_le_of_le (by omega)
                      have h882 : pow2Z 882 = 4 * pow2Z 880 := by
                        rw [show (882 : Int) = ((2 : Nat) : Int) + 880 by omega, pow2Z_add,
                          pow2Z_ofNat_eq 2]; grind
                      have hle := pow2Z_le_of_le (show (882 : Int) ≤ 890 by omega)
                      have hp880 := pow2Z_pos 880; grind
                    refine hQ w2nWs' { out1 with P_hi := pHiNew } _ hw2nL1 ?_ hpHiF hPBox ?_ ?_
                      hp890
                    · unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem
                        BwenCertOutStruct.toWords
                      dsimp only; framecalc
                    · dsimp only [fL0] at hl0Lo; grind
                    · unfold l0CardPrimalFpErr; dsimp only [fL0] at hl0Hi; grind

/-! ## 3. `bwen_l0_card_pool_insert_m1_comp_wp` (`M = 1`) -/

private c0_subexpr! poolShiftM1Sub from bwen_l0_card_pool_insert_body at
  [to_jnz 2, jnzF, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

private theorem pool_shift_m1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV newLenBV posInitBV : BitVec 64}
    {st0 : BwenL0CardStateStruct} {pHiWs pBetaWs candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hnl1 : newLenBV = 1#64) (hpos0 : posInitBV = 0#64)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hpHiLen : pHiWs.length = 1) (hpBetaLen : pBetaWs.length = pBV.toNat)
    (hcandLen : candWs.length = pBV.toNat) (hpHiFin : f64IsFinite pHiBit = true)
    (hcandFin : ∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true)
    (hmExp :
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem)
    (hDone : ∀ (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat
      let st' : BwenL0CardStateStruct := { st0 with poolLen := 1#64 }
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      pHiWs'.length = 1 → pBetaWs'.length = p → PoolWordsFinite p 1 pHiWs' pBetaWs' →
      pHiWs'.getD 0 0#64 = pHiBit →
      decodePool p pHiWs' pBetaWs' 1 = ⟨[cand]⟩ →
      (BwenL0CardStateMem stPtr st' ⋆ array64 st0.pPoolPHi pHiWs' ⋆
        array64 st0.pPoolBeta pBetaWs' ⋆ array64 betaPtr candWs ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (poolShiftM1Sub stPtr betaPtr pHiBit pBV newLenBV posInitBV) mem := by
  subst hnl1 hpos0; let p := pBV.toNat; unfold poolShiftM1Sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64]) (fun (posBV, ()) => posBV = 0#64)
        (fun _ => 0)
        (fun Jw hJw => by sym => fsteps; tactic => rfl)
        (fun Jw (posBV, ()) hposEq ihW => ?_)
      subst hposEq
      sym =>
        fstep
        ftactic =>
          have hWrite0 : J () mem := by
            refine hJ () mem ?_; clear hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                have h0m : (0#64 : BitVec 64) * pBV * 8#64 = 0#64 := by bv_omega
                refine wp_loop_inv (ts := [i64])
                  (fun (jBV, ()) mW => ∃ pBC : List (BitVec 64),
                    (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
                      st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
                      st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
                      st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
                      st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                      array64 st0.pPoolPHi (pHiWs.set 0 pHiBit) ⋆ array64 st0.pPoolBeta pBC ⋆
                      array64 betaPtr candWs ⋆ R) mW ∧
                    pBC.length = p ∧ jBV.toNat ≤ p ∧
                    ∀ k : Nat, k < jBV.toNat → pBC.getD k 0#64 = candWs.getD k 0#64)
                  (fun (jBV, ()) _ => p - jBV.toNat)
                  (fun Jc hJc => by
                    sym =>
                      fsteps
                      tactic => exact ⟨pBetaWs, by framecalc, hpBetaLen, Nat.zero_le _,
                        fun _ h => by simp at h⟩)
                  (fun Jc (jBV, ()) mW ⟨pBC, hmW, hpBCL, hjLe, hpBCeq⟩ ihC => ?_)
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hjLt : jBV.toNat < p := by omega
                      have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
                      rw [hj1]; omega
                  · tactic =>
                      have hjLt : jBV.toNat < p := by omega
                      have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
                      refine ⟨pBC.set jBV.toNat (candWs[jBV.toNat]'(by omega)),
                        by framecalc, by simp [hpBCL],
                        by rw [hj1]; omega, fun k hk => ?_⟩
                      rw [hj1] at hk; by_cases hkj : k = jBV.toNat
                      · rw [hkj, getD_set_self pBC jBV.toNat _ 0#64 (by omega),
                          getElem_eq_getD candWs 0#64 (by omega) rfl]
                      · rw [getD_set_ne pBC jBV.toNat k _ 0#64 hkj]; exact hpBCeq k (by omega)
                  · tactic =>
                      have hjEq : jBV.toNat = p := by omega
                      have hHi0 : (pHiWs.set 0 pHiBit).getD 0 0#64 = pHiBit :=
                        getD_set_self pHiWs 0 pHiBit 0#64 (by omega)
                      have hFin' : PoolWordsFinite p 1 (pHiWs.set 0 pHiBit) pBC := fun a ha => by
                        have ha0 : a = 0 := by omega
                        subst ha0
                        refine ⟨by rw [hHi0]; exact hpHiFin, fun j => ?_⟩
                        simp only [Nat.zero_mul, Nat.zero_add]; rw [hpBCeq j.val (by omega)]
                        exact hcandFin j
                      have hPoolEq : decodePool p (pHiWs.set 0 pHiBit) pBC 1 =
                          ⟨[⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩]⟩ := by
                        unfold decodePool
                        simp only [List.range_one, List.map_cons, List.map_nil]
                        congr 1; congr 1; unfold decodePoolEntry; congr 1
                        · funext j; simp only [Nat.zero_mul, Nat.zero_add]
                          rw [hpBCeq j.val (by omega)]
                        · rw [hHi0]
                      refine hDone (pHiWs.set 0 pHiBit) pBC _ (by simp [hpHiLen]) hpBCL hFin' hHi0
                        hPoolEq ?_
                      unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                        BwenCertOutStruct.toWords
                      simp only [List.cons_append, List.nil_append]; framecalc
          clear hJ
          sym => fsteps_nogrp

public theorem bwen_l0_card_pool_insert_m1_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardPoolInsertM1CompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_pool_insert_body xs m Q X := by
  rintro ⟨stPtr, betaPtr, pHiBit, pBV, mBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, candWs, R, hm, hp1, hpM, hm1, hlenLe1,
      hpHiLen, hpBetaLen, hcandLen, hPoolFin, hpHiFin, hcandFin, hQ⟩
  subst hm1; unfold Func.wp bwen_l0_card_pool_insert_body
  let p := pBV.toNat; let len0 := st0.poolLen.toNat
  let pool0 := decodePool p pHiWs pBetaWs len0
  let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
  have hmExp :
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem := by
    unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm
    exact hm
  clear hm
  have hNotBad := (f64IsFinite_iff_expMask pHiBit).mp hpHiFin
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64, i64])
        (fun (matchIdx, a, ()) => a.toNat ≤ len0 ∧ matchIdx.toNat ≤ len0 ∧
          (matchIdx.toNat < len0 →
            matchIdx.toNat < a.toNat ∧ suppEq cand.beta (pool0.beta matchIdx.toNat)) ∧
          (matchIdx.toNat = len0 → ∀ k : Nat, k < a.toNat → ¬ suppEq cand.beta (pool0.beta k)))
        (fun (_, a, ()) => len0 - a.toNat)
        (fun J1 hJ1 => by
          sym => fsteps; tactic => exact ⟨Nat.zero_le _, Nat.le_refl _, fun h => by omega,
            fun _ _ h => by simp at h⟩)
        (fun J1 (matchIdx, a, ()) ⟨haLe, hmLe, hmHit, hmMiss⟩ ih1 => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have haLt : a.toNat < len0 := by dsimp only [len0]; assumption
            have ha0 : a = 0#64 := BitVec.eq_of_toNat_eq (by
              change a.toNat = 0; dsimp only [len0] at haLt; omega)
            have hlen1 : len0 = 1 := by dsimp only [len0] at *; omega
            subst ha0
            have ha1 : ((0#64 : BitVec 64) + 1).toNat = 1 := rfl
            have haFin := hPoolFin 0 (by omega)
            have h0m : (0#64 : BitVec 64) * pBV * 8#64 = 0#64 := by bv_omega
            refine wp_loop_inv_same (ts := [.bool, i64])
              (fun (same, j, ()) => j.toNat ≤ p ∧
                (same = true ↔ ∀ k : Fin p, k.val < j.toNat →
                  (cand.beta k = 0 ↔ pool0.beta 0 k = 0)))
              (fun (_, j, ()) => p - j.toNat)
              (fun J2 hJ2 => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, by simp⟩)
              (fun J2 (same, j, ()) ⟨hjLe, hsame⟩ ih2 => ?_)
            sym =>
              fsteps_nogrp
              · fstep
                ftactic =>
                  have hjLt : j.toNat < p := by omega
                  have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hpM; omega)
                  let jF : Fin p := ⟨j.toNat, hjLt⟩
                  have hpE :=
                    getElem_eq_getD pBetaWs 0#64 (show j.toNat < pBetaWs.length by omega) rfl
                  have hcE :=
                    getElem_eq_getD candWs 0#64 (show j.toNat < candWs.length by omega) rfl
                  have hBjFin : f64IsFinite (pBetaWs[j.toNat]'(by omega)) = true := by
                    rw [hpE]; have h := haFin.2 jF; simpa using h
                  have hCjFin : f64IsFinite (candWs[j.toNat]'(by omega)) = true := hcE ▸ hcandFin jF
                  have hJsame : ∀ sameN : Bool,
                      (sameN = true ↔ ∀ k : Fin p, k.val < j.toNat + 1 →
                        (cand.beta k = 0 ↔ pool0.beta 0 k = 0)) →
                      True ∧ J (sameN, ()) mem := by
                    intro sN hsN; refine ⟨trivial, hJ (sN, ()) mem ?_⟩; clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => rw [hj1]; exact ⟨by omega, hsN⟩
                  clear hJ
                  have hz1 : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 = true ↔
                      cand.beta jF = 0 := by
                    dsimp only [cand, jF]; rw [← hcE]; exact fcmpLeaf_eq_zero_iff hCjFin
                  have hz2 : fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega)) 0#64 = true ↔
                      pool0.beta 0 jF = 0 := by
                    dsimp only [pool0]; rw [decodePool_beta (by omega)]
                    simp only [Nat.zero_mul, Nat.zero_add]; rw [← hpE]
                    exact fcmpLeaf_eq_zero_iff hBjFin
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hNe32 :
                            BitVec.ofNat 32 (fcmpLeaf .eq .d (candWs[j.toNat]'(by omega))
                              0#64).toNat ≠
                            BitVec.ofNat 32 (fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega))
                              0#64).toNat := by assumption
                        have hne : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 ≠
                            fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega)) 0#64 := fun h =>
                          hNe32 (by rw [h])
                        refine (hJsame false (Iff.intro (fun h => nomatch h) fun hAll => ?_)).2
                        have hiff := hAll jF (by dsimp only [jF]; omega)
                        cases h1 : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 <;>
                          cases h2 : fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega)) 0#64
                        · exact False.elim (hne (h1.trans h2.symm))
                        · exact Bool.noConfusion (h1.symm.trans (hz1.mpr (hiff.mpr (hz2.mp h2))))
                        · exact Bool.noConfusion (h2.symm.trans (hz2.mpr (hiff.mp (hz1.mp h1))))
                        · exact False.elim (hne (h1.trans h2.symm))
                    · tactic =>
                        have hEq32 :
                            BitVec.ofNat 32 (fcmpLeaf .eq .d (candWs[j.toNat]'(by omega))
                              0#64).toNat =
                            BitVec.ofNat 32 (fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega))
                              0#64).toNat := by assumption
                        have heq : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 =
                            fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega)) 0#64 := by
                          cases h1 : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 <;>
                            cases h2 : fcmpLeaf .eq .d (pBetaWs[j.toNat]'(by omega)) 0#64 <;>
                            simp_all
                        refine (hJsame same (Iff.intro (fun hs k hk => ?_) fun hAll =>
                          hsame.mpr (fun k hk => hAll k (by omega)))).2
                        by_cases hkj : k.val = j.toNat
                        · have hkf : k = jF := Fin.ext hkj; subst hkf
                          rw [← hz1, ← hz2, heq]
                        · exact hsame.mp hs k (by omega)
              · fstep
                ftactic =>
                  have hjEq : j.toNat = p := by omega
                  have hSuppIff : same = true ↔ suppEq cand.beta (pool0.beta 0) := by
                    rw [hsame]; exact ⟨fun h k => h k (by omega), fun h k _ => h k⟩
                  have hStepOuter : ∀ mNext : BitVec 64,
                      (mNext.toNat ≤ len0 ∧
                       (mNext.toNat < len0 →
                         mNext.toNat < 1 ∧ suppEq cand.beta (pool0.beta mNext.toNat)) ∧
                       (mNext.toNat = len0 →
                         ∀ k : Nat, k < 1 → ¬ suppEq cand.beta (pool0.beta k))) →
                      True ∧ J (mNext, ()) mem := fun mNext hInvM =>
                    ⟨trivial, hJ (mNext, ()) mem (by
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [ha1]; omega
                        · tactic => rw [ha1]; exact ⟨by omega, hInvM⟩)⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        exact (hStepOuter 0#64 ⟨by omega,
                          fun _ => ⟨by decide, hSuppIff.mp (by assumption)⟩,
                          fun h => by simp at h; omega⟩).2
                    · tactic =>
                        have hNotSupp : ¬ suppEq cand.beta (pool0.beta 0) := fun hs =>
                          Bool.noConfusion ((hSuppIff.mpr hs).symm.trans (by assumption))
                        exact (hStepOuter matchIdx ⟨hmLe,
                          fun hlt => ⟨by have := (hmHit hlt).1; omega, (hmHit hlt).2⟩,
                          fun _ k hk => (by omega : k = 0) ▸ hNotSupp⟩).2
        · fstep
          ftactic =>
            have haEq : a.toNat = len0 := by dsimp only [len0]; omega
            have hKept : len0 = 1 → f64ValRat (pHiWs.getD 0 0#64) ≤ f64ValRat pHiBit →
                Q (1#64, ()) mem := fun hl1 hle => by
              have hlenBV : st0.poolLen = 1#64 := BitVec.eq_of_toNat_eq hl1
              have hmK : (BwenL0CardStateMem stPtr { st0 with poolLen := 1#64 } ⋆
                  array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
                  array64 betaPtr candWs ⋆ R) mem := by
                unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                dsimp only; rw [← hlenBV]; exact hmExp
              exact hQ pHiWs pBetaWs mem hpHiLen hpBetaLen (hl1 ▸ hPoolFin) hle
                (fun _ => Rat.le_refl) hmK
                (fun _ _ => Or.inl (by dsimp only [len0] at hl1; rw [hl1]))
            have hWrite : ∀ (nlBV posBV : BitVec 64), nlBV = 1#64 → posBV = 0#64 →
                (len0 = 1 → f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD 0 0#64)) →
                ((∀ a b, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
                 (∀ a b, a < len0 → b < len0 → a ≠ b → ¬ suppEq (pool0.beta a) (pool0.beta b)) →
                 (∃ idx < len0, suppEq cand.beta (pool0.beta idx) ∧ cand.pHi ≤ pool0.pHi idx ∧
                    (⟨[cand]⟩ : TopMPool p) = poolUpdateSameSupp pool0 idx cand) ∨
                 ((∀ a < len0, ¬ suppEq cand.beta (pool0.beta a)) ∧
                    (len0 < 1 ∨ (len0 = 1 ∧ cand.pHi ≤ pool0.pHi 0)) ∧
                    (⟨[cand]⟩ : TopMPool p) = poolInsertDistinct 1 pool0 cand)) →
                True ∧ J (nlBV, posBV, ()) mem := by
              intro nlBV posBV hnl hpos hLe1 hDisj
              refine ⟨trivial, hJ (nlBV, posBV, ()) mem ?_⟩; clear hJ
              exact pool_shift_m1_wp hnl hpos hp1 hpM hpHiLen hpBetaLen hcandLen hpHiFin hcandFin
                hmExp fun pHiWs' pBetaWs' m' h1 h2 h3 h4 h5 hm' =>
                  hQ pHiWs' pBetaWs' m' h1 h2 h3 (by rw [h4]; exact Rat.le_refl)
                    (fun hl1 => by rw [h4]; exact hLe1 hl1) hm' fun hs hd =>
                      match hDisj hs hd with
                      | Or.inl h => Or.inr (Or.inl (by rw [h5]; exact h))
                      | Or.inr h => Or.inr (Or.inr (by rw [h5]; exact h))
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hmLt : matchIdx.toNat < len0 := by dsimp only [len0]; assumption
                  have hm0 : matchIdx = 0#64 := BitVec.eq_of_toNat_eq (by
                    change matchIdx.toNat = 0; dsimp only [len0] at hmLt; omega)
                  have hm0N : matchIdx.toNat = 0 := by rw [hm0]; rfl
                  have hl1 : len0 = 1 := by dsimp only [len0] at *; omega
                  have hpE := getElem_eq_getD pHiWs 0#64 (show 0 < pHiWs.length by omega) rfl
                  have hlt : f64ValRat pHiBit < f64ValRat (pHiWs.getD 0 0#64) := by
                    have hbv : fcmpLeaf .lt .d pHiBit
                        (pHiWs[matchIdx.toNat]'(by rw [hm0N]; omega)) = true := by assumption
                    simp only [hm0N] at hbv; rw [← hpE]
                    exact (fcmpLeaf_eq_rat_lt hpHiFin (hpE ▸ (hPoolFin 0 (by omega)).1)).mp hbv
                  have hEq : (⟨[cand]⟩ : TopMPool p) = poolUpdateSameSupp pool0 0 cand := by
                    unfold poolUpdateSameSupp pool0 decodePool
                    simp [hl1, removeAt, insertSorted]
                  have hS := (hmHit (by omega)).2; rw [hm0] at hS
                  exact (hWrite st0.poolLen matchIdx (BitVec.eq_of_toNat_eq hl1) hm0
                    (fun _ => Rat.le_of_lt hlt) fun _ _ => Or.inl ⟨0, by omega, hS,
                      by dsimp only [cand, pool0]; rw [decodePool_pHi (by omega)]
                         exact Rat.le_of_lt hlt, hEq⟩).2
              · tactic =>
                  have hmLt : matchIdx.toNat < len0 := by dsimp only [len0]; assumption
                  have hm0 : matchIdx = 0#64 := BitVec.eq_of_toNat_eq (by
                    change matchIdx.toNat = 0; dsimp only [len0] at hmLt; omega)
                  have hm0N : matchIdx.toNat = 0 := by rw [hm0]; rfl
                  have hl1 : len0 = 1 := by dsimp only [len0] at *; omega
                  have hpE := getElem_eq_getD pHiWs 0#64 (show 0 < pHiWs.length by omega) rfl
                  have hge : f64ValRat (pHiWs.getD 0 0#64) ≤ f64ValRat pHiBit := by
                    have hbv : fcmpLeaf .lt .d pHiBit
                        (pHiWs[matchIdx.toNat]'(by rw [hm0N]; omega)) = false := by assumption
                    simp only [hm0N] at hbv
                    exact Classical.byContradiction fun h => Bool.noConfusion
                      (((fcmpLeaf_eq_rat_lt hpHiFin (hpE ▸ (hPoolFin 0 (by omega)).1)).mpr
                        (by rw [hpE]; grind)).symm.trans hbv)
                  rw [(BitVec.eq_of_toNat_eq hl1 : st0.poolLen = 1#64)]; exact hKept hl1 hge
              · fstep
                ftactic =>
                  have hWrite2 : ∀ (nlBV posBV : BitVec 64), nlBV = 1#64 → posBV = 0#64 →
                      (len0 = 1 → f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD 0 0#64)) →
                      ((∀ a b, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
                       (∀ a b, a < len0 → b < len0 → a ≠ b →
                         ¬ suppEq (pool0.beta a) (pool0.beta b)) →
                       (∃ idx < len0, suppEq cand.beta (pool0.beta idx) ∧
                          cand.pHi ≤ pool0.pHi idx ∧
                          (⟨[cand]⟩ : TopMPool p) = poolUpdateSameSupp pool0 idx cand) ∨
                       ((∀ a < len0, ¬ suppEq cand.beta (pool0.beta a)) ∧
                          (len0 < 1 ∨ (len0 = 1 ∧ cand.pHi ≤ pool0.pHi 0)) ∧
                          (⟨[cand]⟩ : TopMPool p) = poolInsertDistinct 1 pool0 cand)) →
                      True ∧ J (nlBV, posBV, ()) mem := fun nlBV posBV hnl hpos hLe1 hDisj =>
                    ⟨trivial, hJ (nlBV, posBV, ()) mem (by
                      sym => fsteps_nogrp; tactic =>
                        exact (hWrite nlBV posBV hnl hpos hLe1 hDisj).2)⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hl1 : len0 = 1 := by
                          have h : st0.poolLen = 1#64 := by assumption
                          dsimp only [len0]; rw [h]; rfl
                        have hpE := getElem_eq_getD pHiWs 0#64 (show 0 < pHiWs.length by omega) rfl
                        have hlt : f64ValRat pHiBit < f64ValRat (pHiWs.getD 0 0#64) := by
                          rw [← hpE]
                          exact (fcmpLeaf_eq_rat_lt hpHiFin (hpE ▸ (hPoolFin 0 (by omega)).1)).mp
                            (by assumption)
                        have hEq : (⟨[cand]⟩ : TopMPool p) = poolInsertDistinct 1 pool0 cand := by
                          unfold poolInsertDistinct pool0 decodePool
                          have hle : cand.pHi ≤ (decodePoolEntry p pHiWs pBetaWs 0).pHi := by
                            dsimp only [cand, decodePoolEntry]; exact Rat.le_of_lt hlt
                          simp [hl1, insertSorted, hle]
                        exact (hWrite2 1#64 (1#64 - 1#64) rfl (by decide)
                          (fun _ => Rat.le_of_lt hlt) fun _ _ => Or.inr
                            ⟨fun k hk => hmMiss (by dsimp only [len0] at *; omega) k (by omega),
                             Or.inr ⟨hl1, by
                               dsimp only [cand, pool0]; rw [decodePool_pHi (by omega)]
                               exact Rat.le_of_lt hlt⟩, hEq⟩).2
                    · tactic =>
                        have hl1 : len0 = 1 := by
                          have h : st0.poolLen = 1#64 := by assumption
                          dsimp only [len0]; rw [h]; rfl
                        have hpE := getElem_eq_getD pHiWs 0#64 (show 0 < pHiWs.length by omega) rfl
                        have hge : f64ValRat (pHiWs.getD 0 0#64) ≤ f64ValRat pHiBit :=
                          Classical.byContradiction fun h => Bool.noConfusion
                            (((fcmpLeaf_eq_rat_lt hpHiFin (hpE ▸ (hPoolFin 0 (by omega)).1)).mpr
                              (by rw [hpE]; grind)).symm.trans (by assumption))
                        rw [(BitVec.eq_of_toNat_eq hl1 : st0.poolLen = 1#64)]; exact hKept hl1 hge
                    · tactic =>
                        have hl0 : len0 = 0 := by
                          have hne : st0.poolLen ≠ 1#64 := by assumption
                          exact Classical.byContradiction fun h =>
                            hne (BitVec.eq_of_toNat_eq (by
                              have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                              dsimp only [len0] at *; omega))
                        have h0BV : st0.poolLen = 0#64 := BitVec.eq_of_toNat_eq hl0
                        have hEq : (⟨[cand]⟩ : TopMPool p) = poolInsertDistinct 1 pool0 cand := by
                          unfold poolInsertDistinct pool0 decodePool; simp [hl0, insertSorted]
                        exact (hWrite2 (st0.poolLen + 1#64) st0.poolLen (by rw [h0BV]; decide) h0BV
                          (fun h => by omega) fun _ _ => Or.inr
                            ⟨fun _ h => by omega, Or.inl (by omega), hEq⟩).2

#assert_std3 bwen_l0_card_validate_prob_comp_wp
#assert_std3 bwen_l0_card_primal_upper_comp_wp
#assert_std3 bwen_l0_card_pool_insert_m1_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPoolComp
