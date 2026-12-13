/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2DualLowerComp`: Tier-2 `bwen_dual_lower` Completeness

Proves `bwen_dual_lower_t2_comp_wp` matching `bwenDualLowerT2CompSpec` (`<= std3`, zero
`maxHeartbeats` overrides), looping over all `g < P.effNg` (`BWEN`, `ELITIST`, active &
inactive `GROUP_SGL`) and combining `dualLowerComp_fit_ub` + `tier2_fit_cancellation` +
`bwenGroupConjHiT2CompSpec`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualLowerComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

public section

private structure BoxP (P : Prop) : Prop where
  unbox : P

private theorem dot_eq_prob_y_t2 {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i) {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
        (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]

private theorem normSq_congr_dim_t2 {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl

private theorem finSum_prefix_step_dl {m : Nat} (g : Nat) (hg : g < m) (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  have h1 : finSum (fun k : Fin m => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin m =>
        (if k.val < g then f k else 0) + (if k = ⟨g, hg⟩ then f ⟨g, hg⟩ else 0)) := by
    refine finSum_congr fun k => ?_
    by_cases hlt : k.val < g
    · have hne : k ≠ ⟨g, hg⟩ := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [hlt, show k.val < g + 1 by omega, hne, ↓reduceIte]; grind
    · by_cases heq : k.val = g
      · have hke : k = ⟨g, hg⟩ := Fin.ext heq; subst hke
        simp only [Nat.lt_irrefl, show g < g + 1 by omega, ↓reduceIte]; grind
      · have hne : k ≠ ⟨g, hg⟩ := fun h => heq (congrArg Fin.val h)
        simp only [hlt, show ¬(k.val < g + 1) by omega, hne, ↓reduceIte]; grind
  rw [h1, finSum_add, finSum_ite_eq]

private theorem t2_dl_prefix_eq_full {m : Nat} (f : Fin m → Rat) :
    finSum (fun k : Fin m => if k.val < m then f k else 0) = finSum f :=
  finSum_congr fun k => by simp [k.isLt]

private theorem t2_dl_next_g0 (P : UnifiedProb) (gF : Fin P.effNg) :
    (if hlt : gF.val + 1 < P.effNg then P.g0 ⟨gF.val + 1, hlt⟩ else P.p) = P.g1 gF := by
  by_cases hn : gF.val + 1 < P.effNg
  · simp only [hn, ↓reduceDIte]; rfl
  · simp only [hn, ↓reduceDIte]
    have hlast : gF.val + 1 = P.effNg := by have := gF.isLt; omega
    unfold UnifiedProb.g1
    have he : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (by simp [hlast])
    rw [he]; exact P.hgPtrLast.symm

/-- Pure helper for one `omega_star_hi = f64_add_hi(omega_star_hi, og_hi)` step (`<= std3`). -/
private theorem t2_dl_om_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {omHi ogHi : BitVec 64}
    (homAbs : (f64ValRat omHi).abs ≤ 4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2)
    (hogAbs : (f64ValRat ogHi).abs ≤
      3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2) :
    (f64ValRat omHi + f64ValRat ogHi).abs ≤ pow2Z 950 ∧
    ∀ om' : BitVec 64,
      f64ValRat omHi + f64ValRat ogHi ≤ f64ValRat om' →
      f64ValRat om' ≤ f64ValRat omHi + f64ValRat ogHi +
        4 * u64 * (f64ValRat omHi + f64ValRat ogHi).abs + 4 * eta64 →
      (f64ValRat om').abs ≤ 4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 ∧
      f64ValRat om' ≤ f64ValRat omHi + f64ValRat ogHi + 28 * u64 * T2.M_conj_t2 + 4 * eta64 := by
  have ⟨_, _, _, _, _, _, hMwv0, _, _, _, _, _, _, _, hMh10, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10)
    grind only
  have homLe4 : (f64ValRat omHi).abs ≤ 4 * T2.M_conj_t2 := by
    have h1 : (P.g0 gF : Rat) / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos]; have := Rat.natCast_le_natCast.mpr (show P.g0 gF ≤ P.p by omega);
        grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 hMconj0; grind
  have hogLe3 : (f64ValRat ogHi).abs ≤ 3 * T2.M_conj_t2 := by
    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos];
        have := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by omega); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 hMconj0; grind
  have hsum7 : (f64ValRat omHi + f64ValRat ogHi).abs ≤ 7 * T2.M_conj_t2 := by
    have ht := rat_abs_add_le (f64ValRat omHi) (f64ValRat ogHi); grind
  have hsum950 : (f64ValRat omHi + f64ValRat ogHi).abs ≤ pow2Z 950 := by
    have h8 : 7 * T2.M_conj_t2 ≤ pow2Z 765 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hMconj762 (by decide : (0 : Rat) ≤ 8)
      have h765 : (8 : Rat) * pow2Z 762 = pow2Z 765 := by
        rw [show (765 : Int) = ((3 : Nat) : Int) + 762 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
      grind
    exact Rat.le_trans hsum7 (Rat.le_trans h8 (pow2Z_le_of_le (by omega)))
  refine ⟨hsum950, fun om' hGe hLe => ?_⟩
  have h28 : 4 * u64 * (f64ValRat omHi + f64ValRat ogHi).abs ≤ 28 * u64 * T2.M_conj_t2 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hsum7 (by have := u64_pos; grind : 0 ≤ 4 * u64); grind
  have h28div : 28 * u64 * T2.M_conj_t2 + 4 * eta64 ≤ (1 / (P.p : Rat)) * T2.M_conj_t2 := by
    have h1 : 28 * u64 * (P.p : Rat) ≤ 1 / 2 := by
      have h32 : 32 * (P.p : Rat) ≤ pow2Z 25 := by
        have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 32)
        have h25 : (32 : Rat) * pow2Z 20 = pow2Z 25 := by
          rw [show (25 : Int) = ((5 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos)
        h32 u64_le_pow2Z_z (by omega : (25 : Int) + (-53) ≤ -28)
      have hle := pow2Z_le_of_le (show (-28 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind
    have h2 : 4 * eta64 * (P.p : Rat) ≤ 1 / 2 := by
      have h4 : 4 * (P.p : Rat) ≤ pow2Z 22 := by
        have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 4)
        have h22 : (4 : Rat) * pow2Z 20 = pow2Z 22 := by
          rw [show (22 : Int) = ((2 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt eta64_pos)
        h4 eta64_le_pow2Z_z (by omega : (22 : Int) + (-1075) ≤ -1053)
      have hle := pow2Z_le_of_le (show (-1053 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle;
        grind
    have hA : 28 * u64 ≤ 1 / (2 * (P.p : Rat)) := by
      rw [rat_le_div_iff (by grind : 0 < 2 * (P.p : Rat))]; grind
    have hB : 4 * eta64 ≤ 1 / (2 * (P.p : Rat)) := by
      rw [rat_le_div_iff (by grind : 0 < 2 * (P.p : Rat))]; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right hA hMconj0
    have hm2 :=
      Rat.mul_le_mul_of_nonneg_left hMconjGe1 (rat_div_nonneg (by
      decide : (0 : Rat) ≤
      1) (by grind : 0 < 2 * (P.p : Rat)))
    have hhalf : 1 / (2 * (P.p : Rat)) * T2.M_conj_t2 + 1 / (2 * (P.p : Rat)) * T2.M_conj_t2 =
        (1 / (P.p : Rat)) * T2.M_conj_t2 := by grind
    grind
  have hAbs' : (f64ValRat om').abs ≤ 4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have hszGe1 : (1 : Rat) ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) :=
      (show ((1 : Nat) : Rat) = 1 from rfl) ▸ Rat.natCast_le_natCast.mpr (by omega)
    have hcast : ((P.g1 gF - P.g0 gF : Nat) : Rat) = (P.g1 gF : Rat) - (P.g0 gF : Rat) := by
      have h := Rat.natCast_add (P.g1 gF - P.g0 gF) (P.g0 gF)
      rw [Nat.sub_add_cancel (Nat.le_of_lt hg01)] at h; grind
    have hsumG : (f64ValRat omHi + f64ValRat ogHi).abs ≤
        4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 +
        3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have ht := rat_abs_add_le (f64ValRat omHi) (f64ValRat ogHi); grind
    have h1Sz : (1 / (P.p : Rat)) * T2.M_conj_t2 ≤
        (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have h1 := rat_div_le_div_of_nonneg_right hszGe1 hpPos
      exact Rat.mul_le_mul_of_nonneg_right h1 hMconj0
    have heq : 4 * ((P.g0 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 +
        4 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 =
        4 * ((P.g1 gF : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by rw [hcast]; grind
    rw [rat_abs_le_iff] at hsumG ⊢; grind only
  exact ⟨hAbs', by grind⟩

/-- Pure final exit step for `dLo = f64_sub_lo(dualFitLo, omHi)` combining `tier2_fit_cancellation`
with `E_dual_t2` (`<= std3`). -/
private theorem t2_dl_final_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {θ : RVec P.n} {dualFitLo omHi : BitVec 64}
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (_hdfUb : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot P.y θ - (1 / 2) * normSq θ - 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit -
      80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64)
    (homAbs : (f64ValRat omHi).abs ≤ 4 * T2.M_conj_t2)
    (homGap : finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k) -
        rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j)) + f64ValRat omHi ≤
      T2.C_blk_dual * finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun j =>
        ratSq (β j - T2.βstar j))) +
      (P.p : Rat) * (T2.C_coord_global * (normSq (vecSub β T2.βstar) +
        normSq (vecSub θ (P.res β))) + T2.E_coord_dual_fp) +
      (P.effNg : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 ∧
    ∀ dLo : BitVec 64,
      f64ValRat dualFitLo - f64ValRat omHi -
        4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs - 4 * eta64 ≤ f64ValRat dLo →
      f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omHi →
      (f64ValRat dLo).abs ≤ pow2Z 800 ∧
      P.unifiedObj T2.βstar T2.sStar - f64ValRat dLo ≤
        (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) +
        (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_dual_t2 := by
  have ⟨_, hMrH222, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hMdfit0 := T2.boxReg.M_dfit_nonneg
  have hMdfit500 : T2.boxReg.M_dfit ≤ pow2Z 500 := by
    unfold BwenBoxRegime.M_dfit
    have h1 :=
      pow2Z_mul_le_z T2.R.hMy T2.boxReg.M_rHat_nonneg T2.R.hNoOverflow.2.1 hMrH222
      (by omega : (100 : Int) + 222 ≤ 322)
    have h2' :=
      pow2Z_mul_le_z T2.boxReg.M_rHat_nonneg T2.boxReg.M_rHat_nonneg hMrH222 hMrH222
      (by omega : (222 : Int) + 222 ≤ 444)
    have h2 : (P.n : Rat) * T2.R.M_y * T2.boxReg.M_rHat + (P.n : Rat) * ratSq T2.boxReg.M_rHat =
        (P.n : Rat) * (T2.R.M_y * T2.boxReg.M_rHat + ratSq T2.boxReg.M_rHat) := by grind
    have h3 : T2.R.M_y * T2.boxReg.M_rHat + ratSq T2.boxReg.M_rHat ≤ pow2Z 445 := by
      unfold ratSq;
        exact pow2Z_sum_le_z (k := 444) (c := 445) h1 h2' (by omega) (by omega) (by omega)
    have h4 :=
      pow2Z_mul_le_z Rat.natCast_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMy T2.boxReg.M_rHat_nonneg) (ratSq_nonneg _))
      hn20 h3 (by omega : (20 : Int) + 445 ≤ 465)
    exact Rat.le_trans h4 (pow2Z_le_of_le (by omega))
  have hsubAbs : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ 4 * (T2.M_conj_t2 + T2.boxReg.M_dfit +
    1) := by
    have h80e : 80 * ((P.n : Rat) + 1) * eta64 ≤ 4 := by
      have hn121 : (P.n : Rat) + 1 ≤ pow2Z 21 := by
        have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have := pow2Z_add_one 20; grind
      have h128 : 80 * ((P.n : Rat) + 1) ≤ pow2Z 28 := by
        have := Rat.mul_le_mul_of_nonneg_left hn121 (by decide : (0 : Rat) ≤ 128)
        have h28 : (128 : Rat) * pow2Z 21 = pow2Z 28 := by
          rw [show (28 : Int) = ((7 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
        have := Rat.natCast_nonneg (a := P.n); grind
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.n);
        grind) (Rat.le_of_lt eta64_pos)
        h128 eta64_le_pow2Z_z (by omega : (28 : Int) + (-1075) ≤ 0)
      rw [pow2Z_zero] at hm; grind
    have ht := rat_abs_add_le (f64ValRat dualFitLo) (-f64ValRat omHi)
    rw [rat_abs_neg,
      show f64ValRat dualFitLo + -f64ValRat omHi = f64ValRat dualFitLo -
      f64ValRat omHi by grind] at ht
    grind
  have hsub950 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 := by
    have h1 : (1 : Rat) ≤ pow2Z 762 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h2 : T2.boxReg.M_dfit ≤ pow2Z 762 := Rat.le_trans hMdfit500 (pow2Z_le_of_le (by omega))
    have h766 : pow2Z 766 = 16 * pow2Z 762 := by
      rw [show (766 : Int) = ((4 : Nat) : Int) + 762 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
    have := pow2Z_pos 762
    exact Rat.le_trans hsubAbs (Rat.le_trans (by grind : _ ≤ pow2Z 766) (pow2Z_le_of_le (by omega)))
  refine ⟨hsub950, fun dLo hdLo hdHi => ?_⟩
  -- Residual square bound `‖θ - res β‖₂² ≤ T2.boxReg.δ_res2`:
  have hRes2 : normSq (vecSub θ (P.res β)) ≤ T2.boxReg.δ_res2 := by
    unfold normSq vecSub BwenBoxRegime.δ_res2; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
      have hδ0 : 0 ≤ T2.R.δ_r0 := by
        unfold Tier2BlockRegime.δ_r0
        have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
          P.p)) (Rat.le_of_lt u64_pos)) T2.R.M_r_nonneg
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
      change (θ i - P.res β i).abs ≤ T2.R.δ_r0.abs; rw [rat_abs_of_nn hδ0]; exact hθNear i)
  -- `normSq (res β - res β*) ≤ n * p * M_X² * normSq (β - β*)`:
  have hResLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
    unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
    have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
        (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
        finSum (fun _ : Fin P.n => (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
      refine finSum_le fun i => ?_
      have heq : (P.y i - finSum (fun k => P.X i k * β k)) - (P.y i - finSum (fun k =>
        P.X i k * T2.βstar k)) =
          -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
        unfold dot vecSub
        rw [show (P.y i - finSum (fun k => P.X i k * β k)) - (P.y i - finSum (fun k =>
          P.X i k * T2.βstar k)) =
          -(finSum (fun k => P.X i k * β k) - finSum (fun k =>
            P.X i k * T2.βstar k)) by grind, ← finSum_sub]
        congr 1; exact finSum_congr fun k => by grind
      rw [heq, show ratSq (-dot (fun k => P.X i k) (vecSub β T2.βstar)) = ratSq (dot (fun k =>
        P.X i k) (vecSub β T2.βstar)) by unfold ratSq; grind]
      have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
      have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
        unfold normSq; rw [← finSum_const (n := P.p)]
        exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX];
          exact T2.R.hX i k)
      exact Rat.le_trans hcsi (Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg _))
    rw [finSum_const] at h1
    have hm : (P.n : Rat) * ((P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) =
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by grind
    unfold normSq vecSub at h1 hm; rwa [hm] at h1
  -- Fit cancellation: `(1/2)‖res β*‖² - (<y, θ> - (1/2)‖θ‖²) + <β*, X^T θ> = (1/2)‖θ - res β*‖²`!
  have hFitCan := tier2_fit_cancellation P T2.βstar θ
  have hTriFit : (1 / 2) * normSq (vecSub θ (P.res T2.βstar)) ≤
      normSq (vecSub θ (P.res β)) + normSq (vecSub (P.res β) (P.res T2.βstar)) := by
    have h2 : normSq (vecSub θ (P.res T2.βstar)) ≤ 2 * normSq (vecSub θ (P.res β)) +
      2 * normSq (vecSub (P.res β) (P.res T2.βstar)) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun i => ?_
      have hsq := ratSq_nonneg ((θ i - P.res β i) - (P.res β i - P.res T2.βstar i))
      unfold ratSq at hsq ⊢; grind
    grind
  -- Partition identities across `g < P.effNg`:
  have hPartLin : finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun j =>
    T2.βstar j * P.xtVec θ j)) =
      dot T2.βstar (P.xtVec θ) := by
    unfold dot; exact finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  have hPartDiff : finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun j =>
    ratSq (β j - T2.βstar j))) =
      normSq (vecSub β T2.βstar) := by
    unfold normSq vecSub; exact finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  have hSubSplit : finSum (fun k : Fin P.effNg => P.blockPen k T2.βstar (T2.sStar k) -
      rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j)) =
      finSum (fun k : Fin P.effNg =>
        P.blockPen k T2.βstar (T2.sStar k)) - dot T2.βstar (P.xtVec θ) := by
    rw [finSum_sub, hPartLin]
  rw [hSubSplit, hPartDiff] at homGap
  -- Combine all FP rounding tails into `T2.E_dual_t2`:
  have hEffLeP : (P.effNg : Rat) ≤ (P.p : Rat) := by
    unfold UnifiedProb.effNg
    have hngP := P.hng; have hp1 := P.hp.1
    split <;> exact Rat.natCast_le_natCast.mpr (by omega)
  have hCglobNN : 0 ≤ T2.C_coord_global := by
    unfold Tier2DualGapRegime.C_coord_global
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      4) Rat.natCast_nonneg) (ratSq_nonneg _))
      (by
        have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X); grind))
      T2.R.hρMinPos
  have hEblkNN : 0 ≤ T2.E_blk_dual_fp := by
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hδPos := T2.hsc.1; have hρMin := T2.R.hρMinPos; have hwMin := T2.R.hwMinPos;
      have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 64 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ T2.M_h1 +
      T2.M_conj_t2 + 1)
    have h2 :=
      rat_div_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      4096) (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a :=
      P.p))) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.hMw)) (ratSq_nonneg ((P.p : Rat) *
      T2.R.M_β + 1))) hδPos
    have h3 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      64) (Rat.natCast_nonneg (a :=
      P.p))) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg T2.R.M_w)))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hρMin
    have h4 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      2097152) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg T2.R.M_w)))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (rat_mul_pos hρMin hδ2)
    have h5 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 65536 * ((P.p : Rat) + 1)) (by
      have := ratSq_nonneg T2.R.M_w; have := T2.R.hMw;
      have := T2.R.hMβ;
      grind : 0 ≤ ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β +
      1)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos (rat_mul_pos hwMin hρMin) hδ2)
    have h6 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 65536 * ((P.p : Rat) + 1)) (by
      have := T2.R.hMw; have := T2.R.hMβ;
      grind : 0 ≤ T2.R.M_w + T2.R.M_β + 1)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos hwMin hρMin)
    grind
  have hFpSum : 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
      (P.p : Rat) * T2.E_coord_dual_fp +
      (P.effNg : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) +
      4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs + 4 * eta64 ≤ T2.E_dual_t2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hEffLeP
      (by
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0; have := eta64_pos; grind :
        0 ≤ T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_left hsubAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h3 : (P.p : Rat) * (28 * u64 * T2.M_conj_t2) + 16 * u64 * (T2.M_conj_t2 +
      T2.boxReg.M_dfit + 1) ≤
        64 * ((P.p : Rat) + 1) * u64 * (T2.M_conj_t2 + T2.boxReg.M_dfit + 1) := by
      have hm1 :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.boxReg.M_dfit + 1))
      have hm2 :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0)
      have hm3 :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.M_conj_t2 + T2.boxReg.M_dfit + 1)
      grind
    have h4 : 80 * ((P.n : Rat) + 1) * eta64 + (P.p : Rat) * (4 * eta64) + 4 * eta64 ≤
        256 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      have := eta64_pos; grind
    have h5 : 80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit ≤
      128 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.n);
        grind : 0 ≤ (P.n : Rat) + 1) (Rat.le_of_lt u64_pos)) hMdfit0; grind
    unfold Tier2DualGapRegime.E_dual_t2; grind
  have hResMul := Rat.mul_le_mul_of_nonneg_left hRes2 (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
    P.p)) hCglobNN)
  have hdLoAbs : (f64ValRat dLo).abs ≤ pow2Z 800 := by
    have h1 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 766 := by
      have h1' : (1 : Rat) ≤ pow2Z 762 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h2' : T2.boxReg.M_dfit ≤ pow2Z 762 := Rat.le_trans hMdfit500 (pow2Z_le_of_le (by omega))
      have h766 : pow2Z 766 = 16 * pow2Z 762 := by
        rw [show (766 : Int) = ((4 : Nat) : Int) + 762 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      have := pow2Z_pos 762; grind
    have h4u : 4 * u64 ≤ 1 := by
      unfold u64; have h4 : (4 : Rat) * pow2Z (-53) = pow2Z (-51) := by
        rw [show (-51 : Int) = ((2 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      rw [h4, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h4e : 4 * eta64 ≤ pow2Z 766 := by
      unfold eta64; have h4 : (4 : Rat) * pow2Z (-1075) = pow2Z (-1073) := by
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      rw [h4]; exact pow2Z_le_of_le (by omega)
    have hm :=
      Rat.mul_le_mul_of_nonneg_right h4u (rat_abs_nonneg (f64ValRat dualFitLo - f64ValRat omHi))
    have h768 : pow2Z 768 = 4 * pow2Z 766 := by
      rw [show (768 : Int) = ((2 : Nat) : Int) + 766 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have hle := pow2Z_le_of_le (show (768 : Int) ≤ 800 by omega)
    have hpos766 := pow2Z_pos 766
    rw [rat_abs_le_iff] at h1 ⊢
    have hAbs766 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 766 := rat_abs_le_iff.mpr h1
    exact ⟨by grind, by grind⟩
  refine ⟨hdLoAbs, ?_⟩
  unfold UnifiedProb.unifiedObj; unfold dot at homGap; dsimp only at hFitCan; grind only

private theorem t2_dl_loop2_step_math {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {θ : RVec P.n} {g : Nat} (hgLt : g < P.effNg)
    {C : Fin P.effNg → Rat} {omHi ogHi omHi' : BitVec 64}
    (homAbs' : (f64ValRat omHi').abs ≤ 4 * ((P.g1 ⟨g, hgLt⟩ : Rat) / (P.p : Rat)) * T2.M_conj_t2)
    (homUb' : f64ValRat omHi' ≤ f64ValRat omHi + f64ValRat ogHi + 28 * u64 * T2.M_conj_t2 +
      4 * eta64)
    (hAddGe : f64ValRat omHi + f64ValRat ogHi ≤ f64ValRat omHi')
    (hCSum : finSum (fun k : Fin P.effNg => if k.val < g then C k else 0) ≤ f64ValRat omHi)
    (hCBd : ∀ k : Fin P.effNg, k.val < g → P.BlockConjBound k (P.xtVec θ) (C k))
    (hogSnd : P.BlockConjBound ⟨g, hgLt⟩ (P.xtVec θ) (f64ValRat ogHi))
    (homGap : finSum (fun k : Fin P.effNg => if k.val < g then
          P.blockPen k T2.βstar (T2.sStar k) - rangeSum (P.g0 k) (P.g1 k) (fun j =>
            T2.βstar j * P.xtVec θ j)
        else 0) + f64ValRat omHi ≤
      T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g then
          rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
      (P.g0 ⟨g, hgLt⟩ : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      (g : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64))
    (hogGap : P.blockPen ⟨g, hgLt⟩ T2.βstar (T2.sStar ⟨g, hgLt⟩) + f64ValRat ogHi -
        rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 ⟨g, hgLt⟩) (P.g1 ⟨g, hgLt⟩) (fun j =>
        ratSq (β j - T2.βstar j)) +
      ((P.g1 ⟨g, hgLt⟩ - P.g0 ⟨g, hgLt⟩ : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp) :
    (f64ValRat omHi').abs ≤
      4 * (((if hlt : g + 1 < P.effNg then P.g0 ⟨g + 1,
        hlt⟩ else P.p : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ∧
    (∃ C' : Fin P.effNg → Rat,
      finSum (fun k : Fin P.effNg => if k.val < g + 1 then C' k else 0) ≤ f64ValRat omHi' ∧
      ∀ k : Fin P.effNg, k.val < g + 1 → P.BlockConjBound k (P.xtVec θ) (C' k)) ∧
    finSum (fun k : Fin P.effNg => if k.val < g + 1 then
          P.blockPen k T2.βstar (T2.sStar k) - rangeSum (P.g0 k) (P.g1 k) (fun j =>
            T2.βstar j * P.xtVec θ j)
        else 0) + f64ValRat omHi' ≤
      T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g + 1 then
          rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
      ((if hlt : g + 1 < P.effNg then P.g0 ⟨g + 1, hlt⟩ else P.p : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      ((g + 1 : Nat) : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64) := by
  let gF : Fin P.effNg := ⟨g, hgLt⟩
  have hgNext : (if hlt : g + 1 < P.effNg then P.g0 ⟨g + 1, hlt⟩ else P.p) = P.g1 gF :=
    t2_dl_next_g0 P gF
  let C' : Fin P.effNg → Rat := fun k => if k.val = g then f64ValRat ogHi else C k
  have hCprev : finSum (fun k : Fin P.effNg => if k.val < g then C' k else 0) =
      finSum (fun k : Fin P.effNg => if k.val < g then C k else 0) :=
    finSum_congr fun k => by
      by_cases hlt : k.val < g
      · dsimp only [C']; simp only [hlt, show k.val ≠ g by omega, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
  have hCstep := finSum_prefix_step_dl g hgLt C'
  rw [hCprev] at hCstep
  have hSelf : C' gF = f64ValRat ogHi := by dsimp only [C', gF]; simp only [↓reduceIte]
  have hStepL := finSum_prefix_step_dl g hgLt (fun k => P.blockPen k T2.βstar (T2.sStar k) -
    rangeSum (P.g0 k) (P.g1 k) (fun j => T2.βstar j * P.xtVec θ j))
  have hStepD := finSum_prefix_step_dl g hgLt (fun k => rangeSum (P.g0 k) (P.g1 k) (fun j =>
    ratSq (β j - T2.βstar j)))
  have hcastSz : (P.g1 gF : Rat) = (P.g0 gF : Rat) + ((P.g1 gF - P.g0 gF : Nat) : Rat) := by
    have hlt01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
    have h := Rat.natCast_add (P.g0 gF) (P.g1 gF - P.g0 gF)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt01)] at h; exact h
  have hcastG : ((g + 1 : Nat) : Rat) = (g : Rat) + 1 := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
  refine ⟨by rw [hgNext]; exact homAbs', ⟨C', by rw [hCstep, hSelf]; grind, fun k hk => ?_⟩, ?_⟩
  · by_cases hlt : k.val < g
    · dsimp only [C']; simp only [show k.val ≠ g by omega, ↓reduceIte]; exact hCBd k hlt
    · have hkLt : k.val < g + 1 := hk
      have hkEq : k = gF := Fin.ext (by dsimp only [gF]; omega)
      rw [hkEq]; dsimp only [C', gF]; simp only [↓reduceIte]; exact hogSnd
  · rw [hgNext, hStepL, hStepD, hcastSz, hcastG]; dsimp only [gF] at hogGap ⊢; grind

private def DlLoop2Inv {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (probPtr betaPtr thetaPtr outPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop)
    (omHi g : BitVec 64) (ml : Mem 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  g.toNat ≤ P.effNg ∧ f64IsFinite omHi = true ∧
  (f64ValRat omHi).abs ≤
    4 * (((if hlt : g.toNat < P.effNg then P.g0 ⟨g.toNat,
      hlt⟩ else P.p : Nat) : Rat) / (P.p : Rat)) *
      T2.M_conj_t2 ∧
  ∃ outL : BwenCertOutStruct,
    outL.P_hi = out0.P_hi ∧
    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ Rm) ml ∧
    (∃ C : Fin P.effNg → Rat,
      finSum (fun k => if k.val < g.toNat then C k else 0) ≤ f64ValRat omHi ∧
      ∀ k : Fin P.effNg, k.val < g.toNat → P.BlockConjBound k (P.xtVec θ) (C k)) ∧
    finSum (fun k : Fin P.effNg => if k.val < g.toNat then
        P.blockPen k T2.βstar (T2.sStar k) - rangeSum (P.g0 k) (P.g1 k) (fun j =>
          T2.βstar j * P.xtVec θ j)
      else 0) + f64ValRat omHi ≤
    T2.C_blk_dual * finSum (fun k : Fin P.effNg => if k.val < g.toNat then
        rangeSum (P.g0 k) (P.g1 k) (fun j => ratSq (β j - T2.βstar j)) else 0) +
    ((if hlt : g.toNat < P.effNg then P.g0 ⟨g.toNat, hlt⟩ else P.p : Nat) : Rat) *
      (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
        T2.E_coord_dual_fp) +
    (g.toNat : Rat) * (T2.E_blk_dual_fp + 28 * u64 * T2.M_conj_t2 + 4 * eta64)

/-- **Tier-2 Completeness for `bwen_dual_lower` (`<= std3`, zero `maxHeartbeats` overrides).** -/
public theorem bwen_dual_lower_t2_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64CompSpec)
    (hGrpConj : Γ.Has "bwen_group_conj_hi" bwenGroupConjHiT2CompSpec) :
    ∀ xs m Q X, bwenDualLowerT2CompSpec xs m Q X → Func.wp Γ bwen_dual_lower_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, betaWs, thetaWs, out0, Rm, hm, hVal, hbetaNe, hbetaL, hthetaL,
      hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp, hThetaBd, hQ⟩
  unfold Func.wp bwen_dual_lower_body
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP _ := ⟨hQ⟩; clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hPngPos : 0 < P.ng := T2.hngPos
  have hngNe0 : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := by rw [h]; rfl
    omega
  have hEffEq : P.effNg = P.ng := by
    unfold UnifiedProb.effNg; have hne : (P.ng == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hn1 := P.hn.1; have hnM := P.hn.2; have hpM := P.hp.2;
    have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMrH222 := (t2_pow2_bounds T2).2.1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hnM
  have hYR870 : (ps.n.toNat : Rat) * T2.R.M_y * T2.boxReg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 :=
      pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMy hn20 T2.R.hNoOverflow.2.1 (by
      omega : (20 : Int) +
      100 ≤ 120)
    have h2 :=
      pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMy) T2.boxReg.M_rHat_nonneg h1 hMrH222
      (by omega : (120 : Int) + 222 ≤ 342)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hRR870 : (ps.n.toNat : Rat) * ratSq T2.boxReg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 :=
      pow2Z_mul_le_z T2.boxReg.M_rHat_nonneg T2.boxReg.M_rHat_nonneg hMrH222 hMrH222
      (by omega : (222 : Int) + 222 ≤ 444)
    have h2 :=
      pow2Z_mul_le_z Rat.natCast_nonneg (ratSq_nonneg _) hn20 h1 (by omega : (20 : Int) + 444 ≤ 464)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  let Rprob : Mem 64 → Prop :=
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws)
  have hProbEq : ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr outS ⋆ Rm) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
          outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
        (Rprob ⋆ array64 betaPtr betaWs ⋆ Rm)) m0 := fun outS m0 => by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
    dsimp only [Rprob]; constructor <;> intro h <;> exact sep_cast h (by sep_perm)
  have hm0 := (hProbEq out0 mem).mp hm; clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: verify finiteness of `theta[0..n)`
      refine wp_loop_inv_same (ts := [i64]) (fun (i, ()) => i.toNat ≤ P.n) (fun (i, ()) =>
        P.n - i.toNat)
        (fun Jt hJt => by sym => fsteps; tactic => exact Nat.zero_le _)
        (fun Jt (i, ()) hiLe ihT => ?_)
      sym =>
        fsteps_nogrp
        · tactic =>
            have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega);
            rw [hi1]; omega
        · tactic =>
            have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega);
            rw [hi1]; omega
        · tactic =>
            have hiLt : i.toNat < P.n := by omega
            have hgt := getElem_eq_getD thetaWs 0#64 (i := i.toNat) (j := i.toNat) (by omega) rfl
            exact False.elim (not_iv_is_finite_false (hgt.symm ▸ (hThetaBd ⟨i.toNat,
              hiLt⟩).1) (by assumption))
        · ftactic =>
            have hmDot : (cell64 (outPtr + 32#64) out0.tmp_lo ⋆
              cell64 (outPtr + 40#64) out0.tmp_hi ⋆
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                  BwenCertOutRest outPtr out0 ⋆ Rm)) mem := by
              have hm := (hProbEq out0 mem).mpr hm0
              rw [bwenCertOutMem_split_tmp_t2] at hm; exact sep_cast hm (by sep_perm)
            have hYT : ∀ mR,
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                  BwenCertOutRest outPtr out0 ⋆ Rm) mR →
                (∃ Ra, (array64 ps.pY pb.yWs ⋆ Ra) mR) ∧ (∃ Rb,
                  (array64 thetaPtr thetaWs ⋆ Rb) mR) := fun mR hmR =>
              ⟨by unfold ProbMem at hmR
                  exact ⟨BwenProbMem probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    (if ps.nGroups = 0#64 then emp
                     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                          array64 ps.pGroupW pb.gWws) ⋆
                    array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                      BwenCertOutRest outPtr out0 ⋆ Rm,
                    sep_cast hmR (by sep_perm)⟩,
               ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenCertOutRest outPtr out0 ⋆ Rm,
                sep_cast hmR (by sep_perm)⟩⟩
            refine head_wp_call (vs :=
              (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
              (hDot (ps.pY, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) mem _ X
                ⟨pb.yWs, thetaWs, out0.tmp_lo, out0.tmp_hi, _, T2.R.M_y, T2.boxReg.M_rHat, hmDot,
                  hYT,
                  by omega, by omega, by omega, by omega, T2.R.hMy, T2.boxReg.M_rHat_nonneg, hYR870,
                  fun i => by
                    have hYi := hYVal ⟨i.val, by omega⟩; have hTi := hThetaBd ⟨i.val, by omega⟩
                    exact ⟨hYi.1, by rw [hYi.2]; exact T2.R.hy ⟨i.val, by omega⟩, hTi.1, hTi.2.1⟩,
                  fun lo1 hi1 m1 hm1 hlo1F _ hlo1Lo hlo1Hi _ _ => ?_⟩)
            let out1 : BwenCertOutStruct := { out0 with tmp_lo := lo1, tmp_hi := hi1 }
            have hm1Re : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
              array64 thetaPtr thetaWs ⋆
                BwenCertOutMem outPtr out1 ⋆ Rm) m1 := by
              rw [← bwenCertOutMem_join_tmp_t2 outPtr out0 lo1 hi1];
                exact sep_cast hm1 (by sep_perm)
            have hm1Exp := (hProbEq out1 m1).mp hm1Re; clear hm1
            rw [dot_eq_prob_y_t2 (fun i => (hYVal i).2) hPn] at hlo1Lo hlo1Hi; rw [hPn] at hlo1Lo
            dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                have hmNorm : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                  cell64 (outPtr + 40#64) out1.tmp_hi ⋆
                    array64 thetaPtr thetaWs ⋆
                    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenCertOutRest outPtr out1 ⋆
                      Rm)) m1 := by
                  rw [bwenCertOutMem_split_tmp_t2] at hm1Re; exact sep_cast hm1Re (by sep_perm)
                refine head_wp_call (vs := (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
                  (hNorm (thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m1 _ X
                    ⟨thetaWs, out1.tmp_lo, out1.tmp_hi, _, T2.boxReg.M_rHat, hmNorm,
                      by omega, by omega, by omega, T2.boxReg.M_rHat_nonneg, hRR870,
                      fun i => ⟨(hThetaBd ⟨i.val, by omega⟩).1, (hThetaBd ⟨i.val, by omega⟩).2.1⟩,
                      fun lo2 hi2 m2 hm2 _ hhi2F _ _ hhi2Lo hhi2Hi => ?_⟩)
                let out2 : BwenCertOutStruct := { out1 with tmp_lo := lo2, tmp_hi := hi2 }
                have hm2Re : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆
                    BwenCertOutMem outPtr out2 ⋆ Rm) m2 := by
                  rw [← bwenCertOutMem_join_tmp_t2 outPtr out1 lo2 hi2];
                    exact sep_cast hm2 (by sep_perm)
                have hm2Exp := (hProbEq out2 m2).mp hm2Re; clear hm2
                rw [normSq_congr_dim_t2 hPn thetaWs] at hhi2Lo hhi2Hi; rw [hPn] at hhi2Hi
                dsimp only
                have hhi2NN : 0 ≤ f64ValRat hi2 := Rat.le_trans (normSq_nonneg θ) hhi2Lo
                have hhi2_900 : f64ValRat hi2 ≤ pow2Z 900 := by
                  have hNormUb : normSq θ ≤ (P.n : Rat) * ratSq T2.boxReg.M_rHat := by
                    unfold normSq; rw [← finSum_const (n := P.n)]
                    exact finSum_le fun i =>
                      rat_sq_le_sq_of_abs_le (by
                      rw [rat_abs_of_nn T2.boxReg.M_rHat_nonneg];
                      exact (hThetaBd i).2.1)
                  have h32nu : 32 * (P.n : Rat) * u64 ≤ 1 := by
                    have h32 : 32 * (P.n : Rat) ≤ pow2Z 25 := by
                      have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 32)
                      have h25 : (32 : Rat) * pow2Z 20 = pow2Z 25 := by
                        rw [show (25 : Int) = ((5 : Nat) : Int) + 20 by omega, pow2Z_add,
                          pow2Z_nat_eq 5]; grind
                      grind only
                    have hm := pow2Z_mul_le_z (by
                      have := Rat.natCast_nonneg (a := P.n);
                      grind) (Rat.le_of_lt u64_pos)
                      h32 u64_le_pow2Z_z (by omega : (25 : Int) + (-53) ≤ 0)
                    rwa [pow2Z_zero] at hm
                  have h32ne : 32 * (P.n : Rat) * eta64 ≤ pow2Z 870 := by
                    have h32 : 32 * (P.n : Rat) ≤ pow2Z 25 := by
                      have := Rat.mul_le_mul_of_nonneg_left hn20 (by decide : (0 : Rat) ≤ 32)
                      have h25 : (32 : Rat) * pow2Z 20 = pow2Z 25 := by
                        rw [show (25 : Int) = ((5 : Nat) : Int) + 20 by omega, pow2Z_add,
                          pow2Z_nat_eq 5]; grind
                      grind only
                    exact pow2Z_mul_le_z (by
                      have := Rat.natCast_nonneg (a := P.n);
                      grind) (Rat.le_of_lt eta64_pos)
                      h32 eta64_le_pow2Z_z (by omega)
                  have hm :=
                    Rat.mul_le_mul_of_nonneg_right h32nu (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                    P.n)) (ratSq_nonneg T2.boxReg.M_rHat))
                  have h872 : pow2Z 872 = 4 * pow2Z 870 := by
                    rw [show (872 : Int) = ((2 : Nat) : Int) + 870 by omega, pow2Z_add,
                      pow2Z_nat_eq 2]; grind
                  have := pow2Z_pos 870; rw [hPn] at hRR870
                  exact Rat.le_trans (by
                    grind : f64ValRat hi2 ≤
                    pow2Z 872) (pow2Z_le_of_le (by omega))
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (hi2, ())) rfl
                      (hSqrtHi (hi2, ()) m2 _ X ⟨hhi2F, hhi2NN, hhi2_900,
                        fun tauHi htauF htauNN htauSq0 htauSqrtUb => ?_⟩)
                    have hFit := DualLowerCompMath.dualLowerComp_fit_ub T2.boxReg (fun i =>
                      (hThetaBd i).2.1)
                      hlo1Lo hlo1Hi hhi2Lo hhi2Hi htauNN htauSqrtUb
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (0x3FE0000000000000#64, hi2, ())) rfl
                          (hMulHi (0x3FE0000000000000#64, hi2, ()) m2 _ X
                            ⟨f64IsFinite_half, hhi2F, by rw [f64ValRat_half]; exact hFit.2.1,
                              fun halfTt hhalfF hhalfGe hhalfLe => ?_⟩)
                        rw [f64ValRat_half] at hhalfGe hhalfLe
                        obtain ⟨hdiff950, hStepDf⟩ := hFit.2.2 halfTt hhalfGe hhalfLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (lo1, halfTt, ())) rfl
                              (hSubLo (lo1, halfTt, ()) m2 _ X ⟨hlo1F, hhalfF, hdiff950,
                                fun dualFitLo hdfF hdfGe hdfLe => ?_⟩)
                            obtain ⟨hdfUb, hdfLo, hdfAbs⟩ := hStepDf dualFitLo hdfGe hdfLe
                            sym =>
                              fsteps_nogrp
                              fjoin0_same False
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join_same_eb (ts := [i64]) (fun xs =>
                                    xs.1.toNat = P.effNg)
                                    (fun _ _ => by sym => fsteps; tactic => rw [hEffEq]; exact hPng)
                                    (fun _ (ng, ()) hngEq => ?_)
                                  peel_blocks; dsimp only at hngEq
                                  -- Loop 2 (`g < ng = P.effNg`): call `bwen_group_conj_hi` for each
                                  -- block!
                                  refine wp_loop_inv (ts := [f64, i64])
                                    (fun (omHi, g, ()) ml =>
                                      DlLoop2Inv T2 probPtr betaPtr thetaPtr outPtr ps pb betaWs
                                      thetaWs out0 Rm omHi g ml)
                                    (fun (_, g, ()) _ => P.effNg - g.toNat)
                                    (fun Jg hJg => by
                                      sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          have hEffPos : 0 < P.effNg := by
                                            unfold UnifiedProb.effNg;
                                            rw [hEffEq]; exact hPngPos
                                          have h0sum : finSum (fun _ : Fin P.effNg =>
                                            (0 : Rat)) = 0 := by rw [finSum_const]; grind
                                          have hg00 : P.g0 ⟨0, hEffPos⟩ = 0 := P.hgPtr0
                                          refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_, out2, rfl,
                                            hm2Re,
                                            ⟨fun _ => 0, ?_, fun _ h => by simp at h⟩, ?_⟩
                                          · have h0bv : (0 : BitVec 64).toNat = 0 := rfl
                                            simp only [h0bv, hEffPos, ↓reduceDIte, hg00,
                                              Iv64ScalarComp.f64ValRat_zero',
                                              show (0 : Rat).abs = 0 by decide,
                                                show ((0 : Nat) : Rat) = 0 from rfl]
                                            have h0div : (0 : Rat) / (P.p : Rat) = 0 := by grind
                                            rw [h0div]; grind only
                                          · change finSum (fun k : Fin P.effNg =>
                                              if k.val < 0 then (0 : Rat) else 0) ≤ f64ValRat 0#64
                                            simp only [Nat.not_lt_zero, ↓reduceIte, h0sum,
                                              f64ValRat_zero]; exact Rat.le_refl
                                          · have h0bv : (0 : BitVec 64).toNat = 0 := rfl
                                            simp only [h0bv, Nat.not_lt_zero, ↓reduceIte, h0sum,
                                              hEffPos, ↓reduceDIte, hg00,
                                              Iv64ScalarComp.f64ValRat_zero',
                                                show ((0 : Nat) : Rat) = 0 from rfl]
                                            grind only)
                                    (fun Jg (omHi, g, ()) ml hinvG ihG => ?_)
                                  rcases hinvG with ⟨hgLe, homF, homAbs, outL, hpL, hml,
                                    ⟨C, hCSum, hCBd⟩, homGap⟩
                                  have hmlExp := (hProbEq outL ml).mp hml
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hgLt : g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                                        let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                                        simp only [hgLt, ↓reduceDIte] at homAbs homGap
                                        refine head_wp_call (vs :=
                                          (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ())) rfl
                                          (hGrpConj (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi,
                                            ()) ml _ X
                                            ⟨ps, pb, P, T2, hgLt, betaWs, thetaWs, outL, Rm, hml,
                                              hVal, hbetaNe, hbetaL, hthetaL,
                                              hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp,
                                                hThetaBd, htauF, htauNN,
                                              Rat.le_trans hhi2Lo htauSq0, hFit.1,
                                              fun ogHi outL' ml' _ hp' _ _ _ _ _ hml' hogF hogSnd
                                                hogAbs hogGap => ?_⟩)
                                        have hml'Exp := (hProbEq outL' ml').mp hml'
                                        have hAddStep := t2_dl_om_add_step T2 gF homAbs hogAbs
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine head_wp_call (vs := (omHi, ogHi, ())) rfl
                                                (hAddHi (omHi, ogHi, ()) ml' _ X ⟨homF, hogF,
                                                  hAddStep.1,
                                                  fun omHi' homF' homGe' homLe' => ?_⟩)
                                              obtain ⟨homAbs', homUb'⟩ :=
                                                hAddStep.2 omHi' homGe' homLe'
                                              sym =>
                                                fsteps_nogrp
                                                · tactic =>
                                                    have hg1 : (g + 1).toNat = g.toNat + 1 :=
                                                      bv64_add1_toNat g (by
                                                      have := P.hng;
                                                      rw [hEffEq] at hgLt; omega)
                                                    rw [hg1]; omega
                                                · tactic =>
                                                    have hg1 : (g + 1).toNat = g.toNat + 1 :=
                                                      bv64_add1_toNat g (by
                                                      have := P.hng;
                                                      rw [hEffEq] at hgLt; omega)
                                                    have hStep :=
                                                      t2_dl_loop2_step_math T2 hgLt homAbs' homUb'
                                                      homGe' hCSum hCBd hogSnd homGap hogGap
                                                    refine ⟨by
                                                      rw [hg1];
                                                      exact Nat.succ_le_of_lt hgLt, homF',
                                                      by rw [hg1]; exact hStep.1,
                                                      outL', hp'.trans hpL, hml', by
                                                        rw [hg1];
                                                        exact hStep.2.1, by
                                                        rw [hg1];
                                                        exact hStep.2.2⟩
                                                · tactic =>
                                                    exact False.elim (not_iv_is_finite_false homF'
                                                    (by assumption))
                                          · tactic =>
                                              exact False.elim (not_iv_is_finite_false hogF
                                              (by assumption))
                                    ·
                                        -- Exit Loop 2 (`g = P.effNg`): `dLo = f64_sub_lo(dualFitLo,
                                        -- omHi)`!
                                      ftactic =>
                                        have hgNot : ¬g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg; rw [← hngEq]; assumption
                                        have hgEq : g.toNat = P.effNg := by
                                          unfold UnifiedProb.effNg at hgNot ⊢; omega
                                        rw [hgEq] at homAbs hCSum hCBd homGap
                                        simp only [Nat.lt_irrefl, ↓reduceDIte] at homAbs homGap
                                        have homAbs4 : (f64ValRat omHi).abs ≤ 4 * T2.M_conj_t2 := by
                                          have hpNe : (P.p : Rat) ≠ 0 := by
                                            have := Rat.natCast_lt_natCast.mpr P.hp.1; grind
                                          have h1 : (P.p : Rat) / (P.p : Rat) = 1 := by grind
                                          rw [h1] at homAbs; grind
                                        rw [t2_dl_prefix_eq_full] at hCSum
                                        rw [t2_dl_prefix_eq_full, t2_dl_prefix_eq_full] at homGap
                                        have hdfUb' : f64ValRat dualFitLo ≤ dot P.y θ -
                                          (1 / 2) * normSq θ := hdfUb
                                        have hdfLo' : dot P.y θ - (1 / 2) * normSq θ -
                                          80 * ((P.n : Rat) + 1) * u64 * T2.boxReg.M_dfit -
                                            80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo :=
                                              hdfLo
                                        have homGap' : finSum (fun k : Fin P.effNg =>
                                          P.blockPen k T2.βstar (T2.sStar k) -
                                            rangeSum (P.g0 k) (P.g1 k) (fun j =>
                                              T2.βstar j * P.xtVec θ j)) + f64ValRat omHi ≤
                                          T2.C_blk_dual * finSum (fun k : Fin P.effNg =>
                                            rangeSum (P.g0 k) (P.g1 k) (fun j =>
                                            ratSq (β j - T2.βstar j))) +
                                          (P.p : Rat) *
                                            (T2.C_coord_global * (normSq (vecSub β T2.βstar) +
                                            normSq (vecSub θ (P.res β))) + T2.E_coord_dual_fp) +
                                          (P.effNg : Rat) * (T2.E_blk_dual_fp +
                                            28 * u64 * T2.M_conj_t2 + 4 * eta64) := homGap
                                        have hFin := t2_dl_final_step T2 (fun i =>
                                          (hThetaBd i).2.2) hdfUb' hdfLo' hdfAbs homAbs4 homGap'
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine head_wp_call (vs := (dualFitLo, omHi, ())) rfl
                                              (hSubLo (dualFitLo, omHi, ()) ml _ X ⟨hdfF, homF,
                                                hFin.1, fun dLo hdF hdGe hdLe => ?_⟩)
                                            obtain ⟨hdAbs, hGapFinal⟩ := hFin.2 dLo hdGe hdLe
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  let outF : BwenCertOutStruct :=
                                                    { outL with D_lo := dLo }
                                                  refine hQp.unbox outF _ hpL
                                                    ((hProbEq outF _).mpr ?_) hdF hdAbs ?_ hGapFinal
                                                  · dsimp only [outF]; framecalc
                                                  · exact ⟨C, by
                                                      dsimp only [outF];
                                                      grind, fun k => hCBd k k.isLt⟩
                                              · tactic =>
                                                  exact False.elim (not_iv_is_finite_false hdF
                                                  (by assumption))
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false htauF (by assumption))
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false hdfF (by assumption))

#assert_std3 bwen_dual_lower_t2_comp_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2DualLowerComp
