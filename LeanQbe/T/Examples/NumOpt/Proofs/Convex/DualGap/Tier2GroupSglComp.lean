/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupBwenComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupElitComp
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActive
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActiveWp
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglInact
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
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
# `NumOpt.Proofs.DualGap.Tier2GroupSglComp`: Complete `bwen_group_conj_hi` Tier-2 WP

Assembles Case 5 (`t2_case5_gen_sgl_wp`) and the top-level Tier-2 completeness proof
`bwen_group_conj_hi_t2_comp_wp` matching `bwenGroupConjHiT2CompSpec` (`<= std3`, zero
`maxHeartbeats` overrides) across ALL Tier-1 and Tier-2 block kinds (`BWEN`, `ELITIST`,
active `GROUP_SGL`, inactive `GROUP_SGL`)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupBwenComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInact
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

public section

/-! ## 1. Sub-AST Slices for `bwen_group_conj_hi` -/

private c0_subexpr! t2AfterHeaderSub from bwen_group_conj_hi_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr_slice! t2HeaderSlice from bwen_group_conj_hi_body at [] cut
  [kAfter at [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]]

private c0_subexpr! t2AfterDenomSub from t2AfterHeaderSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr! t2AfterOneMcSub from t2AfterDenomSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr! t2AfterNormSub from t2AfterOneMcSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr_slice! t2Norm1Slice from t2AfterHeaderSub at [] cut
  [kAfterDenom at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT]]

private c0_subexpr_slice! t2Norm2Slice from t2AfterDenomSub at [] cut
  [kAfterOneMc at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT]]

private c0_subexpr_slice! t2Norm3Slice from t2AfterOneMcSub at [] cut
  [kAfterNorm at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]

private c0_subexpr_slice! t2BranchSlice from t2AfterNormSub at [] cut
  [kCase1 at [to_group, body 0],
   kCase23 at [to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
               to_call "bwen_group_is_pure", callSkip, to_jnz, jnzT],
   kCase4 at [to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
              to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF, to_group, body 0],
   kCase5 at [to_group, entry, to_jnz, jnzF, to_jnz, jnzF,
              to_call "bwen_group_is_pure", callSkip, to_jnz, jnzF,
              to_group, entry, to_jnz, jnzF, to_jnz, jnzF]]

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 2. Case 5 Combiner (`t2_case5_gen_sgl_wp`, `<= std3`) -/

private theorem f64_zero_mul_add_step {a b : BitVec 64} (haF : f64IsFinite a = true)
    (hbF : f64IsFinite b = true) (ha0 : f64ValRat a = 0) (hb0 : f64ValRat b = 0) :
    f64IsFinite (f64Mul b b) = true ∧ f64ValRat (f64Mul b b) = 0 ∧
    f64IsFinite (f64Add a (f64Mul b b)) = true ∧ f64ValRat (f64Add a (f64Mul b b)) = 0 := by
  obtain ⟨_, hnoM⟩ := fmul_nearestOrOverflow hbF hbF
  have hmF : f64IsFinite (f64Mul b b) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hnoM (pow2Z_le_lt_maxFinP_1000
      (by
        rw [hb0, show (0 * 0 : Rat).abs = 0 by unfold Rat.abs; grind];
        exact Rat.le_of_lt (pow2Z_pos 950)) (by omega))
  have hm0 : f64ValRat (f64Mul b b) = 0 := by
    have hnear := (fmul_isNearestF64 hbF hbF hmF).2 0#64 f64IsFinite_zero
    rw [hb0, f64ValRat_zero, show (0 * 0 : Rat) = 0 by grind,
      show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind] at hnear
    have h0 : (f64ValRat (f64Mul b b) - 0).abs = 0 := by
      have := rat_abs_nonneg (f64ValRat (f64Mul b b) - 0); grind
    rw [rat_abs_eq] at h0; split at h0 <;> grind
  obtain ⟨_, hnoA⟩ := fadd_nearestOrOverflow haF hmF
  have haF' : f64IsFinite (f64Add a (f64Mul b b)) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hnoA (pow2Z_le_lt_maxFinP_1000
      (by
        rw [ha0, hm0, show (0 + 0 : Rat).abs = 0 by unfold Rat.abs; grind];
        exact Rat.le_of_lt (pow2Z_pos 950)) (by omega))
  have ha0' : f64ValRat (f64Add a (f64Mul b b)) = 0 := by
    have hnear := (fadd_isNearestF64 haF hmF haF').2 0#64 f64IsFinite_zero
    rw [ha0, hm0, f64ValRat_zero, show (0 + 0 : Rat) = 0 by grind,
      show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind] at hnear
    have h0 : (f64ValRat (f64Add a (f64Mul b b)) - 0).abs = 0 := by
      have := rat_abs_nonneg (f64ValRat (f64Add a (f64Mul b b)) - 0); grind
    rw [rat_abs_eq] at h0; split at h0 <;> grind
  exact ⟨hmF, hm0, haF', ha0'⟩

/-- Complete Case 5 (`case5GenSglSub`) WP covering both active (`0 < T2.sStar gF`) and inactive
(`T2.sStar gF = 0`) `GROUP_SGL` blocks (`<= std3`, zero `maxHeartbeats` overrides). -/
public theorem t2_case5_gen_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLoSh : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hIdent : Tier2InactiveIdentified P T2.βstar T2.sStar (fun c =>
      f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hQ : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp →
      Q (r, ()) ml) :
    wp Γ Q X (case5GenSglSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi)
      mem := by
  unfold case5GenSglSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hAddHiC : Γ.Has "f64_add_hi" f64AddHiCompSpec := f64AddHiComp_of_tight hAddHi
  have hMulHiC : Γ.Has "f64_mul_hi" f64MulHiCompSpec := f64MulHiComp_of_tight hMulHi
  have hSqrtHiC : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec := f64SqrtHiComp_of_det_tight hSqrtHi
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  have hSstarNN : 0 ≤ T2.sStar gF := (T2.hsc.2.2.1 gF).1
  -- Loop 5.0: `bnorm2 += beta[j] * beta[j]`
  refine wp_loop_inv_same (ts := [f64, i64])
    (fun (bn2, j, ()) =>
      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      f64IsFinite bn2 = true ∧ 0 ≤ f64ValRat bn2 ∧
      (T2.sStar gF = 0 → f64ValRat bn2 = 0) ∧
      (0 < T2.sStar gF →
        (1 - 4 * ((j.toNat - P.g0 gF : Nat) : Rat) * u64) * rangeSum (P.g0 gF) j.toNat (fun c =>
          ratSq (β c)) -
            4 * ((j.toNat - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat bn2 ∧
        f64ValRat bn2 ≤
          (1 + 4 * ((j.toNat - P.g0 gF : Nat) : Rat) * u64) * rangeSum (P.g0 gF) j.toNat (fun c =>
            ratSq (β c)) +
            4 * ((j.toNat - P.g0 gF : Nat) : Rat) * eta64))
    (fun (_, j, ()) => g1.toNat - j.toNat)
    (fun J50 hJ50 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
            rw [Iv64ScalarComp.f64ValRat_zero'];
            exact Rat.le_refl,
            fun _ => Iv64ScalarComp.f64ValRat_zero', fun _ => ?_⟩
          rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero']
          change (1 - 4 * 0 * u64) * 0 - 4 * 0 * eta64 ≤ 0 ∧
            0 ≤ (1 + 4 * 0 * u64) * 0 + 4 * 0 * eta64
          exact ⟨by grind, by grind⟩)
    (fun J50 (bn2, j, ()) hinv50 ih50 => ?_)
  rcases hinv50 with ⟨hjGe, hjLe, hbnF, hbnNN, hbnZero, hbnAct⟩
  sym =>
    fsteps_nogrp
    · tactic =>
        have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega); rw [hj1];
        omega
    · tactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjp : j.toNat < P.p := by omega
        have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
        have hget : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
        have hbjF := hBetaFin ⟨j.toNat, hjp⟩
        rename_i prod hRelM hRelA; revert r hRelA; intro bn2' hRelA
        rw [hget] at hRelM
        have hmEq := floatResultRel_mul_eq_f64Mul hbjF hbjF hRelM
        by_cases hs0 : T2.sStar gF = 0
        · have hbj0 : β ⟨j.toNat, hjp⟩ = 0 :=
            ((hIdent gF).2 hKindSgl hgwPos hs0) ⟨j.toNat, hjp⟩ (by
            dsimp only;
            omega) (by dsimp only; omega)
          have hStep0 := f64_zero_mul_add_step hbnF hbjF (hbnZero hs0) hbj0
          rw [hmEq] at hRelA
          have haEq := floatResultRel_add_eq_f64Add hbnF hStep0.1 hRelA
          rw [haEq, hj1]; exact ⟨by omega, by omega, hStep0.2.2.1, by
            rw [hStep0.2.2.2];
            exact Rat.le_refl,
            fun _ => hStep0.2.2.2, fun h => by grind⟩
        · have hsPos : 0 < T2.sStar gF := by grind
          have hm4 : P.g1 gF - P.g0 gF ≤ 4 := T2.hSglActiveSz gF hKindSgl hgwPos hsPos
          have hStep := t2_sgl_act_bnorm2_step T2 hBoxFeas (g0 := P.g0 gF) (j := j.toNat)
            (by omega) hjp (by omega) hbnF hbnNN hbjF rfl (hbnAct hsPos).1 (hbnAct hsPos).2
          rw [hmEq] at hRelA
          have haEq := floatResultRel_add_eq_f64Add hbnF hStep.1 hRelA
          rw [haEq, hj1]
          exact ⟨by omega, by omega, hStep.2.1, hStep.2.2.1, fun h => by grind, fun _ =>
            hStep.2.2.2⟩
    · -- Exit Loop 5.0 (`j = g1`): dispatch active (`bn2 > 0`) vs inactive (`bn2 = 0`)!
      ftactic =>
        have hjEq : j.toNat = P.g1 gF := by omega
        rw [hjEq] at hbnAct
        sym =>
          fjoin (fun (jJ, scaleJ, _) mJ =>
            T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
              betaWs thetaWs out0 R (fcmpLeaf .gt .d bn2 0#64) scaleJ mJ)
          · ftactic =>
              rename_i mJ hJ5
              exact t2_case5_loop12_wp (tauHi :=
                tauHi) T2 hAddHiC hSubLo hSubHi hDotNorm hEncPair hCoord
                hVal hbetaNe hbetaLen hthetaL hBetaFin hBoxFeas hβNear
                (fun i =>
                  ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩) hg0Eq hg1Eq hKindSgl hgwPos hCtx hJ5 hQ
          · fstep
            · ftactic =>
                have hGt : fcmpLeaf .gt .d bn2 0#64 = true := by assumption
                have hsPos : 0 < T2.sStar gF := by
                  by_cases hs0 : T2.sStar gF = 0
                  · exfalso; have h1 := (fcmpLeaf_eq_rat_gt hbnF f64IsFinite_zero).mp hGt
                    rw [hbnZero hs0, f64ValRat_zero] at h1; grind
                  · grind
                have hm4 : P.g1 gF - P.g0 gF ≤ 4 := T2.hSglActiveSz gF hKindSgl hgwPos hsPos
                have hm4R : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ 4 := Rat.natCast_le_natCast.mpr hm4
                have hbnLo16 : (1 - 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
                  ratSq (β c)) - 16 * eta64 ≤ f64ValRat bn2 := by
                  have h1 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt u64_pos)
                  have h2 :=
                    Rat.mul_le_mul_of_nonneg_right (by
                    grind : 1 - 16 * u64 ≤ 1 -
                    4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64)
                    (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun c =>
                      ratSq (β c)) fun _ _ _ => ratSq_nonneg _)
                  have h3 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt eta64_pos)
                  have := (hbnAct hsPos).1; grind
                have hbnUb16 : f64ValRat bn2 ≤
                  (1 + 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
                  ratSq (β c)) + 16 * eta64 := by
                  have h1 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt u64_pos)
                  have h2 :=
                    Rat.mul_le_mul_of_nonneg_right (by
                    grind : 1 +
                    4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 ≤ 1 + 16 * u64)
                    (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun c =>
                      ratSq (β c)) fun _ _ _ => ratSq_nonneg _)
                  have h3 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt eta64_pos)
                  have := (hbnAct hsPos).2; grind
                fsplit_wp (t2_case5a_sgl_wp (bnorm2 :=
                  bn2) T2 hDn hAddHi hMulLoSh hMulHi hDivLo hSqrtHi
                  hbetaNe hbetaLen hBetaFin hBoxFeas hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4
                  hgwF hgwV hbnF hbnLo16 hbnUb16 hGt hPres0 hf0)
                · assumption
            · ftactic =>
                have hNotGt : fcmpLeaf .gt .d bn2 0#64 = false := by assumption
                have hs0 : T2.sStar gF = 0 := by
                  by_cases h0 : T2.sStar gF = 0
                  · exact h0
                  · exfalso
                    have hsPos : 0 < T2.sStar gF := by grind
                    have hm4 : P.g1 gF - P.g0 gF ≤ 4 := T2.hSglActiveSz gF hKindSgl hgwPos hsPos
                    have hm4R : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ 4 :=
                      Rat.natCast_le_natCast.mpr hm4
                    have hbnLo16 : (1 - 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
                      ratSq (β c)) - 16 * eta64 ≤ f64ValRat bn2 := by
                      have h1 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt u64_pos)
                      have h2 :=
                        Rat.mul_le_mul_of_nonneg_right (by
                        grind : 1 - 16 * u64 ≤ 1 -
                        4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64)
                        (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun c =>
                          ratSq (β c)) fun _ _ _ => ratSq_nonneg _)
                      have h3 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt eta64_pos)
                      have := (hbnAct hsPos).1; grind
                    have hbnUb16 : f64ValRat bn2 ≤
                      (1 + 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
                      ratSq (β c)) + 16 * eta64 := by
                      have h1 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt u64_pos)
                      have h2 :=
                        Rat.mul_le_mul_of_nonneg_right (by
                        grind : 1 +
                        4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 ≤ 1 + 16 * u64)
                        (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun c =>
                          ratSq (β c)) fun _ _ _ => ratSq_nonneg _)
                      have h3 := Rat.mul_le_mul_of_nonneg_right hm4R (Rat.le_of_lt eta64_pos)
                      have := (hbnAct hsPos).2; grind
                    obtain ⟨_, _, _, hS2lo, _, hS2hi⟩ :=
                      t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
                    have hpos :=
                      (t2_sgl_act_init_scale T2 gF hKindSgl hgwPos hS2lo hS2hi hgwF hgwV hbnF
                      hbnLo16 hbnUb16).1
                    have hcmp :=
                      (fcmpLeaf_eq_rat_gt hbnF f64IsFinite_zero).mpr (by
                      rw [f64ValRat_zero];
                      exact hpos)
                    rw [hcmp] at hNotGt; cases hNotGt
                fsplit_wp (t2_case5b_sgl_wp (bnorm2 := bn2) (tauHi :=
                  tauHi) T2 hAddHiC hSubLo hSubHi hMulHiC hSqrtHiC
                  hDotNorm hEncPair hCoord hVal hbetaNe hthetaL hβNear hIdentFp hThetaBd
                  hg0Eq hg1Eq hKindSgl hgwPos hs0 hgwF hgwV hNotGt hCtx hPres0 hf0 hQ)
                · assumption

/-! ## 3. Header & Dispatch Slices (`<= std3`, zero `maxHeartbeats` overrides) -/

private theorem t2_bwen_group_conj_header_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {kAfter : Val i64 → Val i64 → Val i64 → Val i32 → Val f64 → Expr Val Cont [f64]}
    (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) (hgF : gF = ⟨g.toNat, hg⟩)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hK : ∀ g0 g1 kd gw,
      g0.toNat = P.g0 gF → g1.toNat = P.g1 gF →
      decodeBlockKind kd.toNat = some (P.gKind gF) →
      f64IsFinite gw = true → f64ValRat gw = P.gWeight gF →
      wp Γ Q X (kAfter ps.n g0 g1 kd gw) mem) :
    wp Γ Q X (t2HeaderSlice probPtr g kAfter) mem := by
  subst hgF; unfold t2HeaderSlice
  have hpM := P.hp.2; have hngP := P.hng; have hPng := hVal.2.2.1; have hPngPos := T2.hngPos
  have hngNe : ps.nGroups ≠ 0#64 := fun h => by
    have : ps.nGroups.toNat = 0 := (by rw [h]; rfl);
    omega
  have hEffEq : P.effNg = P.ng := by
    unfold UnifiedProb.effNg;
    simp [beq_false_of_ne (by omega : P.ng ≠ 0)]
  have hLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPngPos
  have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPngPos
  have hPos := hf0; unfold GrpFlat GrpRest at hPos; simp only [hngNe, ↓reduceIte] at hPos
  sym =>
    fsteps_nogrp
    fjoin_same (fun (g0 : BitVec 64) => g0.toNat = P.g0 ⟨g.toNat, hg⟩)
    · ftactic =>
        rename_i g0 hg0
        sym =>
          fsteps_nogrp
          fjoin_same (fun (g1 : BitVec 64) => g1.toNat = P.g1 ⟨g.toNat, hg⟩)
          · ftactic =>
              rename_i g1 hg1
              sym =>
                fsteps_nogrp
                fjoin_same (fun (kd : BitVec 32) =>
                  decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hg⟩))
                · ftactic =>
                    rename_i kd hkd
                    sym =>
                      fsteps_nogrp
                      fjoin_same (fun (gw : BitVec 64) =>
                        f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight ⟨g.toNat, hg⟩)
                      · ftactic =>
                          rename_i gw hgwF hgwV; exact hK g0 g1 kd gw hg0 hg1 hkd hgwF hgwV
                      · fsteps_nogrp
                        tactic =>
                          rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat) (j :=
                          g.toNat) (by omega) rfl]; exact (hGpos.2 ⟨g.toNat, hg⟩).2
                · fsteps_nogrp
                  tactic =>
                    rw [getElem_eq_getD pb.gKindWs 0#32 (i := g.toNat) (j :=
                    g.toNat) (by omega) rfl]; exact (hGpos.2 ⟨g.toNat, hg⟩).1
          · fsteps_nogrp
            tactic =>
              have hg1N : (g + 1).toNat = g.toNat + 1 :=
                bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1) (j :=
                g.toNat + 1) (by omega) rfl]
              exact hGpos.1 ⟨g.toNat + 1, Nat.succ_lt_succ hg⟩
    · fsteps_nogrp
      tactic =>
        rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat) (j :=
        g.toNat) (by omega) rfl]; exact hGpos.1 ⟨g.toNat, Nat.lt_succ_of_lt hg⟩

private theorem t2_norm1_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {mem : Mem 64}
    {kAfterDenom : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hChain1 : ((P.n : Rat) * u64).abs ≤ pow2Z 950)
    (hK : ∀ nuHi denomLo,
      f64IsFinite nuHi = true → (P.n : Rat) * u64 ≤ f64ValRat nuHi →
      f64ValRat nuHi ≤ (P.n : Rat) * u64 + 4 * u64 * ((P.n : Rat) * u64).abs + 4 * eta64 →
      f64IsFinite denomLo = true →
      1 - f64ValRat nuHi - 4 * u64 * (1 - f64ValRat nuHi).abs - 4 * eta64 ≤ f64ValRat denomLo →
      f64ValRat denomLo ≤ 1 - f64ValRat nuHi →
      (∀ (_ : (1 - f64ValRat nuHi).abs ≤ pow2Z 950), True) →
      (0 < f64ValRat denomLo →
        wp Γ Q X (kAfterDenom (f64OfInt (ps.n.toNat : Int)) nuHi denomLo) mem))
    (h1mnu : ∀ nuHi, (P.n : Rat) * u64 ≤ f64ValRat nuHi →
      f64ValRat nuHi ≤ (P.n : Rat) * u64 + 4 * u64 * ((P.n : Rat) * u64).abs + 4 * eta64 →
      (1 - f64ValRat nuHi).abs ≤ pow2Z 950 ∧
      ∀ denomLo,
        1 - f64ValRat nuHi - 4 * u64 * (1 - f64ValRat nuHi).abs - 4 * eta64 ≤ f64ValRat denomLo →
        f64ValRat denomLo ≤ 1 - f64ValRat nuHi → (3 : Rat) / 4 ≤ f64ValRat denomLo) :
    wp Γ Q X (t2Norm1Slice ps.n kAfterDenom) mem := by
  unfold t2Norm1Slice
  have hPn := hVal.1; have hnM := P.hn.2
  have hnf := uitofp64_exact_lt_2_53 ps.n.toNat (by unfold bwenMaxDim at hnM; omega)
  have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (f64OfInt (ps.n.toNat : Int), 0x3CA0000000000000#64, ())) rfl
        (hMulHi (f64OfInt (ps.n.toNat : Int), 0x3CA0000000000000#64, ()) mem _ X
          ⟨hnf.1, f64IsFinite_u64, by
            rw [hnfV, f64ValRat_u64];
            exact hChain1, fun nuHi hnuF hnuGe hnuLe => ?_⟩)
      rw [hnfV, f64ValRat_u64] at hnuGe hnuLe
      obtain ⟨h1mnu950, hden34Fn⟩ := h1mnu nuHi hnuGe hnuLe; clear h1mnu
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (0x3FF0000000000000#64, nuHi, ())) rfl
            (hSubLo (0x3FF0000000000000#64, nuHi, ()) mem _ X
              ⟨f64IsFinite_one, hnuF, by
                rw [f64ValRat_one];
                exact h1mnu950, fun denomLo hdenF hdenGe hdenLe => ?_⟩)
          rw [f64ValRat_one] at hdenGe hdenLe
          have hden34 := hden34Fn denomLo hdenGe hdenLe; clear hden34Fn
          have hdenPos : 0 < f64ValRat denomLo := by grind
          sym =>
            fsteps_nogrp
            fjoin0_same False
            fsteps_nogrp
            · ftactic =>
                exact hK nuHi denomLo hnuF hnuGe hnuLe hdenF hdenGe hdenLe (fun _ =>
                trivial) hdenPos
            · tactic =>
                have hgt := (fcmpLeaf_gt_zero_iff hdenF).mpr hdenPos
                have hfl : fcmpLeaf .gt .d denomLo 0#64 = false := (by assumption)
                rw [hgt] at hfl; cases hfl
            · tactic => exact False.elim (not_iv_is_finite_false hdenF (by assumption))

private theorem t2_norm2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {nuHi denomLo : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
      {mem : Mem 64}
    {kAfterOneMc : Val f64 → Val f64 → Val f64 → Expr Val Cont [f64]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hnuF : f64IsFinite nuHi = true) (hdenF : f64IsFinite denomLo = true) (hdenPos : 0 <
      f64ValRat denomLo)
    (hChain21 : ((P.n : Rat) * (2 * eta64)).abs ≤ pow2Z 950)
    (hcoeff950 : (f64ValRat nuHi / f64ValRat denomLo).abs ≤ pow2Z 950)
    (hChainMid : ∀ coeffHi,
      f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi →
      f64ValRat coeffHi ≤ f64ValRat nuHi / f64ValRat denomLo +
        4 * u64 * (f64ValRat nuHi / f64ValRat denomLo).abs + 4 * eta64 →
      (1 - f64ValRat coeffHi).abs ≤ pow2Z 950 ∧
      ∀ nEtaHi, (P.n : Rat) * (2 * eta64) ≤ f64ValRat nEtaHi →
        f64ValRat nEtaHi ≤ (P.n : Rat) * (2 * eta64) + 4 * u64 * ((P.n : Rat) * (2 * eta64)).abs +
          4 * eta64 →
        (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 950 ∧
        ∀ etaN, f64ValRat nEtaHi / f64ValRat denomLo ≤ f64ValRat etaN →
          f64ValRat etaN ≤ f64ValRat nEtaHi / f64ValRat denomLo +
            4 * u64 * (f64ValRat nEtaHi / f64ValRat denomLo).abs + 4 * eta64 →
          ∀ oneMcLo,
            1 - f64ValRat coeffHi - 4 * u64 * (1 - f64ValRat coeffHi).abs - 4 * eta64 ≤
            f64ValRat oneMcLo →
            f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi → (3 : Rat) / 4 ≤ f64ValRat oneMcLo)
    (hK : ∀ coeffHi nEtaHi etaN oneMcLo,
      f64IsFinite coeffHi = true →
      f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi →
      f64ValRat coeffHi ≤ f64ValRat nuHi / f64ValRat denomLo +
        4 * u64 * (f64ValRat nuHi / f64ValRat denomLo).abs + 4 * eta64 →
      (P.n : Rat) * (2 * eta64) ≤ f64ValRat nEtaHi →
      f64ValRat nEtaHi ≤ (P.n : Rat) * (2 * eta64) + 4 * u64 * ((P.n : Rat) * (2 * eta64)).abs +
        4 * eta64 →
      f64IsFinite etaN = true →
      f64ValRat nEtaHi / f64ValRat denomLo ≤ f64ValRat etaN →
      f64ValRat etaN ≤ f64ValRat nEtaHi / f64ValRat denomLo +
        4 * u64 * (f64ValRat nEtaHi / f64ValRat denomLo).abs + 4 * eta64 →
      f64IsFinite oneMcLo = true →
      1 - f64ValRat coeffHi - 4 * u64 * (1 - f64ValRat coeffHi).abs - 4 * eta64 ≤
        f64ValRat oneMcLo →
      f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi → 0 < f64ValRat oneMcLo →
      wp Γ Q X (kAfterOneMc coeffHi etaN oneMcLo) mem) :
    wp Γ Q X (t2Norm2Slice (f64OfInt (ps.n.toNat : Int)) nuHi denomLo kAfterOneMc) mem := by
  unfold t2Norm2Slice
  have hPn := hVal.1; have hnM := P.hn.2
  have hnf := uitofp64_exact_lt_2_53 ps.n.toNat (by unfold bwenMaxDim at hnM; omega)
  have hnfV : f64ValRat (f64OfInt (ps.n.toNat : Int)) = (P.n : Rat) := by rw [hnf.2, hPn]
  have hdenNe : f64ValRat denomLo ≠ 0 := by grind
  refine head_wp_call (vs := (nuHi, denomLo, ())) rfl
    (hDivHi (nuHi, denomLo, ()) mem _ X ⟨hnuF, hdenF, hdenNe, hcoeff950,
      fun coeffHi hcoeffF hcoeffGe hcoeffLe => ?_⟩)
  obtain ⟨h1mc950, hM1⟩ := hChainMid coeffHi hcoeffGe hcoeffLe; clear hChainMid
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (f64OfInt (ps.n.toNat : Int), 1#64, ())) rfl
        (hMulHi (f64OfInt (ps.n.toNat : Int), 1#64, ()) mem _ X
          ⟨hnf.1, f64IsFinite_ivEta, by
            rw [hnfV, f64ValRat_ivEta];
            exact hChain21, fun nEtaHi hnEtaF hnEtaGe hnEtaLe => ?_⟩)
      rw [hnfV, f64ValRat_ivEta] at hnEtaGe hnEtaLe
      obtain ⟨heta950, hM2⟩ := hM1 nEtaHi hnEtaGe hnEtaLe; clear hM1 hChain21
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (nEtaHi, denomLo, ())) rfl
            (hDivHi (nEtaHi, denomLo, ()) mem _ X ⟨hnEtaF, hdenF, hdenNe, heta950,
              fun etaN hetaF hetaGe hetaLe => ?_⟩)
          have hM3 := hM2 etaN hetaGe hetaLe; clear hM2
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (0x3FF0000000000000#64, coeffHi, ())) rfl
                (hSubLo (0x3FF0000000000000#64, coeffHi, ()) mem _ X
                  ⟨f64IsFinite_one, hcoeffF, by
                    rw [f64ValRat_one];
                    exact h1mc950, fun oneMcLo homcF homcGe homcLe => ?_⟩)
              rw [f64ValRat_one] at homcGe homcLe
              have homc34 := hM3 oneMcLo homcGe homcLe; clear hM3
              have homcPos : 0 < f64ValRat oneMcLo := by grind
              sym =>
                fsteps_nogrp
                fjoin0_same False
                fsteps_nogrp
                · ftactic =>
                    exact hK coeffHi nEtaHi etaN oneMcLo hcoeffF hcoeffGe hcoeffLe hnEtaGe hnEtaLe
                      hetaF hetaGe hetaLe homcF homcGe homcLe homcPos
                · tactic =>
                    have hgt := (fcmpLeaf_gt_zero_iff homcF).mpr homcPos
                    have hfl : fcmpLeaf .gt .d oneMcLo 0#64 = false := (by assumption)
                    rw [hgt] at hfl; cases hfl
                · tactic => exact False.elim (not_iv_is_finite_false homcF (by assumption))

private theorem t2_norm3_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {tauHi coeffHi etaN oneMcLo : BitVec 64} {mem : Mem 64}
    {kAfterNorm : Val f64 → Val f64 → Expr Val Cont [f64]}
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hTauF : f64IsFinite tauHi = true) (hcoeffF : f64IsFinite coeffHi = true)
    (hetaF : f64IsFinite etaN = true) (homcF : f64IsFinite oneMcLo = true)
    (homcPos : 0 < f64ValRat oneMcLo)
    (hinv950 : (1 / f64ValRat oneMcLo).abs ≤ pow2Z 950)
    (hct950 : (f64ValRat coeffHi * f64ValRat tauHi).abs ≤ pow2Z 950)
    (hK : ∀ inv1mcHi ctHi,
      f64IsFinite inv1mcHi = true →
      1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi →
      f64ValRat inv1mcHi ≤ 1 / f64ValRat oneMcLo + 4 * u64 * (1 / f64ValRat oneMcLo).abs +
        4 * eta64 →
      f64IsFinite ctHi = true →
      f64ValRat coeffHi * f64ValRat tauHi ≤ f64ValRat ctHi →
      f64ValRat ctHi ≤ f64ValRat coeffHi * f64ValRat tauHi +
        4 * u64 * (f64ValRat coeffHi * f64ValRat tauHi).abs + 4 * eta64 →
      wp Γ Q X (kAfterNorm inv1mcHi ctHi) mem) :
    wp Γ Q X (t2Norm3Slice tauHi coeffHi etaN oneMcLo kAfterNorm) mem := by
  unfold t2Norm3Slice
  have homcNe : f64ValRat oneMcLo ≠ 0 := by grind
  refine head_wp_call (vs := (0x3FF0000000000000#64, oneMcLo, ())) rfl
    (hDivHi (0x3FF0000000000000#64, oneMcLo, ()) mem _ X
      ⟨f64IsFinite_one, homcF, homcNe, by
        rw [f64ValRat_one];
        exact hinv950, fun inv1mcHi hinvF hinvGe hinvLe => ?_⟩)
  rw [f64ValRat_one] at hinvGe hinvLe
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (coeffHi, tauHi, ())) rfl
        (hMulHi (coeffHi, tauHi, ()) mem _ X ⟨hcoeffF, hTauF, hct950, fun ctHi hctF hctGe hctLe =>
          ?_⟩)
      sym =>
        fsteps_nogrp
        fjoin0_same False
        fsteps_nogrp
        · ftactic => exact hK inv1mcHi ctHi hinvF hinvGe hinvLe hctF hctGe hctLe
        · tactic => exact False.elim (not_iv_is_finite_false hctF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hetaF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hinvF (by assumption))

private theorem t2_bwen_group_conj_branch_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {kCase1 : Expr Val Cont [f64]}
    {kCase23 : Val .bool → Expr Val Cont [f64]}
    {kCase4 : Expr Val Cont [f64]}
    {kCase5 : Expr Val Cont [f64]}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureT2CompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind gF))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hK1 : (P.gKind gF = .bwen ∨ P.gWeight gF = 0) → wp Γ Q X kCase1 mem)
    (hK23 : P.gKind gF = .elitist → 0 < P.gWeight gF → wp Γ Q X (kCase23 false) mem)
    (hK5 : P.gKind gF = .groupSgl → 0 < P.gWeight gF → wp Γ Q X kCase5 mem) :
    wp Γ Q X (t2BranchSlice probPtr betaPtr g0 g1 kd gw kCase1 kCase23 kCase4 kCase5) mem := by
  unfold t2BranchSlice
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  sym =>
    fjoin0_same (P.gKind gF = .bwen ∨ P.gWeight gF = 0)
    · ftactic => rename_i hBwenOrZero; exact hK1 hBwenOrZero
    · fsteps_nogrp
      · tactic =>
          left; have hkd0 : kd = 0#32 := by assumption
          rw [hkd0] at hkdDec; unfold decodeBlockKind at hkdDec; exact (Option.some.inj hkdDec).symm
      · tactic =>
          right; rw [← hgwV]; exact (fcmpLeaf_eq_zero_iff hgwF).mp (by assumption)
      · ftactic =>
          have hkdNe0 : kd ≠ 0#32 := by assumption
          have hgwPos : 0 < P.gWeight gF := by
            have hne : f64ValRat gw ≠ 0 := fun h0 => by
              have h1 := (fcmpLeaf_eq_zero_iff hgwF).mpr h0
              have hcf : fcmpLeaf .eq .d gw 0#64 = false := by assumption
              rw [h1] at hcf; cases hcf
            have := P.hgWeight gF; rw [← hgwV] at this ⊢; grind
          have hm := mem_of_grpFlat hf0
          refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
            (hPure (probPtr, g0, g1, ()) mem _ X ⟨ps, pb, P, _, sep_cast hm (by sep_perm),
              hVal, by omega, by omega, T2.hρPos, ?_⟩)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hKindEl : P.gKind gF = .elitist := by
                  have hkd1 : kd = 1#32 := by assumption
                  rw [hkd1] at hkdDec; unfold decodeBlockKind at hkdDec;
                    exact (Option.some.inj hkdDec).symm
                exact hK23 hKindEl hgwPos
            · ftactic =>
                have hKindSgl : P.gKind gF = .groupSgl := by
                  have hkdNe1 : kd ≠ 1#32 := by assumption
                  have hkd0 : kd.toNat ≠ 0 := fun h => hkdNe0 (BitVec.eq_of_toNat_eq h)
                  have hkd1 : kd.toNat ≠ 1 := fun h => hkdNe1 (BitVec.eq_of_toNat_eq h)
                  unfold decodeBlockKind at hkdDec
                  cases hk : kd.toNat with
                  | zero => omega
                  | succ n =>
                    cases n with
                    | zero => omega
                    | succ m =>
                      cases m with
                      | zero => rw [hk] at hkdDec; exact (Option.some.inj hkdDec).symm
                      | succ _ => rw [hk] at hkdDec; cases hkdDec
                refine wp_join0_same False (fun _ hF => False.elim hF) (fun _ _ => ?_)
                sym =>
                  fsteps_nogrp
                  ftactic => exact hK5 hKindSgl hgwPos

/-! ## 4. Top-Level `bwen_group_conj_hi_t2_comp_wp` (`<= std3`) -/

/-- **Top-Level Tier-2 Completeness for `bwen_group_conj_hi` (`<= std3`, zero `maxHeartbeats`):**
Covers `BWEN`, `ELITIST`, active `GROUP_SGL`, and inactive `GROUP_SGL`, delivering BOTH
`P.BlockConjBound` soundness AND the KKT-aligned dual-gap upper bound matching
`bwenGroupConjHiT2CompSpec`! -/
public theorem bwen_group_conj_hi_t2_comp_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulLoSh : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureT2CompSpec) :
    ∀ xs m Q X,
      bwenGroupConjHiT2CompSpec xs m Q X → Func.wp Γ bwen_group_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, hg, betaWs, thetaWs, out0, R, hm, hVal, hbetaNe, hbetaL, hthetaL,
      hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp, hThetaBd, hTauF, hTauNN, hTauSq, hTauSqUb, hQ⟩
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hAddHiC : Γ.Has "f64_add_hi" f64AddHiCompSpec := f64AddHiComp_of_tight hAddHi
  have hMulHiC : Γ.Has "f64_mul_hi" f64MulHiCompSpec := f64MulHiComp_of_tight hMulHi
  have hPres0 : OutPres out0 out0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmIf : (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
      array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem := by
    simp only [hbetaNe, ↓reduceIte]; exact hm
  have hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem :=
    grpFlat_of_mem hmIf
  have hQflat : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp →
      Q (r, ()) ml := fun r outL ml hPr hf hrF hSnd hAbs hGap => by
    have hmL := mem_of_grpFlat hf; simp only [hbetaNe, ↓reduceIte] at hmL
    exact hQ r outL ml hPr.1 hPr.2.1 hPr.2.2.1 hPr.2.2.2.1 hPr.2.2.2.2.1 hPr.2.2.2.2.2.1
      hPr.2.2.2.2.2.2
      hmL hrF hSnd hAbs hGap
  refine func_wp_eq (t2HeaderSlice_eq probPtr g betaPtr thetaPtr outPtr tauHi) ?_
  refine t2_bwen_group_conj_header_wp T2 hVal hg rfl hf0
    fun g0 g1 kd gw hg0Eq hg1Eq hkdDec hgwF hgwV => ?_
  change wp Γ Q X (t2AfterHeaderSub probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw) mem
  have hMrH422 : T2.boxReg.M_rHat ≤ pow2Z 422 :=
    Rat.le_trans (t2_pow2_bounds T2).2.1 (pow2Z_le_of_le (by omega))
  have hChain :=
    DualLowerCompMath.grpComp_scalar_chain P.hn.1 P.hn.2 T2.boxReg.M_rHat_nonneg hMrH422 hTauNN
    hTauSqUb
  rw [t2Norm1Slice_eq probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw]
  refine t2_norm1_wp hSubLo hMulHiC hVal hChain.1
    (fun nuHi denomLo hnuF hnuGe hnuLe hdenF hdenGe hdenLe _ hdenPos => ?_)
    (fun nuHi hnuGe hnuLe =>
      let ⟨h1, hC1⟩ := hChain.2.2 nuHi hnuGe hnuLe
      ⟨h1, fun denomLo hdenGe hdenLe => (hC1 denomLo hdenGe hdenLe).1⟩)
  obtain ⟨_, hC1⟩ := hChain.2.2 nuHi hnuGe hnuLe
  obtain ⟨_, hcoeff950, hC2⟩ := hC1 denomLo hdenGe hdenLe
  have hChain21 := hChain.2.1; clear hChain hC1
  change wp Γ Q X (t2AfterDenomSub probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw
    (f64OfInt (ps.n.toNat : Int)) nuHi denomLo) mem
  rw [t2Norm2Slice_eq probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw
    (f64OfInt (ps.n.toNat : Int)) nuHi denomLo]
  refine t2_norm2_wp hSubLo hMulHiC hDivHi hVal hnuF hdenF hdenPos hChain21 hcoeff950
    (fun coeffHi hcGe hcLe =>
      let ⟨_, _, h1mc, _, hC3⟩ := hC2 coeffHi hcGe hcLe
      ⟨h1mc, fun nEtaHi hneGe hneLe =>
        let ⟨heta950, hC4⟩ := hC3 nEtaHi hneGe hneLe
        ⟨heta950, fun etaN hetaGe hetaLe =>
          let ⟨_, _, _, hC5⟩ := hC4 etaN hetaGe hetaLe
          fun oneMcLo homcGe homcLe => (hC5 oneMcLo homcGe homcLe).1⟩⟩)
    fun coeffHi nEtaHi etaN oneMcLo hcoeffF hcoeffGe hcoeffLe hnEtaGe hnEtaLe hetaF hetaGe hetaLe
      homcF homcGe homcLe homcPos => ?_
  obtain ⟨_, _, _, hct950, hC3⟩ := hC2 coeffHi hcoeffGe hcoeffLe; clear hC2
  obtain ⟨_, hC4⟩ := hC3 nEtaHi hnEtaGe hnEtaLe; clear hC3
  obtain ⟨hetaNN, hetaUb, heta450, hC5⟩ := hC4 etaN hetaGe hetaLe; clear hC4
  obtain ⟨_, hinv950, hC6⟩ := hC5 oneMcLo homcGe homcLe; clear hC5
  change wp Γ Q X (t2AfterOneMcSub probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw coeffHi
    etaN oneMcLo) mem
  rw [t2Norm3Slice_eq probPtr betaPtr thetaPtr outPtr tauHi ps.n g0 g1 kd gw coeffHi etaN oneMcLo]
  refine t2_norm3_wp hMulHiC hDivHi hTauF hcoeffF hetaF homcF homcPos hinv950 hct950
    fun inv1mcHi ctHi hinvF hinvGe hinvLe hctF hctGe hctLe => ?_
  obtain ⟨hinvNN, hinv32, hC7⟩ := hC6 inv1mcHi hinvGe hinvLe; clear hC6
  obtain ⟨hctNN, hctUb, hct450⟩ := hC7 ctHi hctGe hctLe; clear hC7
  have hetaNBd : ((P.n : Rat) * eta64) / f64ValRat denomLo ≤ f64ValRat etaN := by
    have h1 : (P.n : Rat) * eta64 ≤ (P.n : Rat) * (2 * eta64) :=
      Rat.mul_le_mul_of_nonneg_left
        (by
          simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right (by
          decide : (1 : Rat) ≤
          2) (Rat.le_of_lt eta64_pos))
        (Rat.natCast_nonneg (a := P.n))
    exact Rat.le_trans (rat_div_le_div_of_nonneg_right (Rat.le_trans h1 hnEtaGe) hdenPos) hetaGe
  have hNormCtx : NormDotCtx P.n (fun i =>
    f64ValRat (thetaWs.getD i.val 0#64)) inv1mcHi ctHi etaN :=
    ⟨nuHi, denomLo, coeffHi, oneMcLo, tauHi, hnuGe, hdenLe, hdenPos,
      hcoeffGe, hetaNBd, homcLe, homcPos, hinvGe, hinvNN, hTauNN, hTauSq, hctGe, hctNN⟩
  have hCtx : T2NormCtx T2 (fun i =>
    f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi :=
    ⟨hTauNN, hTauSqUb, hinvF, hinvNN, hinv32, hetaF, hetaNN, hetaUb, heta450, hctF, hctNN, hctUb,
      hct450, hNormCtx⟩
  change wp Γ Q X (t2AfterNormSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 kd gw etaN inv1mcHi
    ctHi) mem
  rw [t2BranchSlice_eq probPtr betaPtr thetaPtr outPtr ps.n g0 g1 kd gw etaN inv1mcHi ctHi]
  refine t2_bwen_group_conj_branch_wp T2 hPure hVal hbetaNe hg0Eq hg1Eq hkdDec hgwF hgwV hf0 ?_ ?_
    ?_
  · intro hBwenOrZero
    exact t2_case1_bwen_comp_wp (tauHi := tauHi) T2 hAddHiC hDot hDotNorm hEncPair hCoord
      hVal hthetaL (fun i =>
        ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩) hg0Eq hg1Eq hBwenOrZero hCtx hPres0 hf0 hQflat
  · intro hKindEl hgwPos
    exact t2_case23_elitist_comp_wp (tauHi := tauHi) T2 hAddHiC hSubLo hSubHi hMulLo hMulHiC hDivHi
      hDotNorm hEncPair hCoord hVal hbetaNe hbetaL hthetaL hBetaFin hBoxFeas hIdent hβNear hIdentFp
      hThetaBd hg0Eq hg1Eq hKindEl hgwF hgwV hgwPos hCtx hPres0 hf0 hQflat
  · intro hKindSgl hgwPos
    exact t2_case5_gen_sgl_wp (tauHi :=
      tauHi) T2 hDn hAddHi hSubLo hSubHi hMulLoSh hMulHi hDivLo hSqrtHi
      hDotNorm hEncPair hCoord hVal hbetaNe hbetaL hthetaL hBetaFin hBoxFeas hIdent hβNear hIdentFp
      hThetaBd hg0Eq hg1Eq hKindSgl hgwPos hgwF hgwV hCtx hPres0 hf0 hQflat

#assert_std3 t2_case5_gen_sgl_wp
#assert_std3 bwen_group_conj_hi_t2_comp_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglComp
