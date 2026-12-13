/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupBwenComp`: Case 1 (`BWEN`/`gw=0`) Tier-2 WP
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupBwenComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model


private structure BoxP (P : Prop) : Prop where
  unbox : P

private theorem t2_case1_fp_nn {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (β : RVec P.p) :
    T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤ T2.E_coord_dual_fp ∧
    0 ≤ T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) ∧
    0 ≤ T2.E_blk_dual_fp := by
  obtain ⟨_, _, _, _, _, _, hMwv0, _, hδwv0, _, _, _, _, _, _, hMh10, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  refine ⟨?_, ?_, ?_⟩
  · unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδcNN : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      have h1 := Rat.mul_nonneg T2.R.hMβ hδwv0
      have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg
        (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
      have h3 := Rat.mul_nonneg (by
        have := T2.R.hMβ; have := T2.R.hMρ
        grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
      have h4 := pow2Z_pos (-870)
      grind
    have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have h2 := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (ratSq_nonneg (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)))
      T2.R.hρMinPos
    have h3 := Rat.mul_nonneg (by
      have := T2.R.hMw; have := T2.R.hMβ
      grind : 0 ≤ T2.R.M_w + T2.R.M_β) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind only
  · refine Rat.mul_nonneg ?_ (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    unfold Tier2DualGapRegime.C_blk_dual
    have hδSq : 0 < ratSq T2.δ_sc := rat_mul_pos T2.hsc.1 T2.hsc.1
    have h1 : 0 ≤ (P.p : Rat) * T2.R.M_w / 2 :=
      rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw) (by decide)
    have h2 : 0 ≤ T2.R.M_w / T2.δ_sc := rat_div_nonneg T2.R.hMw T2.hsc.1
    have h3 : 0 ≤ (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w +
        256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin :=
      rat_div_nonneg (Rat.add_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
          Rat.natCast_nonneg) Rat.natCast_nonneg) (ratSq_nonneg T2.R.M_w))
        (rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 256)
          (ratSq_nonneg T2.R.M_w)) hδSq)) T2.R.hρMinPos
    grind only
  · unfold Tier2DualGapRegime.E_blk_dual_fp
    have hδSq : 0 < ratSq T2.δ_sc := rat_mul_pos T2.hsc.1 T2.hsc.1
    have h1 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p)
        grind : 0 ≤ 64 * ((P.p : Rat) + 1))
        (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ T2.M_h1 + T2.M_conj_t2 + 1)
    have h2 : 0 ≤ (4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w *
        ratSq ((P.p : Rat) * T2.R.M_β + 1)) / T2.δ_sc :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4096) Rat.natCast_nonneg) Rat.natCast_nonneg)
        (Rat.le_of_lt u64_pos)) T2.R.hMw) (ratSq_nonneg _)) T2.hsc.1
    have h3 : 0 ≤ (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w *
        ratSq ((P.p : Rat) * T2.R.M_β + 1)) / T2.R.ρMin :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (by decide : (0 : Rat) ≤ 64) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos))
        (ratSq_nonneg _)) (ratSq_nonneg _)) T2.R.hρMinPos
    have h4 : 0 ≤ (2097152 * u64 * ratSq T2.R.M_w *
        ratSq ((P.p : Rat) * T2.R.M_β + 1)) / (T2.R.ρMin * ratSq T2.δ_sc) :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
        (by decide : (0 : Rat) ≤ 2097152) (Rat.le_of_lt u64_pos)) (ratSq_nonneg _))
        (ratSq_nonneg _)) (rat_mul_pos T2.R.hρMinPos hδSq)
    have h5 : 0 ≤ (65536 * ((P.p : Rat) + 1) * (ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1) *
        eta64) / (T2.R.wMin * T2.R.ρMin * ratSq T2.δ_sc) :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p)
        grind : 0 ≤ 65536 * ((P.p : Rat) + 1))
        (by have := T2.R.hMw; have := T2.R.hMβ; have := ratSq_nonneg T2.R.M_w
            grind : 0 ≤ ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1))
        (Rat.le_of_lt eta64_pos)) (rat_mul_pos (rat_mul_pos T2.R.hwMinPos T2.R.hρMinPos) hδSq)
    have h6 : 0 ≤ (65536 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64) /
        (T2.R.wMin * T2.R.ρMin) :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p)
        grind : 0 ≤ 65536 * ((P.p : Rat) + 1))
        (by have := T2.R.hMw; have := T2.R.hMβ; grind : 0 ≤ T2.R.M_w + T2.R.M_β + 1))
        (Rat.le_of_lt eta64_pos)) (rat_mul_pos T2.R.hwMinPos T2.R.hρMinPos)
    grind only

/-- Tier-2 completeness for `case1BwenSub` (`P.gKind gF = .bwen ∨ P.gWeight gF = 0`, `<= std3`,
zero `maxHeartbeats` overrides). -/
public theorem t2_case1_bwen_comp_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 tauHi etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64CompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hBwenOrZero : P.gKind gF = .bwen ∨ P.gWeight gF = 0)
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
    wp Γ Q X (case1BwenSub probPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi) mem := by
  unfold case1BwenSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hQBox : BoxP _ := ⟨hQ⟩; clear hQ
  obtain ⟨_, _, _, _, hMu0, _, hMwv0, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hMdvLeMw : T2.boxReg.M_dual_v ≤ T2.M_w_v := by unfold Tier2DualGapRegime.M_w_v; grind only
  have hδdvLeδw : T2.boxReg.δ_dual_v ≤ T2.δ_w_v := by
    unfold Tier2DualGapRegime.δ_w_v
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMwv0; have := eta64_pos; grind only
  have hOneCoordUb : ∀ j : Fin P.p,
    (T2.toBwen.conjCoord j (P.xtVec θ j)).abs ≤ T2.M_conj_t2 / (P.p : Rat) := by
    intro j
    have hc := t2_conj_coord_abs_le T2 j (Rat.le_trans (t2_xtVec_abs_le T2 (fun i =>
      (hThetaBd i).2) j) hMdvLeMw)
    have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
    rw [rat_le_div_iff hpPos]; unfold Tier2DualGapRegime.M_conj_t2
    have h1 := Rat.mul_le_mul_of_nonneg_right (by
      grind only :
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β ≤
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) (Rat.le_of_lt hpPos)
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hcMul := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hpPos)
    grind only
  have hErrSmall := (t2_δconj_small T2).2
  have hFlatUnf0 := hf0; unfold GrpFlat at hFlatUnf0
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sumHi, j, ()) ml =>
      g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧ f64IsFinite sumHi = true ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (∃ c : RVec P.p,
          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
            ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z → P.xtVec θ k * z ≤ P.penCoord k z + c k) ∧
          rangeSum g0.toNat j.toNat c ≤ f64ValRat sumHi) ∧
        rangeSum g0.toNat j.toNat (fun c => T2.toBwen.conjCoord c (P.xtVec θ c)) ≤ f64ValRat sumHi ∧
        f64ValRat sumHi ≤ rangeSum g0.toNat j.toNat (fun c => T2.toBwen.conjCoord c (P.xtVec θ c)) +
          ((j.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64))
    (fun (_, j, ()) _ => g1.toNat - j.toNat)
    (fun J1 hJ1 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, out0, hPres0, hf0,
            ⟨fun _ => 0, fun _ h1 h2 => by omega,
             by change rangeSum g0.toNat g0.toNat _ ≤ f64ValRat 0#64
                rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩,
            by change rangeSum g0.toNat g0.toNat _ ≤ f64ValRat 0#64
               rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
            by
              change f64ValRat 0#64 ≤ rangeSum g0.toNat g0.toNat _ +
                ((g0.toNat - g0.toNat : Nat) : Rat) * _
              rw [rangeSum_empty, Nat.sub_self, f64ValRat_zero,
                show ((0 : Nat) : Rat) = 0 from rfl]; grind⟩)
    (fun J1 (sumHi, j, ()) ml hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hjGe, hjLe, hsumF, outL, hPresL, hfL, hSndInv, hSumLo, hSumUb⟩
  have hU := hfL; unfold GrpFlat at hU; clear hf0 hFlatUnf0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjP : j.toNat < P.p := by omega
        let jF : Fin P.p := ⟨j.toNat, hjP⟩
        have hsumAbs : (f64ValRat sumHi).abs ≤ 2 * T2.M_conj_t2 := by
          have hrgAbs : (rangeSum g0.toNat j.toNat (fun c =>
            T2.toBwen.conjCoord c (P.xtVec θ c))).abs ≤
              T2.M_conj_t2 := by
            unfold rangeSum
            have ha := finSum_abs_le_l1 (fun c : Fin P.p =>
              if g0.toNat ≤ c.val ∧ c.val < j.toNat then T2.toBwen.conjCoord c (P.xtVec θ c) else 0)
            unfold l1Norm at ha
            have hb : finSum (fun c : Fin P.p =>
                (if g0.toNat ≤ c.val ∧
                  c.val < j.toNat then T2.toBwen.conjCoord c (P.xtVec θ c) else 0).abs) ≤
                finSum (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
              refine finSum_le fun c => ?_; split
              · exact hOneCoordUb c
              · rw [show (0 : Rat).abs = 0 by decide]
                exact rat_div_nonneg hMconj0 (Rat.natCast_lt_natCast.mpr P.hp.1)
            rw [finSum_const] at hb
            have hpNe : (P.p : Rat) ≠ 0 := by have := Rat.natCast_lt_natCast.mpr P.hp.1; grind
            have hcan : (P.p : Rat) * (T2.M_conj_t2 / (P.p : Rat)) = T2.M_conj_t2 := by grind
            rw [hcan] at hb; exact Rat.le_trans ha hb
          have hszLeP : ((j.toNat - g0.toNat : Nat) : Rat) ≤ (P.p : Rat) :=
            Rat.natCast_le_natCast.mpr (by omega)
          have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
            have hδcNN : 0 ≤ T2.δ_conj_t2 := by
              unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
              have h1 := Rat.mul_nonneg T2.R.hMβ hδwv0
              have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg
                (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
                (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
              have h3 := Rat.mul_nonneg (by
                have := T2.R.hMβ; have := T2.R.hMρ;
                grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
              have h4 := pow2Z_pos (-870)
              grind
            have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0; have := eta64_pos; grind
          have h1 := Rat.mul_le_mul_of_nonneg_right hszLeP herrNN
          rw [rat_abs_le_iff] at hrgAbs ⊢; grind only
        -- Join after fast path (`cj` ALWAYS finite!)
        refine wp_join_group
          (fun (xs : Tup Val [f64]) mA =>
            ∃ outA, OutPres out0 outA ∧
              GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outA R mA ∧
              f64IsFinite xs.1 = true ∧
              (∀ z, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat xs.1) ∧
              T2.toBwen.conjCoord jF (P.xtVec θ jF) ≤ f64ValRat xs.1 ∧
              f64ValRat xs.1 ≤ T2.toBwen.conjCoord jF (P.xtVec θ jF) + T2.δ_conj_t2)
          (fun _ ⟨cjF, ⟨⟩⟩ mA hCjA => ?_) (fun Jf hJf => ?_)
        · rcases hCjA with ⟨outA, hPresA, hfA, hcjF, hcjSnd, hcjLo, hcjUb⟩
          have hUA := hfA; unfold GrpFlat at hUA; clear hfL hU
          refine wp_join_group
            (fun (xs : Tup Val [f64]) mB =>
              ∃ outB, OutPres out0 outB ∧
                GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outB R mB ∧
                f64IsFinite xs.1 = true ∧
                (∀ z, loSat (P.lo jF) z → hiSat (P.hi jF) z →
                  P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat xs.1) ∧
                T2.toBwen.conjCoord jF (P.xtVec θ jF) ≤ f64ValRat xs.1 ∧
                f64ValRat xs.1 ≤ T2.toBwen.conjCoord jF (P.xtVec θ jF) + T2.δ_conj_t2)
            (fun _ ⟨cjB, ⟨⟩⟩ mB hCjB => ?_) (fun Jb hJb => ?_)
          · rcases hCjB with ⟨outB, hPresB, hfB, hcjBF, hcjBSnd, hcjBLo, hcjBUb⟩
            clear hfA hUA
            have hAcc := t2_conj_acc_step T2 (j := jF) (w := P.xtVec θ jF)
              (Rat.le_trans (t2_xtVec_abs_le T2 (fun i => (hThetaBd i).2) jF) hMdvLeMw)
              hsumAbs hcjBLo hcjBUb
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (sumHi, cjB, ())) rfl
                  (hAddHi (sumHi, cjB, ()) mB _ X ⟨hsumF, hcjBF, hAcc.1,
                    fun sumHi' hsumF' hAddGe hAddLe => ?_⟩)
                obtain ⟨hLo', hUb'⟩ := hAcc.2 sumHi' hAddGe hAddLe
                sym =>
                  fsteps_nogrp
                  · tactic => have hj1 := bv64_add1_toNat j (by omega); rw [hj1]; omega
                  · tactic =>
                      have hj1 := bv64_add1_toNat j (by omega)
                      have hstep := rangeSum_step hjGe hjP (fun c =>
                        T2.toBwen.conjCoord c (P.xtVec θ c))
                      have hsub : ((j.toNat + 1 - g0.toNat : Nat) : Rat) =
                        ((j.toNat - g0.toNat : Nat) : Rat) + 1 := by
                        rw [show j.toNat + 1 - g0.toNat = (j.toNat - g0.toNat) + 1 by omega,
                          Rat.natCast_add]; rfl
                      refine ⟨by rw [hj1]; omega, by
                        rw [hj1];
                        omega, hsumF', outB, hPresB, hfB, ?_, ?_, ?_⟩
                      · rw [hj1]
                        have hSnd' := coord_sum_step hjGe hjP (fun _ => hSndInv) hcjBSnd
                          (fun _ => ⟨hsumF, hcjBF, hAddGe⟩) hsumF'
                        exact hSnd'
                      · rw [hj1, hstep]; dsimp only [jF] at hcjBLo; grind only
                      · rw [hj1, hstep]; dsimp only [jF] at hUb' ⊢
                        have hd : ((j.toNat + 1 - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 +
                          16 * u64 * T2.M_conj_t2 + 4 * eta64) =
                            ((j.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 +
                              16 * u64 * T2.M_conj_t2 + 4 * eta64) +
                            (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) := by
                              rw [hsub];
                              grind
                        grind only
          · sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJfb : J () mA := by
                  apply hJ () mA
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hmA := mem_of_grpFlat hfA
                      have hPn : ps.n.toNat = P.n := hVal.1
                      have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
                      have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
                        have h1 := Nat.mul_le_mul_right P.n (by omega : j.toNat + 1 ≤ P.p)
                        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega
                      have hmDot : (cell64 (outPtr + 32#64) outA.tmp_lo ⋆
                          cell64 (outPtr + 40#64) outA.tmp_hi ⋆
                          (ProbMem probPtr ps pb ⋆
                            (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                            array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outA ⋆ R)) mA := by
                        rw [bwenCertOutMem_split_tmp_t2] at hmA; exact sep_cast hmA (by sep_perm)
                      have hMdv870 : (P.n : Rat) * T2.R.M_X * T2.boxReg.M_rHat ≤ pow2Z 870 :=
                        Rat.le_trans (t2_pow2_bounds T2).2.2.1 (pow2Z_le_of_le (by omega))
                      refine head_wp_call
                        (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                          outPtr + 32#64, outPtr + 40#64, ())) rfl
                        (hDot (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
                          outPtr + 32#64, outPtr + 40#64, ()) mA _ X
                          ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
                            outA.tmp_lo, outA.tmp_hi, _, T2.R.M_X, T2.boxReg.M_rHat, hmDot,
                            fun mR hmR => ⟨probMem_col_slice (R :=
                                (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                                array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outA ⋆ R)
                                (sep_cast hmR (by sep_perm)) hVal hjP,
                              ⟨ProbMem probPtr ps pb ⋆
                                (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                                BwenCertOutRest outPtr outA ⋆ R, sep_cast hmR (by sep_perm)⟩⟩,
                            by simp [List.length_take, List.length_drop, hPn]; omega,
                            by omega, by have := P.hn.1; omega, by
                              have := P.hn.2;
                              unfold bwenMaxDim at this; omega,
                            T2.R.hMX, T2.boxReg.M_rHat_nonneg, hPn.symm ▸ hMdv870,
                            fun i => by
                              have hXval :=
                                hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, by omega⟩ jF
                              have hget : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
                                  pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
                                rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take,
                                  List.getElem_drop, getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
                              rw [hget, hXval.2]
                              exact ⟨hXval.1, T2.R.hX ⟨i.val, by omega⟩ jF,
                                (hThetaBd ⟨i.val, by omega⟩).1, (hThetaBd ⟨i.val, by omega⟩).2⟩,
                            fun lo2 hi2 m2 hm2 hlo2F hhi2F hlo2Lo hlo2Le hhi2Ge hhi2Ub => ?_⟩)
                      let out2 : BwenCertOutStruct := { outA with tmp_lo := lo2, tmp_hi := hi2 }
                      have hm2Re : (ProbMem probPtr ps pb ⋆
                          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
                          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out2 ⋆ R) m2 := by
                        rw [← bwenCertOutMem_join_tmp_t2 outPtr outA lo2 hi2]
                        exact sep_cast hm2 (by sep_perm)
                      have hf2 := grpFlat_of_mem hm2Re
                      have hU2 := hf2; unfold GrpFlat at hU2; clear hfA hUA hm2 hm2Re hmA hmDot
                      have hdotEq := (dot_col_eq_xtVec_t2 (thetaWs := thetaWs) hVal j.toNat hjP).1
                      rw [hdotEq] at hlo2Lo hlo2Le hhi2Ge hhi2Ub; rw [hPn] at hlo2Lo hhi2Ub
                      have hWidth2 : f64ValRat hi2 - f64ValRat lo2 ≤ 2 * T2.δ_w_v := by
                        have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
                          (Rat.natCast_nonneg (a := P.n))) (Rat.le_of_lt u64_pos)
                        have h1 :=
                          Rat.mul_nonneg hnn (Rat.mul_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg)
                        have h2 := Rat.mul_nonneg hnn (Rat.mul_nonneg (by
                          have := T2.R.hMX;
                          have := T2.boxReg.M_rHat_nonneg; grind :
                          0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537))))
                        have h3 :=
                          Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos)
                        have hW0 : f64ValRat hi2 - f64ValRat lo2 ≤ 2 * T2.boxReg.δ_dual_v := by
                          unfold BwenBoxRegime.δ_dual_v
                          change _ ≤
                            2 * (64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X *
                            T2.boxReg.M_rHat +
                            128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
                              1) * pow2Z (-537) +
                            64 * (P.n : Rat) * eta64)
                          grind
                        grind only
                      dsimp only; sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf2 hVal hjP hlo2F hhi2F
                            (P.xtVec θ jF) (Rat.le_trans (t2_xtVec_abs_le T2 (fun i =>
                              (hThetaBd i).2) jF) hMdvLeMw)
                            hlo2Le hhi2Ge hWidth2 fun cj2 hcj2F hcj2Snd hcj2Lo hcj2Ub => ?_
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                exact ⟨out2, hPresA, hf2, hcj2F,
                                fun z hloZ hhiZ => hcj2Snd (P.xtVec θ jF) z hlo2Le hhi2Ge hloZ hhiZ,
                                hcj2Lo, hcj2Ub⟩
                            · tactic =>
                                exact False.elim (not_iv_is_finite_false hcj2F (by assumption))
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic => exact ⟨outA, hPresA, hfA, hcjF, hcjSnd, hcjLo, hcjUb⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPresL hfL hVal hjP hthetaL hThetaBd
                fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjP rfl hPres0' hf0'
                    (fun i => (hThetaBd i).2) hCtx hsF ha2F ha2NN hS hX
                    fun out1 m1 hPres1 hf1 hloF hhiF hloLe hhiGe hWidth => ?_
                  have hU1 := hf1; unfold GrpFlat at hU1; clear hfL hU
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf1 hVal hjP hloF hhiF
                        (P.xtVec θ jF) (Rat.le_trans (t2_xtVec_abs_le T2 (fun i =>
                          (hThetaBd i).2) jF) hMdvLeMw)
                        hloLe hhiGe (Rat.le_trans hWidth (by
                          grind only : 2 * T2.boxReg.δ_dual_v ≤
                          2 * T2.δ_w_v))
                        fun cj hcjF hcjSnd hcjLo hcjUb => ?_
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨out1, hPres1, hf1, hcjF,
                            fun z hloZ hhiZ => hcjSnd (P.xtVec θ jF) z hloLe hhiGe hloZ hhiZ,
                            hcjLo, hcjUb⟩
    · ftactic =>
        have hjNot : ¬j.toNat < g1.toNat := by assumption
        have hjEq : j.toNat = g1.toNat := by omega
        rw [hjEq, hg0Eq, hg1Eq] at hSndInv hSumLo hSumUb
        have hsumAbs : (f64ValRat sumHi).abs ≤
          3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
          have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
          have hrgAbs : (rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
            T2.toBwen.conjCoord c (P.xtVec θ c))).abs ≤
              ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) := by
            unfold rangeSum
            have ha := finSum_abs_le_l1 (fun c : Fin P.p =>
              if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.toBwen.conjCoord c (P.xtVec θ c) else 0)
            unfold l1Norm at ha
            have hb : finSum (fun c : Fin P.p =>
                (if P.g0 gF ≤ c.val ∧
                  c.val < P.g1 gF then T2.toBwen.conjCoord c (P.xtVec θ c) else 0).abs) ≤
                rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
              unfold rangeSum; refine finSum_le fun c => ?_; split
              · exact hOneCoordUb c
              · rw [show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
            rw [rangeSum_const (Nat.le_of_lt hg0Lt1) hg1LeP] at hb
            exact Rat.le_trans ha hb
          have herrDiv : T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤
            T2.M_conj_t2 / (2 * (P.p : Rat)) := by
            rw [rat_le_div_iff (by grind : 0 < 2 * (P.p : Rat))]; grind only
          have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
            unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
            have h1 := Rat.mul_nonneg T2.R.hMβ hδwv0
            have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg
              (Rat.mul_nonneg T2.R.hMβ (by have := T2.R.hMlam; grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
              (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
            have h3 := Rat.mul_nonneg (by
              have := T2.R.hMβ; have := T2.R.hMρ;
              grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
            have h4 := pow2Z_pos (-870)
            have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0; have := eta64_pos; grind
          have h1 := Rat.mul_le_mul_of_nonneg_left herrDiv (Rat.natCast_nonneg (a :=
            P.g1 gF - P.g0 gF))
          have h2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) +
              ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (2 * (P.p : Rat))) ≤
              3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
            have heq : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) +
                ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (2 * (P.p : Rat))) =
                (3 / 2) * (((P.g1 gF -
                  P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by grind
            have hnn :=
              Rat.mul_nonneg (rat_div_nonneg (Rat.natCast_nonneg (a :=
              P.g1 gF - P.g0 gF)) hpPos) hMconj0
            grind
          rw [rat_abs_le_iff] at hrgAbs ⊢
          have hnnSz := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) herrNN
          grind only
        have hBlkSnd : P.BlockConjBound gF (P.xtVec θ) (f64ValRat sumHi) := by
          obtain ⟨c, hc, hcsum⟩ := hSndInv
          exact blockConjBound_mono (P.blockConj_bwen gF (P.xtVec θ) c hBwenOrZero hc) hcsum
        have hBlkPen : P.blockPen gF T2.βstar (T2.sStar gF) =
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) := by
          unfold UnifiedProb.blockPen
          rcases hBwenOrZero with hbw | hgw0
          · rw [hbw]
          · cases P.gKind gF <;> simp [hgw0] <;> grind
        have hSumPert : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.toBwen.conjCoord j (P.xtVec θ j)) -
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
            ((P.g1 gF - P.g0 gF : Nat) : Rat) *
              (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β)))) := by
          have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.toBwen.conjCoord j (P.xtVec θ j)) -
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) =
              rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
                P.penCoord j (T2.βstar j) + T2.toBwen.conjCoord j (P.xtVec θ j) -
                  T2.βstar j * P.xtVec θ j) := by
            unfold rangeSum; rw [← finSum_add, ← finSum_sub]
            exact finSum_congr fun j => by split <;> grind
          rw [h1]
          have h2 : rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
                P.penCoord j (T2.βstar j) + T2.toBwen.conjCoord j (P.xtVec θ j) -
                  T2.βstar j * P.xtVec θ j) ≤
              rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p =>
                T2.C_coord_global * (normSq (vecSub β T2.βstar) +
                  normSq (vecSub θ (P.res β)))) := by
            unfold rangeSum; refine finSum_le fun j => ?_; split
            · rename_i hrg
              have hp := t2_coord_kkt_perturb T2 gF j hrg.1 hrg.2 β θ 0
              have hu0 : tier2KktSplit P T2.βstar T2.sStar gF j = 0 := by
                unfold tier2KktSplit
                rcases hBwenOrZero with hbw | hgw0
                · rw [hbw]
                · cases P.gKind gF <;> simp [hgw0]
              rw [hu0] at hp
              have h0 : P.xtVec θ j - 0 = P.xtVec θ j := by grind
              have hsq0 : ratSq (0 - 0 : Rat) = 0 := by unfold ratSq; grind
              rw [h0, hsq0] at hp; grind
            · exact Rat.le_refl
          have hconst : rangeSum (p := P.p) (P.g0 gF) (P.g1 gF) (fun _ =>
              T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β)))) =
              ((P.g1 gF - P.g0 gF : Nat) : Rat) *
                (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β)))) :=
            rangeSum_const (Nat.le_of_lt hg0Lt1) hg1LeP _
          exact Rat.le_trans h2 (by rw [hconst]; exact Rat.le_refl)
        obtain ⟨hFpLe, hCblkNN, hEblkNN⟩ := t2_case1_fp_nn T2 gF β
        have hSzFp := Rat.mul_le_mul_of_nonneg_left hFpLe (Rat.natCast_nonneg (a :=
          P.g1 gF - P.g0 gF))
        exact hQBox.unbox sumHi outL ml hPresL hfL hsumF hBlkSnd hsumAbs (by
          rw [hBlkPen];
          grind only)

#assert_std3 t2_case1_bwen_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupBwenComp
