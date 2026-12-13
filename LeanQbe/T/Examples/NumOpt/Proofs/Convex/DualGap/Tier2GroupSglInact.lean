/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActiveWp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglInactMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglInact`: Inactive `GROUP_SGL` Completeness

Proves completeness (`<= std3`, zero `maxHeartbeats` overrides) for inactive `GROUP_SGL`
(`T2.sStar gF = 0`, `β_g = 0`, `t2Case5bSglSub` & `t2Case5bFusedSub`):
- When `sm_norm == 0`: falls through to Loop 12 with `useBetaDir = false`, `u = 0`.
- When `sm_norm > 0`: strict complementarity (`‖soft(v*_g)‖₂ ≤ gw - δ_sc`) + `E_ident_fp ≤ δ_sc / 4`
  implies `sm_norm ≤ gw` (`scale = 1.0`, `uj = sm_j`) and `unorm_chk ≤ gw`, returning `h2_try`
  directly from `t2Case5bFusedSub`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInact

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
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInactMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Sub-ASTs & Pure Inactive-SGL Math (`<= std3`) -/

c0_subexpr! t2Case5bSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr! t2Case5bFusedSub from t2Case5bSglSub at
  [to_group, body 0, to_jnz, jnzF, to_call "f64_sqrt_hi", callSkip,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

public section

public theorem floatResultRel_add_eq_f64Add {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b))
      r) :
    r = f64Add a b :=
  floatResultRel_eq_pack_of_res_not_nan hRel (fadd_nearestOrOverflow ha hb).1

public theorem floatResultRel_sub_eq_f64Sub {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hRel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b))
      r) :
    r = f64Sub a b :=
  floatResultRel_eq_pack_of_res_not_nan hRel (fsub_nearestOrOverflow ha hb).1

public theorem floatResultRel_mul_eq_f64Mul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      r) :
    r = f64Mul a b :=
  floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow ha hb).1

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 2. Fused Pass WP (`t2_case5b_fused_wp`, `<= std3`) -/

private theorem t2_sgl_inact_fused_abs_exit {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {θ : RVec P.n} {u : RVec P.p} {h2Val : Rat}
    (hOneCoordUb : ∀ (k : Fin P.p) (uk : Rat), uk.abs ≤ P.gWeight gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - uk)).abs ≤ T2.M_conj_t2 / (P.p : Rat))
    (huAbs : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (u k).abs ≤ P.gWeight gF)
    (hh2Lo : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ h2Val)
    (hh2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    h2Val.abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  obtain ⟨_, _, _, _, _, _, hMwv0, _, hδwv0, _, _, _, _, _, _, _, hMconj0, _⟩ := t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  have hrgAbs : (rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) := by
    unfold rangeSum
    have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
      if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
    unfold l1Norm at ha
    have hb : finSum (fun k : Fin P.p =>
        (if P.g0 gF ≤ k.val ∧
          k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
      unfold rangeSum; refine finSum_le fun k => ?_; split
      · rename_i hrg; exact hOneCoordUb k (u k) (huAbs k hrg.1 hrg.2)
      · rw [show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
    rw [rangeSum_const (Nat.le_of_lt hg0Lt1) hg1LeP] at hb; exact Rat.le_trans ha hb
  have herrDiv : T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤
    T2.M_conj_t2 / (2 * (P.p : Rat)) := by
    rw [rat_le_div_iff (by grind : 0 < 2 * (P.p : Rat))]; grind only
  have h1 := Rat.mul_le_mul_of_nonneg_left herrDiv (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  have h2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (2 * (P.p : Rat))) ≤
      3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have heq : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (2 * (P.p : Rat))) =
        (3 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by grind
    have :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) hpPos) hMconj0;
      grind
  have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
    unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
    have := Rat.mul_nonneg T2.R.hMβ hδwv0
    have :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by
      have :=
      T2.R.hMlam;
      grind : 0 ≤ T2.M_w_v + T2.R.M_lam)) (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
    have := Rat.mul_nonneg (by
      have := T2.R.hMβ; have := T2.R.hMρ;
      grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
    have := pow2Z_pos (-870); have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0;
      have := eta64_pos; grind
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) herrNN
  rw [rat_abs_le_iff] at hrgAbs ⊢; grind

private theorem t2_sgl_inact_fused_pre_abs {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {θ : RVec P.n} {u : RVec P.p} {g0 jT h2T : BitVec 64}
    (hg0Eq : g0.toNat = P.g0 gF) (hjGe : g0.toNat ≤ jT.toNat) (hjLe : jT.toNat ≤ P.g1 gF)
    (hgwLeMu : P.gWeight gF ≤ T2.M_u)
    (hThetaBd : ∀ i : Fin P.n, (θ i).abs ≤ T2.boxReg.M_rHat)
    (huBd : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < jT.toNat → (u k).abs ≤ P.gWeight gF)
    (hh2Lo : rangeSum g0.toNat jT.toNat (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ f64ValRat h2T)
    (hh2Ub : f64ValRat h2T ≤ rangeSum g0.toNat jT.toNat (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
      ((jT.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    (∀ (k : Fin P.p) (uk : Rat), uk.abs ≤ P.gWeight gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - uk)).abs ≤ T2.M_conj_t2 / (P.p : Rat)) ∧
    (f64ValRat h2T).abs ≤ 2 * T2.M_conj_t2 := by
  have hg1LeP := P.g1_le_p gF
  obtain ⟨_, _, _, _, _, _, _, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  have hOneCoordUb : ∀ (k : Fin P.p) (uk : Rat), uk.abs ≤ P.gWeight gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - uk)).abs ≤ T2.M_conj_t2 / (P.p : Rat) := fun k uk huk =>
        by
    have hvAbs := t2_xtVec_abs_le T2 hThetaBd k
    have hwAbs : (P.xtVec θ k - uk).abs ≤ T2.M_w_v := by
      have ht := rat_abs_add_le (P.xtVec θ k) (-uk)
      rw [rat_abs_neg, show P.xtVec θ k + -uk = P.xtVec θ k - uk by grind] at ht
      unfold Tier2DualGapRegime.M_w_v; grind
    have hc := t2_conj_coord_abs_le T2 k hwAbs
    have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
    rw [rat_le_div_iff hpPos]; unfold Tier2DualGapRegime.M_conj_t2
    have h1 := Rat.mul_le_mul_of_nonneg_right (by
      grind :
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β ≤
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) (Rat.le_of_lt hpPos)
    have hcMul := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hpPos); grind only
  refine ⟨hOneCoordUb, ?_⟩
  have hrgAbs : (rangeSum g0.toNat jT.toNat (fun k =>
    T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤ T2.M_conj_t2 := by
    unfold rangeSum
    have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
      if g0.toNat ≤ k.val ∧
        k.val < jT.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
    unfold l1Norm at ha
    have hb : finSum (fun k : Fin P.p =>
        (if g0.toNat ≤ k.val ∧
          k.val < jT.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
        finSum (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
      refine finSum_le fun k => ?_; split
      · rename_i hrg; exact hOneCoordUb k (u k) (huBd k (by omega) (by omega))
      · rw [show (0 : Rat).abs = 0 by decide]
        exact rat_div_nonneg hMconj0 (Rat.natCast_lt_natCast.mpr P.hp.1)
    rw [finSum_const] at hb
    have hpNe : (P.p : Rat) ≠ 0 := by have := Rat.natCast_lt_natCast.mpr P.hp.1; grind
    have hcan : (P.p : Rat) * (T2.M_conj_t2 / (P.p : Rat)) = T2.M_conj_t2 := by grind
    rw [hcan] at hb; exact Rat.le_trans ha hb
  have hszLeP : ((jT.toNat - g0.toNat : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
    unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
    have := Rat.mul_nonneg T2.R.hMβ hδwv0
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by
      have := T2.R.hMlam; grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
      (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
    have := Rat.mul_nonneg (by
      have := T2.R.hMβ; have := T2.R.hMρ; grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1)
      (Rat.le_of_lt eta64_pos)
    have := pow2Z_pos (-870); have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have := eta64_pos; grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hszLeP herrNN
  rw [rat_abs_le_iff] at hrgAbs ⊢; grind only

private theorem t2_sgl_inact_fcmp_ge_neg {vm ln : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hlnF : f64IsFinite ln = true)
    (hfc : fcmpLeaf .lt .d vm (ln ^^^ 0x8000000000000000#64) = false) :
    -f64ValRat ln ≤ f64ValRat vm := by
  have hnegF : f64IsFinite (ln ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hlnF
  by_cases hlt : f64ValRat vm < -f64ValRat ln
  · exfalso
    have h1 := (fcmpLeaf_eq_rat_lt hvmF hnegF).mpr (by rw [f64ValRat_neg]; exact hlt)
    rw [h1] at hfc; cases hfc
  · grind

private theorem t2_sgl_inact_fcmp_le_pos {vm lp : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hlpF : f64IsFinite lp = true)
    (hfc : fcmpLeaf .gt .d vm lp = false) :
    f64ValRat vm ≤ f64ValRat lp := by
  by_cases hgt : f64ValRat lp < f64ValRat vm
  · exfalso; have := (fcmpLeaf_eq_rat_gt hvmF hlpF).mpr hgt; rw [this] at hfc; cases hfc
  · grind

private theorem t2_sgl_inact_fcmp_lt_neg {vm ln : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hlnF : f64IsFinite ln = true)
    (hfc : fcmpLeaf .lt .d vm (ln ^^^ 0x8000000000000000#64) = true) :
    f64ValRat vm < -f64ValRat ln := by
  have hnegF : f64IsFinite (ln ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hlnF
  have h1 := (fcmpLeaf_eq_rat_lt hvmF hnegF).mp hfc
  rwa [f64ValRat_neg] at h1

private theorem t2_case5b_fused_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5b : Cont [i64, f64]} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64) (hthetaL : thetaWs.length = P.n)
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) (hs0 : T2.sStar gF = 0)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hPresL : OutPres out0 outL)
    (hfL : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml)
    (hQ : BoxP (∀ (r : BitVec 64) (outF : BwenCertOutStruct) (mF : Mem 64),
      OutPres out0 outF →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outF R mF →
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
      Q (r, ()) mF)) :
    wp Γ Q X
      (t2Case5bFusedSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi
        (J5b, ()) 0x3FF0000000000000#64) ml := by
  unfold t2Case5bFusedSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hMu0, _, hMwv0, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  have hU := hfL; unfold GrpFlat at hU
  have hgwLeMu : P.gWeight gF ≤ T2.M_u := by
    have hgwMw := T2.R.hgwHi gF
    unfold Tier2DualGapRegime.M_u
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
    have := T2.boxReg.M_dual_v_nonneg; grind
  have hgw950 : P.gWeight gF ≤ pow2Z 950 :=
    Rat.le_trans (Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1)
      (pow2Z_le_of_le (by omega))
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (jT, usqT, h2T, ()) ml2 =>
      g0.toNat ≤ jT.toNat ∧ jT.toNat ≤ g1.toNat ∧
      f64IsFinite usqT = true ∧ 0 ≤ f64ValRat usqT ∧ f64IsFinite h2T = true ∧
      ∃ out2, OutPres out0 out2 ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 R ml2 ∧
        ∃ u c : RVec P.p,
          (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < jT.toNat →
            (u k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
              T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
            (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)).abs ≤
              2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64 ∧
            (u k).abs ≤ P.gWeight gF) ∧
          rangeSum (P.g0 gF) jT.toNat (fun k => ratSq (u k)) ≤ f64ValRat usqT ∧
          f64ValRat usqT ≤ ratPow (1 + 4 * u64) (jT.toNat - P.g0 gF + 1) *
              rangeSum (P.g0 gF) jT.toNat (fun k => ratSq (u k)) +
            16 * ((jT.toNat - P.g0 gF : Nat) : Rat) * eta64 ∧
          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jT.toNat →
            ∀ z,
              loSat (P.lo k) z → hiSat (P.hi k) z →
              (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
          rangeSum g0.toNat jT.toNat c ≤ f64ValRat h2T ∧
          rangeSum g0.toNat jT.toNat (fun k =>
            T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ f64ValRat h2T ∧
          f64ValRat h2T ≤ rangeSum g0.toNat jT.toNat (fun k =>
            T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
            ((jT.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
              4 * eta64))
    (fun (jT, _, _, ()) _ => g1.toNat - jT.toNat)
    (fun Jt hJt => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
            rw [Iv64ScalarComp.f64ValRat_zero'];
            exact Rat.le_refl, f64IsFinite_zero,
            outL, hPresL, hfL, fun _ => 0, fun _ => 0, fun _ h1 h2 => by omega,
            by rw [hg0Eq, rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl,
            by
              rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero'];
              change 0 ≤ ratPow (1 + 4 * u64) 1 * 0 + 16 * 0 * eta64; grind,
            fun _ h1 h2 => by omega,
            by rw [rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl,
            by rw [rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl,
            by
              rw [rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero'];
              change 0 ≤ 0 + 0 * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64); grind⟩)
    (fun Jt (jT, usqT, h2T, ()) ml2 hinvT ihT => ?_)
  rcases hinvT with ⟨hjGe, hjLe, husqF, husqNN, hh2F, out2, hPres2, hf2, u, c, huProps, husqLo,
    husqUb, hcBd, hcSum, hh2Lo, hh2Ub⟩
  have hU2 := hf2; unfold GrpFlat at hU2; simp only [hbetaNe, ↓reduceIte] at hU2; clear hfL hU
  obtain ⟨hOneCoordUb, hH2Abs⟩ := t2_sgl_inact_fused_pre_abs T2 gF hg0Eq hjGe (by omega) hgwLeMu
    (fun i => (hThetaBd i).2.1) (fun k h0 h1 => (huProps k h0 h1).2.2) hh2Lo hh2Ub
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        clear hJ
        have hjLt : jT.toNat < g1.toNat := by assumption
        have hjp : jT.toNat < P.p := by omega
        let kF : Fin P.p := ⟨jT.toNat, hjp⟩
        refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPres2 hf2 hVal hjp hthetaL
          (fun i => ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩)
          fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjp rfl hPres0' hf0'
              (fun i => (hThetaBd i).2.1) hCtx hsF ha2F ha2NN hS hX
              fun out3 m3 hPres3 hf3 hloF hhiF hloLe hhiGe hWidth => ?_
            have hU3 := hf3; unfold GrpFlat at hU3; simp only [hbetaNe, ↓reduceIte] at hU3
            clear hf2 hU2
            have hVm := t2_vmid_err T2 hloF hhiF (t2_xtVec_abs_le T2 (fun i =>
              (hThetaBd i).2.1) kF) hloLe hhiGe hWidth
            have hCk := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kF
            have hlpW : f64IsFinite (pb.lpWs.getD kF.val 0#64) = true ∧
              f64ValRat (pb.lpWs.getD kF.val 0#64) = P.lamPos kF := ⟨hCk.1, hCk.2.1⟩
            have hlnW : f64IsFinite (pb.lnWs.getD kF.val 0#64) = true ∧
              f64ValRat (pb.lnWs.getD kF.val 0#64) = P.lamNeg kF := ⟨hCk.2.2.1, hCk.2.2.2.1⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i vSum hRelA hRelM; revert r hRelM; intro vm hRelM
                have hAddEq := floatResultRel_add_eq_f64Add hloF hhiF hRelA
                rw [hAddEq] at hRelM
                have hVmEq := floatResultRel_mul_eq_f64Mul f64IsFinite_half hVm.1 hRelM
                have hglp : pb.lpWs[jT.toNat]'(by omega) = pb.lpWs.getD jT.toNat 0#64 :=
                  getElem_eq_getD pb.lpWs 0#64 (i := jT.toNat) (j := jT.toNat) (by omega) rfl
                have hgln : pb.lnWs[jT.toNat]'(by omega) = pb.lnWs.getD jT.toNat 0#64 :=
                  getElem_eq_getD pb.lnWs 0#64 (i := jT.toNat) (j := jT.toNat) (by omega) rfl
                sym =>
                  fjoin_same (fun (sm : BitVec 64) =>
                    f64IsFinite sm = true ∧
                    (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF)).abs ≤
                      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
                    (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF - f64ValRat sm)).abs ≤
                      2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
                  · ftactic =>
                    rename_i sm hsmF hsmErr hsmRes
                    -- Construct extended `u'` agreeing with `u` on `< jT`, `sm` on `jT`, exact
                    -- `soft` on `> jT`
                    let u' : RVec P.p := fun k =>
                      if k.val < jT.toNat then u k
                      else if k.val = jT.toNat then f64ValRat sm
                      else ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)
                    have hu'Err : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
                        (u' k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
                          T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := fun k hk0 hk1 => by
                      dsimp only [u']; split
                      · exact (huProps k hk0 (by omega)).1
                      · split
                        · rename_i heq; have hkEq : k = kF := Fin.ext heq; rw [hkEq]; exact hsmErr
                        · rw [show ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) -
                              ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) = 0 by grind,
                            show (0 : Rat).abs = 0 by decide]
                          have :=
                            Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg hMwv0 T2.R.hMlam)
                          have := eta64_pos; grind
                    have hNormU' := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
                      (fun i => (hThetaBd i).2.2) hIdentFp hu'Err
                    have hsmAbsGw : (f64ValRat sm).abs ≤ P.gWeight gF := by
                      have := hNormU'.2.1 kF (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)
                      dsimp only [u', kF] at this; simp only [Nat.lt_irrefl, ↓reduceIte] at this;
                        exact this
                    have hMul1 := f64Mul_one_valRat hsmF (Rat.le_trans hsmAbsGw hgw950)
                    have hSqStep := t2_sgl_inact_sq_step T2 gF hgwPos (j :=
                      jT.toNat) (by omega) (by omega) hNormU'.2.1
                      (smBit := f64Mul 0x3FF0000000000000#64 sm)
                      (by rw [hMul1.2]; dsimp only [u']; simp only [Nat.lt_irrefl, ↓reduceIte])
                      husqNN
                      (by
                        rw [rangeSum_congr (h := fun k => ratSq (u k)) fun k _ hk =>
                        by dsimp only [u']; split; rfl; omega]; exact husqLo)
                      (by
                        rw [rangeSum_congr (h := fun k => ratSq (u k)) fun k _ hk =>
                        by dsimp only [u']; split; rfl; omega]; exact husqUb)
                    have hWSub := t2_w_sub_step T2 (t2_xtVec_abs_le T2 (fun i =>
                      (hThetaBd i).2.1) kF)
                      hloLe hhiGe hWidth hMul1.2 (Rat.le_trans hsmAbsGw hgwLeMu)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hRelMul : floatResultRel .d (UnpackedFloat.mul .binary64
                            (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d sm))
                              r := by assumption
                        have hujEq : r = f64Mul 0x3FF0000000000000#64 sm :=
                          floatResultRel_mul_eq_f64Mul f64IsFinite_one hsmF hRelMul
                        rw [hujEq]
                        refine head_wp_call (vs :=
                          (f64Mul 0x3FF0000000000000#64 sm, f64Mul 0x3FF0000000000000#64 sm,
                          ())) rfl
                          (hMulHi (f64Mul 0x3FF0000000000000#64 sm, f64Mul 0x3FF0000000000000#64 sm,
                            ()) m3 _ X
                            ⟨hMul1.1, hMul1.1, hSqStep.1, fun sqj hsqjF hsqjGe hsqjLe => ?_⟩)
                        obtain ⟨hsum950, hSqStep2⟩ := hSqStep.2 sqj hsqjGe hsqjLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (usqT, sqj, ())) rfl
                              (hAddHi (usqT, sqj, ()) m3 _ X ⟨husqF, hsqjF, hsum950,
                                fun usqT' husqF' husqGe' husqLe' => ?_⟩)
                            obtain ⟨husqNN', husqLo', husqUb'⟩ := hSqStep2 usqT' husqGe' husqLe'
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine head_wp_call (vs :=
                                  (out3.tmp_lo, f64Mul 0x3FF0000000000000#64 sm, ())) rfl
                                  (hSubLo (out3.tmp_lo, f64Mul 0x3FF0000000000000#64 sm, ()) m3 _ X
                                    ⟨hloF, hMul1.1, hWSub.2.1, fun wLo hwLoF hwLoLo hwLoLe => ?_⟩)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine head_wp_call (vs :=
                                      (out3.tmp_hi, f64Mul 0x3FF0000000000000#64 sm, ())) rfl
                                      (hSubHi (out3.tmp_hi, f64Mul 0x3FF0000000000000#64 sm,
                                        ()) m3 _ X
                                        ⟨hhiF, hMul1.1, hWSub.2.2.1, fun wHi hwHiF hwHiGe hwHiUb =>
                                          ?_⟩)
                                    obtain ⟨hwLoBr, hwHiBr, hwWidth⟩ :=
                                      hWSub.2.2.2 wLo wHi hwLoLo hwLoLe hwHiGe hwHiUb
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf3 hVal hjp
                                          hwLoF hwHiF
                                          (P.xtVec θ kF -
                                            f64ValRat sm) hWSub.1 hwLoBr hwHiBr hwWidth
                                          fun cj hcjF hcjSnd hcjLo hcjUb => ?_
                                        have hAcc := t2_conj_acc_step T2 (j := kF) (w :=
                                          P.xtVec θ kF - f64ValRat sm)
                                          hWSub.1 hH2Abs hcjLo hcjUb
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine head_wp_call (vs := (h2T, cj, ())) rfl
                                              (hAddHi (h2T, cj, ()) m3 _ X ⟨hh2F, hcjF, hAcc.1,
                                                fun h2T' hh2F' hAddGe hAddLe => ?_⟩)
                                            obtain ⟨hh2Lo', hh2Ub'⟩ := hAcc.2 h2T' hAddGe hAddLe
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                  have hj1 : (jT + 1).toNat = jT.toNat + 1 :=
                                                  bv64_add1_toNat jT (by omega); rw [hj1]; omega
                                              · tactic =>
                                                  have hj1 : (jT + 1).toNat = jT.toNat + 1 :=
                                                    bv64_add1_toNat jT (by omega)
                                                  let c' : RVec P.p := fun k =>
                                                    if k.val = jT.toNat then f64ValRat cj else c k
                                                  have hstepConj := rangeSum_step hjGe hjp (fun k =>
                                                    T2.toBwen.conjCoord k (P.xtVec θ k - u' k))
                                                  have hcongrPrev : rangeSum g0.toNat jT.toNat
                                                    (fun k =>
                                                    T2.toBwen.conjCoord k (P.xtVec θ k - u' k)) =
                                                      rangeSum g0.toNat jT.toNat (fun k =>
                                                        T2.toBwen.conjCoord k (P.xtVec θ k -
                                                        u k)) :=
                                                    rangeSum_congr fun k _ hk => by
                                                      dsimp only [u'];
                                                      split; rfl; omega
                                                  have hsub : ((jT.toNat + 1 -
                                                    g0.toNat : Nat) : Rat) =
                                                    ((jT.toNat - g0.toNat : Nat) : Rat) + 1 := by
                                                    rw [show jT.toNat + 1 - g0.toNat =
                                                      (jT.toNat - g0.toNat) + 1 by omega,
                                                      Rat.natCast_add]; rfl
                                                  refine ⟨by rw [hj1]; omega, by
                                                    rw [hj1];
                                                    omega, husqF', husqNN', hh2F',
                                                    out3, hPres3, hf3, u', c', ?_, by
                                                      rw [hj1];
                                                      exact husqLo', by rw [hj1]; exact husqUb',
                                                    ?_, ?_, ?_, ?_⟩
                                                  · intro k hk0 hk1; rw [hj1] at hk1
                                                    by_cases hlt : k.val < jT.toNat
                                                    · dsimp only [u']; split;
                                                        exact huProps k hk0 hlt; omega
                                                    · have heq : k.val = jT.toNat := by omega
                                                      have hkEq : k = kF := Fin.ext heq; rw [hkEq]
                                                      dsimp only [u', kF];
                                                        simp only [Nat.lt_irrefl, ↓reduceIte]
                                                      exact ⟨hsmErr, hsmRes, hsmAbsGw⟩
                                                  · intro k hk0 hk1 z hloZ hhiZ; rw [hj1] at hk1
                                                    by_cases hlt : k.val < jT.toNat
                                                    · dsimp only [u', c']; split
                                                      · split; omega;
                                                          exact hcBd k hk0 hlt z hloZ hhiZ
                                                      · omega
                                                    · have heq : k.val = jT.toNat := by omega
                                                      have hkEq : k = kF := Fin.ext heq;
                                                        rw [hkEq] at hloZ hhiZ ⊢
                                                      dsimp only [u', c', kF];
                                                        simp only [Nat.lt_irrefl, ↓reduceIte]
                                                      exact hcjSnd (P.xtVec θ kF -
                                                        f64ValRat sm) z hwLoBr hwHiBr hloZ hhiZ
                                                  · rw [hj1, rangeSum_step hjGe hjp]
                                                    have hcPrev : rangeSum g0.toNat jT.toNat c' =
                                                      rangeSum g0.toNat jT.toNat c :=
                                                      rangeSum_congr fun k _ hk =>
                                                        by dsimp only [c']; split; omega; rfl
                                                    rw [hcPrev]; dsimp only [c'];
                                                      simp only [↓reduceIte]; grind
                                                  · rw [hj1, hstepConj, hcongrPrev];
                                                      dsimp only [u'];
                                                      simp only [Nat.lt_irrefl, ↓reduceIte]
                                                    have h1 : rangeSum g0.toNat jT.toNat (fun k =>
                                                      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
                                                        T2.toBwen.conjCoord ⟨jT.toNat,
                                                          hjp⟩ (P.xtVec θ ⟨jT.toNat,
                                                          hjp⟩ - f64ValRat sm) ≤
                                                        f64ValRat h2T + f64ValRat cj := by
                                                      have hc1 : T2.toBwen.conjCoord ⟨jT.toNat,
                                                        hjp⟩ (P.xtVec θ ⟨jT.toNat,
                                                        hjp⟩ - f64ValRat sm) ≤ f64ValRat cj := hcjLo
                                                      grind
                                                    exact Rat.le_trans h1 hh2Lo'
                                                  · rw [hj1, hstepConj, hcongrPrev];
                                                      dsimp only [u'];
                                                      simp only [Nat.lt_irrefl, ↓reduceIte]
                                                    have hd : ((jT.toNat + 1 -
                                                      g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 +
                                                      16 * u64 * T2.M_conj_t2 + 4 * eta64) =
                                                        ((jT.toNat -
                                                          g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 +
                                                          16 * u64 * T2.M_conj_t2 + 4 * eta64) +
                                                        (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
                                                          4 * eta64) := by rw [hsub]; grind
                                                    rw [hd]
                                                    have h1 : f64ValRat h2T' ≤ f64ValRat h2T +
                                                        T2.toBwen.conjCoord ⟨jT.toNat,
                                                          hjp⟩ (P.xtVec θ ⟨jT.toNat,
                                                          hjp⟩ - f64ValRat sm) +
                                                        T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
                                                          4 * eta64 := hh2Ub'
                                                    grind
                  · -- `sm = (vm > lp) ? (vm - lp) : ((vm < -ln) ? (vm + ln) : 0.0)`
                    fsteps
                    · tactic =>
                        rename_i hRelS; revert r hRelS; intro smSub hRelS
                        rw [hVmEq, hglp] at hRelS
                        have hSubEq := floatResultRel_sub_eq_f64Sub hVm.2.1 hlpW.1 hRelS
                        have hgt : f64ValRat (pb.lpWs.getD jT.toNat 0#64) <
                          f64ValRat (f64Mul 0x3FE0000000000000#64
                          (f64Add out3.tmp_lo out3.tmp_hi)) := by
                          have hc : fcmpLeaf .gt .d vm (pb.lpWs[jT.toNat]'(by omega)) =
                            true := by assumption
                          rw [hVmEq, hglp] at hc; exact (fcmpLeaf_eq_rat_gt hVm.2.1 hlpW.1).mp hc
                        rw [hSubEq]
                        exact t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
                          hlnW.1 hlnW.2 (Or.inl ⟨hgt, rfl⟩)
                    · tactic =>
                        rename_i hRelAd; revert r hRelAd; intro smAdd hRelAd
                        rw [hVmEq, hgln] at hRelAd
                        have hAdEq := floatResultRel_add_eq_f64Add hVm.2.1 hlnW.1 hRelAd
                        have hc1 : fcmpLeaf .gt .d vm (pb.lpWs[jT.toNat]'(by omega)) = false :=
                          by assumption
                        rw [hVmEq, hglp] at hc1
                        have hle := t2_sgl_inact_fcmp_le_pos hVm.2.1 hlpW.1 hc1
                        have hc2 : fcmpLeaf .lt .d vm (pb.lnWs[jT.toNat]'(by omega) ^^^
                          0x8000000000000000#64) = true := by assumption
                        rw [hVmEq, hgln] at hc2
                        have hlt := t2_sgl_inact_fcmp_lt_neg hVm.2.1 hlnW.1 hc2
                        rw [hAdEq]
                        exact t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
                          hlnW.1 hlnW.2 (Or.inr (Or.inl ⟨hle, hlt, rfl⟩))
                    · tactic =>
                        have hc1 : fcmpLeaf .gt .d vm (pb.lpWs[jT.toNat]'(by omega)) = false :=
                          by assumption
                        rw [hVmEq, hglp] at hc1
                        have hle := t2_sgl_inact_fcmp_le_pos hVm.2.1 hlpW.1 hc1
                        have hc2 : fcmpLeaf .lt .d vm (pb.lnWs[jT.toNat]'(by omega) ^^^
                          0x8000000000000000#64) = false := by assumption
                        rw [hVmEq, hgln] at hc2
                        have hge := t2_sgl_inact_fcmp_ge_neg hVm.2.1 hlnW.1 hc2
                        exact t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
                          hlnW.1 hlnW.2 (Or.inr (Or.inr ⟨hge, hle, rfl⟩))
    · -- Exit fused loop (`jT = g1`): `unorm_chk = f64_sqrt_hi(usq_chk) ≤ gw` → return `h2_try`!
      ftactic =>
        have hjEq : jT.toNat = P.g1 gF := by omega
        rw [hjEq] at huProps husqLo husqUb hcBd hcSum hh2Lo hh2Ub
        rw [hg0Eq] at hcBd hcSum hh2Lo hh2Ub
        have hNorm := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
          (fun i => (hThetaBd i).2.2) hIdentFp (fun k h0 h1 => (huProps k h0 h1).1)
        have hpowLe := t2_sgl_inact_pow_le (P := P) (P.g1 gF - P.g0 gF + 1) (by omega)
        have hszLeP1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) + 1 := by
          have := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by omega); grind
        have husqUb' : f64ValRat usqT ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
            rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
              ratSq (u k)) + 16 * ((P.p : Rat) + 1) * eta64 := by
          have h1 := Rat.mul_le_mul_of_nonneg_right hpowLe
            (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun k =>
              ratSq (u k)) fun _ _ _ => ratSq_nonneg _)
          have h2 := Rat.mul_le_mul_of_nonneg_right hszLeP1 (Rat.le_of_lt eta64_pos); grind
        have hsq900 := (hNorm.2.2 (f64ValRat usqT) 0 husqNN husqUb' (fun B hB _ => by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 8 * u64) hB;
            have := eta64_pos; grind)).1
        refine head_wp_call (vs := (usqT, ())) rfl
          (hSqrtHi (usqT, ()) ml2 _ X ⟨husqF, husqNN, hsq900, fun unormChk hunF hunNN hunSq hunUb =>
            ?_⟩)
        have hunLeGw : f64ValRat unormChk ≤ P.gWeight gF :=
          (hNorm.2.2 (f64ValRat usqT) (f64ValRat unormChk) husqNN husqUb' hunUb).2
        have hunCmp : fcmpLeaf .le .d unormChk gw = true :=
          (fcmpLeaf_eq_rat_le hunF hgwF).mpr (hgwV.symm ▸ hunLeGw)
        sym =>
          fsteps_nogrp
          · fsteps
            · tactic =>
                have hBlkSnd : P.BlockConjBound gF (P.xtVec θ) (f64ValRat h2T) := by
                  have huNorm : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
                    ratSq (u k)) ≤ ratSq (P.gWeight gF) :=
                    Rat.le_trans husqLo (Rat.le_trans hunSq (ratSq_le_of_le_nonneg hunNN hunLeGw))
                  exact groupSgl_infconv_blockConj P gF (P.xtVec θ) u c hKindSgl huNorm hcBd hcSum
                have hH2AbsExit : (f64ValRat h2T).abs ≤
                  3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
                  t2_sgl_inact_fused_abs_exit T2 gF hOneCoordUb (fun k h0 h1 =>
                    (huProps k h0 h1).2.2) hh2Lo hh2Ub
                exact hQ.unbox h2T out2 ml2 hPres2 hf2 hh2F hBlkSnd hH2AbsExit
                  (t2_sgl_inact_fused_gap T2 gF hKindSgl hgwPos hs0 (fun k h0 h1 =>
                    (huProps k h0 h1).2.1) hh2Ub)
            · tactic => exact False.elim (not_iv_is_finite_false hh2F (by assumption))
          · tactic => exact False.elim (not_iv_is_finite_false hunF (by assumption))

/-! ## 3. Case 5b Entry WP (`t2_case5b_sgl_wp`, `<= std3`) -/

/-- Inactive `GROUP_SGL` (`T2.sStar gF = 0`, `bnorm2 == 0`) completeness (`<= std3`,
zero `maxHeartbeats` overrides). -/
public theorem t2_case5b_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi bnorm2 tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64) (hthetaL : thetaWs.length = P.n)
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) (hs0 : T2.sStar gF = 0)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hF : fcmpLeaf .gt .d bnorm2 0#64 = false)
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
      Q (r, ()) ml)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X
      (t2Case5bSglSub probPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi (J5, ())) mem := by
  unfold t2Case5bSglSub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQBox : BoxP _ := ⟨hQ⟩; clear hQ
  have hJ5Box : BoxP _ := ⟨hJ5⟩; clear hJ5
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jS, smSq, ()) ml =>
      g0.toNat ≤ jS.toNat ∧ jS.toNat ≤ g1.toNat ∧
      f64IsFinite smSq = true ∧ 0 ≤ f64ValRat smSq ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        ∃ sm : RVec P.p,
          (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < jS.toNat →
            (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
              T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64) ∧
          rangeSum (P.g0 gF) jS.toNat (fun k => ratSq (sm k)) ≤ f64ValRat smSq ∧
          f64ValRat smSq ≤ ratPow (1 + 4 * u64) (jS.toNat - P.g0 gF + 1) *
              rangeSum (P.g0 gF) jS.toNat (fun k => ratSq (sm k)) +
            16 * ((jS.toNat - P.g0 gF : Nat) : Rat) * eta64)
    (fun (jS, _, ()) _ => g1.toNat - jS.toNat)
    (fun Js hJs => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
            rw [Iv64ScalarComp.f64ValRat_zero'];
            exact Rat.le_refl,
            out0, hPres0, hf0, fun _ => 0, fun _ h1 h2 => by omega,
            by rw [hg0Eq, rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl,
            by
              rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero'];
              change 0 ≤ ratPow (1 + 4 * u64) 1 * 0 + 16 * 0 * eta64; grind⟩)
    (fun Js (jS, smSq, ()) ml hinvS ihS => ?_)
  rcases hinvS with ⟨hjGe, hjSLe, hsmSqF, hsmSqNN, outL, hPresL, hfL, smV, hsmProps, hsmLo, hsmUb⟩
  have hU := hfL; unfold GrpFlat at hU; simp only [hbetaNe, ↓reduceIte] at hU; clear hf0 hU50
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        clear hJ
        have hjLt : jS.toNat < g1.toNat := by assumption
        have hjp : jS.toNat < P.p := by omega
        let kF : Fin P.p := ⟨jS.toNat, hjp⟩
        refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPresL hfL hVal hjp hthetaL
          (fun i => ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩)
          fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjp rfl hPres0' hf0'
              (fun i => (hThetaBd i).2.1) hCtx hsF ha2F ha2NN hS hX
              fun out1 m1 hPres1 hf1 hloF hhiF hloLe hhiGe hWidth => ?_
            have hU1 := hf1; unfold GrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1;
              clear hfL hU
            have hVm := t2_vmid_err T2 hloF hhiF (t2_xtVec_abs_le T2 (fun i =>
              (hThetaBd i).2.1) kF) hloLe hhiGe hWidth
            have hCk := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 kF
            have hlpW : f64IsFinite (pb.lpWs.getD kF.val 0#64) = true ∧
              f64ValRat (pb.lpWs.getD kF.val 0#64) = P.lamPos kF := ⟨hCk.1, hCk.2.1⟩
            have hlnW : f64IsFinite (pb.lnWs.getD kF.val 0#64) = true ∧
              f64ValRat (pb.lnWs.getD kF.val 0#64) = P.lamNeg kF := ⟨hCk.2.2.1, hCk.2.2.2.1⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i vSum hRelA hRelM; revert r hRelM; intro vm hRelM
                have hAddEq := floatResultRel_add_eq_f64Add hloF hhiF hRelA
                rw [hAddEq] at hRelM
                have hVmEq := floatResultRel_mul_eq_f64Mul f64IsFinite_half hVm.1 hRelM
                have hglp : pb.lpWs[jS.toNat]'(by omega) = pb.lpWs.getD jS.toNat 0#64 :=
                  getElem_eq_getD pb.lpWs 0#64 (i := jS.toNat) (j := jS.toNat) (by omega) rfl
                have hgln : pb.lnWs[jS.toNat]'(by omega) = pb.lnWs.getD jS.toNat 0#64 :=
                  getElem_eq_getD pb.lnWs 0#64 (i := jS.toNat) (j := jS.toNat) (by omega) rfl
                sym =>
                  fjoin_same (fun (sm : BitVec 64) =>
                    f64IsFinite sm = true ∧
                    (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (P.xtVec θ kF)).abs ≤
                      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64)
                  · ftactic =>
                    rename_i sm hsmF hsmErr
                    let sm' : RVec P.p := fun k =>
                      if k.val < jS.toNat then smV k
                      else if k.val = jS.toNat then f64ValRat sm
                      else ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)
                    have hsm'Err : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
                        (sm' k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
                          T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := fun k hk0 hk1 => by
                      dsimp only [sm']; split
                      · exact hsmProps k hk0 (by omega)
                      · split
                        · rename_i heq; have hkEq : k = kF := Fin.ext heq; rw [hkEq]; exact hsmErr
                        · rw [show ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) -
                              ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) = 0 by grind,
                            show (0 : Rat).abs = 0 by decide]
                          have :=
                            Rat.mul_nonneg (Rat.le_of_lt u64_pos)
                            (Rat.add_nonneg (t2_pow2_bounds T2).2.2.2.2.2.2.1 T2.R.hMlam)
                          have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1; have := eta64_pos; grind
                    have hNorm' := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
                      (fun i => (hThetaBd i).2.2) hIdentFp hsm'Err
                    have hSqStep := t2_sgl_inact_sq_step T2 gF hgwPos (j :=
                      jS.toNat) (by omega) (by omega) hNorm'.2.1
                      (smBit := sm) (by dsimp only [sm']; simp only [Nat.lt_irrefl, ↓reduceIte])
                      hsmSqNN
                      (by
                        rw [rangeSum_congr (h := fun k => ratSq (smV k)) fun k _ hk =>
                        by dsimp only [sm']; split; rfl; omega]; exact hsmLo)
                      (by
                        rw [rangeSum_congr (h := fun k => ratSq (smV k)) fun k _ hk =>
                        by dsimp only [sm']; split; rfl; omega]; exact hsmUb)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (sm, sm, ())) rfl
                          (hMulHi (sm, sm, ()) m1 _ X ⟨hsmF, hsmF, hSqStep.1,
                            fun sqj hsqjF hsqjGe hsqjLe => ?_⟩)
                        obtain ⟨hsum950, hSqStep2⟩ := hSqStep.2 sqj hsqjGe hsqjLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (smSq, sqj, ())) rfl
                              (hAddHi (smSq, sqj, ()) m1 _ X ⟨hsmSqF, hsqjF, hsum950,
                                fun smSq' hsmSqF' hGe' hLe' => ?_⟩)
                            obtain ⟨hsmSqNN', hsmLo', hsmUb'⟩ := hSqStep2 smSq' hGe' hLe'
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hj1 : (jS + 1).toNat = jS.toNat + 1 :=
                                  bv64_add1_toNat jS (by omega); rw [hj1]; omega
                              · tactic =>
                                  have hj1 : (jS + 1).toNat = jS.toNat + 1 :=
                                    bv64_add1_toNat jS (by omega)
                                  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, hsmSqF', hsmSqNN',
                                    out1, hPres1, hf1, sm', fun k hk0 hk1 =>
                                      hsm'Err k hk0 (by rw [hj1] at hk1; omega),
                                    by rw [hj1]; exact hsmLo', by rw [hj1]; exact hsmUb'⟩
                  · fsteps
                    · tactic =>
                        rename_i hRelS; revert r hRelS; intro smSub hRelS
                        rw [hVmEq, hglp] at hRelS
                        have hSubEq := floatResultRel_sub_eq_f64Sub hVm.2.1 hlpW.1 hRelS
                        have hgt : f64ValRat (pb.lpWs.getD jS.toNat 0#64) <
                          f64ValRat (f64Mul 0x3FE0000000000000#64
                          (f64Add out1.tmp_lo out1.tmp_hi)) := by
                          have hc : fcmpLeaf .gt .d vm (pb.lpWs[jS.toNat]'(by omega)) =
                            true := by assumption
                          rw [hVmEq, hglp] at hc; exact (fcmpLeaf_eq_rat_gt hVm.2.1 hlpW.1).mp hc
                        rw [hSubEq]
                        have h :=
                          t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
                          hlnW.1 hlnW.2 (Or.inl ⟨hgt, rfl⟩)
                        exact ⟨h.1, h.2.1⟩
                    · tactic =>
                        rename_i hRelAd; revert r hRelAd; intro smAdd hRelAd
                        rw [hVmEq, hgln] at hRelAd
                        have hAdEq := floatResultRel_add_eq_f64Add hVm.2.1 hlnW.1 hRelAd
                        have hle : f64ValRat (f64Mul 0x3FE0000000000000#64
                          (f64Add out1.tmp_lo out1.tmp_hi)) ≤
                          f64ValRat (pb.lpWs.getD jS.toNat 0#64) := by
                          have hc : fcmpLeaf .gt .d vm (pb.lpWs[jS.toNat]'(by omega)) =
                            false := by assumption
                          rw [hVmEq, hglp] at hc
                          by_cases hgt : f64ValRat (pb.lpWs.getD jS.toNat 0#64) <
                            f64ValRat (f64Mul 0x3FE0000000000000#64
                            (f64Add out1.tmp_lo out1.tmp_hi))
                          · exfalso; have := (fcmpLeaf_eq_rat_gt hVm.2.1 hlpW.1).mpr hgt;
                              rw [this] at hc; cases hc
                          · grind
                        have hlt : f64ValRat (f64Mul 0x3FE0000000000000#64
                          (f64Add out1.tmp_lo out1.tmp_hi)) <
                          -f64ValRat (pb.lnWs.getD jS.toNat 0#64) := by
                          have hc : fcmpLeaf .lt .d vm (pb.lnWs[jS.toNat]'(by omega) ^^^
                            0x8000000000000000#64) = true := by assumption
                          rw [hVmEq, hgln] at hc;
                            have hnegF : f64IsFinite (pb.lnWs.getD jS.toNat 0#64 ^^^
                            0x8000000000000000#64) = true := by rw [f64IsFinite_fneg]; exact hlnW.1
                          have h1 := (fcmpLeaf_eq_rat_lt hVm.2.1 hnegF).mp hc;
                            rwa [f64ValRat_neg] at h1
                        rw [hAdEq]
                        have h :=
                          t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
                          hlnW.1 hlnW.2 (Or.inr (Or.inl ⟨hle, hlt, rfl⟩))
                        exact ⟨h.1, h.2.1⟩
                    · tactic =>
                        have hle : f64ValRat (f64Mul 0x3FE0000000000000#64
                          (f64Add out1.tmp_lo out1.tmp_hi)) ≤
                          f64ValRat (pb.lpWs.getD jS.toNat 0#64) := by
                          have hc : fcmpLeaf .gt .d vm (pb.lpWs[jS.toNat]'(by omega)) =
                            false := by assumption
                          rw [hVmEq, hglp] at hc
                          by_cases hgt : f64ValRat (pb.lpWs.getD jS.toNat 0#64) <
                            f64ValRat (f64Mul 0x3FE0000000000000#64
                            (f64Add out1.tmp_lo out1.tmp_hi))
                          · exfalso; have := (fcmpLeaf_eq_rat_gt hVm.2.1 hlpW.1).mpr hgt;
                              rw [this] at hc; cases hc
                          · grind
                        have hge : -f64ValRat (pb.lnWs.getD jS.toNat 0#64) ≤
                          f64ValRat (f64Mul 0x3FE0000000000000#64
                          (f64Add out1.tmp_lo out1.tmp_hi)) := by
                          have hc : fcmpLeaf .lt .d vm (pb.lnWs[jS.toNat]'(by omega) ^^^
                            0x8000000000000000#64) = false := by assumption
                          rw [hVmEq, hgln] at hc;
                            have hnegF : f64IsFinite (pb.lnWs.getD jS.toNat 0#64 ^^^
                            0x8000000000000000#64) = true := by rw [f64IsFinite_fneg]; exact hlnW.1
                          by_cases hlt : f64ValRat (f64Mul 0x3FE0000000000000#64
                            (f64Add out1.tmp_lo out1.tmp_hi)) <
                            -f64ValRat (pb.lnWs.getD jS.toNat 0#64)
                          · exfalso;
                              have h1 :=
                              (fcmpLeaf_eq_rat_lt hVm.2.1 hnegF).mpr (by
                              rw [f64ValRat_neg];
                              exact hlt)
                            rw [h1] at hc; cases hc
                          · grind
                        have h :=
                          t2_sgl_inact_sm_step T2 kF hVm.2.1 hVm.2.2.2 hVm.2.2.1 hlpW.1 hlpW.2
                          hlnW.1 hlnW.2 (Or.inr (Or.inr ⟨hge, hle, rfl⟩))
                        exact ⟨h.1, h.2.1⟩
    · -- Exit Pass 1 (`jS = g1`): `sm_norm = f64_sqrt_hi(sm_sq)`
      ftactic =>
        have hjEq : jS.toNat = P.g1 gF := by omega
        rw [hjEq] at hsmProps hsmLo hsmUb
        have hNorm := t2_sgl_inact_sm_norm_le_gw T2 gF hKindSgl hgwPos hs0 hβNear
          (fun i => (hThetaBd i).2.2) hIdentFp hsmProps
        have hpowLe := t2_sgl_inact_pow_le (P := P) (P.g1 gF - P.g0 gF + 1) (by omega)
        have hszLeP1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) + 1 := by
          have := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by omega); grind
        have hsmUb' : f64ValRat smSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
            rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
              ratSq (smV k)) + 16 * ((P.p : Rat) + 1) * eta64 := by
          have h1 := Rat.mul_le_mul_of_nonneg_right hpowLe
            (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun k =>
              ratSq (smV k)) fun _ _ _ => ratSq_nonneg _)
          have h2 := Rat.mul_le_mul_of_nonneg_right hszLeP1 (Rat.le_of_lt eta64_pos); grind
        have hsq900 := (hNorm.2.2 (f64ValRat smSq) 0 hsmSqNN hsmUb' (fun B hB _ => by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 8 * u64) hB;
            have := eta64_pos; grind)).1
        refine head_wp_call (vs := (smSq, ())) rfl
          (hSqrtHi (smSq, ()) ml _ X ⟨hsmSqF, hsmSqNN, hsq900, fun smNorm hsnF hsnNN hsnSq hsnUb =>
            ?_⟩)
        have hsnLeGw : f64ValRat smNorm ≤ P.gWeight gF :=
          (hNorm.2.2 (f64ValRat smSq) (f64ValRat smNorm) hsmSqNN hsmUb' hsnUb).2
        have hsnCmp : fcmpLeaf .le .d smNorm gw = true :=
          (fcmpLeaf_eq_rat_le hsnF hgwF).mpr (hgwV.symm ▸ hsnLeGw)
        sym =>
          fsteps_nogrp
          fjoin (fun (_, scaleOut, _) mOut =>
            T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
              betaWs thetaWs out0 R false scaleOut mOut)
          · fsteps_nogrp; tactic => apply hJ5Box.unbox; rw [hF]; exact (by assumption)
          · fsteps_nogrp
            · -- `iv_is_finite(sm_norm) && sm_norm > 0.0`: `scale = 1.0`, fused pass!
              fjoin_same (fun (scS : BitVec 64) => scS = 0x3FF0000000000000#64)
              · ftactic =>
                  rename_i scS hscS; rw [hscS]
                  exact t2_case5b_fused_wp (tauHi := tauHi) T2 hAddHi hSubLo hSubHi hMulHi hSqrtHi
                    hDotNorm hEncPair hCoord hVal hbetaNe hthetaL hβNear hIdentFp hThetaBd
                    hg0Eq hg1Eq hKindSgl hgwPos hs0 hgwF hgwV hCtx hPresL hfL hQBox
              · fsteps_nogrp
                tactic => rfl
            ·
                -- `sm_norm ≤ 0` (`sm_norm = 0` → `smV k = 0` for all `k ∈ g`!) → Loop 12 with `u =
                -- 0`!
              tactic =>
                have hsnNotGt : fcmpLeaf .gt .d smNorm 0#64 = false := by assumption
                have hsnZero : f64ValRat smNorm = 0 := by
                  by_cases hpos : 0 < f64ValRat smNorm
                  · exfalso;
                      have h1 :=
                      (fcmpLeaf_eq_rat_gt hsnF f64IsFinite_zero).mpr (by
                      rw [f64ValRat_zero];
                      exact hpos)
                    rw [h1] at hsnNotGt; cases hsnNotGt
                  · grind
                have hsmSq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (smV k)) = 0 := by
                  have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (smV k)) ≤ 0 := by
                    rw [hsnZero] at hsnSq; unfold ratSq at hsnSq; grind
                  have h2 := rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f :=
                    fun k => ratSq (smV k)) (fun _ _ _ => ratSq_nonneg _)
                  grind
                refine T2Case5JoinInv.mk_inactive hPresL hfL hs0 fun k hk0 hk1 => ?_
                have hsmk0 : smV k = 0 := by
                  have hle : ratSq (smV k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
                    ratSq (smV c)) := by
                    unfold rangeSum; rw [← finSum_ite_eq k (ratSq (smV k))]
                    exact finSum_le fun c => by
                      split
                      · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte];
                          exact Rat.le_refl
                      · split; exact ratSq_nonneg _; exact Rat.le_refl
                  have h0 : ratSq (smV k) = 0 := by have := ratSq_nonneg (smV k); grind
                  unfold ratSq at h0; by_cases hne : smV k = 0; exact hne
                  exfalso; have := rat_mul_pos (show 0 < (smV k).abs by
                    rw [rat_abs_eq];
                    split <;> grind)
                    (show 0 < (smV k).abs by rw [rat_abs_eq]; split <;> grind)
                  have heq := rat_abs_sq (smV k); unfold ratSq at heq; grind
                have h1 := hsmProps k hk0 hk1
                rw [hsmk0, show (0 : Rat) - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) =
                    -(ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) by grind,
                      rat_abs_neg] at h1
                have hδ0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
                have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
                have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg hMwv0 T2.R.hMlam)
                have := eta64_pos; grind
            · tactic => exact False.elim (not_iv_is_finite_false hsnF (by assumption))

#assert_std3 t2_case5b_sgl_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInact
