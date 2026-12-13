/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupElitMath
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
# `NumOpt.Proofs.DualGap.Tier2GroupElitComp`: Tier-2 `ELITIST_L12` `bwen_group_conj_hi` Completeness

Proves `t2_case23_elitist_comp_wp` (`<= std3`, zero `maxHeartbeats` overrides) for
`case23ElitistSub`
(`isPure = false`, `betaPtr ≠ 0#64`, `P.gKind gF = .elitist`, `0 < P.gWeight gF`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private structure BoxP (P : Prop) : Prop where
  unbox : P

private c0_subexpr! case3GenElitistT2Sub from case23ElitistSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! case3Loop3bT2Sub from case3GenElitistT2Sub at
  [to_group, body 0, to_jnz, jnzF, to_jnz, jnzT]

private c0_subexpr! case3ExitT2Sub from case3Loop3bT2Sub at
  [to_group, body 0, to_jnz, jnzF]

/-! ## 2. FrameCalc WP Proof for Case 3 (`ELITIST_L12`) -/

private theorem t2_elit_loop3b_exit_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr gw cap uMax h2Hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec) (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hKindEl : P.gKind gF = .elitist) (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw =
      P.gWeight gF)
    (hgwPos : 0 < P.gWeight gF) (hcapNN : 0 ≤ f64ValRat cap) (hcapLeMu : f64ValRat cap ≤ T2.M_u)
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (p := P.p) (P.g0 gF) (P.g1 gF)
        (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (huF : f64IsFinite uMax = true) (huNN : 0 ≤ f64ValRat uMax) (huLeCap : f64ValRat uMax ≤
      f64ValRat cap)
    (hh2F : f64IsFinite h2Hi = true)
    (hh2Abs0 : (f64ValRat h2Hi).abs ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) *
      (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.δ_conj_t2 +
        16 * u64 * T2.M_conj_t2 + 4 * eta64))
    (hPresL : OutPres out0 outL) (hfL : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
      outL R ml)
    (hSndInv : let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      ∃ u c : RVec P.p,
        (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (u k).abs ≤ f64ValRat uMax) ∧
        (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
          ∀ z,
            loSat (P.lo k) z → hiSat (P.hi k) z → (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
        rangeSum (P.g0 gF) (P.g1 gF) c ≤ f64ValRat h2Hi)
    (hGapInv : let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let capStar := P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
      rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.penCoord k (T2.βstar k)) + f64ValRat h2Hi -
          rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.βstar k * P.xtVec θ k) ≤
        -(f64ValRat cap * rangeSum (P.g0 gF) (P.g1 gF) (fun k => (T2.βstar k).abs)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            ratSq (f64ValRat cap - capStar) / T2.R.ρMin + (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
            T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64))
    (hQ : BoxP (∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL → GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true → let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r - rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp → Q (r, ()) ml)) :
    wp Γ Q X (case3ExitT2Sub gw uMax h2Hi) ml := by
  unfold case3ExitT2Sub
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hErrHalf := (t2_δconj_small T2).2
  have hh2AbsExit : (f64ValRat h2Hi).abs ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) *
      (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
        T2.M_conj_t2 / (2 * (P.p : Rat))) := by
    have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
    have herrDiv : T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤
      T2.M_conj_t2 / (2 * (P.p : Rat)) := by
      rw [rat_le_div_iff (by grind : 0 < 2 * (P.p : Rat))]; grind only
    have h1 := Rat.mul_le_mul_of_nonneg_left (by
      grind :
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.δ_conj_t2 +
        16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
        T2.M_conj_t2 / (2 * (P.p : Rat))) (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
    grind only
  have hEx :=
    t2_elit_exit_step T2 gF hKindEl hgwPos hBoxFeas hgwV hcapNN hcapLeMu huNN huLeCap hcapErr
    hh2AbsExit hGapInv
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (0x4000000000000000#64, gw, ())) rfl
        (hMulLo (0x4000000000000000#64, gw, ()) ml _ X ⟨f64IsFinite_two, hgwF,
          by rw [f64ValRat_two]; exact hEx.1, fun twoGwLo h2F h2Ge h2Le => ?_⟩)
      rw [f64ValRat_two] at h2Ge h2Le; obtain ⟨h2Pos, hu2_950, hEx2⟩ := hEx.2 twoGwLo h2Ge h2Le
      sym =>
        fjoin0_same False
        fsteps_nogrp
        · ftactic =>
            refine head_wp_call (vs :=
              (uMax, uMax, ())) rfl (hMulHi (uMax, uMax, ()) ml _ X ⟨huF, huF, hu2_950,
              fun sqHi hsqF hsqGe hsqLe => ?_⟩)
            obtain ⟨hdiv950, hEx3⟩ := hEx2 sqHi hsqGe hsqLe
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs :=
                  (sqHi, twoGwLo, ())) rfl (hDivHi (sqHi, twoGwLo, ()) ml _ X ⟨hsqF, h2F, by grind,
                  hdiv950, fun h1Hi hh1F hh1Ge hh1Le => ?_⟩)
                obtain ⟨hsum950, hEx4⟩ := hEx3 h1Hi hh1Ge hh1Le
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs :=
                      (h1Hi, h2Hi, ())) rfl (hAddHi (h1Hi, h2Hi, ()) ml _ X ⟨hh1F, hh2F, hsum950,
                      fun res hresF hresGe hresLe => ?_⟩)
                    obtain ⟨hresAbs, hresGap⟩ := hEx4 res hresGe hresLe
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        obtain ⟨u, c, hu, hc, hsum⟩ := hSndInv
                        have hdiv1 : ratSq (f64ValRat uMax) / f64ValRat twoGwLo ≤
                          f64ValRat sqHi / f64ValRat twoGwLo :=
                          rat_div_le_div_of_nonneg_right (by unfold ratSq; exact hsqGe) h2Pos
                        exact hQ.unbox res outL ml hPresL hfL hresF
                          (t2_elitist_general_blockConj P gF (P.xtVec θ) u c hKindEl hgwPos huNN hu
                            hc h2Pos (hgwV ▸ h2Le) (by grind) hsum hresGe)
                          hresAbs hresGap
        · tactic =>
            have h1 := (fcmpLeaf_gt_zero_iff h2F).mpr h2Pos
            have hcf : fcmpLeaf .gt .d twoGwLo 0#64 = false := (by assumption)
            rw [h1] at hcf; cases hcf
        · tactic => exact False.elim (not_iv_is_finite_false h2F (by assumption))

private def ElitLoop3bInv {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (probPtr betaPtr thetaPtr outPtr g0 g1 cap : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (gF : Fin P.effNg)
    (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop)
    (j uMax h2Hi : BitVec 64) (ml : Mem 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let capStar := P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
  let Estep := T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
    ratSq (f64ValRat cap - capStar) / T2.R.ρMin + (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
    T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64
  let Bcoord := T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β
  g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
  f64IsFinite uMax = true ∧ 0 ≤ f64ValRat uMax ∧ f64ValRat uMax ≤ f64ValRat cap ∧
  f64IsFinite h2Hi = true ∧
  (f64ValRat h2Hi).abs ≤ ((j.toNat - g0.toNat : Nat) : Rat) *
    (Bcoord + T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) ∧
  ∃ outL, OutPres out0 outL ∧
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
    (∃ u c : RVec P.p,
      (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat → (u k).abs ≤ f64ValRat uMax) ∧
      (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
        ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z → (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
      rangeSum g0.toNat j.toNat c ≤ f64ValRat h2Hi) ∧
    rangeSum g0.toNat j.toNat (fun k => P.penCoord k (T2.βstar k)) + f64ValRat h2Hi -
        rangeSum g0.toNat j.toNat (fun k => T2.βstar k * P.xtVec θ k) ≤
      -(f64ValRat cap * rangeSum g0.toNat j.toNat (fun k => (T2.βstar k).abs)) +
      ((j.toNat - g0.toNat : Nat) : Rat) * Estep

private theorem t2_elit_loop3b_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi tauHi cap : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 →
      Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec) (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length =
      P.p) (hthetaL : thetaWs.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hIdent : Tier2InactiveIdentified P T2.βstar T2.sStar (fun c =>
      f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) (hEident : T2.E_ident_fp ≤
        T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF) (hKindEl : P.gKind gF = .elitist)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hcapF : f64IsFinite cap = true) (hcapNN : 0 ≤ f64ValRat cap) (hcapLeMu : f64ValRat cap ≤
      T2.M_u)
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (p := P.p) (P.g0 gF) (P.g1 gF)
        (fun c : Fin P.p => (f64ValRat (betaWs.getD c.val 0#64)).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hPres0 : OutPres out0 out0) (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
      out0 R mem)
    (hQ : BoxP (∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL → GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true → let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp → Q (r, ()) ml)) :
    wp Γ Q X (case3Loop3bT2Sub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi cap)
      mem := by
  unfold case3Loop3bT2Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64);
    let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  let capStar := P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
  let Estep := T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
    ratSq (f64ValRat cap - capStar) / T2.R.ρMin + (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
    T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64
  let Bcoord := T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF;
    have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hErrSmall := (t2_δconj_small T2).2;
    have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
    have hErrHalf : (P.p : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) ≤
    T2.M_conj_t2 / 2 := hErrSmall
  have hBcoord0 : 0 ≤ Bcoord := Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by
    have :=
    (t2_pow2_bounds T2).2.2.2.2.2.2.1; have := T2.R.hMlam;
    grind)) (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg _))
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (j, uMax, h2Hi, ()) ml =>
      ElitLoop3bInv T2 probPtr betaPtr thetaPtr outPtr g0 g1 cap ps pb gF betaWs thetaWs out0 R j
      uMax h2Hi ml)
    (fun (j, _, _, ()) _ => g1.toNat - j.toNat)
    (fun J3b hJ3b => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
            rw [Iv64ScalarComp.f64ValRat_zero'];
            decide,
            by
              rw [Iv64ScalarComp.f64ValRat_zero'];
              exact hcapNN, f64IsFinite_zero, ?_, out0, hPres0, hf0, ?_, ?_⟩
          · change (f64ValRat 0#64).abs ≤ ((g0.toNat - g0.toNat : Nat) : Rat) * _
            rw [f64ValRat_zero, Nat.sub_self, show (0 : Rat).abs = 0 by decide,
              show ((0 : Nat) : Rat) = 0 from rfl]; grind
          · refine ⟨fun _ => 0, fun _ => 0, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, ?_⟩
            change rangeSum g0.toNat g0.toNat _ ≤ f64ValRat 0#64
            rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl
          · change rangeSum g0.toNat g0.toNat _ + f64ValRat 0#64 - rangeSum g0.toNat g0.toNat _ ≤
              -(f64ValRat cap * rangeSum g0.toNat g0.toNat _) +
                ((g0.toNat - g0.toNat : Nat) : Rat) * Estep
            rw [rangeSum_empty, rangeSum_empty, rangeSum_empty, f64ValRat_zero, Nat.sub_self,
              show ((0 : Nat) : Rat) = 0 from rfl]; grind)
    (fun J3b (j, uMax, h2Hi, ()) ml hinv3b ih3b => ?_)
  rcases hinv3b with ⟨hjGe, hjLe, huF, huNN, huLeCap, hh2F, hh2Abs0, outL, hPresL, hfL, hSndInv,
    hGapInv⟩
  have hU := hfL; unfold GrpFlat at hU; simp only [hbetaNe, ↓reduceIte] at hU
  clear hf0
  have hh2Abs2M : (f64ValRat h2Hi).abs ≤ 2 * T2.M_conj_t2 := by
    have hszLeP : ((j.toNat - g0.toNat : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have herrNN : 0 ≤ Bcoord + T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have hδc0 : 0 ≤ T2.δ_conj_t2 := by
        unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
        have h1 := Rat.mul_nonneg T2.R.hMβ hδwv0
        have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg
          (Rat.mul_nonneg T2.R.hMβ (by
            have := (t2_pow2_bounds T2).2.2.2.2.2.2.1;
            have := T2.R.hMlam; grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
          (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
        have h3 := Rat.mul_nonneg (by
          have := T2.R.hMβ; have := T2.R.hMρ;
          grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
        have h4 := pow2Z_pos (-870)
        grind
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0; have := eta64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hszLeP herrNN
    have hpB : (P.p : Rat) * Bcoord ≤ T2.M_conj_t2 := by
      unfold Tier2DualGapRegime.M_conj_t2; dsimp only [Bcoord]
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMh10; grind
    grind only
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        have hjLt : j.toNat < g1.toNat := by assumption
        have hjP : j.toNat < P.p := by omega
        let jF : Fin P.p := ⟨j.toNat, hjP⟩
        refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPresL hfL hVal hjP hthetaL
          (fun i => ⟨(hThetaBd i).1, (hThetaBd i).2.1⟩)
          fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjP rfl hPres0' hf0'
              (fun i => (hThetaBd i).2.1) hCtx hsF ha2F ha2NN hS hX
              fun out1 m1 hPres1 hf1 hloF hhiF hloLe hhiGe hWidth => ?_
            have hU1 := hf1; unfold GrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
            clear hfL hU
            have hgb := getElem_eq_getD betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hbjF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hgb.symm ▸ hBetaFin jF
            have hbjV : f64ValRat (betaWs[j.toNat]'(by omega)) = β jF := by rw [hgb]
            sym =>
              fsteps_nogrp
              ftactic =>
                -- Join for `uj`
                fjoin_same (fun (uj : BitVec 64) =>
                  f64IsFinite uj = true ∧ (f64ValRat uj).abs ≤ f64ValRat cap ∧
                  (0 < β jF → f64ValRat uj = f64ValRat cap) ∧
                  (β jF < 0 → f64ValRat uj = -f64ValRat cap) ∧
                  (β jF = 0 → ∃ vm : Rat, (vm - P.xtVec θ jF).abs ≤ T2.δ_w_v ∧
                    f64ValRat uj = ratClamp (-f64ValRat cap) (f64ValRat cap) vm))
                rotate_left
                · set_option framecalc.normIdx false in
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hpos : 0 < β jF :=
                          hbjV ▸ (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                        exact ⟨hcapF, by rw [rat_abs_of_nn hcapNN]; exact Rat.le_refl,
                          fun _ => rfl, fun h => by grind, fun h => by grind⟩
                    · ftactic =>
                        sym =>
                          fjoin_same (fun (uj : BitVec 64) =>
                            f64IsFinite uj = true ∧ (f64ValRat uj).abs ≤ f64ValRat cap ∧
                            (0 < β jF → f64ValRat uj = f64ValRat cap) ∧
                            (β jF < 0 → f64ValRat uj = -f64ValRat cap) ∧
                            (β jF = 0 → ∃ vm : Rat, (vm - P.xtVec θ jF).abs ≤ T2.δ_w_v ∧
                              f64ValRat uj = ratClamp (-f64ValRat cap) (f64ValRat cap) vm))
                          · fsteps;
                              tactic =>
                              exact ⟨by assumption, by assumption, by assumption, by assumption,
                              by assumption⟩
                          · fsteps_nogrp
                            · tactic =>
                                have hneg : β jF < 0 :=
                                  hbjV ▸ (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption)
                                have hncF : f64IsFinite (cap ^^^ 0x8000000000000000#64) = true := by
                                  rwa [f64IsFinite_fneg]
                                have hncV : f64ValRat (cap ^^^ 0x8000000000000000#64) =
                                  -f64ValRat cap := f64ValRat_neg cap
                                exact ⟨hncF, by
                                  rw [hncV, rat_abs_neg, rat_abs_of_nn hcapNN];
                                  exact Rat.le_refl,
                                  fun h => by grind, fun _ => hncV, fun h => by grind⟩
                            · ftactic =>
                                have hβ0 : β jF = 0 := by
                                  have h1 : ¬(0 < β jF) := fun h => by
                                    have hc := (fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ h)
                                    have hcf : fcmpLeaf .gt .d (betaWs[j.toNat]'(by omega)) 0#64 =
                                      false := by assumption
                                    rw [hc] at hcf; cases hcf
                                  have h2 : ¬(β jF < 0) := fun h => by
                                    have hc := (fcmpLeaf_lt_zero_iff hbjF).mpr (hbjV.symm ▸ h)
                                    have hcf : fcmpLeaf .lt .d (betaWs[j.toNat]'(by omega)) 0#64 =
                                      false := by assumption
                                    rw [hc] at hcf; cases hcf
                                  grind
                                have hvm := t2_vmid_err T2 hloF hhiF (t2_xtVec_abs_le T2 (fun i =>
                                  (hThetaBd i).2.1) jF) hloLe hhiGe hWidth
                                have hncF : f64IsFinite (cap ^^^ 0x8000000000000000#64) = true := by
                                  rwa [f64IsFinite_fneg]
                                have hncV : f64ValRat (cap ^^^ 0x8000000000000000#64) =
                                  -f64ValRat cap := f64ValRat_neg cap
                                obtain ⟨sumV, hRelA, hRelM⟩ : ∃ sv : BitVec 64,
                                    floatResultRel .d (UnpackedFloat.add .binary64
                                      (unpackFloat .d out1.tmp_lo) (unpackFloat .d out1.tmp_hi)) sv
                                      ∧
                                    floatResultRel .d (UnpackedFloat.mul .binary64
                                      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d sv))
                                      r :=
                                  ⟨_, by assumption, by assumption⟩
                                have hAeq :=
                                  floatResultRel_eq_pack_of_res_not_nan hRelA
                                  (fadd_nearestOrOverflow hloF hhiF).1
                                rw [hAeq] at hRelM
                                have hMeq :=
                                  floatResultRel_eq_pack_of_res_not_nan hRelM
                                  (fmul_nearestOrOverflow f64IsFinite_half hvm.1).1
                                have hvmF : f64IsFinite r = true := hMeq ▸ hvm.2.1
                                have hvmN := not_abs_gt_expMask_of_finite hvmF
                                have hncN := not_abs_gt_expMask_of_finite hncF
                                have hcapN := not_abs_gt_expMask_of_finite hcapF
                                sym =>
                                  fjoin_same (fun (uj : BitVec 64) =>
                                    f64IsFinite uj = true ∧ (f64ValRat uj).abs ≤ f64ValRat cap ∧
                                    (0 < β jF → f64ValRat uj = f64ValRat cap) ∧
                                    (β jF < 0 → f64ValRat uj = -f64ValRat cap) ∧
                                    (β jF = 0 → ∃ vm : Rat, (vm - P.xtVec θ jF).abs ≤ T2.δ_w_v ∧
                                      f64ValRat uj = ratClamp (-f64ValRat cap) (f64ValRat cap) vm))
                                  · fsteps;
                                      tactic =>
                                      exact ⟨by assumption, by assumption, by assumption,
                                      by assumption, by assumption⟩
                                  · fjoin0_same False
                                    fsteps_nogrp
                                    · tactic =>
                                        have hlt :=
                                          (fcmpLeaf_eq_rat_lt hvmF hncF).mp (by assumption);
                                          rw [hMeq, hncV] at hlt
                                        exact ⟨hncF, by
                                          rw [hncV, rat_abs_neg,
                                          rat_abs_of_nn hcapNN]; exact Rat.le_refl,
                                          fun h => by grind, fun h => by grind, fun _ =>
                                            ⟨_, hvm.2.2.1, by
                                            rw [hncV]; unfold ratClamp;
                                            simp only [hlt, ↓reduceIte]⟩⟩
                                    · tactic =>
                                        have hgt :=
                                          (fcmpLeaf_eq_rat_gt hvmF hcapF).mp (by assumption);
                                          rw [hMeq] at hgt
                                        have hnotLt :
                                          ¬(f64ValRat (f64Mul 0x3FE0000000000000#64
                                          (f64Add out1.tmp_lo out1.tmp_hi)) <
                                          -f64ValRat cap) := by grind
                                        exact ⟨hcapF, by
                                          rw [rat_abs_of_nn hcapNN];
                                          exact Rat.le_refl,
                                          fun h => by grind, fun h => by grind, fun _ =>
                                            ⟨_, hvm.2.2.1, by
                                            unfold ratClamp;
                                            simp only [hnotLt, hgt, ↓reduceIte]⟩⟩
                                    · tactic =>
                                        have hge : f64ValRat (cap ^^^ 0x8000000000000000#64) ≤
                                          f64ValRat r := by
                                          by_cases hlt : f64ValRat r <
                                            f64ValRat (cap ^^^ 0x8000000000000000#64)
                                          · exfalso;
                                              have hc := (fcmpLeaf_eq_rat_lt hvmF hncF).mpr hlt
                                            have hcf : fcmpLeaf .lt .d r
                                              (cap ^^^ 0x8000000000000000#64) =
                                              false := by assumption
                                            rw [hc] at hcf; cases hcf
                                          · grind
                                        have hle := f64_le_of_not_gt hvmF hcapF (by assumption)
                                        rw [hMeq, hncV] at hge; rw [hMeq] at hle
                                        have hnl :
                                          ¬(f64ValRat (f64Mul 0x3FE0000000000000#64
                                          (f64Add out1.tmp_lo out1.tmp_hi)) <
                                          -f64ValRat cap) := by grind
                                        have hng : ¬(f64ValRat cap <
                                          f64ValRat (f64Mul 0x3FE0000000000000#64
                                          (f64Add out1.tmp_lo out1.tmp_hi))) := by grind
                                        exact ⟨hvmF, by rw [hMeq, rat_abs_le_iff]; exact ⟨hge, hle⟩,
                                          fun h => by grind, fun h => by grind, fun _ =>
                                            ⟨_, hvm.2.2.1, by
                                            rw [hMeq]; unfold ratClamp;
                                              simp only [hnl, hng, ↓reduceIte]⟩⟩
                rename_i uj hujF hujLeCap hujPos hujNeg hujZero
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    -- Join for `u_max = iv_max(u_max, iv_abs(uj))`
                    fjoin_same (fun (uMax' : BitVec 64) =>
                      f64IsFinite uMax' = true ∧ 0 ≤ f64ValRat uMax' ∧
                        f64ValRat uMax' ≤ f64ValRat cap ∧
                      f64ValRat uMax ≤ f64ValRat uMax' ∧ (f64ValRat uj).abs ≤ f64ValRat uMax')
                    rotate_left
                    · set_option framecalc.normIdx false in
                      sym =>
                        fsteps
                        · tactic => exact absurd (by assumption) (not_abs_gt_expMask_of_finite huF)
                        · tactic =>
                            exact absurd (by assumption) (not_abs_gt_expMask_of_finite
                            (f64IsFinite_abs_word hujF))
                        · tactic =>
                            have hgt :=
                              (fcmpLeaf_eq_rat_gt huF (f64IsFinite_abs_word hujF)).mp
                              (by assumption)
                            rw [f64ValRat_abs_word] at hgt
                            exact ⟨huF, huNN, huLeCap, Rat.le_refl, Rat.le_of_lt hgt⟩
                        · tactic =>
                            have hle :=
                              f64_le_of_not_gt huF (f64IsFinite_abs_word hujF) (by assumption)
                            rw [f64ValRat_abs_word] at hle
                            exact ⟨f64IsFinite_abs_word hujF, by
                              rw [f64ValRat_abs_word];
                              exact rat_abs_nonneg _,
                              by
                                rw [f64ValRat_abs_word];
                                exact hujLeCap, by rw [f64ValRat_abs_word]; exact hle,
                              by rw [f64ValRat_abs_word]; exact Rat.le_refl⟩
                    rename_i uMax' huF' huNN' huLeCap' huLe' hujBd'
                    have hW := t2_w_sub_step T2 (t2_xtVec_abs_le T2 (fun i =>
                      (hThetaBd i).2.1) jF) hloLe hhiGe hWidth
                      rfl (Rat.le_trans hujLeCap hcapLeMu)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (out1.tmp_lo, uj, ())) rfl
                          (hSubLo (out1.tmp_lo, uj, ()) m1 _ X ⟨hloF, hujF, hW.2.1,
                            fun wLo hwLoF hwLo1 hwLo2 => ?_⟩)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (out1.tmp_hi, uj, ())) rfl
                              (hSubHi (out1.tmp_hi, uj, ()) m1 _ X ⟨hhiF, hujF, hW.2.2.1,
                                fun wHi hwHiF hwHi1 hwHi2 => ?_⟩)
                            obtain ⟨hwLoLe, hwHiGe, hwWidth⟩ :=
                              hW.2.2.2 wLo wHi hwLo1 hwLo2 hwHi1 hwHi2
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf1 hVal hjP hwLoF
                                  hwHiF
                                  (P.xtVec θ jF - f64ValRat uj) hW.1 hwLoLe hwHiGe hwWidth
                                  fun cj hcjF hcjSnd hcjLo hcjUb => ?_
                                have hAcc := t2_conj_acc_step T2 (j := jF) (w :=
                                  P.xtVec θ jF - f64ValRat uj)
                                  hW.1 hh2Abs2M hcjLo hcjUb
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine head_wp_call (vs := (h2Hi, cj, ())) rfl
                                        (hAddHi (h2Hi, cj, ()) m1 _ X ⟨hh2F, hcjF, hAcc.1,
                                          fun h2Hi' hh2F' hAddGe hAddLe => ?_⟩)
                                      obtain ⟨_, hh2Ub'⟩ := hAcc.2 h2Hi' hAddGe hAddLe
                                      have hCoordB :=
                                        t2_elit_coord_bound T2 gF hKindEl hgwPos hIdent hβNear
                                        hEident
                                        (fun i => (hThetaBd i).2.2) jF (by
                                          dsimp only [jF];
                                          omega) (by dsimp only [jF]; omega) hcapNN hcapErr
                                        ⟨hujPos, hujNeg, hujZero⟩
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                            bv64_add1_toNat j (by omega); rw [hj1]; omega
                                        · tactic =>
                                            have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                              bv64_add1_toNat j (by omega)
                                            have hcjAbs : (T2.toBwen.conjCoord jF (P.xtVec θ jF -
                                              f64ValRat uj)).abs ≤ Bcoord :=
                                              t2_conj_coord_abs_le T2 jF hW.1
                                            refine ⟨by rw [hj1]; omega, by
                                              rw [hj1];
                                              omega, huF', huNN', huLeCap', hh2F', ?_,
                                              out1, hPres1, hf1, ?_, ?_⟩
                                            · rw [hj1,
                                                show j.toNat + 1 - g0.toNat = (j.toNat - g0.toNat) +
                                                1 by omega]
                                              have hδc0 : 0 ≤ T2.δ_conj_t2 +
                                                (16 * u64 * T2.M_conj_t2 + 4 * eta64) := by
                                                unfold Tier2DualGapRegime.δ_conj_t2
                                                  coordConjDeltaGen
                                                have :=
                                                  Rat.mul_nonneg T2.R.hMβ
                                                  (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
                                                have :=
                                                  Rat.mul_nonneg (Rat.le_of_lt u64_pos)
                                                  (Rat.add_nonneg
                                                  (Rat.mul_nonneg T2.R.hMβ
                                                    (Rat.add_nonneg
                                                    (t2_pow2_bounds T2).2.2.2.2.2.2.1 T2.R.hMlam))
                                                  (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
                                                have := Rat.mul_nonneg (by
                                                  have := T2.R.hMβ;
                                                  have := T2.R.hMρ;
                                                  grind : 0 ≤ T2.R.M_β + T2.R.M_ρ +
                                                  1) (Rat.le_of_lt eta64_pos)
                                                have := pow2Z_pos (-870);
                                                  have :=
                                                  Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0;
                                                  have := eta64_pos; grind
                                              have hstep :=
                                                t2_elit_h2abs_step (e :=
                                                16 * u64 * T2.M_conj_t2 + 4 * eta64)
                                                (by
                                                  grind only : (f64ValRat h2Hi).abs ≤
                                                  ((j.toNat - g0.toNat : Nat) : Rat) * (Bcoord +
                                                  T2.δ_conj_t2 + (16 * u64 * T2.M_conj_t2 +
                                                  4 * eta64)))
                                                hcjAbs hcjLo hAddGe (by grind only) hδc0
                                              grind only
                                            · rw [hj1]
                                              exact t2_elitist_gen_step hjGe hjP huLe' hujBd'
                                                hSndInv
                                                (fun z hloZ hhiZ =>
                                                  hcjSnd _ z hwLoLe hwHiGe hloZ hhiZ) hAddGe
                                            · rw [hj1,
                                                show j.toNat + 1 - g0.toNat = (j.toNat - g0.toNat) +
                                                1 by omega,
                                                rangeSum_step hjGe hjP, rangeSum_step hjGe hjP,
                                                  rangeSum_step hjGe hjP]
                                              change _ ≤ _ +
                                                (((j.toNat - g0.toNat) + 1 : Nat) : Rat) * Estep
                                              rw [Rat.natCast_add,
                                                show ((1 : Nat) : Rat) = 1 from rfl]
                                              dsimp only [jF, capStar, Estep] at hCoordB hh2Ub' ⊢;
                                                grind only
                                  · tactic =>
                                      exact False.elim (not_iv_is_finite_false hcjF (by assumption))
    · ftactic =>
        have hjNot : ¬j.toNat < g1.toNat := by assumption
        have hjEq : j.toNat = g1.toNat := by omega
        rw [hjEq, hg0Eq, hg1Eq] at hh2Abs0 hSndInv hGapInv
        exact t2_elit_loop3b_exit_wp T2 hAddHi hMulLo hMulHi hDivHi hBoxFeas hKindEl hgwF hgwV
          hgwPos hcapNN hcapLeMu hcapErr huF huNN huLeCap hh2F hh2Abs0 hPresL hfL hSndInv hGapInv hQ

/-- Tier-2 completeness for `case23ElitistSub` (`isPure = false`, `betaPtr ≠ 0#64`, `<= std3`). -/
public theorem t2_case23_elitist_comp_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw etaN inv1mcHi ctHi tauHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 →
      Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec) (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length =
      P.p) (hthetaL : thetaWs.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hIdent : Tier2InactiveIdentified P T2.βstar T2.sStar (fun c =>
      f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hEident : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hThetaBd : ∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat ∧
      (f64ValRat (thetaWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ T2.R.δ_r0)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF) (hKindEl : P.gKind gF = .elitist)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hPres0 : OutPres out0 out0) (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
      out0 R mem)
    (hQ : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL → GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true → let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp → Q (r, ()) ml) :
    wp Γ Q X (case23ElitistSub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN inv1mcHi ctHi
      false) mem := by
  unfold case23ElitistSub
  have hQBox : BoxP _ := ⟨hQ⟩; clear hQ
  sym =>
    fjoin0_same False
    fsteps_nogrp
    ftactic =>
      change wp Γ Q X (case3GenElitistT2Sub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 gw etaN
        inv1mcHi ctHi) mem
      unfold case3GenElitistT2Sub
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
      have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP : P.g1 gF ≤ P.p := P.g1_le_p gF
      have hg01 : g0.toNat ≤ g1.toNat := by omega
      have hU3a := hf0; unfold GrpFlat at hU3a; simp only [hbetaNe, ↓reduceIte] at hU3a
      refine wp_loop_inv_same (ts := [f64, i64])
        (fun (sg, j, ()) =>
          g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          f64IsFinite sg = true ∧ 0 ≤ f64ValRat sg ∧
          (f64ValRat sg - rangeSum g0.toNat j.toNat (fun c => (β c).abs)).abs ≤
            2 * ((j.toNat - g0.toNat : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64))
        (fun (_, j, ()) => g1.toNat - j.toNat)
        (fun J3a hJ3a => by
          sym =>
            fsteps_nogrp
            tactic =>
              refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
                rw [Iv64ScalarComp.f64ValRat_zero'];
                decide, ?_⟩
              change (f64ValRat 0#64 - rangeSum g0.toNat g0.toNat _).abs ≤
                2 * ((g0.toNat - g0.toNat : Nat) : Rat) * _
              rw [rangeSum_empty, f64ValRat_zero, Nat.sub_self,
                show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind,
                show ((0 : Nat) : Rat) = 0 from rfl]; grind)
        (fun J3a (sg, j, ()) hinv3a ih3a => ?_)
      rcases hinv3a with ⟨hjGe, hjLe, hsgF, hsgNN, hsgErr⟩
      sym =>
        fsteps_nogrp
        · tactic =>
            have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega);
            rw [hj1]; omega
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hjP : j.toNat < P.p := by omega
            have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
            have hgb := getElem_eq_getD betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hbjF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true :=
              hgb.symm ▸ hBetaFin ⟨j.toNat, hjP⟩
            have hbjV : f64ValRat (betaWs[j.toNat]'(by omega)) = β ⟨j.toNat, hjP⟩ := by rw [hgb]
            have hRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sg)
                (unpackFloat .d ((betaWs[j.toNat]'(by omega)) &&& 0x7FFFFFFFFFFFFFFF#64)))
                  r := by assumption
            have hEq := floatResultRel_eq_pack_of_res_not_nan hRel
              (fadd_nearestOrOverflow hsgF (f64IsFinite_abs_word hbjF)).1
            have hStep := t2_elit_sg_step T2 hBoxFeas hjGe hjP hsgF hsgNN hbjF hbjV hsgErr
            rw [hEq, hj1]
            exact ⟨by omega, by omega, hStep.1, hStep.2.1, hStep.2.2⟩
        · ftactic =>
            have hjNot : ¬j.toNat < g1.toNat := by assumption
            have hjEq : j.toNat = g1.toNat := by omega
            rw [hjEq, hg0Eq, hg1Eq] at hsgErr
            have hRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d gw)
              (unpackFloat .d sg)) r := by assumption
            have hCapEq :=
              floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow hgwF hsgF).1
            have hCap := t2_elit_cap_step T2 hBoxFeas gF hgwPos hgwF hgwV hsgF hsgNN hsgErr
            rw [hCapEq]
            exact t2_elit_loop3b_wp (tauHi := tauHi) T2 hAddHi hSubLo hSubHi hMulLo hMulHi
              hDivHi hDotNorm hEncPair hCoord hVal hbetaNe hbetaLen hthetaL hBetaFin hBoxFeas
              hIdent hβNear hEident hThetaBd hg0Eq hg1Eq hKindEl hgwF hgwV hgwPos
              hCap.1 hCap.2.1 hCap.2.2.1 hCap.2.2.2 hCtx hPres0 hf0 hQBox
        · tactic =>
            have hjNot : ¬j.toNat < g1.toNat := by assumption
            have hjEq : j.toNat = g1.toNat := by omega
            rw [hjEq, hg0Eq, hg1Eq] at hsgErr
            have hRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d gw)
              (unpackFloat .d sg)) r := by assumption
            have hCapEq :=
              floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow hgwF hsgF).1
            have hCap := t2_elit_cap_step T2 hBoxFeas gF hgwPos hgwF hgwV hsgF hsgNN hsgErr
            have hCapF' : f64IsFinite r = true := by rw [hCapEq]; exact hCap.1
            exact False.elim (not_iv_is_finite_false hCapF' (by assumption))

#assert_std3 t2_case23_elitist_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitComp
