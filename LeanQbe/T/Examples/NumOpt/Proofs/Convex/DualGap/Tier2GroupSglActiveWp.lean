/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActive
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActiveExit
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
# `NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp`: Active `GROUP_SGL` & Loop 12 WP Completeness

Proves WP completeness (`<= std3`, zero `maxHeartbeats` overrides) for:
- `t2_case5a_sgl_wp` (`t2Case5aSglSub`: active `GROUP_SGL` 6-try projection + `usq_chk` pass),
- `t2_case5_loop12_wp` (`t2Case5Loop12Sub`: final coordinate conjugate sum for both active
  `useBetaDir = true` and inactive `useBetaDir = false` with `sm_norm = 0`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp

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
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Sub-ASTs & Shared Case-5 Join Invariant -/

c0_subexpr! t2Case5Loop12Sub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]

c0_subexpr! t2Case5aSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! t2Case5aChkSub from t2Case5aSglSub at
  [to_group, body 0, to_group, body 0]

private c0_subexpr! t2Case5aTriesSub from t2Case5aSglSub at
  [to_group, body 0, to_group, entry]

private c0_subexpr! t2Case5aTryBodySub from t2Case5aTriesSub at
  [to_group, body 0, to_jnz, jnzT]

public section

/-- Join invariant between `case5a`/`case5b` and Loop 12 (`<= std3`). -/
public def T2Case5JoinInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct)
    (R : Mem 64 → Prop) (useBetaDir : Bool) (scaleJ : BitVec 64) (mJ : Mem 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  ∃ (outJ : BwenCertOutStruct) (u : RVec P.p),
    OutPres out0 outJ ∧
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight gF) ∧
    (useBetaDir = false →
      T2.sStar gF = 0 ∧
      (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        u k = 0 ∧
        (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
          2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)) ∧
    (useBetaDir = true →
      0 < T2.sStar gF ∧ f64IsFinite scaleJ = true ∧
      pow2Z (-250) ≤ f64ValRat scaleJ ∧ f64ValRat scaleJ ≤ pow2Z 250 ∧
      (1 - 600 * u64) * ratSq (P.gWeight gF) ≤
        ratSq (f64ValRat scaleJ) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ∧
      ratSq (f64ValRat scaleJ) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
        (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
      (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        let uj := f64Mul scaleJ (betaWs.getD k.val 0#64)
        f64IsFinite uj = true ∧ u k = f64ValRat uj ∧
        (u k).abs ≤ T2.M_u ∧
        (u k - f64ValRat scaleJ * β k).abs ≤ u64 * (f64ValRat scaleJ * β k).abs + eta64))

public theorem T2Case5JoinInv.mk_inactive {probPtr betaPtr thetaPtr outPtr scaleJ : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {T2 : Tier2DualGapRegime P}
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 outJ : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hPres : OutPres out0 outJ)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ)
    (hs0 : T2.sStar gF = 0)
    (hsoft : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k)
        (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k)).abs ≤
        2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64) :
    T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF betaWs thetaWs out0 R false scaleJ
      mJ :=
  ⟨outJ, fun _ => 0, hPres, hf,
    by rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun _ _ _ => by unfold ratSq; grind)]
       unfold rangeSum;
         rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
       exact ratSq_nonneg _,
    fun _ => ⟨hs0, fun k hk0 hk1 => ⟨rfl, hsoft k hk0 hk1⟩⟩, fun h => by cases h⟩

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 2. Pure Soundness + Rounding Helpers for Case 5a & Loop 12 -/

private theorem t2_sgl_infconv_blockConj (P : UnifiedProb) (g : Fin P.effNg) (v u c : RVec P.p)
    (hKind : P.gKind g = .groupSgl)
    (huNorm : rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight g))
    (hc : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g →
      ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z → (v k - u k) * z ≤ P.penCoord k z + c k)
    {h2 : Rat} (hsum : rangeSum (P.g0 g) (P.g1 g) c ≤ h2) :
    P.BlockConjBound g v h2 := by
  intro β sβ hFeas hsNN hNormSq
  unfold UnifiedProb.blockPen; rw [hKind]
  have hcoord : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g →
      v k * β k ≤ P.penCoord k (β k) + c k + u k * β k := fun k h0 h1 => by
    have := hc k h0 h1 (β k) (hFeas k).1 (hFeas k).2; grind
  have h1 := rangeSum_le hcoord
  have hrhs : rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k) + c k + u k * β k) =
      rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k)) +
      rangeSum (P.g0 g) (P.g1 g) c +
      rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) := by
    unfold rangeSum; rw [← finSum_add, ← finSum_add]
    exact finSum_congr fun k => by split <;> grind
  have hcs : rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) ≤ P.gWeight g * sβ := by
    let uV : RVec P.p := fun k => if P.g0 g ≤ k.val ∧ k.val < P.g1 g then u k else 0
    let bV : RVec P.p := fun k => if P.g0 g ≤ k.val ∧ k.val < P.g1 g then β k else 0
    have hsq := cauchy_schwarz_sq uV bV
    have hd : dot uV bV = rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) := by
      dsimp only [uV, bV]; unfold dot rangeSum; exact finSum_congr fun k => by split <;> grind
    have hn1 : normSq uV = rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (u k)) := by
      dsimp only [uV]; unfold normSq rangeSum;
        exact finSum_congr fun k => by split <;> (try unfold ratSq) <;> grind
    have hn2 : normSq bV = rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (β k)) := by
      dsimp only [bV]; unfold normSq rangeSum;
        exact finSum_congr fun k => by split <;> (try unfold ratSq) <;> grind
    rw [hd, hn1, hn2] at hsq
    have hmul := rat_mul_le_mul_nn (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) huNorm hNormSq
    have hprod : ratSq (P.gWeight g) * ratSq sβ = ratSq (P.gWeight g * sβ) := by unfold ratSq; grind
    have hnn : 0 ≤ P.gWeight g * sβ := Rat.mul_nonneg (P.hgWeight g) hsNN
    by_cases hneg : rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) ≤ 0
    · grind
    · exact rat_le_of_sq_le (by grind) hnn (by grind)
  rw [hrhs] at h1; grind

private theorem t2_sgl_inactive_zero_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {θ : RVec P.n}
    (hsoft : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
        2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
    {h2Val : Rat}
    (h2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - 0)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hβs0 : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.βstar k = 0 := by
    intro k hk0 hk1
    have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = 0 := by
      rw [hscSgl.1, hs0]; unfold ratSq; grind
    have hle : ratSq (T2.βstar k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (T2.βstar k))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have hnn := ratSq_nonneg (T2.βstar k)
    have h0 : ratSq (T2.βstar k) = 0 := by grind
    unfold ratSq at h0; by_cases hne : T2.βstar k = 0; exact hne
    exfalso; have := rat_mul_pos (show 0 < (T2.βstar k).abs by rw [rat_abs_eq]; split <;> grind)
      (show 0 < (T2.βstar k).abs by rw [rat_abs_eq]; split <;> grind)
    have heq := rat_abs_sq (T2.βstar k); unfold ratSq at heq; grind
  have hbp0 : P.blockPen gF T2.βstar (T2.sStar gF) = 0 := by
    unfold UnifiedProb.blockPen; rw [hKind, hs0]
    have h0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.penCoord k (T2.βstar k)) = 0 := by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by
        rw [hβs0 k h0 h1]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq; simp; grind)]
      unfold rangeSum;
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
    rw [h0]; grind
  have hlin0 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) = 0 := by
    rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by rw [hβs0 k h0 h1]; grind)]
    unfold rangeSum;
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρMin := T2.R.hρMinPos; have hδPos := T2.hsc.1
  let eTerm : Rat :=
    (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
      8 * eta64)) / T2.R.ρMin
  have hCoordUb : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      T2.toBwen.conjCoord k (P.xtVec θ k - 0) ≤ eTerm := fun k hk0 hk1 => by
    rw [show P.xtVec θ k - 0 = P.xtVec θ k by grind]
    have h1 := t2_optConjCoord_le_softSq_div_two_rho T2 k (P.xtVec θ k)
    have hbigNN : 0 ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
      T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.add_nonneg (Rat.add_nonneg hMwv0 T2.R.hMlam)
          (rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos))
      have := eta64_pos; grind
    have hsq : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) ≤
        ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
          8 * eta64) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hbigNN]; exact Rat.le_trans (hsoft k hk0 hk1) (by
          have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg hMwv0 T2.R.hMlam)
          have h2 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
            (rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos)
          have := eta64_pos; grind))
    have h2 : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) / (2 * P.rho k) ≤
      eTerm := by
      have hdiv1 := rat_div_le_div_of_nonneg_right
        (by
          have :=
          ratSq_nonneg (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64); grind :
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) ≤
            4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
              T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64))
        (by have := T2.hρPos k; grind : 0 < 2 * P.rho k)
      have hdiv2 := Rat.mul_le_mul_of_nonneg_left
        (rat_one_div_le_one_div hρMin (by have := T2.R.hrhoLo k; grind : T2.R.ρMin ≤ 2 * P.rho k))
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg (2 * T2.δ_w_v +
          8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)))
      dsimp only [eTerm]; grind
    exact Rat.le_trans h1 h2
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hSumUb : rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - 0)) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * eTerm := by
    rw [← rangeSum_const hg01 hg1p eTerm]; exact rangeSum_le hCoordUb
  have hEcoord : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) + eTerm ≤
    T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδcNN : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      have := Rat.mul_nonneg T2.R.hMβ hδwv0
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
      have := Rat.mul_nonneg (by
        have := T2.R.hMβ; have := T2.R.hMρ;
        grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
      have := pow2Z_pos (-870); grind
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos); have := eta64_pos
    dsimp only [eTerm]; grind
  have hCblkNN : 0 ≤ T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
    ratSq (β j - T2.βstar j)) := by
    refine Rat.mul_nonneg ?_ (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    unfold Tier2DualGapRegime.C_blk_dual
    have h1 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
      P.p)) T2.R.hMw) (by decide : (0 : Rat) < 2)
    have h2 := rat_div_nonneg T2.R.hMw hδPos
    have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have h3 := rat_div_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        4) (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_w))
      (rat_div_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        256) (ratSq_nonneg T2.R.M_w)) hδ2)) hρMin
    grind
  have hCglobNN : 0 ≤ T2.C_coord_global * (normSq (vecSub β T2.βstar) +
    normSq (vecSub θ (P.res β))) := by
    refine Rat.mul_nonneg ?_ (Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    unfold Tier2DualGapRegime.C_coord_global
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      4) Rat.natCast_nonneg) (ratSq_nonneg T2.R.M_X))
      (by
        have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X); grind)) hρMin
  have hEblkNN : 0 ≤ T2.E_blk_dual_fp := by
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwMinPos := T2.R.hwMinPos; have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have h1 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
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
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (rat_mul_pos hρMin hδSqPos)
    have h5 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 65536 * ((P.p : Rat) + 1))
      (by
        have := ratSq_nonneg T2.R.M_w; have := T2.R.hMw; have := T2.R.hMβ;
        grind : 0 ≤ ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β +
        1)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos (rat_mul_pos hwMinPos hρMin) hδSqPos)
    have h6 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 65536 * ((P.p : Rat) + 1))
      (by
        have := T2.R.hMw; have := T2.R.hMβ;
        grind : 0 ≤ T2.R.M_w + T2.R.M_β + 1)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos hwMinPos hρMin)
    grind
  have hmul1 :=
    Rat.mul_le_mul_of_nonneg_left (by
    grind : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
    eTerm ≤
    T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      T2.E_coord_dual_fp)
    (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  rw [hbp0, hlin0]; grind only

/-! ## 3. Case 5a WP (`t2_case5a_chk_wp`, `t2_case5a_tries_wp`, `t2_case5a_sgl_wp`, `<= std3`) -/

private def T2Case5aBreakInv (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs : List (BitVec 64)) (scaleB : BitVec 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  f64IsFinite scaleB = true ∧
  pow2Z (-250) ≤ f64ValRat scaleB ∧ f64ValRat scaleB ≤ pow2Z 250 ∧
  (1 - 600 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scaleB) * S2 ∧
  ratSq (f64ValRat scaleB) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
  (f64ValRat (f64SqrtHiDet (t2SglUsqDet scaleB betaWs (P.g0 gF) (P.g1 gF - P.g0 gF))) ≤
    P.gWeight gF ∨
    ratSq (f64ValRat scaleB) * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF))

private theorem t2_case5a_chk_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 scaleB : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hBrk : T2Case5aBreakInv P gF betaWs scaleB)
    (hJ5Box : BoxP (∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ)) :
    wp Γ Q X (t2Case5aChkSub betaPtr g0 g1 gw (J5, ()) scaleB) mem := by
  unfold t2Case5aChkSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hS2nn : 0 ≤ S2 := rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  obtain ⟨_, _, _, hS2lo, _, _⟩ := t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  have hu10000 : 10000 * u64 ≤ 1 := by
    unfold u64; have h16384 : (16384 : Rat) * pow2Z (-53) = pow2Z (-39) := by
      rw [show (-39 : Int) = ((14 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 14]; grind
    have hle := pow2Z_le_of_le (show (-39 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-53); grind
  rcases hBrk with ⟨hscBF, hscBL, hscBH, hscBSqLo, hscBSqUb, hBrkOk⟩
  have hScBHalf : (1 / 2) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scaleB) * S2 := by
    have := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : (1 / 2 : Rat) ≤ 1 - 600 * u64) (ratSq_nonneg (P.gWeight gF))
    grind
  have hScBTwo : ratSq (f64ValRat scaleB) * S2 ≤ 2 * ratSq (P.gWeight gF) := by
    have := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : 1 + 30 * u64 ≤ 2) (ratSq_nonneg (P.gWeight gF))
    grind
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64, f64])
        (fun (jC, usqChk, ()) =>
          g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
          f64IsFinite usqChk = true ∧ 0 ≤ f64ValRat usqChk ∧
          usqChk = t2SglUsqDet scaleB betaWs (P.g0 gF) (jC.toNat - P.g0 gF) ∧
          rangeSum (P.g0 gF) jC.toNat (fun k : Fin P.p =>
            ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤
            f64ValRat usqChk ∧
          (1 -
            (2005 / 1000) * u64) * (ratSq (f64ValRat scaleB) * rangeSum (P.g0 gF) jC.toNat (fun c =>
            ratSq (β c))) -
              ((jC.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usqChk ∧
          f64ValRat usqChk ≤
              (1 + ((53 / 10) + (32 / 10) * ((jC.toNat - P.g0 gF : Nat) : Rat)) * u64) *
                (ratSq (f64ValRat scaleB) * rangeSum (P.g0 gF) jC.toNat (fun c => ratSq (β c))) +
              ((jC.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-968))
        (fun (jC, _, ()) => g1.toNat - jC.toNat)
        (fun Jc hJc => by
          sym =>
            fsteps
            tactic =>
              refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
                rw [Iv64ScalarComp.f64ValRat_zero'];
                exact Rat.le_refl,
                by rw [hg0Eq, Nat.sub_self]; rfl,
                by rw [hg0Eq, rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl,
                by rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero']; grind,
                by rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero']; grind⟩)
        (fun Jc (jC, usqChk, ()) hinvC ihC => ?_)
      rcases hinvC with ⟨hjGe, hjLe, husqF, husqNN, husqDet, husqSnd, husqLo, husqUb⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : jC.toNat < g1.toNat := by assumption
            have hjp : jC.toNat < P.p := by omega
            have hk4 : jC.toNat - P.g0 gF < 4 := by omega
            have hget : betaWs[jC.toNat]'(by omega) = betaWs.getD jC.toNat 0#64 :=
              getElem_eq_getD betaWs 0#64 (by omega) rfl
            have hRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d scaleB)
                (unpackFloat .d (betaWs[jC.toNat]'(by omega)))) r := by assumption
            rw [hget] at hRel
            have hbjF := hBetaFin ⟨jC.toNat, hjp⟩
            have hrEq : r = f64Mul scaleB (betaWs.getD jC.toNat 0#64) :=
              floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow hscBF hbjF).1
            have hStep := t2_sgl_act_usq_step T2 gF hKindSgl hgwPos (by omega) (by omega) hk4
              hscBF hscBL hscBH hS2lo hScBTwo hbjF rfl husqNN husqLo husqUb
            obtain ⟨hujF, _, hujSq950, hStep1⟩ := hStep
            rw [← hrEq] at hujF hujSq950 hStep1
            refine head_wp_call (vs := (r, r, ())) rfl
              (hMulHi (r, r, ()) mem _ X ⟨hujF, hujF, hujSq950, fun sqj hsqEq hsqF hsqGe hsqLe =>
                ?_⟩)
            obtain ⟨hsum950, hStep2⟩ := hStep1 sqj hsqGe hsqLe
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (usqChk, sqj, ())) rfl
                  (hAddHi (usqChk, sqj, ()) mem _ X ⟨husqF, hsqF, hsum950,
                    fun usqChk' husqEq' husqF' husqGe' husqLe' => ?_⟩)
                obtain ⟨husqNN', husqLo', husqUb'⟩ := hStep2 usqChk' husqGe' husqLe'
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hj1 : (jC + 1).toNat = jC.toNat + 1 := bv64_add1_toNat jC (by omega);
                      rw [hj1]; omega
                  · tactic =>
                      have hj1 : (jC + 1).toNat = jC.toNat + 1 := bv64_add1_toNat jC (by omega)
                      have hstepSnd := rangeSum_step (g0 := P.g0 gF) (j := jC.toNat) (by omega) hjp
                        (fun k => ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64))))
                      have hdet' : usqChk' = t2SglUsqDet scaleB betaWs (P.g0 gF) (jC.toNat + 1 -
                        P.g0 gF) := by
                        have heq : jC.toNat + 1 - P.g0 gF = (jC.toNat - P.g0 gF) + 1 := by omega
                        rw [heq]; unfold t2SglUsqDet; dsimp only
                        have hidx : P.g0 gF + (jC.toNat - P.g0 gF) = jC.toNat := by omega
                        rw [hidx, husqEq', husqDet, hsqEq, hrEq]
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, husqF', husqNN', by
                        rw [hj1];
                        exact hdet', ?_,
                        by rw [hj1]; exact husqLo', by rw [hj1]; exact husqUb'⟩
                      rw [hj1]
                      change rangeSum (P.g0 gF) (jC.toNat + 1) (fun k : Fin P.p =>
                        ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤
                        f64ValRat usqChk'
                      rw [hstepSnd]
                      have hsqEq' : ratSq (f64ValRat (f64Mul scaleB (betaWs.getD jC.toNat 0#64))) ≤
                        f64ValRat sqj := by
                        unfold f64Mul; rw [← hrEq]; unfold ratSq; exact hsqGe
                      exact Rat.le_trans (by have := husqSnd; have := hsqEq'; grind) husqGe'
        · ftactic =>
            have hjEq : jC.toNat = P.g1 gF := by omega
            rw [hjEq] at husqDet husqSnd husqLo husqUb
            have hExit :=
              t2_sgl_act_usq_exit T2 gF hKindSgl hgwPos hm4 hS2nn hScBHalf hScBTwo husqLo husqUb
            refine head_wp_call (vs := (usqChk, ())) rfl
              (hSqrtHi (usqChk, ()) mem _ X ⟨husqF, husqNN, hExit.1,
                fun unormChk hunEq hunF hunNN hunSq hunUb => ?_⟩)
            have hUnOut := hExit.2.2.2 unormChk hunNN hunSq hunUb
            have hunLeGw : f64ValRat unormChk ≤ P.gWeight gF := by
              rcases hBrkOk with hL | hR
              · rw [hunEq, husqDet]; exact hL
              · exact hUnOut.2.2.2 hR
            have hunLeCmp : fcmpLeaf .le .d unormChk gw = true :=
              (fcmpLeaf_eq_rat_le hunF hgwF).mpr (hgwV.symm ▸ hunLeGw)
            sym =>
              fsteps_nogrp
              fjoin_same (fun (scaleOut : BitVec 64) =>
                T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
                  betaWs thetaWs out0 R true scaleOut mem)
              · fsteps_nogrp
                tactic => exact hJ5Box.unbox _ _ (by rw [hT]; exact (by assumption))
              · fsteps_nogrp
                · tactic =>
                    refine ⟨out0, fun k =>
                      f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)), hPres0, hf0, ?_,
                      fun h : true = false => Bool.noConfusion h,
                      fun _ => ⟨hsPos, hscBF, hscBL, hscBH, hscBSqLo, hscBSqUb, fun k hk0 hk1 =>
                        ?_⟩⟩
                    · have hsqGw := ratSq_le_of_le_nonneg hunNN hunLeGw
                      exact Rat.le_trans husqSnd (Rat.le_trans hunSq hsqGw)
                    · have hbjF := hBetaFin k
                      have hbjSqLe : ratSq (β k) ≤ S2 := by
                        dsimp only [S2]; unfold rangeSum; rw [← finSum_ite_eq k (ratSq (β k))]
                        exact finSum_le fun c => by
                          split
                          · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte];
                              exact Rat.le_refl
                          · split; exact ratSq_nonneg _; exact Rat.le_refl
                      have hprodSq : ratSq (f64ValRat scaleB * β k) ≤ 2 * ratSq (P.gWeight gF) := by
                        rw [show ratSq (f64ValRat scaleB * β k) =
                          ratSq (f64ValRat scaleB) * ratSq (β k) by unfold ratSq; grind]
                        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg _))
                          hScBTwo
                      have hprodAbs : (f64ValRat scaleB * β k).abs ≤ (3 / 2) * P.gWeight gF := by
                        have h1 : 2 * ratSq (P.gWeight gF) ≤ ratSq ((3 / 2) * P.gWeight gF) := by
                          have := ratSq_nonneg (P.gWeight gF); unfold ratSq at this ⊢; grind
                        exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by
                          rw [rat_abs_sq];
                          exact Rat.le_trans hprodSq h1)
                      have hgwHi : P.gWeight gF ≤ pow2Z 100 :=
                        Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
                      have hprod950 : (f64ValRat scaleB * β k).abs ≤ pow2Z 950 := by
                        have h101 := pow2Z_add_one 100; have := pow2Z_pos 100
                        exact Rat.le_trans hprodAbs (Rat.le_trans (by
                          grind : (3 / 2) *
                          P.gWeight gF ≤ pow2Z 101) (pow2Z_le_of_le (by omega)))
                      obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow hscBF hbjF
                      have hujF : f64IsFinite (f64Mul scaleB (betaWs.getD k.val 0#64)) = true :=
                        f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000
                          hprod950 (by omega))
                      have hujErr := fmul_mixedRnErr hscBF hbjF hujF
                      unfold MixedRnErr at hujErr
                      have hujAbs : (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64))).abs ≤
                        T2.M_u := by
                        have htri := rat_abs_add_le (f64ValRat scaleB * β k)
                          (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)) -
                            f64ValRat scaleB * β k)
                        rw [show f64ValRat scaleB * β k +
                          (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)) -
                          f64ValRat scaleB * β k) =
                          f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)) by grind] at htri
                        have hm := Rat.mul_le_mul_of_nonneg_right (by
                          have := u64_pos;
                          grind : u64 ≤ 1 / 4) (rat_abs_nonneg (f64ValRat scaleB * β k))
                        have he : eta64 ≤ 1 := by
                          unfold eta64; rw [← pow2Z_zero];
                          exact pow2Z_le_of_le (by omega)
                        have hgwMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
                        have hMu : 2 * P.gWeight gF + 1 ≤ T2.M_u := by
                          unfold Tier2DualGapRegime.M_u
                          have :=
                            Rat.mul_nonneg (Rat.natCast_nonneg (a :=
                            P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
                          have := T2.boxReg.M_dual_v_nonneg; grind
                        grind only
                      exact ⟨hujF, rfl, hujAbs, hujErr⟩
                · tactic => exact False.elim (not_iv_is_finite_false hunF (by assumption))

private def T2Case5aTriesInv (P : UnifiedProb) (gF : Fin P.effNg) (betaWs : List (BitVec 64))
    (scT : BitVec 64) (tries : BitVec 32) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  tries.toNat ≤ 6 ∧ f64IsFinite scT = true ∧
  pow2Z (-250) ≤ f64ValRat scT ∧ f64ValRat scT ≤ pow2Z 250 ∧
  (1 - (30 + 90 * (tries.toNat : Rat)) * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scT) * S2 ∧
  ratSq (f64ValRat scT) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
  (1 ≤ tries.toNat → ratSq (f64ValRat scT) * S2 ≤
    (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) (tries.toNat -
      1) * P.gWeight gF)) ∧
  (tries.toNat = 6 → ratSq (f64ValRat scT) * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF))

private theorem t2_case5a_try_body_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw scT : BitVec 64} {tries : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Jbrk Jtr : Cont [i64, f64, i32]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (htLt : tries.toNat < 6) (hinvTr : T2Case5aTriesInv P gF betaWs scT tries)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJbrk : ∀ xs : Tup Val [i64, f64, i32], T2Case5aBreakInv P gF betaWs xs.2.1 → Jbrk xs mem)
    (ihtr : ∀ xs : Tup Val [i64, f64, i32], 6 - xs.2.2.1.toNat < 6 - tries.toNat →
      T2Case5aTriesInv P gF betaWs xs.2.1 xs.2.2.1 → Jtr xs mem) :
    wp Γ Q X (t2Case5aTryBodySub betaPtr g0 g1 gw (Jbrk, ()) (Jtr, ()) scT tries) mem := by
  unfold t2Case5aTryBodySub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hS2nn : 0 ≤ S2 := rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  obtain ⟨_, _, _, hS2lo, _, hS2hi⟩ :=
    t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
  have hU50 := hf0; unfold GrpFlat at hU50; simp only [hbetaNe, ↓reduceIte] at hU50
  have hu10000 : 10000 * u64 ≤ 1 := by
    unfold u64; have h16384 : (16384 : Rat) * pow2Z (-53) = pow2Z (-39) := by
      rw [show (-39 : Int) = ((14 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 14]; grind
    have hle := pow2Z_le_of_le (show (-39 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-53); grind
  rcases hinvTr with ⟨htrLe, hscTF, hscTL, hscTH, hscTSqLo, hscTSqUb, hscTShrink, _⟩
  have hScTHalf : (1 / 2) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scT) * S2 := by
    have ht6 : (tries.toNat : Rat) ≤ 6 := Rat.natCast_le_natCast.mpr htrLe
    have hm := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : 30 + 90 * (tries.toNat : Rat) ≤ 600) (Rat.le_of_lt u64_pos)
    have h1 := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : (1 / 2 : Rat) ≤ 1 -
      (30 + 90 * (tries.toNat : Rat)) * u64) (ratSq_nonneg (P.gWeight gF))
    grind
  have hScTTwo : ratSq (f64ValRat scT) * S2 ≤ 2 * ratSq (P.gWeight gF) := by
    have := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : 1 + 30 * u64 ≤ 2) (ratSq_nonneg (P.gWeight gF))
    grind
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (jI, usqI, ()) =>
      g0.toNat ≤ jI.toNat ∧ jI.toNat ≤ g1.toNat ∧
      f64IsFinite usqI = true ∧ 0 ≤ f64ValRat usqI ∧
      usqI = t2SglUsqDet scT betaWs (P.g0 gF) (jI.toNat - P.g0 gF) ∧
      (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat scT) * rangeSum (P.g0 gF) jI.toNat (fun c =>
        ratSq (β c))) -
          ((jI.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usqI ∧
      f64ValRat usqI ≤
          (1 + ((53 / 10) + (32 / 10) * ((jI.toNat - P.g0 gF : Nat) : Rat)) * u64) *
            (ratSq (f64ValRat scT) * rangeSum (P.g0 gF) jI.toNat (fun c => ratSq (β c))) +
          ((jI.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-968))
    (fun (jI, _, ()) => g1.toNat - jI.toNat)
    (fun Ji hJi => by
      sym =>
        fsteps
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, by
            rw [Iv64ScalarComp.f64ValRat_zero'];
            exact Rat.le_refl,
            by rw [hg0Eq, Nat.sub_self]; rfl,
            by rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero']; grind,
            by rw [hg0Eq, rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero']; grind⟩)
    (fun Ji (jI, usqI, ()) hinvI ihI => ?_)
  rcases hinvI with ⟨hjIGe, hjILe, husqIF, husqINN, husqIDet, husqILo, husqIUb⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjILt : jI.toNat < g1.toNat := by assumption
        have hjp : jI.toNat < P.p := by omega
        have hk4 : jI.toNat - P.g0 gF < 4 := by omega
        have hget : betaWs[jI.toNat]'(by omega) = betaWs.getD jI.toNat 0#64 :=
          getElem_eq_getD betaWs 0#64 (by omega) rfl
        have hRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d scT)
            (unpackFloat .d (betaWs[jI.toNat]'(by omega)))) r := by assumption
        rw [hget] at hRel
        have hbjF := hBetaFin ⟨jI.toNat, hjp⟩
        have hrEq : r = f64Mul scT (betaWs.getD jI.toNat 0#64) :=
          floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow hscTF hbjF).1
        have hStep := t2_sgl_act_usq_step T2 gF hKindSgl hgwPos (by omega) (by omega) hk4
          hscTF hscTL hscTH hS2lo hScTTwo hbjF rfl husqINN husqILo husqIUb
        obtain ⟨hujF, _, hujSq950, hStep1⟩ := hStep
        rw [← hrEq] at hujF hujSq950 hStep1
        refine head_wp_call (vs := (r, r, ())) rfl
          (hMulHi (r, r, ()) mem _ X ⟨hujF, hujF, hujSq950, fun sqj hsqEq hsqF hsqGe hsqLe => ?_⟩)
        obtain ⟨hsum950, hStep2⟩ := hStep1 sqj hsqGe hsqLe
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call (vs := (usqI, sqj, ())) rfl
              (hAddHi (usqI, sqj, ()) mem _ X ⟨husqIF, hsqF, hsum950,
                fun usqI' husqEq' husqF' husqGe' husqLe' => ?_⟩)
            obtain ⟨husqNN', husqLo', husqUb'⟩ := hStep2 usqI' husqGe' husqLe'
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hj1 : (jI + 1).toNat = jI.toNat + 1 := bv64_add1_toNat jI (by omega);
                  rw [hj1]; omega
              · tactic =>
                  have hj1 : (jI + 1).toNat = jI.toNat + 1 := bv64_add1_toNat jI (by omega)
                  have hdet' : usqI' = t2SglUsqDet scT betaWs (P.g0 gF) (jI.toNat + 1 -
                    P.g0 gF) := by
                    have heq : jI.toNat + 1 - P.g0 gF = (jI.toNat - P.g0 gF) + 1 := by omega
                    rw [heq]; unfold t2SglUsqDet; dsimp only
                    have hidx : P.g0 gF + (jI.toNat - P.g0 gF) = jI.toNat := by omega
                    rw [hidx, husqEq', husqIDet, hsqEq, hrEq]
                  refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, husqF', husqNN', by
                    rw [hj1];
                    exact hdet',
                    by rw [hj1]; exact husqLo', by rw [hj1]; exact husqUb'⟩
    · ftactic =>
        have hjEq : jI.toNat = P.g1 gF := by omega
        rw [hjEq] at husqIDet husqILo husqIUb
        have hExit :=
          t2_sgl_act_usq_exit T2 gF hKindSgl hgwPos hm4 hS2nn hScTHalf hScTTwo husqILo husqIUb
        refine head_wp_call (vs := (usqI, ())) rfl
          (hSqrtHi (usqI, ()) mem _ X ⟨husqIF, husqINN, hExit.1,
            fun unormHi hunEq hunF hunNN hunSq hunUb => ?_⟩)
        have hUnOut := hExit.2.2.2 unormHi hunNN hunSq hunUb
        have hunGt0 : fcmpLeaf .gt .d unormHi 0#64 = true :=
          (fcmpLeaf_eq_rat_gt hunF f64IsFinite_zero).mpr (by rw [f64ValRat_zero]; exact hUnOut.1)
        sym =>
          fsteps_nogrp
          fjoin0_same (fcmpLeaf .le .d unormHi gw = false)
          · ftactic =>
              rename_i hunNotLe
              have hunGtGw : f64ValRat gw < f64ValRat unormHi := by
                by_cases hle : f64ValRat unormHi ≤ f64ValRat gw
                · exfalso; have h1 := (fcmpLeaf_eq_rat_le hunF hgwF).mpr hle; rw [h1] at hunNotLe;
                    cases hunNotLe
                · grind
              have hShrink := t2_sgl_act_try_shrink T2 gF hKindSgl hgwPos htLt hS2lo hS2hi hgwV
                hscTL hscTH hunGtGw (hUnOut.2.2.1 hscTSqUb) hUnOut.2.1 hscTSqLo hscTSqUb hscTShrink
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine head_wp_call (vs := (gw, unormHi, ())) rfl
                      (hDivLo (gw, unormHi, ()) mem _ X ⟨hgwF, hunF, hShrink.1, hShrink.2.1,
                        fun q hqF hqLo hqHi => ?_⟩)
                    obtain ⟨h1L, h1H, h2L, h2H, hShrink1⟩ := hShrink.2.2 q hqF hqLo hqHi
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (scT, q, ())) rfl
                          (hMulLo (scT, q, ()) mem _ X ⟨hscTF, hqF, h1L, h1H, h2L, h2H,
                            fun p hpF hpLo hpHi hpSh => ?_⟩)
                        obtain ⟨_, hsc'F, hsc'L, hsc'H, hsc'SqLo, hsc'Sq30, hsc'Sh, hsc'5⟩ :=
                          hShrink1 p hpF hpLo hpHi hpSh
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (p, ())) rfl (hDn (p, ()) mem _ X ?_)
                            dsimp only [f64NextDnSpec]
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have ht1 : (tries + 1).toNat = tries.toNat + 1 := by bv_omega
                                  rw [ht1]; omega
                              · tactic =>
                                  have ht1 : (tries + 1).toNat = tries.toNat + 1 := by bv_omega
                                  refine ⟨by rw [ht1]; omega, hsc'F, hsc'L, hsc'H, by
                                    rw [ht1];
                                    exact hsc'SqLo,
                                    hsc'Sq30, fun _ =>
                                      by
                                      rw [ht1, show tries.toNat + 1 - 1 = tries.toNat by omega];
                                      exact hsc'Sh,
                                    fun h6 => hsc'5 (by rw [ht1] at h6; omega)⟩
                · tactic => exact False.elim (not_iv_is_finite_false hunF (by assumption))
          · fsteps_nogrp
            · tactic =>
                have hunLe : f64ValRat unormHi ≤ P.gWeight gF := by
                  rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp (by assumption)
                have h600 : (1 - 600 * u64) * ratSq (P.gWeight gF) ≤
                  ratSq (f64ValRat scT) * S2 := by
                  have ht6 : (tries.toNat : Rat) ≤ 6 :=
                    (show ((6 : Nat) : Rat) = 6 from rfl) ▸ Rat.natCast_le_natCast.mpr htrLe
                  have hm :=
                    Rat.mul_le_mul_of_nonneg_right (by
                    grind : 30 + 90 * (tries.toNat : Rat) ≤
                    600) (Rat.le_of_lt u64_pos)
                  have h1 :=
                    Rat.mul_le_mul_of_nonneg_right (by
                    grind : 1 - 600 * u64 ≤ 1 -
                    (30 + 90 * (tries.toNat : Rat)) * u64) (ratSq_nonneg (P.gWeight gF))
                  exact Rat.le_trans h1 hscTSqLo
                exact ⟨hscTF, hscTL, hscTH, h600, hscTSqUb, Or.inl (by
                  rw [← husqIDet, ← hunEq];
                  exact hunLe)⟩
            · tactic => exact (by assumption)
            · tactic => exact False.elim (not_iv_is_finite_false hunF (by assumption))

private theorem t2_case5a_tries_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw j0 scInit : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Jbrk : Cont [i64, f64, i32]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hsc0F : f64IsFinite scInit = true)
    (hsc0L : pow2Z (-250) ≤ f64ValRat scInit) (hsc0H : f64ValRat scInit ≤ pow2Z 250)
    (hsc0SqLo : (1 - 30 * u64) * ratSq (P.gWeight gF) ≤
      ratSq (f64ValRat scInit) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
        ratSq (f64ValRat (betaWs.getD c.val 0#64))))
    (hsc0SqUb : ratSq (f64ValRat scInit) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
      ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤
      (1 + 30 * u64) * ratSq (P.gWeight gF))
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJbrk : ∀ xs : Tup Val [i64, f64, i32], T2Case5aBreakInv P gF betaWs xs.2.1 → Jbrk xs mem) :
    wp Γ Q X (t2Case5aTriesSub betaPtr g0 g1 gw j0 scInit (Jbrk, ())) mem := by
  unfold t2Case5aTriesSub
  refine wp_loop_inv_same (ts := [i64, f64, i32])
    (fun (_, scT, tries, ()) => T2Case5aTriesInv P gF betaWs scT tries)
    (fun (_, _, tries, ()) => 6 - tries.toNat)
    (fun Jtr hJtr => by
      sym =>
        fsteps
        tactic =>
          refine ⟨by decide, hsc0F, hsc0L, hsc0H, ?_, hsc0SqUb, fun h => by simp at h, fun h =>
            by simp at h⟩
          rw [show (0 : BitVec 32).toNat = 0 from rfl]; grind)
    (fun Jtr (jT, scT, tries, ()) hinvTr ihtr => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact t2_case5a_try_body_wp T2 hDn hAddHi hMulLo hMulHi hDivLo hSqrtHi hbetaNe hbetaLen
          hBetaFin hBoxFeas hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4 hgwF hgwV
          (by assumption) hinvTr hf0 hJbrk ihtr
    · tactic =>
        rcases hinvTr with ⟨htrLe, hscTF, hscTL, hscTH, hscTSqLo, hscTSqUb, _, hscT6⟩
        have hnot : ¬tries.toNat < 6 := (by assumption)
        have ht6 : tries.toNat = 6 := by omega
        have h600 : (1 - 600 * u64) * ratSq (P.gWeight gF) ≤
            ratSq (f64ValRat scT) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
              ratSq (f64ValRat (betaWs.getD c.val 0#64))) := by
          rw [ht6] at hscTSqLo
          have h1 := Rat.mul_le_mul_of_nonneg_right (by
            have := u64_pos;
            grind : 1 - 600 * u64 ≤ 1 -
            (30 + 90 * ((6 : Nat) : Rat)) * u64) (ratSq_nonneg (P.gWeight gF))
          exact Rat.le_trans h1 hscTSqLo
        exact ⟨hscTF, hscTL, hscTH, h600, hscTSqUb, Or.inr (hscT6 ht6)⟩

/-- Active `GROUP_SGL` (`0 < T2.sStar gF`, `m ≤ 4`) 6-try projection + `usq_chk` completeness
(`<= std3`, zero `maxHeartbeats` overrides). -/
public theorem t2_case5a_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 j0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hbnF : f64IsFinite bnorm2 = true)
    (hbnLo : (1 - 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
      ratSq (f64ValRat (betaWs.getD c.val 0#64))) -
        16 * eta64 ≤ f64ValRat bnorm2)
    (hbnUb : f64ValRat bnorm2 ≤
        (1 + 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
          ratSq (f64ValRat (betaWs.getD c.val 0#64))) +
        16 * eta64)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X (t2Case5aSglSub betaPtr g0 g1 gw bnorm2 j0 (J5, ())) mem := by
  unfold t2Case5aSglSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  obtain ⟨_, _, _, hS2lo, _, hS2hi⟩ :=
    t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
  have hInit := t2_sgl_act_init_scale T2 gF hKindSgl hgwPos hS2lo hS2hi hgwF hgwV hbnF hbnLo hbnUb
  have hJ5Box : BoxP _ := ⟨hJ5⟩; clear hJ5
  sym =>
    fsteps_nogrp
    fjoin_same (fun (scInit : BitVec 64) =>
      f64IsFinite scInit = true ∧
      pow2Z (-250) ≤ f64ValRat scInit ∧ f64ValRat scInit ≤ pow2Z 250 ∧
      (1 - 30 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scInit) * S2 ∧
      ratSq (f64ValRat scInit) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF))
    · rename_i scInit hsc0F hsc0L hsc0H hsc0SqLo hsc0SqUb
      fsteps_nogrp
      ftactic =>
        refine wp_join_same (ts := [i64, f64, i32])
          (fun xs => T2Case5aBreakInv P gF betaWs xs.2.1)
          (fun _ (jB, scaleB, triesB, ()) hBrk => by
            peel_blocks
            exact t2_case5a_chk_wp T2 hAddHi hMulHi hSqrtHi hbetaNe hbetaLen hBetaFin hBoxFeas
              hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4 hgwF hgwV hT hPres0 hf0 hBrk hJ5Box)
          (fun Jbrk hJbrk =>
            t2_case5a_tries_wp T2 hDn hAddHi hMulLo hMulHi hDivLo hSqrtHi hbetaNe hbetaLen hBetaFin
              hBoxFeas hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4 hgwF hgwV hsc0F hsc0L hsc0H
              hsc0SqLo hsc0SqUb hf0 hJbrk)
    · fsteps_nogrp
      · tactic =>
          obtain ⟨bnorm, hRelSq, hRelDiv⟩ : ∃ b : BitVec 64,
              floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d bnorm2)) b ∧
              floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d gw) (unpackFloat .d b))
                r :=
            ⟨_, by assumption, by assumption⟩
          have hbnEq : bnorm = f64Sqrt bnorm2 :=
            floatResultRel_eq_pack_of_res_not_nan hRelSq (fsqrt_finite_of_nonneg hbnF (by grind)).1
          rw [hbnEq] at hRelDiv
          have hscEq : r = f64Div gw (f64Sqrt bnorm2) :=
            floatResultRel_eq_pack_of_res_not_nan hRelDiv (fdiv_nearestOrOverflow hgwF hInit.2.1
              (by grind)).1
          rw [hscEq]
          exact ⟨hInit.2.2.2.1, Rat.le_trans (pow2Z_le_of_le (by omega)) hInit.2.2.2.2.1,
            hInit.2.2.2.2.2.1, hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2⟩
      · tactic =>
          obtain ⟨bnorm, hRelSq, hF⟩ : ∃ b : BitVec 64,
              floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d bnorm2)) b ∧
              fcmpLeaf .gt .d b 0#64 = false := ⟨_, by assumption, by assumption⟩
          have hbnEq : bnorm = f64Sqrt bnorm2 :=
            floatResultRel_eq_pack_of_res_not_nan hRelSq (fsqrt_finite_of_nonneg hbnF (by grind)).1
          have hgt := (fcmpLeaf_eq_rat_gt hInit.2.1 f64IsFinite_zero).mpr (by
            rw [f64ValRat_zero];
            exact hInit.2.2.1)
          rw [hbnEq, hgt] at hF; cases hF

/-! ## 4. Loop 12 WP (`t2_case5_loop12_wp`, `<= std3`) -/

/-- Final `GROUP_SGL` coordinate conjugate loop (`t2Case5Loop12Sub`) completeness for BOTH
active (`useBetaDir = true`) and inactive (`useBetaDir = false`, `sm_norm = 0`) (`<= std3`,
zero `maxHeartbeats` overrides). -/
public theorem t2_case5_loop12_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 etaN inv1mcHi ctHi scaleJ tauHi : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hJ5 : T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
      betaWs thetaWs out0 R useBetaDir scaleJ mJ)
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
    wp Γ Q X
      (t2Case5Loop12Sub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi
        useBetaDir scaleJ) mJ := by
  unfold t2Case5Loop12Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := by omega
  have hQBox : BoxP _ := ⟨hQ⟩; clear hQ
  obtain ⟨_, _, _, _, hMu0, _, hMwv0, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  rcases hJ5 with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
  have huAbsAll : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (u k).abs ≤ T2.M_u :=
    fun k hk0 hk1 => by
    cases useBetaDir
    · rw [(huFalse rfl).2 k hk0 hk1 |>.1, show (0 : Rat).abs = 0 by decide]; exact hMu0
    · exact ((huTrue rfl).2.2.2.2.2.2 k hk0 hk1).2.2.1
  have hOneCoordUb : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - u k)).abs ≤ T2.M_conj_t2 / (P.p : Rat) :=
        fun k hk0 hk1 => by
    have hvAbs := t2_xtVec_abs_le T2 (fun i => (hThetaBd i).2) k
    have hwAbs : (P.xtVec θ k - u k).abs ≤ T2.M_w_v := by
      have htri := rat_abs_add_le (P.xtVec θ k) (-(u k))
      rw [rat_abs_neg, show P.xtVec θ k + -(u k) = P.xtVec θ k - u k by grind] at htri
      have := huAbsAll k hk0 hk1; unfold Tier2DualGapRegime.M_w_v; grind
    have hc := t2_conj_coord_abs_le T2 k hwAbs
    have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
    rw [rat_le_div_iff hpPos]; unfold Tier2DualGapRegime.M_conj_t2
    have h1 := Rat.mul_le_mul_of_nonneg_right (by
      grind :
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β ≤
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) (Rat.le_of_lt hpPos)
    have hcMul := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hpPos)
    grind only
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jF, h2Hi, ()) ml =>
      g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧ f64IsFinite h2Hi = true ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (∃ c : RVec P.p,
          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
            ∀ z,
              loSat (P.lo k) z → hiSat (P.hi k) z →
              (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
          rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi) ∧
        rangeSum g0.toNat jF.toNat (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ f64ValRat h2Hi ∧
        f64ValRat h2Hi ≤ rangeSum g0.toNat jF.toNat (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
          ((jF.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
            4 * eta64))
    (fun (jF, _, ()) _ => g1.toNat - jF.toNat)
    (fun J12 hJ12 => by
      sym =>
        fsteps_nogrp
        tactic =>
          refine ⟨Nat.le_refl _, hg01, f64IsFinite_zero, outJ, hPresJ, hfJ,
            ⟨fun _ => 0, fun _ h1 h2 =>
              by omega, by rw [rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl⟩,
            by rw [rangeSum_empty, Iv64ScalarComp.f64ValRat_zero']; exact Rat.le_refl,
            by rw [rangeSum_empty, Nat.sub_self, Iv64ScalarComp.f64ValRat_zero']; grind⟩)
    (fun J12 (jF, h2Hi, ()) ml hinv12 ih12 => ?_)
  rcases hinv12 with ⟨hjGe, hjLe, hh2F, outL, hPresL, hfL, hSndInv, hH2Lo, hH2Ub⟩
  have hU := hfL; unfold GrpFlat at hU; simp only [hbetaNe, ↓reduceIte] at hU; clear hfJ
  have hH2Abs : (f64ValRat h2Hi).abs ≤ 2 * T2.M_conj_t2 := by
    have hrgAbs : (rangeSum g0.toNat jF.toNat (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤ T2.M_conj_t2 := by
      unfold rangeSum
      have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
        if g0.toNat ≤ k.val ∧
          k.val < jF.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
      unfold l1Norm at ha
      have hb : finSum (fun k : Fin P.p =>
          (if g0.toNat ≤ k.val ∧
            k.val < jF.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
          finSum (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
        refine finSum_le fun k => ?_; split
        · rename_i hrg; exact hOneCoordUb k (by omega) (by omega)
        · rw [show (0 : Rat).abs = 0 by decide];
            exact rat_div_nonneg hMconj0 (Rat.natCast_lt_natCast.mpr P.hp.1)
      rw [finSum_const] at hb
      have hpNe : (P.p : Rat) ≠ 0 := by have := Rat.natCast_lt_natCast.mpr P.hp.1; grind
      have hcan : (P.p : Rat) * (T2.M_conj_t2 / (P.p : Rat)) = T2.M_conj_t2 := by grind
      rw [hcan] at hb; exact Rat.le_trans ha hb
    have hszLeP : ((jF.toNat - g0.toNat : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
      have hδcNN : 0 ≤ T2.δ_conj_t2 := by
        unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
        have := Rat.mul_nonneg T2.R.hMβ hδwv0
        have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
          (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
        have := Rat.mul_nonneg (by
          have := T2.R.hMβ; have := T2.R.hMρ;
          grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
        have := pow2Z_pos (-870); grind
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0; have := eta64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hszLeP herrNN
    rw [rat_abs_le_iff] at hrgAbs ⊢; grind only
  sym =>
    fsteps_nogrp
    · fstep; fsteps_nogrp
      ftactic =>
        clear hJ
        have hjLt : jF.toNat < g1.toNat := by assumption
        have hjp : jF.toNat < P.p := by omega
        let kF : Fin P.p := ⟨jF.toNat, hjp⟩
        refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPresL hfL hVal hjp hthetaL hThetaBd
          fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjp rfl hPres0' hf0'
              (fun i => (hThetaBd i).2) hCtx hsF ha2F ha2NN hS hX
              fun out1 m1 hPres1 hf1 hloF hhiF hloLe hhiGe hWidth => ?_
            have hU1 := hf1; unfold GrpFlat at hU1; simp only [hbetaNe, ↓reduceIte] at hU1
            clear hfL hU
            sym =>
              fsteps_nogrp
              ftactic =>
                fjoin_same (fun (uj : BitVec 64) => f64IsFinite uj = true ∧ f64ValRat uj = u kF)
                rotate_left
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hTrue := huTrue (by assumption)
                        have hRel : floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d scaleJ)
                            (unpackFloat .d (betaWs[jF.toNat]'(by omega)))) r := by assumption
                        rw [getElem_eq_getD betaWs 0#64 (i := jF.toNat) (j :=
                          jF.toNat) (by omega) rfl] at hRel
                        have hrEq :=
                          floatResultRel_eq_pack_of_res_not_nan hRel
                          (fmul_nearestOrOverflow hTrue.2.1 (hBetaFin kF)).1
                        have hk := hTrue.2.2.2.2.2.2 kF (by
                          dsimp only [kF];
                          omega) (by dsimp only [kF]; omega)
                        rw [hrEq]; exact ⟨hk.1, hk.2.1.symm⟩
                    · tactic =>
                        have hFalse := huFalse (by assumption)
                        exact ⟨f64IsFinite_zero, by
                          rw [Iv64ScalarComp.f64ValRat_zero',
                          (hFalse.2 kF (by dsimp only [kF]; omega) (by dsimp only [kF]; omega)).1]⟩
                rename_i uj hujF hujV
                have hWSub := t2_w_sub_step T2 (t2_xtVec_abs_le T2 (fun i => (hThetaBd i).2) kF)
                  hloLe hhiGe hWidth hujV (huAbsAll kF (by
                    dsimp only [kF];
                    omega) (by dsimp only [kF]; omega))
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (out1.tmp_lo, uj, ())) rfl
                      (hSubLo (out1.tmp_lo, uj, ()) m1 _ X ⟨hloF, hujF, hWSub.2.1,
                        fun wLo hwLoF hwLoLo hwLoLe => ?_⟩)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (out1.tmp_hi, uj, ())) rfl
                          (hSubHi (out1.tmp_hi, uj, ()) m1 _ X ⟨hhiF, hujF, hWSub.2.2.1,
                            fun wHi hwHiF hwHiGe hwHiUb => ?_⟩)
                        obtain ⟨hwLoBr, hwHiBr, hwWidth⟩ :=
                          hWSub.2.2.2 wLo wHi hwLoLo hwLoLe hwHiGe hwHiUb
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf1 hVal hjp hwLoF hwHiF
                              (P.xtVec θ kF - u kF) hWSub.1 hwLoBr hwHiBr hwWidth
                              fun cj hcjF hcjSnd hcjLo hcjUb => ?_
                            have hAcc := t2_conj_acc_step T2 (j := kF) (w := P.xtVec θ kF - u kF)
                              hWSub.1 hH2Abs hcjLo hcjUb
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine head_wp_call (vs := (h2Hi, cj, ())) rfl
                                    (hAddHi (h2Hi, cj, ()) m1 _ X ⟨hh2F, hcjF, hAcc.1,
                                      fun h2Hi' hh2F' hAddGe hAddLe => ?_⟩)
                                  obtain ⟨hH2Lo', hH2Ub'⟩ := hAcc.2 h2Hi' hAddGe hAddLe
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hj1 : (jF + 1).toNat = jF.toNat + 1 :=
                                        bv64_add1_toNat jF (by omega); rw [hj1]; omega
                                    · tactic =>
                                        have hj1 : (jF + 1).toNat = jF.toNat + 1 :=
                                          bv64_add1_toNat jF (by omega)
                                        have hstep := rangeSum_step hjGe hjp (fun k =>
                                          T2.toBwen.conjCoord k (P.xtVec θ k - u k))
                                        have hsub : ((jF.toNat + 1 - g0.toNat : Nat) : Rat) =
                                          ((jF.toNat - g0.toNat : Nat) : Rat) + 1 := by
                                          rw [show jF.toNat + 1 - g0.toNat = (jF.toNat - g0.toNat) +
                                            1 by omega, Rat.natCast_add]; rfl
                                        refine ⟨by rw [hj1]; omega, by
                                          rw [hj1];
                                          omega, hh2F', out1, hPres1, hf1, ?_, ?_, ?_⟩
                                        · rw [hj1]
                                          exact coord_sum_step (v := fun k =>
                                            P.xtVec θ k - u k) hjGe hjp
                                            (fun _ => hSndInv) (fun z hloZ hhiZ =>
                                              hcjSnd (P.xtVec θ kF -
                                              u kF) z hwLoBr hwHiBr hloZ hhiZ)
                                            (fun _ => ⟨hh2F, hcjF, hAddGe⟩) hh2F'
                                        · rw [hj1, hstep]
                                          have hsum : rangeSum g0.toNat jF.toNat (fun k =>
                                            T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
                                              T2.toBwen.conjCoord ⟨jF.toNat,
                                                hjp⟩ (P.xtVec θ ⟨jF.toNat, hjp⟩ - u ⟨jF.toNat,
                                                hjp⟩) ≤
                                              f64ValRat h2Hi + f64ValRat cj := by
                                            have h1 : rangeSum g0.toNat jF.toNat (fun k =>
                                              T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤
                                              f64ValRat h2Hi := hH2Lo
                                            have h2 : T2.toBwen.conjCoord ⟨jF.toNat,
                                              hjp⟩ (P.xtVec θ ⟨jF.toNat, hjp⟩ - u ⟨jF.toNat,
                                              hjp⟩) ≤ f64ValRat cj := hcjLo
                                            grind only
                                          exact Rat.le_trans hsum hH2Lo'
                                        · rw [hj1, hstep]
                                          have hd : ((jF.toNat + 1 -
                                            g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 +
                                            16 * u64 * T2.M_conj_t2 + 4 * eta64) =
                                              ((jF.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 +
                                                16 * u64 * T2.M_conj_t2 + 4 * eta64) +
                                              (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
                                                4 * eta64) := by rw [hsub]; grind
                                          grind only
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false hcjF (by assumption))
    · -- Exit Loop 12 (`jF = g1`)
      tactic =>
        have hjEq : jF.toNat = g1.toNat := by omega
        rw [hg0Eq, hjEq, hg1Eq] at hSndInv hH2Lo hH2Ub
        rcases hSndInv with ⟨cVec, hcBd, hcSum⟩
        have hBlkSnd : P.BlockConjBound gF (P.xtVec θ) (f64ValRat h2Hi) :=
          t2_sgl_infconv_blockConj P gF (P.xtVec θ) u cVec hKindSgl huNorm
            (fun k h0 h1 => hcBd k (by omega) (by omega)) hcSum
        have hH2AbsExit : (f64ValRat h2Hi).abs ≤
          3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
          have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
          have hrgAbs : (rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
            T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤
              ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) := by
            unfold rangeSum
            have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
              if P.g0 gF ≤ k.val ∧
                k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
            unfold l1Norm at ha
            have hb : finSum (fun k : Fin P.p =>
                (if P.g0 gF ≤ k.val ∧
                  k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
                rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
              unfold rangeSum; refine finSum_le fun k => ?_; split
              · rename_i hrg; exact hOneCoordUb k hrg.1 hrg.2
              · rw [show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
            rw [rangeSum_const (Nat.le_of_lt hg0Lt1) hg1LeP] at hb
            exact Rat.le_trans ha hb
          have herrDiv : T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤
            T2.M_conj_t2 / (2 * (P.p : Rat)) := by
            rw [rat_le_div_iff (by grind : 0 < 2 * (P.p : Rat))]; grind only
          have herrNN : 0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
            unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
            have := Rat.mul_nonneg T2.R.hMβ hδwv0
            have :=
              Rat.mul_nonneg (Rat.le_of_lt u64_pos)
              (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
              (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
            have := Rat.mul_nonneg (by
              have := T2.R.hMβ; have := T2.R.hMρ;
              grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
            have := pow2Z_pos (-870); have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0;
              have := eta64_pos; grind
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
        refine hQBox.unbox h2Hi outL ml hPresL hfL hh2F hBlkSnd hH2AbsExit ?_
        cases useBetaDir
        · obtain ⟨hs0, hu0⟩ := huFalse rfl
          have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
            T2.toBwen.conjCoord k (P.xtVec θ k - u k)) =
              rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - 0)) :=
            rangeSum_congr fun k h0 h1 => by rw [(hu0 k h0 h1).1]
          rw [hcongr] at hH2Ub
          exact t2_sgl_inactive_zero_gap T2 gF hKindSgl hgwPos hs0 (fun k h0 h1 =>
            (hu0 k h0 h1).2) hH2Ub
        · obtain ⟨hsPos, _, hscL, _, hScSqLo, hScSqUb, huAct⟩ := huTrue rfl
          have hscPos : 0 < f64ValRat scaleJ := by have := pow2Z_pos (-250); grind
          exact t2_sgl_act_final_gap T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear hscPos hScSqLo
            hScSqUb
            (fun k h0 h1 => (huAct k h0 h1).2.2.2) hH2Ub

#assert_std3 t2_case5a_sgl_wp
#assert_std3 t2_case5_loop12_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp
