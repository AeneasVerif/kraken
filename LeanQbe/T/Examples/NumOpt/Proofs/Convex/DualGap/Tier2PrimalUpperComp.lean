/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalUpperMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalRegComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2PrimalUpperComp`: Tier-2 `bwen_primal_upper` Completeness (`<= std3`)

Proves `bwen_primal_upper_t2_comp_wp` against `bwenPrimalUpperT2CompSpec` (zero `maxHeartbeats`
overrides, zero `sorry`), reusing `PrimalComp.bwen_primal_upper_comp_wp_cont` verbatim for the
vectorized residual + fit phase and certifying the Tier-2 `BWEN` + `ELITIST` + `GROUP_SGL`
regularizer loop in `puRegSub`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private c0_subexpr! puGrpInnerT2Sub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! puGrpExitT2Sub from puGrpInnerT2Sub at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puGrpRidgeAccT2Sub from puGrpInnerT2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! puGrpAccT2Sub from puGrpRidgeAccT2Sub at
  [to_group, body 0]

private c0_subexpr! puGrpL1NegT2Sub from puGrpInnerT2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_group, body 0]

private theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

private theorem wp_join0_same_eb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join0_same P hbody hentry

/-! ## 2. Tier-2 Inner-Block & Full Regularizer WP (`pu_grp_inner_t2_comp_wp`, `pu_reg_t2_comp_wp`)
-/

private theorem finSum_prefix_step_t2 {m : Nat} (g : Nat) (hg : g < m)
    (f1 f2 : Fin m → Rat) (hEq : ∀ k : Fin m, k.val < g → f1 k = f2 k) :
    finSum (fun k : Fin m => if k.val < g + 1 then f2 k else 0) =
      finSum (fun k : Fin m => if k.val < g then f1 k else 0) + f2 ⟨g, hg⟩ := by
  have hc := finSum_add
    (fun k : Fin m => if k.val < g then f1 k else 0)
    (fun k : Fin m => if k = ⟨g, hg⟩ then f2 ⟨g, hg⟩ else 0)
  rw [finSum_ite_eq] at hc; rw [← hc]
  refine finSum_congr fun k => ?_
  by_cases hlt : k.val < g
  · have hne : k ≠ ⟨g, hg⟩ := fun h => by rw [h] at hlt; simp at hlt
    simp [hlt, hne, show k.val < g + 1 by omega, hEq k hlt]; grind
  · by_cases heq : k = ⟨g, hg⟩
    · subst heq; simp; grind
    · have hneV : k.val ≠ g := fun h => heq (Fin.ext h)
      simp [hlt, heq, show ¬(k.val < g + 1) by omega]; grind

private theorem pu_grp_exit_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {reg_hi g gw j5a regC l1Hi l2sqHi : BitVec 64} {kd : BitVec 32}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hBoxFeas : P.BoxFeas β) (hgLt : g.toNat < P.effNg)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregF : f64IsFinite regC = true) (hl1F : f64IsFinite l1Hi = true) (hl2F : f64IsFinite l2sqHi =
      true)
    (hregCNN : 0 ≤ f64ValRat regC) (hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hregLo : f64ValRat reg_hi + rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩)
      (fun c => P.penCoord c (β c)) ≤ f64ValRat regC)
    (hregUb : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
      f64ValRat regC ≤
        finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
        rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => P.penCoord c (β c)) +
        (P.g1 ⟨g.toNat,
          hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (g.toNat : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64))
    (hl1Inv : kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => (β c).abs) ≤ f64ValRat l1Hi ∧
      f64ValRat l1Hi ≤ rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => (β c).abs) +
        ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) *
          (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64))
    (hl2Inv : kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c =>
        ratSq (β c)) ≤ f64ValRat l2sqHi ∧
      f64ValRat l2sqHi ≤
        (1 + 16 * ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) * u64) *
          rangeSum (P.g0 ⟨g.toNat, hgLt⟩) (P.g1 ⟨g.toNat, hgLt⟩) (fun c => ratSq (β c)) +
        16 * ((P.g1 ⟨g.toNat, hgLt⟩ - P.g0 ⟨g.toNat, hgLt⟩ : Nat) : Rat) * eta64)
    (hregSnd0 : ∃ sβ : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g.toNat →
        0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
      finSum (fun k : Fin P.effNg =>
        if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤ f64ValRat reg_hi)
    (hJ5 : ∀ (j5' regAfter : BitVec 64),
      f64IsFinite regAfter = true →
      (∃ sβ' : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat + 1 →
          0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ' k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then P.blockPen k β (sβ' k) else 0) ≤
          f64ValRat regAfter) →
      (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat regAfter ≤
          finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then P.blockPen k β (s' k) else 0) +
          (P.g1 ⟨g.toNat,
            hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
          ((g.toNat + 1 : Nat) : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
            128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) →
      J5 (j5', regAfter, g + 1#64, ()) m3) :
    wp Γ Q X (puGrpExitT2Sub (J5, ()) g kd gw j5a regC l1Hi l2sqHi) m3 := by
  unfold puGrpExitT2Sub
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  let Ecoord := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
  let Eblk :=
    128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
  let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
  have hTightNB := t2_tight_normBounds β
  have hsmall := t2_reg_err_small T2
  have hElIff : kd = 1#32 → P.gKind gF = .elitist := fun h => by
    rw [h] at hkdDec; unfold decodeBlockKind at hkdDec; exact (Option.some.inj hkdDec).symm
  have hSglIff : kd = 2#32 → P.gKind gF = .groupSgl := fun h => by
    rw [h] at hkdDec; unfold decodeBlockKind at hkdDec; exact (Option.some.inj hkdDec).symm
  have hBwOf : kd ≠ 1#32 → kd ≠ 2#32 → P.gKind gF = .bwen := fun h1 h2 => by
    unfold decodeBlockKind at hkdDec
    have h1' : kd.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
    have h2' : kd.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
    cases hkd : kd.toNat with
    | zero => rw [hkd] at hkdDec; exact (Option.some.inj hkdDec).symm
    | succ k => cases k with
      | zero => exact absurd hkd h1'
      | succ k' => cases k' with
        | zero => exact absurd hkd h2'
        | succ _ => rw [hkd] at hkdDec; simp at hkdDec
  let P_blk (regAfter : BitVec 64) : Prop :=
    f64IsFinite regAfter = true ∧
    (∃ s_g : Rat, 0 ≤ s_g ∧ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s_g ∧
      f64ValRat reg_hi + P.blockPen gF β s_g ≤ f64ValRat regAfter) ∧
    (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
      f64ValRat regAfter ≤
        finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then P.blockPen k β (s' k) else 0) +
        (P.g1 gF : Rat) * Ecoord + ((g.toNat + 1 : Nat) : Rat) * Eblk)
  have hBlkNone : (P.gKind gF = .bwen ∨ P.gWeight gF = 0) → P_blk regC := fun hcond => by
    refine ⟨hregF, ⟨sTight gF, (hTightNB gF).1, (hTightNB gF).2, ?_⟩, fun s' hs' => ?_⟩
    · unfold UnifiedProb.blockPen
      rcases hcond with hbw | hgw0
      · rw [hbw]; exact hregLo
      · cases P.gKind gF <;> simp [hgw0] <;> grind
    · have hstep := finSum_prefix_step_t2 g.toNat hgLt
        (fun k => P.blockPen k β (s' k)) (fun k => P.blockPen k β (s' k)) (fun _ _ => rfl)
      have hbpEq : P.blockPen gF β (s' gF) = rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
        P.penCoord c (β c)) := by
        unfold UnifiedProb.blockPen
        rcases hcond with hbw | hgw0
        · rw [hbw]
        · cases P.gKind gF <;> simp [hgw0] <;> grind
      have h := hregUb s' hs'
      have hgCast : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 := Rat.natCast_add _ _
      have hEb0 := hsmall.1; dsimp only [gF, Ecoord, Eblk] at *; rw [hstep, hbpEq, hgCast];
        grind only
  refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
    (fun Jb hJb => ?_) (fun _ (regAfter, ()) ⟨hAF, ⟨s_g, hs0, hsSq, hBlkLo⟩, hBlkUb⟩ => ?_)
  · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
      (fun Je hJe => ?_) (fun _ hNotEl => ?_)
    · sym =>
        fsteps_nogrp
        · ftactic =>
            have hkd1 : kd = 1#32 := by assumption
            have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
            have hkind := hElIff hkd1
            have hgwP' : 0 < P.gWeight gF := hgwV ▸ hgwP
            have ⟨hl1Lo, hl1Ub⟩ := hl1Inv ⟨hkd1, hgwP⟩
            have hEl :=
              t2_elitist_blk_step T2 hBoxFeas gF hkind hgwP' hgwV hregCNN hregCMax hl1Lo hl1Ub
            refine head_wp_call (vs := (l1Hi, l1Hi, ())) rfl
              (hMulHi (l1Hi, l1Hi, ()) m3 _ X ⟨hl1F, hl1F, hEl.1, fun l1Sq hl1SqF h1Ge h1Le => ?_⟩)
            obtain ⟨hgw950, hEl2⟩ := hEl.2 l1Sq h1Ge h1Le
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (gw, l1Sq, ())) rfl
                  (hMulHi (gw, l1Sq, ()) m3 _ X ⟨hgwF, hl1SqF, hgw950, fun gwL1 hgwL1F h2Ge h2Le =>
                    ?_⟩)
                obtain ⟨hhalf950, hEl3⟩ := hEl2 gwL1 h2Ge h2Le
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (0x3FE0000000000000#64, gwL1, ())) rfl
                      (hMulHi (0x3FE0000000000000#64, gwL1, ()) m3 _ X ⟨f64IsFinite_half, hgwL1F,
                        by rw [f64ValRat_half]; exact hhalf950,
                        fun halfGw hhalfF h3Ge h3Le => ?_⟩)
                    rw [f64ValRat_half] at h3Ge h3Le
                    obtain ⟨hsum950, hEl4⟩ := hEl3 halfGw h3Ge h3Le
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call (vs := (regC, halfGw, ())) rfl
                          (hAddHi (regC, halfGw, ()) m3 _ X ⟨hregF, hhalfF, hsum950,
                            fun regAfter hAF h4Ge h4Le => ?_⟩)
                        obtain ⟨hElLo, hElUb⟩ := hEl4 regAfter h4Ge h4Le
                        sym =>
                          fsteps
                          tactic =>
                            refine ⟨hAF, ⟨sTight gF, (hTightNB gF).1, (hTightNB gF).2, ?_⟩,
                              fun s' hs' => ?_⟩
                            · unfold UnifiedProb.blockPen; rw [hkind]; grind only
                            · have hstep := finSum_prefix_step_t2 g.toNat hgLt
                                (fun k => P.blockPen k β (s' k)) (fun k =>
                                  P.blockPen k β (s' k)) (fun _ _ => rfl)
                              have hbp : P.blockPen gF β (s' gF) =
                                  rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) +
                                  (P.gWeight gF / 2) * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
                                    (β c).abs)) := by
                                unfold UnifiedProb.blockPen; rw [hkind]
                              have h := hregUb s' hs'
                              have hgCast : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 :=
                                Rat.natCast_add g.toNat 1
                              rw [hstep, hbp]; dsimp only [gF, Ecoord, Eblk] at h hElUb ⊢;
                                grind only
        · tactic =>
            intro ⟨_, hgwP⟩; have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwP
            have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
            rw [h1] at hcf; cases hcf
        · tactic => intro ⟨hkd1, _⟩; exact absurd hkd1 (by assumption)
    · peel_blocks
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_blk xs.1)
        (fun Jb' hJb' => ?_) (fun _ (regAfter, ()) hBlk' => by
          peel_blocks; sym =>
          fsteps;
          tactic => exact hBlk')
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hkd2 : kd = 2#32 := by assumption
            have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
            have hkind := hSglIff hkd2
            have hgwP' : 0 < P.gWeight gF := hgwV ▸ hgwP
            have ⟨hl2Lo, hl2Ub⟩ := hl2Inv ⟨hkd2, hgwP⟩
            have hSgl :=
              t2_sgl_blk_step T2 hBoxFeas gF hkind hgwP' hgwV hregCNN hregCMax hl2Lo hl2Ub
            refine head_wp_call (vs := (l2sqHi, ())) rfl
              (hSqrtHi (l2sqHi, ()) m3 _ X ⟨hl2F, hSgl.1, hSgl.2.1,
                fun sqBit hsqF hsqNN hsqGe hsqUb => ?_⟩)
            obtain ⟨hgw950, hSgl2⟩ := hSgl.2.2 sqBit hsqNN hsqGe hsqUb
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (gw, sqBit, ())) rfl
                  (hMulHi (gw, sqBit, ()) m3 _ X ⟨hgwF, hsqF, hgw950, fun gwSq hgwSqF h2Ge h2Le =>
                    ?_⟩)
                obtain ⟨hsum950, hSgl3⟩ := hSgl2 gwSq h2Ge h2Le
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine head_wp_call (vs := (regC, gwSq, ())) rfl
                      (hAddHi (regC, gwSq, ()) m3 _ X ⟨hregF, hgwSqF, hsum950,
                        fun regAfter hAF h3Ge h3Le => ?_⟩)
                    obtain ⟨⟨hsqNN', hsqS2, hSglLo⟩, hSglUb⟩ := hSgl3 regAfter h3Ge h3Le
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨hAF, ⟨f64ValRat sqBit, hsqNN', hsqS2, ?_⟩, fun s' hs' => ?_⟩
                        · unfold UnifiedProb.blockPen; rw [hkind]; grind only
                        · have hstep := finSum_prefix_step_t2 g.toNat hgLt
                            (fun k => P.blockPen k β (s' k)) (fun k =>
                              P.blockPen k β (s' k)) (fun _ _ => rfl)
                          have hbp : P.blockPen gF β (s' gF) =
                              rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) +
                              P.gWeight gF * s' gF := by unfold UnifiedProb.blockPen; rw [hkind]
                          have h1 := hSglUb (s' gF) (hs' gF).1 (hs' gF).2
                          have h2 := hregUb s' hs'
                          have hgCast : ((g.toNat + 1 : Nat) : Rat) = (g.toNat : Rat) + 1 :=
                            Rat.natCast_add g.toNat 1
                          rw [hstep, hbp]; dsimp only [gF, Ecoord, Eblk] at h1 h2 ⊢; grind only
        · tactic =>
            right
            by_cases h0 : P.gWeight gF = 0
            · exact h0
            · exfalso
              have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr (by
                rw [hgwV]; have := P.hgWeight gF;
                grind)
              have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
              rw [h1] at hcf; cases hcf
        · tactic =>
            by_cases h1 : kd = 1#32
            · right; have := P.hgWeight gF
              by_cases hp : 0 < f64ValRat gw
              · exact absurd ⟨h1, hp⟩ hNotEl
              · grind
            · left; exact hBwOf h1 (by assumption)
  -- Re-enter Loop 5 with `(j5a, regAfter, g + 1)`
  sym =>
    fsteps_nogrp
    · tactic => exact hAF
    · tactic =>
        obtain ⟨sβ, hsβPrev, hsumPrev⟩ := hregSnd0
        let sβ' : Fin P.effNg → Rat := fun k => if k.val = g.toNat then s_g else sβ k
        refine ⟨sβ', fun k hk => ?_, ?_⟩
        · dsimp only [sβ']; by_cases hkg : k.val = g.toNat
          · simp only [hkg, ↓reduceIte]; have hkEq : k = gF := Fin.ext hkg; subst hkEq;
              exact ⟨hs0, hsSq⟩
          · simp only [hkg, ↓reduceIte]; exact hsβPrev k (by omega)
        · rw [finSum_prefix_step_t2 g.toNat hgLt (fun k => P.blockPen k β (sβ k))
            (fun k => P.blockPen k β (sβ' k)) (fun k hk => by
              dsimp only [sβ'];
              simp only [show k.val ≠ g.toNat by omega, ↓reduceIte])]
          have hSelf : sβ' gF = s_g := by dsimp only [sβ', gF]; simp only [↓reduceIte]
          dsimp only [gF] at hSelf; rw [hSelf]; grind only
    · tactic => exact hBlkUb

private theorem pu_grp_acc_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {gw j5a l1Hi l2sqHi bj reg2 : BitVec 64} {kd : BitVec 32}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {m3 : Mem 64} {J5a : Cont [i64, f64, f64, f64]}
    {gF : Fin P.effNg}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hBoxFeas : P.BoxFeas β)
    (hjGe : P.g0 gF ≤ j5a.toNat) (hjP : j5a.toNat < P.p)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j5a.toNat, hjP⟩)
    (hgwF : f64IsFinite gw = true)
    (hl1F : f64IsFinite l1Hi = true) (hl2F : f64IsFinite l2sqHi = true)
    (hl1Inv : kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤ f64ValRat l1Hi ∧
      f64ValRat l1Hi ≤ rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) +
        ((j5a.toNat - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64))
    (hl2Inv : kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi ∧
      f64ValRat l2sqHi ≤
        (1 + 16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * u64) *
          rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) +
        16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * eta64)
    (hJ5a : ∀ (l1' l2sq' : BitVec 64),
      f64IsFinite l1' = true → f64IsFinite l2sq' = true →
      (kd = 1#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1' ∧
        f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) +
          ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) +
            8 * eta64)) →
      (kd = 2#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq' ∧
        f64ValRat l2sq' ≤
          (1 + 16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * u64) *
            rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) +
          16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * eta64) →
      J5a (j5a + 1#64, reg2, l1', l2sq', ()) m3) :
    wp Γ Q X (puGrpAccT2Sub kd gw (J5a, ()) j5a l1Hi l2sqHi bj reg2) m3 := by
  unfold puGrpAccT2Sub
  let P_grp (l1' l2sq' : BitVec 64) : Prop :=
    f64IsFinite l1' = true ∧ f64IsFinite l2sq' = true ∧
    (kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) ≤ f64ValRat l1' ∧
      f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => (β c).abs) +
        ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) +
          8 * eta64)) ∧
    (kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2sq' ∧
      f64ValRat l2sq' ≤
        (1 + 16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * u64) *
          rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c => ratSq (β c)) +
        16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * eta64)
  refine wp_join_same_eb (ts := [f64, f64]) (fun xs => P_grp xs.1 xs.2.1)
    (fun Jc hJc => ?_) (fun _ (l1', l2sq', ()) ⟨hl1F', hl2F', hl1Inv', hl2Inv'⟩ => ?_)
  · refine wp_join0_same_eb (¬(kd = 1#32 ∧ 0 < f64ValRat gw))
      (fun Je2 hJe2 => ?_) (fun _ hNotEl => ?_)
    · sym =>
        fsteps_nogrp
        · ftactic =>
            have hkd1 : kd = 1#32 := by assumption
            have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
            have ⟨hl1Lo, hl1Ub⟩ := hl1Inv ⟨hkd1, hgwP⟩
            have hL1 := t2_l1_acc_step T2 hBoxFeas hjGe hjP hbjV hl1Lo hl1Ub
            refine head_wp_call (vs := (l1Hi, bj &&& 0x7FFFFFFFFFFFFFFF#64, ())) rfl
              (hAddHi (l1Hi, bj &&& 0x7FFFFFFFFFFFFFFF#64, ()) m3 _ X
                ⟨hl1F, f64IsFinite_abs_word hbjF, hL1.1, fun l1New hl1NewF hGe hLe => ?_⟩)
            have hRes := hL1.2 l1New hGe hLe
            sym =>
              fsteps_nogrp
              tactic =>
                exact ⟨hl1NewF, hl2F, fun _ => hRes, fun ⟨hkd2, _⟩ => by
                rw [hkd1] at hkd2;
                cases hkd2⟩
        · tactic =>
            intro ⟨_, hgwP⟩; have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwP
            have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
            rw [h1] at hcf; cases hcf
        · tactic => intro ⟨hkd1, _⟩; exact absurd hkd1 (by assumption)
    · peel_blocks
      refine wp_join_same_eb (ts := [f64]) (fun xs => P_grp l1Hi xs.1)
        (fun Jc' hJc' => ?_) (fun _ (l2sq', ()) _ => by peel_blocks; sym => fsteps_nogrp)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hkd2 : kd = 2#32 := by assumption
            have hgwP : 0 < f64ValRat gw := (fcmpLeaf_gt_zero_iff hgwF).mp (by assumption)
            have ⟨hl2Lo, hl2Ub⟩ := hl2Inv ⟨hkd2, hgwP⟩
            have hL2 := t2_l2_acc_step T2 hBoxFeas hjGe hjP hbjV hl2Lo hl2Ub
            refine head_wp_call (vs := (bj, bj, ())) rfl
              (hMulHi (bj, bj, ()) m3 _ X ⟨hbjF, hbjF, hL2.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
            obtain ⟨hs950, hAdd⟩ := hL2.2 b2 hb2Ge hb2Le
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call (vs := (l2sqHi, b2, ())) rfl
                  (hAddHi (l2sqHi, b2, ()) m3 _ X ⟨hl2F, hb2F, hs950, fun l2New hl2NewF hGe hLe =>
                    ?_⟩)
                have hRes := hAdd l2New hGe hLe
                sym =>
                  fsteps_nogrp;
                  tactic => exact ⟨hl1F, hl2NewF, fun h => absurd h hNotEl, fun _ => hRes⟩
        · tactic =>
            refine ⟨hl1F, hl2F, fun h => absurd h hNotEl, fun ⟨_, hgwP⟩ => ?_⟩
            exfalso; have h1 := (fcmpLeaf_gt_zero_iff hgwF).mpr hgwP
            have hcf : fcmpLeaf .gt .d gw 0#64 = false := by assumption
            rw [h1] at hcf; cases hcf
        · tactic =>
            refine ⟨hl1F, hl2F, fun h => absurd h hNotEl, fun ⟨hkd2, _⟩ =>
              absurd hkd2 (by assumption)⟩
  sym =>
    fsteps_nogrp
    · tactic => exact hl1F'
    · tactic => exact hl2F'
    · tactic => exact hl1Inv'
    · tactic => exact hl2Inv'

private theorem pu_grp_ridge_acc_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr gw j5a l1Hi l2sqHi bj reg1 : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5a : Cont [i64, f64, f64, f64]}
    {gF : Fin P.effNg}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hjGe : P.g0 gF ≤ j5a.toNat) (hjP : j5a.toNat < P.p)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = f64ValRat (betaWs.getD j5a.toNat 0#64))
    (hgwF : f64IsFinite gw = true)
    (hreg1F : f64IsFinite reg1 = true) (hl1F : f64IsFinite l1Hi = true) (hl2F : f64IsFinite l2sqHi =
      true)
    (hreg1NN : 0 ≤ f64ValRat reg1) (hreg1Max : f64ValRat reg1 ≤ 2 * (T2.M_reg_t2 + 1))
    (hl1Inv : kd = 1#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
        (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1Hi ∧
      f64ValRat l1Hi ≤ rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
        (f64ValRat (betaWs.getD c.val 0#64)).abs) +
        ((j5a.toNat - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64))
    (hl2Inv : kd = 2#32 ∧ 0 < f64ValRat gw →
      rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
        ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat l2sqHi ∧
      f64ValRat l2sqHi ≤
        (1 + 16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * u64) *
          rangeSum (P.g0 gF) j5a.toNat (fun c : Fin P.p =>
            ratSq (f64ValRat (betaWs.getD c.val 0#64))) +
        16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * eta64)
    (hJ5a : ∀ (reg2 l1' l2sq' : BitVec 64),
      f64IsFinite reg2 = true → f64IsFinite l1' = true → f64IsFinite l2sq' = true →
      f64ValRat reg1 + (P.rho ⟨j5a.toNat,
        hjP⟩ / 2) * ratSq (f64ValRat (betaWs.getD j5a.toNat 0#64)) ≤ f64ValRat reg2 →
      f64ValRat reg2 ≤ f64ValRat reg1 + (P.rho ⟨j5a.toNat,
        hjP⟩ / 2) * ratSq (f64ValRat (betaWs.getD j5a.toNat 0#64)) +
        28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64 →
      (kd = 1#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
          (f64ValRat (betaWs.getD c.val 0#64)).abs) ≤ f64ValRat l1' ∧
        f64ValRat l1' ≤ rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
          (f64ValRat (betaWs.getD c.val 0#64)).abs) +
          ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) +
            8 * eta64)) →
      (kd = 2#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
          ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat l2sq' ∧
        f64ValRat l2sq' ≤
          (1 + 16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * u64) *
            rangeSum (P.g0 gF) (j5a.toNat + 1) (fun c : Fin P.p =>
              ratSq (f64ValRat (betaWs.getD c.val 0#64))) +
          16 * ((j5a.toNat + 1 - P.g0 gF : Nat) : Rat) * eta64) →
      J5a (j5a + 1#64, reg2, l1', l2sq', ()) m3) :
    wp Γ Q X (puGrpRidgeAccT2Sub probPtr kd gw (J5a, ()) j5a l1Hi l2sqHi bj reg1) m3 := by
  unfold puGrpRidgeAccT2Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cF
  dsimp only [PuMem] at hm4
  let rhoTerm := (P.rho cF / 2) * ratSq (β cF)
  let P_reg2 (reg2 : BitVec 64) : Prop :=
    f64IsFinite reg2 = true ∧
    f64ValRat reg1 + rhoTerm ≤ f64ValRat reg2 ∧
    f64ValRat reg2 ≤ f64ValRat reg1 + rhoTerm +
      28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64
  refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg2 xs.1)
    (fun Jr2 hJr2 => ?_) (fun _ (reg2, ()) ⟨hreg2F, hreg2Lo, hreg2Ub⟩ => ?_)
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hgrh := getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j :=
            j5a.toNat) (by omega) rfl
          have hrhoF : f64IsFinite (pb.rhoWs[j5a.toNat]'(by omega)) = true :=
            hgrh.symm ▸ hCj.2.2.2.2.1
          have hrhoV : f64ValRat (pb.rhoWs[j5a.toNat]'(by omega)) = P.rho cF :=
            hgrh.symm ▸ hCj.2.2.2.2.2.1
          have hbjBd : (f64ValRat bj).abs ≤ T2.R.M_β := by
            rw [hbjV];
            exact (t2_pen_coord_bd T2 hBoxFeas cF).1
          have hR := t2_reg_rho_add_step T2 (hrhoV.symm ▸ P.hrho cF) (hrhoV.symm ▸ T2.R.hrhoHi cF)
            hbjBd hreg1NN hreg1Max
          refine head_wp_call (vs := (bj, bj, ())) rfl
            (hMulHi (bj, bj, ()) m3 _ X ⟨hbjF, hbjF, hR.1, fun b2 hb2F hb2Ge hb2Le => ?_⟩)
          obtain ⟨hrb950, hRbStep⟩ := hR.2 b2 hb2Ge hb2Le
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call (vs := (pb.rhoWs[j5a.toNat]'(by omega), b2, ())) rfl
                (hMulHi (pb.rhoWs[j5a.toNat]'(by omega), b2, ()) m3 _ X ⟨hrhoF, hb2F, hrb950,
                  fun rb2 hrbF hrbGe hrbLe => ?_⟩)
              obtain ⟨hhalf950, hHalfStep⟩ := hRbStep rb2 hrbGe hrbLe
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call (vs := (0x3FE0000000000000#64, rb2, ())) rfl
                    (hMulHi (0x3FE0000000000000#64, rb2, ()) m3 _ X ⟨f64IsFinite_half, hrbF,
                      by rw [f64ValRat_half]; exact hhalf950,
                      fun hrb2 hhrbF hhrbGe hhrbLe => ?_⟩)
                  rw [f64ValRat_half] at hhrbGe hhrbLe
                  obtain ⟨hsum950, hAddStep⟩ := hHalfStep hrb2 hhrbGe hhrbLe
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (reg1, hrb2, ())) rfl
                        (hAddHi (reg1, hrb2, ()) m3 _ X ⟨hreg1F, hhrbF, hsum950,
                          fun reg2 hr2F hr2Ge hr2Le => ?_⟩)
                      obtain ⟨hLo2, hUb2⟩ := hAddStep reg2 hr2Ge hr2Le
                      rw [hrhoV, hbjV] at hLo2 hUb2
                      sym => fsteps_nogrp; tactic => exact ⟨hr2F, hLo2, hUb2⟩
      · tactic =>
          have hb0 : β cF = 0 := by
            by_cases h0 : β cF = 0
            · exact h0
            · exfalso
              have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr (by rw [hbjV]; exact h0)
              have hcf : fcmpLeaf .ne .d bj 0#64 = false := by assumption
              rw [h1] at hcf; cases hcf
          have hr0 : rhoTerm = 0 := by dsimp only [rhoTerm]; rw [hb0]; unfold ratSq; grind
          have hnn1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 28 * u64)
            (by have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1; grind : 0 ≤ T2.M_reg_t2 + 1)
          have hnn2 := Rat.mul_nonneg (by
            have := T2.R.hMρ;
            grind : 0 ≤ 20 * (T2.R.M_ρ + 1)) (Rat.le_of_lt eta64_pos)
          exact ⟨hreg1F, by rw [hr0]; grind only, by rw [hr0]; grind only⟩
      · tactic =>
          have hgrh := getElem_eq_getD pb.rhoWs 0#64 (i := j5a.toNat) (j :=
            j5a.toNat) (by omega) rfl
          have hρPos := T2.hρPos cF
          have h1 :=
            (fcmpLeaf_gt_zero_iff (hgrh.symm ▸ hCj.2.2.2.2.1)).mpr (by
            rw [hgrh, hCj.2.2.2.2.2.1];
            exact hρPos)
          have hcf : fcmpLeaf .gt .d (pb.rhoWs[j5a.toNat]'(by omega)) 0#64 = false := by assumption
          rw [h1] at hcf; cases hcf
  peel_blocks
  fsplit_wp (pu_grp_acc_t2_comp_wp (gF := gF) T2 hAddHi hMulHi hBoxFeas
    hjGe hjP hbjF hbjV hgwF hl1F hl2F hl1Inv hl2Inv fun l1' l2sq' hl1F' hl2F' hl1Inv' hl2Inv' =>
      hJ5a reg2 l1' l2sq' hreg2F hl1F' hl2F' hreg2Lo hreg2Ub hl1Inv' hl2Inv')

private theorem pu_grp_l1_neg_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j5a regC bj : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Jr1 : Cont [f64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hVal : ValidatedProb ps pb P)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hjP : j5a.toNat < P.p)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = f64ValRat (betaWs.getD j5a.toNat 0#64))
    (hregF : f64IsFinite regC = true)
    (hregCNN : 0 ≤ f64ValRat regC) (hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hLp0 : 0 < f64ValRat (betaWs.getD j5a.toNat 0#64) → P.lamPos ⟨j5a.toNat, hjP⟩ = 0)
    (hJr1 : ∀ reg1 : BitVec 64,
      let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
      let βj := f64ValRat (betaWs.getD j5a.toNat 0#64)
      let l1Term := P.lamPos cF * ratPosPart βj + P.lamNeg cF * ratNegPart βj
      f64IsFinite reg1 = true ∧
      f64ValRat regC + l1Term ≤ f64ValRat reg1 ∧
      f64ValRat reg1 ≤ f64ValRat regC + l1Term +
        20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 →
      Jr1 (reg1, ()) m3) :
    wp Γ Q X (puGrpL1NegT2Sub probPtr j5a regC bj (Jr1, ())) m3 := by
  unfold puGrpL1NegT2Sub
  let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
  let βj := f64ValRat (betaWs.getD j5a.toNat 0#64)
  let l1Term := P.lamPos cF * ratPosPart βj + P.lamNeg cF * ratNegPart βj
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cF
  dsimp only [PuMem] at hm4
  let P_reg1 (reg1 : BitVec 64) : Prop :=
    f64IsFinite reg1 = true ∧ f64ValRat regC + l1Term ≤ f64ValRat reg1 ∧
    f64ValRat reg1 ≤ f64ValRat regC + l1Term + 20 * u64 * (T2.M_reg_t2 + 1) +
      12 * (T2.R.M_ρ + 1) * eta64
  have hReg1Noop : (βj < 0 → P.lamNeg cF = 0) → P_reg1 regC := fun hLn0 => by
    have hl10 : l1Term = 0 := by
      dsimp only [l1Term]; unfold ratPosPart ratNegPart
      by_cases hp : 0 ≤ βj
      · by_cases hn : βj ≤ 0
        · have hz : βj = 0 := by grind
          rw [hz]; simp only [Rat.le_refl, ↓reduceIte]; grind
        · simp only [hp, hn, ↓reduceIte]; rw [hLp0 (by grind)]; grind
      · simp only [hp, show βj ≤ 0 by grind, ↓reduceIte]; rw [hLn0 (by grind)]; grind
    have hnn1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64)
      (by have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1; grind : 0 ≤ T2.M_reg_t2 + 1)
    have hnn2 := Rat.mul_nonneg (by
      have := T2.R.hMρ;
      grind : 0 ≤ 12 * (T2.R.M_ρ + 1)) (Rat.le_of_lt eta64_pos)
    exact ⟨hregF, by rw [hl10]; grind only, by rw [hl10]; grind only⟩
  refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
    (fun Jr1' hJr1' => ?_) (fun _ (reg1, ()) hP => by
      peel_blocks; sym =>
      fsteps_nogrp;
      tactic => exact hP)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgln := getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
        have hlnF : f64IsFinite (pb.lnWs[j5a.toNat]'(by omega)) = true := hgln.symm ▸ hCj.2.2.1
        have hlnV : f64ValRat (pb.lnWs[j5a.toNat]'(by omega)) = P.lamNeg cF :=
          hgln.symm ▸ hCj.2.2.2.1
        have hbNeg : βj < 0 := by
          have h := (fcmpLeaf_lt_zero_iff hbjF).mp (by assumption); rw [hbjV] at h; exact h
        have hnbF : f64IsFinite (bj ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
        have hnbV : f64ValRat (bj ^^^ 0x8000000000000000#64) = -βj := by rw [f64ValRat_neg, hbjV]
        have hL1 := t2_reg_l1_add_step T2 (hlnV.symm ▸ P.hlamNeg cF) (hlnV.symm ▸ (T2.R.hlam cF).2)
          (by rw [hnbV]; grind)
          (by
            rw [hnbV]; have := (t2_pen_coord_bd T2 hBoxFeas cF).1; rw [rat_abs_le_iff] at this;
            grind)
          hregCNN hregCMax
        refine head_wp_call (vs :=
          (pb.lnWs[j5a.toNat]'(by omega), bj ^^^ 0x8000000000000000#64, ())) rfl
          (hMulHi (pb.lnWs[j5a.toNat]'(by omega), bj ^^^ 0x8000000000000000#64, ()) m3 _ X
            ⟨hlnF, hnbF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
        obtain ⟨hsum950, hAdd⟩ := hL1.2 prod hpGe hpLe
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call (vs := (regC, prod, ())) rfl
              (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950, fun reg1 hr1F hr1Ge hr1Le =>
                ?_⟩)
            obtain ⟨hLo1, hUb1⟩ := hAdd reg1 hr1Ge hr1Le
            have hl1Eq : l1Term = f64ValRat (pb.lnWs[j5a.toNat]'(by omega)) *
                f64ValRat (bj ^^^ 0x8000000000000000#64) := by
              dsimp only [l1Term]; rw [hlnV, hnbV]; unfold ratPosPart ratNegPart
              simp only [show ¬(0 ≤ βj) by grind, show βj ≤ 0 by grind, ↓reduceIte]; grind
            sym =>
              fsteps_nogrp; tactic =>
              exact ⟨hr1F, by rw [hl1Eq]; exact hLo1, by
              rw [hl1Eq];
              exact hUb1⟩
    · tactic =>
        have hgln := getElem_eq_getD pb.lnWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
        intro _
        by_cases h0 : P.lamNeg cF = 0
        · exact h0
        · exfalso
          have h1 := (fcmpLeaf_gt_zero_iff (hgln.symm ▸ hCj.2.2.1)).mpr (by
            rw [hgln, hCj.2.2.2.1];
            have := P.hlamNeg cF; grind)
          have hcf : fcmpLeaf .gt .d (pb.lnWs[j5a.toNat]'(by omega)) 0#64 = false := by assumption
          rw [h1] at hcf; cases hcf
    · tactic =>
        intro hlt; exfalso
        have h1 := (fcmpLeaf_lt_zero_iff hbjF).mpr (by rw [hbjV]; exact hlt)
        have hcf : fcmpLeaf .lt .d bj 0#64 = false := by assumption
        rw [h1] at hcf; cases hcf

private theorem t2_reg1_max_step {M_reg M_ρ Ec Eb bp rj rj1 l1 rhoT rC r1 : Rat} {j g : Nat}
    (hMreg0 : 0 ≤ M_reg) (hMρ0 : 0 ≤ M_ρ) (hrho0 : 0 ≤ rhoT)
    (hEcDef : Ec = 48 * u64 * (M_reg + 1) + 32 * (M_ρ + 1) * eta64)
    (hstep : rj1 = rj + (l1 + rhoT))
    (hNextBd : bp + rj1 ≤ M_reg)
    (hregUb : rC ≤ bp + rj + (j : Rat) * Ec + (g : Rat) * Eb)
    (hExtra : ((j + 1 : Nat) : Rat) * Ec + (g : Rat) * Eb ≤ (1 / 2) * (M_reg + 1))
    (hreg1Ub : r1 ≤ rC + l1 + 20 * u64 * (M_reg + 1) + 12 * (M_ρ + 1) * eta64) :
    r1 ≤ 2 * (M_reg + 1) := by
  have h20 : 20 * u64 * (M_reg + 1) + 12 * (M_ρ + 1) * eta64 ≤ Ec := by
    rw [hEcDef]
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ M_reg + 1)
    have := Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos); grind
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := Rat.natCast_add j 1
  have hd : ((j : Rat) + 1) * Ec = (j : Rat) * Ec + Ec := by grind
  rw [hcast, hd] at hExtra; grind only

private theorem pu_grp_inner_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr reg_hi g g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64} {J5 : Cont [i64, f64, i64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hgLt : g.toNat < P.effNg)
    (hg0Eq : g0.toNat = P.g0 ⟨g.toNat, hgLt⟩) (hg1Eq : g1.toNat = P.g1 ⟨g.toNat, hgLt⟩)
    (hkdDec : decodeBlockKind kd.toNat = some (P.gKind ⟨g.toNat, hgLt⟩))
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight ⟨g.toNat, hgLt⟩)
    (hregF0 : f64IsFinite reg_hi = true)
    (hregSnd0 : ∃ sβ : Fin P.effNg → Rat,
      (∀ k : Fin P.effNg, k.val < g.toNat →
        0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k)
          (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ ratSq (sβ k)) ∧
      finSum (fun k : Fin P.effNg => if k.val < g.toNat then
        P.blockPen k (fun c =>
          f64ValRat (betaWs.getD c.val 0#64)) (sβ k) else 0) ≤ f64ValRat reg_hi)
    (hregUb0 : ∀ s' : Fin P.effNg → Rat, P.NormBounds (fun c =>
      f64ValRat (betaWs.getD c.val 0#64)) s' →
      f64ValRat reg_hi ≤
        finSum (fun k : Fin P.effNg => if k.val < g.toNat then
          P.blockPen k (fun c => f64ValRat (betaWs.getD c.val 0#64)) (s' k) else 0) +
        (P.g0 ⟨g.toNat,
          hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (g.toNat : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64))
    (hJ5 : ∀ (j5' regAfter : BitVec 64),
      f64IsFinite regAfter = true →
      (∃ sβ' : Fin P.effNg → Rat,
        (∀ k : Fin P.effNg, k.val < g.toNat + 1 →
          0 ≤ sβ' k ∧ rangeSum (P.g0 k) (P.g1 k)
            (fun c : Fin P.p => ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤ ratSq (sβ' k)) ∧
        finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then
          P.blockPen k (fun c =>
            f64ValRat (betaWs.getD c.val 0#64)) (sβ' k) else 0) ≤ f64ValRat regAfter) →
      (∀ s' : Fin P.effNg → Rat, P.NormBounds (fun c => f64ValRat (betaWs.getD c.val 0#64)) s' →
        f64ValRat regAfter ≤
          finSum (fun k : Fin P.effNg => if k.val < g.toNat + 1 then
            P.blockPen k (fun c => f64ValRat (betaWs.getD c.val 0#64)) (s' k) else 0) +
          (P.g1 ⟨g.toNat,
            hgLt⟩ : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
          ((g.toNat + 1 : Nat) : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
            128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) →
      J5 (j5', regAfter, g + 1#64, ()) m3) :
    wp Γ Q X (puGrpInnerT2Sub probPtr betaPtr (J5, ()) reg_hi g g0 g1 kd gw) m3 := by
  unfold puGrpInnerT2Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
  have hVal0 := hVal
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlpL, hlnL, hrhoL, _, _, _, _, _, hC, _,
    _⟩
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hsmall := t2_reg_err_small T2
  have hMreg0 : 0 ≤ T2.M_reg_t2 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  let Ecoord := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
  let Eblk :=
    128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
  let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
  have hTightNB := t2_tight_normBounds β
  let basePref (s : Fin P.effNg → Rat) : Rat :=
    finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s k) else 0)
  have hPrefTightBd := t2_prefix_blockPen_le_M_reg T2 hBoxFeas g.toNat
  have hExtraUb : ∀ (k : Nat), k ≤ P.p → (k : Rat) * Ecoord + (g.toNat : Rat) * Eblk ≤
      (1 / 2) * (T2.M_reg_t2 + 1) := fun k hk => by
    have hgLeP : (g.toNat : Rat) ≤ (P.p : Rat) := by
      have h1 : g.toNat ≤ P.p := by
        have hlt := hgLt; unfold UnifiedProb.effNg at hlt; have := P.hp.1; have := P.hng;
          split at hlt <;> omega
      exact Rat.natCast_le_natCast.mpr h1
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) hsmall.2.1
    have h2 := Rat.mul_le_mul_of_nonneg_right hgLeP hsmall.1
    have h3 := hsmall.2.2; dsimp only [Ecoord, Eblk]; grind only
  have hregHiNN : 0 ≤ f64ValRat reg_hi := by
    obtain ⟨sβ, hsβ, hsum⟩ := hregSnd0
    have h1 : 0 ≤ basePref sβ := finSum_nonneg fun k => by
      split
      · have hc := rangeSum_nonneg (p := P.p) (g0 := P.g0 k) (g1 := P.g1 k)
          (f := fun c => P.penCoord c (β c)) fun c _ _ => (t2_pen_coord_bd T2 hBoxFeas c).2.1
        unfold UnifiedProb.blockPen; cases P.gKind k with
        | bwen => exact hc
        | elitist =>
          have := Rat.mul_nonneg (by have := P.hgWeight k; grind : 0 ≤ P.gWeight k / 2)
            (ratSq_nonneg (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)))
          grind only
        | groupSgl => have := Rat.mul_nonneg (P.hgWeight k) (hsβ k (by omega)).1; grind only
      · exact Rat.le_refl
    grind only
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (j5a, regC, l1Hi, l2sqHi, ()) =>
      P.g0 gF ≤ j5a.toNat ∧ j5a.toNat ≤ P.g1 gF ∧
      f64IsFinite regC = true ∧ f64IsFinite l1Hi = true ∧ f64IsFinite l2sqHi = true ∧
      f64ValRat reg_hi + rangeSum (P.g0 gF) j5a.toNat (fun c =>
        P.penCoord c (β c)) ≤ f64ValRat regC ∧
      (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
        f64ValRat regC ≤ basePref s' + rangeSum (P.g0 gF) j5a.toNat (fun c => P.penCoord c (β c)) +
          (j5a.toNat : Rat) * Ecoord + (g.toNat : Rat) * Eblk) ∧
      (kd = 1#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) ≤ f64ValRat l1Hi ∧
        f64ValRat l1Hi ≤ rangeSum (P.g0 gF) j5a.toNat (fun c => (β c).abs) +
          ((j5a.toNat - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64)) ∧
      (kd = 2#32 ∧ 0 < f64ValRat gw →
        rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) ≤ f64ValRat l2sqHi ∧
        f64ValRat l2sqHi ≤
          (1 + 16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * u64) *
            rangeSum (P.g0 gF) j5a.toNat (fun c => ratSq (β c)) +
          16 * ((j5a.toNat - P.g0 gF : Nat) : Rat) * eta64))
    (fun (j5a, _, _, _, ()) => P.g1 gF - j5a.toNat)
    (fun J5a hJ5a => by
      sym =>
        fsteps
        tactic =>
          refine ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ Nat.le_of_lt hg01,
            hregF0, f64IsFinite_zero, f64IsFinite_zero, ?_, ?_, ?_, ?_⟩
          · rw [hg0Eq, rangeSum_empty]; grind
          · intro s' hs'; rw [hg0Eq, rangeSum_empty]; have := hregUb0 s' hs';
              dsimp only [basePref, Ecoord, Eblk]; grind
          · intro _; rw [hg0Eq, rangeSum_empty, Nat.sub_self]
            change 0 ≤ f64ValRat 0#64 ∧ f64ValRat 0#64 ≤ 0 + ((0 : Nat) : Rat) * _
            rw [f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
          · intro _; rw [hg0Eq, rangeSum_empty, Nat.sub_self]
            change 0 ≤ f64ValRat 0#64 ∧ f64ValRat 0#64 ≤ _ * 0 + 16 * ((0 : Nat) : Rat) * _
            rw [f64ValRat_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind)
    (fun J5a (j5a, regC, l1Hi, l2sqHi, ()) hinv5a ih5a => ?_)
  rcases hinv5a with ⟨hjGe, hjLe, hregF, hl1F, hl2F, hregLo, hregUb, hl1Inv, hl2Inv⟩
  have hPrevSumBd : ∀ m, P.g0 gF ≤ m → m ≤ P.g1 gF →
      basePref sTight + rangeSum (P.g0 gF) m (fun c => P.penCoord c (β c)) ≤ T2.M_reg_t2 :=
        fun m hm0 hm1 => by
    have h1 : rangeSum (P.g0 gF) m (fun c => P.penCoord c (β c)) ≤ P.blockPen gF β (sTight gF) := by
      have hle : rangeSum (P.g0 gF) m (fun c => P.penCoord c (β c)) ≤
          rangeSum (P.g0 gF) (P.g1 gF) (fun c => P.penCoord c (β c)) := by
        unfold rangeSum; refine finSum_le fun c => ?_
        by_cases h1 : P.g0 gF ≤ c.val ∧ c.val < m
        · simp only [h1, and_self, show c.val < P.g1 gF by omega, ↓reduceIte]; exact Rat.le_refl
        · simp only [h1, ↓reduceIte]; split
          · exact (t2_pen_coord_bd T2 hBoxFeas c).2.1
          · exact Rat.le_refl
      unfold UnifiedProb.blockPen; cases P.gKind gF with
      | bwen => exact hle
      | elitist =>
        have := Rat.mul_nonneg (by have := P.hgWeight gF; grind : 0 ≤ P.gWeight gF / 2)
          (ratSq_nonneg (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)))
        grind only
      | groupSgl => have := Rat.mul_nonneg (P.hgWeight gF) (hTightNB gF).1; grind only
    have hstep := finSum_prefix_step_t2 g.toNat hgLt
      (fun k => P.blockPen k β (sTight k)) (fun k => P.blockPen k β (sTight k)) (fun _ _ => rfl)
    have hnext := (t2_prefix_blockPen_le_M_reg T2 hBoxFeas (g.toNat + 1)).2
    dsimp only [basePref, gF] at *; grind only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
        have hjP : j5a.toNat < P.p := by omega
        let cF : Fin P.p := ⟨j5a.toNat, hjP⟩
        have hgb := getElem_eq_getD betaWs 0#64 (i := j5a.toNat) (j := j5a.toNat) (by omega) rfl
        have hbjF : f64IsFinite (betaWs[j5a.toNat]'(by omega)) = true := hgb.symm ▸ hBetaFin cF
        have hbjV : f64ValRat (betaWs[j5a.toNat]'(by omega)) = β cF := by rw [hgb]
        have hCj := hC cF
        have hregCNN : 0 ≤ f64ValRat regC := by
          have := rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := j5a.toNat)
            (f := fun c => P.penCoord c (β c)) fun c _ _ => (t2_pen_coord_bd T2 hBoxFeas c).2.1
          grind only
        have hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1) := by
          have h1 := hregUb sTight hTightNB; have h2 := hPrevSumBd j5a.toNat hjGe hjLe
          have h3 := hExtraUb j5a.toNat (by omega); grind only
        let l1Term := P.lamPos cF * ratPosPart (β cF) + P.lamNeg cF * ratNegPart (β cF)
        let P_reg1 (reg1 : BitVec 64) : Prop :=
          f64IsFinite reg1 = true ∧
          f64ValRat regC + l1Term ≤ f64ValRat reg1 ∧
          f64ValRat reg1 ≤ f64ValRat regC + l1Term +
            20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64
        refine wp_join_same_eb (ts := [f64]) (fun xs => P_reg1 xs.1)
          (fun Jr1 hJr1 => ?_) (fun _ (reg1, ()) ⟨hreg1F, hreg1Lo, hreg1Ub⟩ => ?_)
        · clear hJ5 hregSnd0 hregUb0 hregUb hPrevSumBd hExtraUb hPrefTightBd hTightNB ih5a hl1Inv
            hl2Inv hregLo
          refine wp_join0_same_eb (0 < β cF → P.lamPos cF = 0)
            (fun Je1 hJe1 => ?_) (fun _ hLp0 => ?_)
          · clear hm4 hVal0
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hglp := getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j :=
                    j5a.toNat) (by omega) rfl
                  have hlpF : f64IsFinite (pb.lpWs[j5a.toNat]'(by omega)) = true :=
                    hglp.symm ▸ hCj.1
                  have hlpV : f64ValRat (pb.lpWs[j5a.toNat]'(by omega)) = P.lamPos cF :=
                    hglp.symm ▸ hCj.2.1
                  have hbPos : 0 < β cF := hbjV ▸ (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
                  have hL1 :=
                    t2_reg_l1_add_step T2 (hlpV.symm ▸ P.hlamPos cF) (hlpV.symm ▸ (T2.R.hlam cF).1)
                    (hbjV.symm ▸ Rat.le_of_lt hbPos)
                    (by
                      rw [hbjV]; have := (t2_pen_coord_bd T2 hBoxFeas cF).1;
                      rw [rat_abs_le_iff] at this; grind)
                    hregCNN hregCMax
                  refine head_wp_call (vs :=
                    (pb.lpWs[j5a.toNat]'(by omega), betaWs[j5a.toNat]'(by omega), ())) rfl
                    (hMulHi (pb.lpWs[j5a.toNat]'(by omega), betaWs[j5a.toNat]'(by omega), ()) m3 _ X
                      ⟨hlpF, hbjF, hL1.1, fun prod hpF hpGe hpLe => ?_⟩)
                  obtain ⟨hsum950, hAdd⟩ := hL1.2 prod hpGe hpLe
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (regC, prod, ())) rfl
                        (hAddHi (regC, prod, ()) m3 _ X ⟨hregF, hpF, hsum950,
                          fun reg1 hr1F hr1Ge hr1Le => ?_⟩)
                      obtain ⟨hLo1, hUb1⟩ := hAdd reg1 hr1Ge hr1Le
                      have hl1Eq : l1Term =
                        f64ValRat (pb.lpWs[j5a.toNat]'(by omega)) *
                        f64ValRat (betaWs[j5a.toNat]'(by omega)) := by
                        dsimp only [l1Term]; rw [hlpV, hbjV]; unfold ratPosPart ratNegPart
                        simp only [show 0 ≤ β cF by grind, show ¬(β cF ≤ 0) by grind, ↓reduceIte];
                          grind
                      sym =>
                        fsteps_nogrp; tactic =>
                        exact ⟨hr1F, by
                        rw [hl1Eq];
                        exact hLo1, by rw [hl1Eq]; exact hUb1⟩
              · tactic =>
                  intro _;
                    have hglp := getElem_eq_getD pb.lpWs 0#64 (i := j5a.toNat) (j :=
                    j5a.toNat) (by omega) rfl
                  by_cases h0 : P.lamPos cF = 0
                  · exact h0
                  · exfalso
                    have h1 :=
                      (fcmpLeaf_gt_zero_iff (hglp.symm ▸ hCj.1)).mpr (by
                      rw [hglp, hCj.2.1];
                      have := P.hlamPos cF; grind)
                    have hcf : fcmpLeaf .gt .d (pb.lpWs[j5a.toNat]'(by omega)) 0#64 =
                      false := by assumption
                    rw [h1] at hcf; cases hcf
              · tactic =>
                  intro hgt; exfalso
                  have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (hbjV.symm ▸ hgt)
                  have hcf : fcmpLeaf .gt .d (betaWs[j5a.toNat]'(by omega)) 0#64 =
                    false := by assumption
                  rw [h1] at hcf; cases hcf
          · peel_blocks
            fsplit_wp (pu_grp_l1_neg_t2_comp_wp T2 hAddHi hMulHi hVal0 hBoxFeas hm4 hjP hbjF hbjV
              hregF hregCNN hregCMax hLp0 fun reg1 hP => hJr1 (reg1, ()) hP)
        -- Join B (Ridge) + Join C (`l1_hi` / `l2sq_hi`) + backedge to Loop 5a
        peel_blocks
        have hreg1NN : 0 ≤ f64ValRat reg1 := by
          have hl1NN : 0 ≤ l1Term := by
            dsimp only [l1Term]
            have hp0 : 0 ≤ ratPosPart (β cF) := by unfold ratPosPart; split <;> grind
            have hn0 : 0 ≤ ratNegPart (β cF) := by unfold ratNegPart; split <;> grind
            have h1 := Rat.mul_nonneg (P.hlamPos cF) hp0
            have h2 := Rat.mul_nonneg (P.hlamNeg cF) hn0
            grind only
          grind only
        have hreg1Max : f64ValRat reg1 ≤ 2 * (T2.M_reg_t2 + 1) :=
          t2_reg1_max_step hMreg0 T2.R.hMρ
            (Rat.mul_nonneg (by have := P.hrho cF; grind : 0 ≤ P.rho cF / 2) (ratSq_nonneg (β cF)))
            rfl (rangeSum_step hjGe hjP (fun c => P.penCoord c (β c)))
            (hPrevSumBd (j5a.toNat + 1) (by omega) (by omega))
            (hregUb sTight hTightNB) (hExtraUb (j5a.toNat + 1) (by omega)) hreg1Ub
        exact pu_grp_ridge_acc_t2_comp_wp (gF := gF) T2 hAddHi hMulHi hVal0
          hBoxFeas hm4 hjGe hjP hbjF hbjV hgwF hreg1F hl1F hl2F hreg1NN hreg1Max hl1Inv hl2Inv
          fun reg2 l1' l2sq' hreg2F hl1F' hl2F' hreg2Lo hreg2Ub hl1Inv' hl2Inv' => by
            have hj1 : (j5a + 1#64).toNat = j5a.toNat + 1 := bv64_add1_toNat j5a (by omega)
            have hstep := rangeSum_step hjGe hjP (fun c => P.penCoord c (β c))
            have hcast : ((j5a.toNat + 1 : Nat) : Rat) = (j5a.toNat : Rat) + 1 :=
              Rat.natCast_add _ _
            have hpenEq : P.penCoord cF (β cF) =
                l1Term + (P.rho cF / 2) * ratSq (β cF) := rfl
            refine ih5a (j5a + 1#64, reg2, l1', l2sq', ()) (by dsimp only; rw [hj1]; omega)
              ⟨by rw [hj1]; omega, by rw [hj1]; omega, hreg2F, hl1F', hl2F', ?_, ?_,
                hj1.symm ▸ hl1Inv', hj1.symm ▸ hl2Inv'⟩
            · rw [hj1, hstep]; dsimp only [cF] at hpenEq; grind only
            · intro s' hs'; rw [hj1, hstep]
              have hd : ((j5a.toNat + 1 : Nat) : Rat) * Ecoord = (j5a.toNat : Rat) * Ecoord +
                Ecoord := by
                rw [hcast]; grind
              have h := hregUb s' hs'; dsimp only [cF, Ecoord] at hpenEq hd ⊢; grind only
    -- Exit Loop 5a (`j5a = g1`): add block penalty & return to Loop 5
    · ftactic =>
        have hjNot : ¬j5a.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
        have hjEq : j5a.toNat = P.g1 gF := by omega
        rw [hjEq] at hregLo hregUb hl1Inv hl2Inv
        have hregCNN : 0 ≤ f64ValRat regC := by
          have := rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
            (f := fun c => P.penCoord c (β c)) fun c _ _ => (t2_pen_coord_bd T2 hBoxFeas c).2.1
          grind only
        have hregCMax : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1) := by
          have h1 := hregUb sTight hTightNB
          have h2 := hPrevSumBd (P.g1 gF) (Nat.le_of_lt hg01) (Nat.le_refl _)
          have h3 := hExtraUb (P.g1 gF) hg1p; grind only
        fsplit_wp (pu_grp_exit_t2_comp_wp T2 hAddHi hMulHi hSqrtHi hBoxFeas hgLt hkdDec hgwF hgwV
          hregF hl1F hl2F hregCNN hregCMax hregLo hregUb hl1Inv hl2Inv hregSnd0 hJ5)

private theorem pu_reg_t2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr j3 r2_hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hr2F : f64IsFinite r2_hi = true)
    (hr2Lo : normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSq (P.res (fun c => f64ValRat (betaWs.getD c.val 0#64))) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq T2.boxReg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (T2.boxReg.M_r + 1) * eta64)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { out0 with P_hi := pHi } R m' →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      f64IsFinite pHi = true →
      (∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi ∧
        ∀ s' : Fin P.effNg → Rat,
          P.NormBounds β s' → f64ValRat pHi ≤ P.unifiedObj β s' + T2.E_primal_t2) →
      Q (true, ()) m') :
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) m3 := by
  unfold puRegSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgL, _, _, _, hGpos,
    _⟩
  have hPngPos : 0 < P.ng := T2.hngPos
  have hngNe0 : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := by rw [h]; rfl
    omega
  have hEffEq : P.effNg = P.ng := by
    unfold UnifiedProb.effNg
    have hneB : (P.ng == 0) = false := beq_false_of_ne (by omega)
    simp only [hneB, Bool.false_eq_true, ↓reduceIte]
  have hResBd : normSq (P.res β) ≤ T2.boxReg.M_fit := by
    have hres : ∀ i : Fin P.n, (P.res β i).abs ≤ T2.boxReg.M_r := fun i => by
      have h1 := rat_abs_add_le (P.y i) (-(finSum fun j : Fin P.p => P.X i j * β j))
      rw [rat_abs_neg, show P.y i + -(finSum fun j : Fin P.p => P.X i j * β j) = P.res β i by
        unfold UnifiedProb.res UnifiedProb.matVec vecSub; grind] at h1
      have h2 : (finSum fun j : Fin P.p =>
        P.X i j * β j).abs ≤ (P.p : Rat) * T2.R.M_X * T2.R.M_β := by
        have ha := finSum_abs_le_l1 (fun j : Fin P.p => P.X i j * β j); unfold l1Norm at ha
        have hb : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤
            finSum (fun _ : Fin P.p => T2.R.M_X * T2.R.M_β) :=
          finSum_le fun j => by
            rw [rat_abs_mul]
            exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j)
              (t2_pen_coord_bd T2 hBoxFeas j).1
        rw [finSum_const] at hb; grind
      have hy := T2.R.hy i; unfold BwenBoxRegime.M_r;
        change (P.res β i).abs ≤ T2.R.M_y + (P.p : Rat) * T2.R.M_X * T2.R.M_β; grind
    unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn T2.boxReg.M_r_nonneg];
      exact hres i)
  have hFitPre := primalComp_fit_final T2.boxReg (normSq_nonneg _) hResBd hr2Lo hr2Ub
  have hm4u := hm4; dsimp only [PuMem] at hm4u
  have ⟨hgpL, hgkL, hgwL⟩ := hgL hPngPos
  let Ecoord := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
  let Eblk :=
    128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
  sym =>
    ftactic =>
      refine head_wp_call (vs := (0x3FE0000000000000#64, r2_hi, ())) rfl
        (hMulHi (0x3FE0000000000000#64, r2_hi, ()) m3 _ X ⟨f64IsFinite_half, hr2F,
          by rw [f64ValRat_half]; exact hFitPre.1,
          fun fit_hi hfitF hfitGe hfitLe => ?_⟩)
      rw [f64ValRat_half] at hfitGe hfitLe
      obtain ⟨hFitLo, hFitUb⟩ := hFitPre.2 fit_hi hfitGe hfitLe
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.effNg)
        (fun Jng hJng => by sym => fsteps; tactic => rw [hEffEq]; exact hPng)
        (fun _ (ng, ()) hngEq => ?_)
      peel_blocks; dsimp only at hngEq
      refine wp_loop_inv_same (ts := [i64, f64, i64])
        (fun (_, reg_hi, g, ()) =>
          g.toNat ≤ P.effNg ∧ f64IsFinite reg_hi = true ∧
          (∃ sβ : Fin P.effNg → Rat,
            (∀ k : Fin P.effNg, k.val < g.toNat →
              0 ≤ sβ k ∧ rangeSum (P.g0 k) (P.g1 k) (fun c => ratSq (β c)) ≤ ratSq (sβ k)) ∧
            finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (sβ k) else 0) ≤
              f64ValRat reg_hi) ∧
          (∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
            f64ValRat reg_hi ≤
              finSum (fun k : Fin P.effNg => if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
              ((if hlt : g.toNat < P.effNg then P.g0 ⟨g.toNat, hlt⟩ else P.p) : Rat) * Ecoord +
              (g.toNat : Rat) * Eblk))
        (fun (_, _, g, ()) => P.effNg - g.toNat)
        (fun J5 hJ5 => by
          sym =>
            fsteps
            tactic =>
              have h0 : finSum (fun _ : Fin P.effNg => (0 : Rat)) = 0 := by rw [finSum_const]; grind
              have hEffPos : 0 < P.effNg := by unfold UnifiedProb.effNg; rw [hEffEq]; exact hPngPos
              have hg00 : P.g0 ⟨0, hEffPos⟩ = 0 := P.hgPtr0
              refine ⟨Nat.zero_le _, f64IsFinite_zero,
                ⟨fun _ => 0, fun _ h => by simp at h, ?_⟩, fun s' _ => ?_⟩
              · change finSum (fun k : Fin P.effNg =>
                  if k.val < 0 then P.blockPen k β 0 else 0) ≤ f64ValRat 0#64
                simp only [Nat.not_lt_zero, ↓reduceIte, h0, f64ValRat_zero]; exact Rat.le_refl
              · change f64ValRat 0#64 ≤ finSum (fun k : Fin P.effNg =>
                  if k.val < 0 then P.blockPen k β (s' k) else 0) +
                  ((if hlt : 0 < P.effNg then P.g0 ⟨0,
                    hlt⟩ else P.p) : Rat) * Ecoord + ((0 : Nat) : Rat) * Eblk
                simp only [Nat.not_lt_zero, ↓reduceIte, h0, hEffPos, ↓reduceDIte, hg00,
                  f64ValRat_zero,
                  show ((0 : Nat) : Rat) = 0 from rfl]
                grind)
        (fun J5 (j5, reg_hi, g, ()) hinv5 ih5 => ?_)
      rcases hinv5 with ⟨hgLe, hregF, hregSnd, hregUb⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hgLt : g.toNat < P.effNg := by unfold UnifiedProb.effNg; rw [← hngEq]; assumption
            let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
            have hgLtNg : g.toNat < P.ng := by rw [← hEffEq]; exact hgLt
            have hEffLt64 : P.effNg < 2 ^ 64 := by
              have := P.hng; have := P.hp.2; unfold bwenMaxDim UnifiedProb.effNg at *; rw [hEffEq];
                omega
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
              (fun _ _ => by
                have hm4g := hm4u; clear hm4u; simp only [hngNe0, ↓reduceIte] at hm4g
                sym =>
                  fsteps; tactic =>
                  rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat) (j :=
                    g.toNat) (by omega) rfl]
                  exact (hGpos hPngPos).1 gF.castSucc)
              (fun _ (g0, ()) hg0Eq => ?_)
            peel_blocks; dsimp only at hg0Eq
            refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
              (fun _ _ => by
                have hm4g := hm4u; clear hm4u; simp only [hngNe0, ↓reduceIte] at hm4g
                sym =>
                  fsteps; tactic =>
                  rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1) (j :=
                    g.toNat + 1) (by omega) rfl]
                  exact (hGpos hPngPos).1 gF.succ)
              (fun _ (g1, ()) hg1Eq => ?_)
            peel_blocks; dsimp only at hg1Eq
            refine wp_join_same_eb (ts := [i32]) (fun xs =>
              decodeBlockKind xs.1.toNat = some (P.gKind gF))
              (fun _ _ => by
                have hm4g := hm4u; clear hm4u; simp only [hngNe0, ↓reduceIte] at hm4g
                sym =>
                  fsteps; tactic =>
                  rw [getElem_eq_getD pb.gKindWs 0#32 (i := g.toNat) (j := g.toNat) (by omega) rfl]
                  exact ((hGpos hPngPos).2 gF).1)
              (fun _ (kd, ()) hkdDec => ?_)
            peel_blocks; dsimp only at hkdDec
            refine wp_join_same_eb (ts := [f64]) (fun xs =>
              f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
              (fun _ _ => by
                have hm4g := hm4u; clear hm4u; simp only [hngNe0, ↓reduceIte] at hm4g
                sym =>
                  fsteps; tactic =>
                  rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat) (j := g.toNat) (by omega) rfl]
                  exact ⟨((hGpos hPngPos).2 gF).2.1, ((hGpos hPngPos).2 gF).2.2⟩)
              (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
            peel_blocks; dsimp only at hgwF hgwV ⊢
            have hregUb' : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
                f64ValRat reg_hi ≤ finSum (fun k : Fin P.effNg =>
                  if k.val < g.toNat then P.blockPen k β (s' k) else 0) +
                  (P.g0 gF : Rat) * Ecoord + (g.toNat : Rat) * Eblk := fun s' hs' => by
              have h := hregUb s' hs'; simp only [hgLt, ↓reduceDIte] at h; exact h
            exact pu_grp_inner_t2_comp_wp T2 hAddHi hMulHi hSqrtHi hVal0 hbetaL hBetaFin hBoxFeas
              hm4
              hgLt hg0Eq hg1Eq hkdDec hgwF hgwV hregF hregSnd hregUb' fun j5' regAfter hAF hSnd'
                hUb' => by
                have hg1 : (g + 1#64).toNat = g.toNat + 1 := bv64_add1_toNat g (by omega)
                refine ih5 (j5', regAfter, g + 1#64, ()) (by
                  dsimp only;
                  unfold UnifiedProb.effNg at *; rw [hg1]; omega)
                  ⟨by unfold UnifiedProb.effNg at *; rw [hg1]; omega, hAF, ?_, ?_⟩
                · rw [hg1]; exact hSnd'
                · intro s' hs'; rw [hg1]
                  have h := hUb' s' hs'
                  by_cases hnext : g.toNat + 1 < P.effNg
                  · have hnext' : g.toNat + 1 < if (P.ng == 0) = true then 1 else P.ng := hnext
                    simp only [hnext', ↓reduceDIte]
                    have hcont : P.g1 gF = P.g0 ⟨g.toNat + 1, hnext⟩ := rfl
                    rw [← hcont]; exact h
                  · have hnext' : ¬g.toNat + 1 < if (P.ng == 0) = true then 1 else P.ng := hnext
                    simp only [hnext', ↓reduceDIte]
                    have hlast : g.toNat + 1 = P.effNg := by omega
                    have hgp : P.g1 gF = P.p := by
                      unfold UnifiedProb.g1
                      have heq : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ :=
                        Fin.ext (by simp [gF, hlast])
                      rw [heq]; exact P.hgPtrLast
                    rw [← hgp]; exact h
        · ftactic =>
            have hgNot : ¬g.toNat < P.effNg := by unfold UnifiedProb.effNg; rw [← hngEq]; assumption
            have hgEq : g.toNat = P.effNg := by unfold UnifiedProb.effNg at *; omega
            have hRegSndFull : ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
                finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) ≤ f64ValRat reg_hi := by
              obtain ⟨sβ, hsβ, hsum⟩ := hregSnd
              rw [hgEq] at hsβ hsum
              have hc : finSum (fun k : Fin P.effNg =>
                if k.val < P.effNg then P.blockPen k β (sβ k) else 0) =
                  finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) := finSum_congr fun k =>
                    by simp [k.isLt]
              exact ⟨sβ, fun k => hsβ k k.isLt, hc ▸ hsum⟩
            have hRegUbFull : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
                f64ValRat reg_hi ≤ finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) +
                  (P.p : Rat) * Ecoord + (P.effNg : Rat) * Eblk := fun s' hs' => by
              have h := hregUb s' hs'
              rw [hgEq] at h; simp only [Nat.lt_irrefl, ↓reduceDIte] at h
              have hc : finSum (fun k : Fin P.effNg =>
                if k.val < P.effNg then P.blockPen k β (s' k) else 0) =
                  finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) := finSum_congr fun k =>
                    by simp [k.isLt]
              rwa [hc] at h
            have hFin := t2_final_P_hi_step T2 hBoxFeas hFitLo hFitUb hRegSndFull hRegUbFull
            refine head_wp_call (vs := (fit_hi, reg_hi, ())) rfl
              (hAddHi (fit_hi, reg_hi, ()) m3 _ X ⟨hfitF, hregF, hFin.1, fun pHi hpF hpGe hpLe =>
                ?_⟩)
            have hRes := hFin.2 pHi hpGe hpLe
            sym =>
              fsteps
              · tactic =>
                  exact hRetTrue rWs3 aWs3 pHi _ hrL3 haL3 (by
                    dsimp only [PuMem];
                    framecalc) hpF hRes
              · tactic => exact False.elim (not_iv_is_finite_false hpF (by assumption))

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperT2CompSpec` on Tier-2 finite-box problems
(`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides). -/
public theorem bwen_primal_upper_t2_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec) :
    ∀ xs m Q X, bwenPrimalUpperT2CompSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, betaWs, w2nWs, out0, Rm, hm, hVal, hbetaL, hw2nL, hBetaFin, hBoxFeas, hQ⟩
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hBBoxFeas : T2.toBwen.BoxFeas β :=
    (P.toBwenProblem_boxFeas_iff T2.loVal T2.hiVal T2.hlo T2.hhi T2.hcurv β).mpr hBoxFeas
  exact bwen_primal_upper_comp_wp_cont (Reg :=
    T2.boxReg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
    hm hVal hbetaL hw2nL hBetaFin hBBoxFeas fun j3 r2_hi rWs3 aWs3 outJ mJoin hr3 ha3 hr2F hr2Lo
      hr2Ub hmJ =>
    pu_reg_t2_comp_wp T2 hAddHi hMulHi hSqrtHi hVal hbetaL hr3 ha3 hBetaFin hBoxFeas hr2F
      hr2Lo hr2Ub hmJ fun rWs aWs pHi m' hrL haL hm' hpF hRes => by
        refine hQ (rWs ++ aWs) { outJ with P_hi := pHi } m' (by simp [hrL, haL]; omega) ?_
          hpF hBoxFeas hRes
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        dsimp only [PuMem] at hm'
        rw [array64_append work2nPtr rWs aWs, hrL]
        exact sep_cast hm' (by sep_perm)

#assert_std3 bwen_primal_upper_t2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperComp
