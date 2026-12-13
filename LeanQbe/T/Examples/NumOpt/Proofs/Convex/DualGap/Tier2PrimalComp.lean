/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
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
# `NumOpt.Proofs.DualGap.Tier2PrimalComp`: Tier-2 Scalar, Purity & Primal-Upper Completeness

Proves (`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides):
1. `f64_mul_lo_shrink_wp` (`f64MulLoShrinkSpec`)
2. `f64_sqrt_hi_tight_wp` (`f64SqrtHiTightSpec`)
3. `bwen_group_is_pure_t2_comp_wp` (`bwenGroupIsPureT2CompSpec`)
4. `bwen_primal_upper_t2_comp_wp` (`bwenPrimalUpperT2CompSpec`, reusing
   `PrimalComp.bwen_primal_upper_comp_wp_cont` verbatim for the vectorized residual/fit phase!)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp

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
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Tight Scalar Completeness (`f64_mul_lo`, `f64_sqrt_hi`) & `bwen_group_is_pure` -/

public theorem f64_mul_lo_shrink_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoShrinkSpec xs m Q X → Func.wp Γ f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, haLo, haHi, hbLo, hbHi, hQ⟩
  have haPos : 0 < f64ValRat a := by have := pow2Z_pos (-900); grind
  have hbPos : 0 < f64ValRat b := by have := pow2Z_pos (-10); grind
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
        f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
          f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a * f64ValRat b ∧
        f64ValRat r ≤ (1 - 2 * u64) * f64ValRat a) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4
  clear hQ
  unfold Func.wp f64_mul_lo_body
  sym =>
    fsteps
    · tactic => exact absurd ((fcmpLeaf_eq_zero_iff ha).mp (by assumption)) (by grind)
    · tactic => exact absurd ((fcmpLeaf_eq_zero_iff hb).mp (by assumption)) (by grind)
    · fcall hDn
      fsteps
      tactic =>
        obtain ⟨hnan, _⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        rw [hpeq]; exact f64Mul_ivNextDn_shrink ha hb haLo haHi hbLo hbHi
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_sqrt_hi_tight_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiTightSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X ⟨hx, hxNN, hxBd, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
        (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
          f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64)) → Q (r, ()) mem :=
    fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4
  clear hQ
  unfold Func.wp f64_sqrt_hi_body
  sym =>
    fsteps
    · tactic => have hlt := (fcmpLeaf_lt_zero_iff hx).mp (by assumption); grind
    · tactic =>
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp (by assumption)
        refine ⟨f64IsFinite_zero, by rw [f64ValRat_zero']; decide,
          by rw [f64ValRat_zero', hx0]; unfold ratSq; grind, fun B hB _ => ?_⟩
        rw [f64ValRat_zero']
        have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 5 * u64) hB
        have h2 := eta64_pos; grind
    · fcall hUp
      fsteps
      tactic =>
        obtain ⟨hnan, hsFin⟩ := fsqrt_finite_of_nonneg hx hxNN
        have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        rw [hreq]; exact ivNextUp_sqrt_5u hx hxNN hxBd hsFin
    · tactic => exact False.elim (not_iv_is_finite_false hx (by assumption))

public theorem bwen_group_is_pure_t2_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenGroupIsPureT2CompSpec xs m Q X →
      Func.wp Γ bwen_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, P, Rm, hm, hVal, hg01, hg1p, hρPos, hQ⟩
  unfold Func.wp bwen_group_is_pure_body
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg0Lt : g0.toNat < P.p := by omega
  let c0 : Fin P.p := ⟨g0.toNat, hg0Lt⟩
  have hρ0F : f64IsFinite (pb.rhoWs.getD g0.toNat 0#64) = true := (hC c0).2.2.2.2.1
  have hρ0V : f64ValRat (pb.rhoWs.getD g0.toNat 0#64) = P.rho c0 := (hC c0).2.2.2.2.2.1
  have hρ0Ne : fcmpLeaf .ne .d (pb.rhoWs[g0.toNat]'(by omega)) 0#64 = true := by
    rw [getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl, fcmpLeaf_ne_zero_iff hρ0F, hρ0V]
    have := hρPos c0; grind
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j = g0) (fun _ => 0)
        (fun J hJ => by sym => fsteps; tactic => rfl)
        (fun J (j, ()) hjEq _ => ?_)
      subst hjEq
      sym =>
        fsteps

/-! ## 2. Pure Math Helpers for Tier-2 `pu_reg_t2_comp_wp` -/

private c0_subexpr! puGrpInnerT2Sub from puRegSub at
  [to_group, body 0, to_group, body 0, to_jnz, jnzT,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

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

public theorem t2_pen_coord_bd {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (c : Fin P.p) :
    (β c).abs ≤ T2.R.M_β ∧
    0 ≤ P.penCoord c (β c) ∧
    P.penCoord c (β c) ≤ T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β := by
  have ⟨hloC, hhiC⟩ := hBox c
  rw [T2.hlo c] at hloC; rw [T2.hhi c] at hhiC
  dsimp only [loSat, hiSat] at hloC hhiC
  have ⟨hlB, hhB⟩ := T2.hboxBd c
  rw [rat_abs_le_iff] at hlB hhB
  have hβBd : (β c).abs ≤ T2.R.M_β := by rw [rat_abs_le_iff]; grind
  have hpos : 0 ≤ ratPosPart (β c) ∧ ratPosPart (β c) ≤ T2.R.M_β := by
    unfold ratPosPart; rw [rat_abs_le_iff] at hβBd; split <;> grind
  have hneg : 0 ≤ ratNegPart (β c) ∧ ratNegPart (β c) ≤ T2.R.M_β := by
    unfold ratNegPart; rw [rat_abs_le_iff] at hβBd; split <;> grind
  have h1 := T2.R.hlam c; have h3 := T2.R.hrhoHi c
  have hlp := P.hlamPos c; have hln := P.hlamNeg c; have hρ := P.hrho c
  have hlpB := rat_mul_le_mul_nn hlp hpos.1 h1.1 hpos.2
  have hlnB := rat_mul_le_mul_nn hln hneg.1 h1.2 hneg.2
  have hl1 : P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) ≤
      T2.R.M_lam * T2.R.M_β := by
    unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
    by_cases h0 : 0 ≤ β c
    · by_cases h0' : β c ≤ 0
      · have hz : β c = 0 := by grind
        rw [hz]; simp only [Rat.le_refl, ↓reduceIte]
        have := Rat.mul_nonneg T2.R.hMlam T2.R.hMβ; grind
      · simp only [h0, h0', ↓reduceIte] at hlpB ⊢; grind
    · have h0' : β c ≤ 0 := by grind
      simp only [h0, h0', ↓reduceIte] at hlnB ⊢; grind
  have hb2 : ratSq (β c) ≤ ratSq T2.R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hβBd)
  have hrB : (P.rho c / 2) * ratSq (β c) ≤ T2.R.M_ρ * ratSq T2.R.M_β := by
    have hm := rat_mul_le_mul_nn hρ (ratSq_nonneg _) h3 hb2
    have := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β); grind
  have hnn1 := Rat.mul_nonneg hlp hpos.1; have hnn2 := Rat.mul_nonneg hln hneg.1
  have hnn3 := Rat.mul_nonneg (by grind : 0 ≤ P.rho c / 2) (ratSq_nonneg (β c))
  unfold UnifiedProb.penCoord; exact ⟨hβBd, by grind, by grind⟩

private theorem t2_blockPen_le_M_reg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (k : Fin P.effNg) :
    let sTight : Rat := rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
    0 ≤ P.blockPen k β sTight ∧
    P.blockPen k β sTight ≤
      ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) +
      ((T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) + T2.R.M_w * ((P.p : Rat) * T2.R.M_β +
        1)) := by
  intro sTight
  have hcoordNN : 0 ≤ rangeSum (P.g0 k) (P.g1 k) (fun c => P.penCoord c (β c)) :=
    rangeSum_nonneg fun c _ _ => (t2_pen_coord_bd T2 hBox c).2.1
  have hcoordUb : rangeSum (P.g0 k) (P.g1 k) (fun c => P.penCoord c (β c)) ≤
      ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) := by
    have h1 := rangeSum_le (p := P.p) (g0 := P.g0 k) (g1 := P.g1 k)
      (f := fun c => P.penCoord c (β c))
      (h := fun _ => T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)
      fun c _ _ => (t2_pen_coord_bd T2 hBox c).2.2
    have hconst : rangeSum (p := P.p) (P.g0 k) (P.g1 k)
        (fun _ => T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) =
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) := by
      have hg01 := P.hgPtrMono k; have hg1p := P.g1_le_p k
      have aux : ∀ m, P.g0 k ≤ m → m ≤ P.p →
          rangeSum (p := P.p) (P.g0 k) m (fun _ =>
            T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) =
            ((m - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) := by
        intro m hle hmp; induction m with
        | zero =>
          have h0 : P.g0 k = 0 := by omega
          rw [h0, rangeSum_empty]; simp
        | succ m ih =>
          by_cases heq : P.g0 k = m + 1
          · rw [heq, rangeSum_empty]; simp
          · rw [rangeSum_step (by omega) (by omega), ih (by omega) (by omega)]
            have hsub : m + 1 - P.g0 k = (m - P.g0 k) + 1 := by omega
            rw [hsub, Rat.natCast_add]; grind
      exact aux (P.g1 k) (Nat.le_of_lt hg01) hg1p
    rwa [hconst] at h1
  have hl1NN : 0 ≤ sTight := rangeSum_nonneg fun c _ _ => rat_abs_nonneg _
  have hl1Ub : sTight ≤ (P.p : Rat) * T2.R.M_β := by
    dsimp only [sTight]; unfold rangeSum
    have h1 : finSum (fun c : Fin P.p => if P.g0 k ≤ c.val ∧ c.val < P.g1 k then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by split; exact (t2_pen_coord_bd T2 hBox c).1; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have hgwNN := P.hgWeight k; have hgwUb := T2.R.hgwHi k
  have helNN : 0 ≤ (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) :=
    Rat.mul_nonneg (by have := T2.R.hMw; grind) (ratSq_nonneg ((P.p : Rat) * T2.R.M_β))
  have hpβNN : 0 ≤ (P.p : Rat) * T2.R.M_β + 1 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMβ; grind
  have hsglNN : 0 ≤ T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) := Rat.mul_nonneg T2.R.hMw hpβNN
  unfold UnifiedProb.blockPen
  cases P.gKind k with
  | bwen => exact ⟨hcoordNN, by grind⟩
  | elitist =>
    have hsq : ratSq sTight ≤ ratSq ((P.p : Rat) * T2.R.M_β) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hl1NN, rat_abs_of_nn (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ)]
        exact hl1Ub)
    have hgw2 : P.gWeight k / 2 ≤ T2.R.M_w / 2 := by grind
    have h1 := rat_mul_le_mul_nn (by grind : 0 ≤ P.gWeight k / 2) (ratSq_nonneg sTight) hgw2 hsq
    have hnn := Rat.mul_nonneg (by grind : 0 ≤ P.gWeight k / 2) (ratSq_nonneg sTight)
    exact ⟨by grind, by grind⟩
  | groupSgl =>
    have h1 := rat_mul_le_mul_nn hgwNN hl1NN hgwUb (by grind : sTight ≤ (P.p : Rat) * T2.R.M_β + 1)
    have hnn := Rat.mul_nonneg hgwNN hl1NN
    exact ⟨by grind, by grind⟩

public theorem t2_prefix_blockPen_le_M_reg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (g : Nat) :
    let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
    0 ≤ finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sTight k) else 0) ∧
    finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sTight k) else 0) ≤
      T2.M_reg_t2 := by
  intro sTight
  have hnn : 0 ≤ finSum (fun k : Fin P.effNg =>
    if k.val < g then P.blockPen k β (sTight k) else 0) :=
    finSum_nonneg fun k => by split; exact (t2_blockPen_le_M_reg T2 hBox k).1; exact Rat.le_refl
  refine ⟨hnn, ?_⟩
  have h1 : finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sTight k) else 0) ≤
      finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) :=
    finSum_le fun k => by split; exact Rat.le_refl; exact (t2_blockPen_le_M_reg T2 hBox k).1
  have h2 : finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) ≤
      finSum (fun k : Fin P.effNg =>
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)) +
      finSum (fun _ : Fin P.effNg =>
        (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) + T2.R.M_w * ((P.p : Rat) * T2.R.M_β +
          1)) := by
    rw [← finSum_add]
    exact finSum_le fun k => (t2_blockPen_le_M_reg T2 hBox k).2
  have hszSum : finSum (fun k : Fin P.effNg => ((P.g1 k - P.g0 k : Nat) : Rat)) = (P.p : Rat) := by
    have hpart := finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun _ : Fin P.p => (1 : Rat))
    rw [finSum_const] at hpart
    have heq : ∀ k : Fin P.effNg, rangeSum (p := P.p) (P.g0 k) (P.g1 k) (fun _ => (1 : Rat)) =
        ((P.g1 k - P.g0 k : Nat) : Rat) := fun k => by
      have hg01 := P.hgPtrMono k; have hg1p := P.g1_le_p k
      have aux : ∀ m, P.g0 k ≤ m → m ≤ P.p →
          rangeSum (p := P.p) (P.g0 k) m (fun _ => (1 : Rat)) = ((m - P.g0 k : Nat) : Rat) := by
        intro m hle hmp; induction m with
        | zero =>
          have h0 : P.g0 k = 0 := by omega
          rw [h0, rangeSum_empty]; rfl
        | succ m ih =>
          by_cases heq : P.g0 k = m + 1
          · rw [heq, rangeSum_empty, Nat.sub_self]; rfl
          · rw [rangeSum_step (by omega) (by omega), ih (by omega) (by omega)]
            have hsub : m + 1 - P.g0 k = (m - P.g0 k) + 1 := by omega
            rw [hsub, Rat.natCast_add]; grind
      exact aux (P.g1 k) (Nat.le_of_lt hg01) hg1p
    have hc : finSum (fun k : Fin P.effNg => ((P.g1 k - P.g0 k : Nat) : Rat)) =
        finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun _ => (1 : Rat))) :=
      finSum_congr fun k => (heq k).symm
    rw [hc]; unfold UnifiedProb.g0 UnifiedProb.g1; rw [hpart]; grind
  have hpart1 : finSum (fun k : Fin P.effNg =>
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)) =
      T2.boxReg.M_reg := by
    have hpull : finSum (fun k : Fin P.effNg =>
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)) =
        (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) *
          finSum (fun k : Fin P.effNg => ((P.g1 k - P.g0 k : Nat) : Rat)) := by
      rw [← finSum_mul_left]; exact finSum_congr fun _ => by grind
    rw [hpull, hszSum]; unfold BwenBoxRegime.M_reg
    change _ = (P.p : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β); grind
  have heffLe : (P.effNg : Rat) ≤ (P.p : Rat) := by
    have hle : P.effNg ≤ P.p := by
      unfold UnifiedProb.effNg; have := P.hp.1; have := P.hng; split <;> omega
    exact Rat.natCast_le_natCast.mpr hle
  have hpart2 : finSum (fun _ : Fin P.effNg =>
        (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) + T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1)) ≤
      T2.M_blk_reg := by
    rw [finSum_const]; unfold Tier2DualGapRegime.M_blk_reg
    have hpβNN : 0 ≤ (P.p : Rat) * T2.R.M_β + 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMβ; grind
    have hnnB : 0 ≤ (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) +
        T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) := by
      have := Rat.mul_nonneg (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w / 2)
        (ratSq_nonneg ((P.p : Rat) * T2.R.M_β))
      have := Rat.mul_nonneg T2.R.hMw hpβNN; grind
    exact Rat.mul_le_mul_of_nonneg_right heffLe hnnB
  unfold Tier2DualGapRegime.M_reg_t2; grind

public theorem t2_l1_acc_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {l1Hi bj : BitVec 64} (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hl1Lo : rangeSum g0 j (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Ub : f64ValRat l1Hi ≤ rangeSum g0 j (fun c => (β c).abs) +
      ((j - g0 : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64)) :
    let pb := (P.p : Rat) * T2.R.M_β
    (f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64)).abs ≤ pow2Z 950 ∧
    ∀ l1New : BitVec 64,
      f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat l1New →
      f64ValRat l1New ≤ f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64) +
        4 * u64 * (f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64)).abs + 4 * eta64 →
      rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ f64ValRat l1New ∧
      f64ValRat l1New ≤ rangeSum g0 (j + 1) (fun c => (β c).abs) +
        ((j + 1 - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) := by
  intro pb
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hpb120 : pb ≤ pow2Z 120 :=
    pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
  have habsEq : f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64) = (β ⟨j, hj⟩).abs := by
    rw [f64ValRat_abs_word, hbjV]
  have hsumLe : rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ pb := by
    unfold rangeSum
    have h1 : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j + 1 then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by split; exact (t2_pen_coord_bd T2 hBox c).1; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have hstepEq : rangeSum g0 (j + 1) (fun c => (β c).abs) =
      rangeSum g0 j (fun c => (β c).abs) + (β ⟨j, hj⟩).abs := rangeSum_step hg0 hj _
  have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have h1 : 8 * (P.p : Rat) ≤ pow2Z 23 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 8)
      have h23 : (8 : Rat) * pow2Z 20 = pow2Z 23 := by
        rw [show (23 : Int) = ((3 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
      grind
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z_z (by omega : (23 : Int) + (-53) ≤ -30)
    have h3 : pow2Z (-30) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind
  have hjLeP : ((j - g0 : Nat) : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hnnPrev : 0 ≤ rangeSum g0 j (fun c => (β c).abs) := rangeSum_nonneg fun _ _ _ =>
    rat_abs_nonneg _
  have hnnSum : 0 ≤ f64ValRat l1Hi + (β ⟨j, hj⟩).abs := by have := rat_abs_nonneg (β ⟨j, hj⟩); grind
  have hsumUb : f64ValRat l1Hi + (β ⟨j, hj⟩).abs ≤ (3 / 2) * pb + 8 * (P.p : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLeP
      (by
        have := u64_pos; have := eta64_pos; have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN;
        grind :
        0 ≤ 8 * u64 * pb + 8 * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_right h8pu hpbNN
    grind
  have h8pe : 8 * (P.p : Rat) * eta64 ≤ pow2Z 120 := by
    have h1 : 8 * (P.p : Rat) ≤ pow2Z 23 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 8)
      have h23 : (8 : Rat) * pow2Z 20 = pow2Z 23 := by
        rw [show (23 : Int) = ((3 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
      grind
    exact pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) Rat.natCast_nonneg)
      (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z_z (by omega)
  have h950 : (f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64)).abs ≤ pow2Z 950 := by
    rw [habsEq, rat_abs_of_nn hnnSum]
    have h1 : (3 / 2) * pb + 8 * (P.p : Rat) * eta64 ≤ 4 * pow2Z 120 := by
      have := pow2Z_pos 120; grind
    have h4 : 4 * pow2Z 120 = pow2Z 122 := by
      rw [show (122 : Int) = ((2 : Nat) : Int) + 120 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    rw [h4] at h1
    exact Rat.le_trans (Rat.le_trans hsumUb h1) (pow2Z_le_of_le (by omega))
  refine ⟨h950, fun l1New hGe hLe => ?_⟩
  rw [habsEq] at hGe hLe; rw [rat_abs_of_nn hnnSum] at hLe
  have h4e : 4 * u64 * (8 * (P.p : Rat) * eta64) ≤ 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h8pu (Rat.le_of_lt eta64_pos)
    have heq : 4 * u64 * (8 * (P.p : Rat) * eta64) =
      4 * ((8 * (P.p : Rat) * u64) * eta64) := by grind
    have := eta64_pos; rw [heq]; grind only
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [show j + 1 - g0 = (j - g0) + 1 by omega, Rat.natCast_add]; rfl
  have h8pb : 4 * u64 * ((3 / 2) * pb) ≤ 8 * u64 * pb := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN; grind
  exact ⟨by grind, by rw [hsub, hstepEq]; grind⟩

public theorem t2_l2_acc_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {l2Hi bj : BitVec 64} (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hl2Lo : rangeSum g0 j (fun c => ratSq (β c)) ≤ f64ValRat l2Hi)
    (hl2Ub : f64ValRat l2Hi ≤
      (1 + 16 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
      16 * ((j - g0 : Nat) : Rat) * eta64) :
    (f64ValRat bj * f64ValRat bj).abs ≤ pow2Z 950 ∧
    ∀ b2 : BitVec 64,
      f64ValRat bj * f64ValRat bj ≤ f64ValRat b2 →
      f64ValRat b2 ≤ f64ValRat bj * f64ValRat bj +
        4 * u64 * (f64ValRat bj * f64ValRat bj).abs + 4 * eta64 →
      (f64ValRat l2Hi + f64ValRat b2).abs ≤ pow2Z 950 ∧
      ∀ l2New : BitVec 64,
        f64ValRat l2Hi + f64ValRat b2 ≤ f64ValRat l2New →
        f64ValRat l2New ≤ f64ValRat l2Hi + f64ValRat b2 +
          4 * u64 * (f64ValRat l2Hi + f64ValRat b2).abs + 4 * eta64 →
        rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2New ∧
        f64ValRat l2New ≤
          (1 + 16 * ((j + 1 - g0 : Nat) : Rat) * u64) * rangeSum g0 (j + 1) (fun c => ratSq (β c)) +
          16 * ((j + 1 - g0 : Nat) : Rat) * eta64 := by
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  let pb2 := ratSq ((P.p : Rat) * T2.R.M_β)
  have hpb120 : (P.p : Rat) * T2.R.M_β ≤ pow2Z 120 :=
    pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
  have hpb2_240 : pb2 ≤ pow2Z 240 := by
    dsimp only [pb2]; unfold ratSq
    exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ)
      (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ) hpb120 hpb120 (by omega)
  have hbjSq : ratSq (β ⟨j, hj⟩) ≤ pb2 := by
    have h1 := (t2_pen_coord_bd T2 hBox ⟨j, hj⟩).1
    have h2 : T2.R.M_β ≤ (P.p : Rat) * T2.R.M_β := by
      have := Rat.mul_le_mul_of_nonneg_right hp1 T2.R.hMβ; grind
    exact rat_sq_le_sq_of_abs_le
      (by rw [rat_abs_of_nn (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ)]; grind)
  have hsqEq : f64ValRat bj * f64ValRat bj = ratSq (β ⟨j, hj⟩) := by rw [hbjV]; rfl
  have hb2_950 : (f64ValRat bj * f64ValRat bj).abs ≤ pow2Z 950 := by
    rw [hsqEq, rat_abs_of_nn (ratSq_nonneg _)]
    exact Rat.le_trans hbjSq (Rat.le_trans hpb2_240 (pow2Z_le_of_le (by omega)))
  have hsumLe : rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ pb2 := by
    have h1 : rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤
        finSum (fun _ : Fin P.p => ratSq T2.R.M_β) := by
      unfold rangeSum; refine finSum_le fun c => ?_
      split
      · exact rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMβ];
          exact (t2_pen_coord_bd T2 hBox c).1)
      · exact ratSq_nonneg _
    rw [finSum_const] at h1
    have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
      unfold ratSq; have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p));
        grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hpSq (ratSq_nonneg T2.R.M_β)
    have h3 : pb2 = ratSq (P.p : Rat) * ratSq T2.R.M_β := by dsimp only [pb2]; unfold ratSq; grind
    grind
  have hstepEq : rangeSum g0 (j + 1) (fun c => ratSq (β c)) =
      rangeSum g0 j (fun c => ratSq (β c)) + ratSq (β ⟨j, hj⟩) := rangeSum_step hg0 hj _
  have h64pu : 64 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have h1 : 64 * (P.p : Rat) ≤ pow2Z 26 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 64)
      have h26 : (64 : Rat) * pow2Z 20 = pow2Z 26 := by
        rw [show (26 : Int) = ((6 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
      grind
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64) Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z_z (by omega : (26 : Int) + (-53) ≤ -27)
    have h3 : pow2Z (-27) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind
  have hjLeP : ((j - g0 : Nat) : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hnnPrev : 0 ≤ rangeSum g0 j (fun c => ratSq (β c)) := rangeSum_nonneg fun _ _ _ =>
    ratSq_nonneg _
  have hnnNext : 0 ≤ rangeSum g0 (j + 1) (fun c => ratSq (β c)) := rangeSum_nonneg fun _ _ _ =>
    ratSq_nonneg _
  refine ⟨hb2_950, fun b2 hb2Ge hb2Le => ?_⟩
  rw [hsqEq] at hb2Ge hb2Le; rw [rat_abs_of_nn (ratSq_nonneg _)] at hb2Le
  have hnnSum : 0 ≤ f64ValRat l2Hi + f64ValRat b2 := by have := ratSq_nonneg (β ⟨j, hj⟩); grind
  have hku : 16 * ((j - g0 : Nat) : Rat) * u64 ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hjLeP (Rat.le_of_lt u64_pos); grind
  have h4u : 4 * u64 ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt u64_pos); grind
  have hcomb : f64ValRat l2Hi + f64ValRat b2 ≤
      (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) * rangeSum g0 (j + 1) (fun c => ratSq (β c)) +
      (16 * ((j - g0 : Nat) : Rat) + 4) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (by
        have := u64_pos; grind : 1 + 16 * ((j - g0 : Nat) : Rat) * u64 ≤
        1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) hnnPrev
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j - g0)) (Rat.le_of_lt u64_pos); grind :
        1 + 4 * u64 ≤ 1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) (ratSq_nonneg (β ⟨j, hj⟩))
    rw [hstepEq]; grind
  have h20pe : (16 * ((j - g0 : Nat) : Rat) + 4) * eta64 ≤ pow2Z 240 := by
    have h1 : 16 * ((j - g0 : Nat) : Rat) + 4 ≤ 20 * (P.p : Rat) := by grind
    have h2 : 20 * (P.p : Rat) ≤ pow2Z 25 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 20)
      have h25 : (32 : Rat) * pow2Z 20 = pow2Z 25 := by
        rw [show (25 : Int) = ((5 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
      have := pow2Z_pos 20; grind
    exact pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := j - g0); grind)
      (Rat.le_of_lt eta64_pos) (Rat.le_trans h1 h2) eta64_le_pow2Z_z (by omega)
  have hs950 : (f64ValRat l2Hi + f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hnnSum]
    have hnnU : 0 ≤ 1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64 := by
      have := Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := j - g0); grind :
        0 ≤ 16 * ((j - g0 : Nat) : Rat) + 4) (Rat.le_of_lt u64_pos)
      grind
    have h1 : (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) *
        rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ 2 * pow2Z 240 :=
      rat_mul_le_mul_nn hnnU hnnNext (by grind : 1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64 ≤ 2)
        (Rat.le_trans hsumLe hpb2_240)
    have h242 : pow2Z 242 = 4 * pow2Z 240 := by
      rw [show (242 : Int) = ((2 : Nat) : Int) + 240 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 240
    exact Rat.le_trans (by
      grind : f64ValRat l2Hi + f64ValRat b2 ≤
      pow2Z 242) (pow2Z_le_of_le (by omega))
  refine ⟨hs950, fun l2New hGe hLe => ?_⟩
  rw [rat_abs_of_nn hnnSum] at hLe
  have hmulC : (1 + 4 * u64) * (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) ≤
      1 + 16 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    have h1 : 4 * (16 * ((j - g0 : Nat) : Rat) + 4) * u64 ≤ 8 := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
    grind
  have hmulE : (1 + 4 * u64) * ((16 * ((j - g0 : Nat) : Rat) + 4) * eta64) + 4 * eta64 ≤
      16 * (((j - g0 : Nat) : Rat) + 1) * eta64 := by
    have h1 : 4 * u64 * (16 * ((j - g0 : Nat) : Rat) + 4) ≤ 8 := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
    grind
  have hstep := Rat.mul_le_mul_of_nonneg_left hcomb (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
  have hmS := Rat.mul_le_mul_of_nonneg_right hmulC hnnNext
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [show j + 1 - g0 = (j - g0) + 1 by omega, Rat.natCast_add]; rfl
  exact ⟨by grind, by rw [hsub]; grind⟩

public theorem t2_reg_err_small {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    let Eblk : Rat := 128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
      128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
    let Ecoord : Rat := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
    0 ≤ Eblk ∧ 0 ≤ Ecoord ∧
    (P.p : Rat) * Ecoord + (P.p : Rat) * Eblk ≤
      (1 / 2) * (T2.M_reg_t2 + 1) := by
  intro Eblk Ecoord
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hEb0 : 0 ≤ Eblk := by
    dsimp only [Eblk]
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p); grind :
      0 ≤ 128 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ T2.M_reg_t2 + 1)
    have h2 := Rat.mul_nonneg (by
      have := T2.R.hMw; have := T2.R.hMβ; grind :
      0 ≤ 128 * (T2.R.M_w + T2.R.M_β + 1)) (Rat.le_of_lt eta64_pos)
    grind
  have hEc0 : 0 ≤ Ecoord := by
    dsimp only [Ecoord]
    have h1 :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      48) (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ T2.M_reg_t2 + 1)
    have h2 := Rat.mul_nonneg (by
      have := T2.R.hMρ;
      grind : 0 ≤ 32 * (T2.R.M_ρ + 1)) (Rat.le_of_lt eta64_pos)
    grind
  refine ⟨hEb0, hEc0, ?_⟩
  have hp1 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
    have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    exact pow2Z_sum_le_z (k := 20) (c := 21) hp20 h1 (by omega) (by omega) (by omega)
  have h256p2u : 256 * (P.p : Rat) * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
    have hsq := pow2Z_mul_le_z Rat.natCast_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind)
      hp20 hp1 (by omega : (20 : Int) + 21 ≤ 41)
    have h256 : 256 * ((P.p : Rat) * ((P.p : Rat) + 1)) ≤ pow2Z 49 := by
      have := Rat.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Rat) ≤ 256)
      have h49 : (256 : Rat) * pow2Z 41 = pow2Z 49 := by
        rw [show (49 : Int) = ((8 : Nat) : Int) + 41 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
      grind
    have h2 := pow2Z_mul_le_z
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
            (by have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ (P.p : Rat) + 1); grind)
      (Rat.le_of_lt u64_pos) h256 u64_le_pow2Z_z (by omega : (49 : Int) + (-53) ≤ -4)
    have h3 : pow2Z (-4) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind
  have h176 : (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1)) * u64 ≤ 1 / 4 := by
    have h1 : 48 * (P.p : Rat) ≤ 128 * (P.p : Rat) * ((P.p : Rat) + 1) := by
      have hp1' : (1 : Rat) ≤ (P.p : Rat) + 1 := by have := Rat.natCast_nonneg (a := P.p); grind
      have := Rat.mul_le_mul_of_nonneg_left hp1' (Rat.natCast_nonneg (a := P.p)); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos); grind
  have hetaBd : (P.p : Rat) * (32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1)) * eta64 ≤
    1 / 4 := by
    have hM : T2.R.M_ρ + T2.R.M_w + T2.R.M_β + 2 ≤ pow2Z 103 := by
      have h2 : (2 : Rat) ≤ pow2Z 100 := by
        rw [show (2 : Rat) = pow2Z ((1 : Nat) : Int) by rw [pow2Z_nat_eq 1]; rfl]
        exact pow2Z_le_of_le (by omega)
      have s1 := pow2Z_sum_le_z (k := 100) (c :=
        101) T2.R.hNoOverflow.2.2.2.2.1 T2.R.hNoOverflow.2.2.2.2.2.1
        (by omega) (by omega) (by omega)
      have s2 := pow2Z_sum_le_z (k := 100) (c :=
        101) T2.R.hNoOverflow.2.2.1 h2 (by omega) (by omega) (by omega)
      have s3 := pow2Z_sum_le_z (k := 101) (c := 102) s1 s2 (by omega) (by omega) (by omega)
      exact Rat.le_trans (by grind) (Rat.le_trans s3 (pow2Z_le_of_le (by omega)))
    have h128 : 32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) ≤ pow2Z 111 := by
      have hnn := T2.R.hMρ; have hnn2 := T2.R.hMw; have hnn3 := T2.R.hMβ
      have h1 : 32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) ≤
          128 * (T2.R.M_ρ + T2.R.M_w + T2.R.M_β + 2) := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left hM (by decide : (0 : Rat) ≤ 128)
      have h110 : (128 : Rat) * pow2Z 103 = pow2Z 110 := by
        rw [show (110 : Int) = ((7 : Nat) : Int) + 103 by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
      exact Rat.le_trans (Rat.le_trans h1 (h110 ▸ h2)) (pow2Z_le_of_le (by omega))
    have hpm := pow2Z_mul_le_z Rat.natCast_nonneg
      (by have := T2.R.hMρ; have := T2.R.hMw; have := T2.R.hMβ; grind)
      hp20 h128 (by omega : (20 : Int) + 111 ≤ 131)
    have hfe := pow2Z_mul_le_z
      (Rat.mul_nonneg Rat.natCast_nonneg (by
        have := T2.R.hMρ; have := T2.R.hMw; have := T2.R.hMβ;
        grind))
      (Rat.le_of_lt eta64_pos) hpm eta64_le_pow2Z_z (by omega : (131 : Int) + (-1075) ≤ -944)
    have hq : pow2Z (-944) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind
  have hmU := Rat.mul_le_mul_of_nonneg_right h176 (by grind : 0 ≤ T2.M_reg_t2 + 1)
  dsimp only [Eblk, Ecoord]; grind

public theorem t2_elitist_blk_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (gF : Fin P.effNg)
    (_hkind : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {gwBit l1Hi regC : BitVec 64}
    (hgwV : f64ValRat gwBit = P.gWeight gF)
    (hregNN : 0 ≤ f64ValRat regC)
    (hregUb : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hl1Lo : rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Ub : f64ValRat l1Hi ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64)) :
    let L1 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)
    let blk := (P.gWeight gF / 2) * ratSq L1
    (f64ValRat l1Hi * f64ValRat l1Hi).abs ≤ pow2Z 950 ∧
    ∀ l1Sq : BitVec 64,
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq →
      f64ValRat l1Sq ≤ f64ValRat l1Hi * f64ValRat l1Hi +
        4 * u64 * (f64ValRat l1Hi * f64ValRat l1Hi).abs + 4 * eta64 →
      (f64ValRat gwBit * f64ValRat l1Sq).abs ≤ pow2Z 950 ∧
      ∀ gwL1 : BitVec 64,
        f64ValRat gwBit * f64ValRat l1Sq ≤ f64ValRat gwL1 →
        f64ValRat gwL1 ≤ f64ValRat gwBit * f64ValRat l1Sq +
          4 * u64 * (f64ValRat gwBit * f64ValRat l1Sq).abs + 4 * eta64 →
        ((1 / 2 : Rat) * f64ValRat gwL1).abs ≤ pow2Z 950 ∧
        ∀ halfGw : BitVec 64,
          (1 / 2 : Rat) * f64ValRat gwL1 ≤ f64ValRat halfGw →
          f64ValRat halfGw ≤ (1 / 2 : Rat) * f64ValRat gwL1 +
            4 * u64 * ((1 / 2 : Rat) * f64ValRat gwL1).abs + 4 * eta64 →
          (f64ValRat regC + f64ValRat halfGw).abs ≤ pow2Z 950 ∧
          ∀ regAfter : BitVec 64,
            f64ValRat regC + f64ValRat halfGw ≤ f64ValRat regAfter →
            f64ValRat regAfter ≤ f64ValRat regC + f64ValRat halfGw +
              4 * u64 * (f64ValRat regC + f64ValRat halfGw).abs + 4 * eta64 →
            f64ValRat regC + blk ≤ f64ValRat regAfter ∧
            f64ValRat regAfter ≤ f64ValRat regC + blk +
              128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
              128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
  intro L1 blk
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hL1nn : 0 ≤ L1 := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
  have hL1ub : L1 ≤ (P.p : Rat) * T2.R.M_β := by
    dsimp only [L1]; unfold rangeSum
    have h1 : finSum (fun c : Fin P.p =>
      if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by split; exact (t2_pen_coord_bd T2 hBox c).1; exact T2.R.hMβ
    rwa [finSum_const] at h1
  let pb := (P.p : Rat) * T2.R.M_β
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 :=
    pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (by have := P.g1_le_p gF; omega)
  have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 / 8 := by
    have h1 : 8 * (P.p : Rat) ≤ pow2Z 23 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 8)
      have h23 : (8 : Rat) * pow2Z 20 = pow2Z 23 := by
        rw [show (23 : Int) = ((3 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
      grind
    have h2 := pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z_z (by omega : (23 : Int) + (-53) ≤ -30)
    have h3 : pow2Z (-30) ≤ 1 / 8 := by
      rw [show (1 : Rat) / 8 = pow2Z (-3) by
        rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind
  have hMreg_ge_blk : (T2.R.M_w / 2) * ratSq pb + T2.R.M_w * (pb + 1) ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 Tier2DualGapRegime.M_blk_reg
    have hbr := T2.boxReg.M_reg_nonneg
    have h1 := Rat.mul_nonneg (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w / 2) (ratSq_nonneg pb)
    have h2 := Rat.mul_nonneg T2.R.hMw (by grind : 0 ≤ pb + 1)
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 (by
      grind :
      0 ≤ (T2.R.M_w / 2) * ratSq pb + T2.R.M_w * (pb + 1))
    dsimp only [pb] at *; grind
  have hblkLeMreg : blk ≤ T2.M_reg_t2 := by
    have hsq : ratSq L1 ≤ ratSq pb :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hL1nn, rat_abs_of_nn hpbNN]; exact hL1ub)
    have hgw2 : P.gWeight gF / 2 ≤ T2.R.M_w / 2 := by grind
    have hm := rat_mul_le_mul_nn (by grind : 0 ≤ P.gWeight gF / 2) (ratSq_nonneg L1) hgw2 hsq
    have := Rat.mul_nonneg T2.R.hMw (by grind : 0 ≤ pb + 1); grind
  let δl1 := (P.p : Rat) * (8 * u64 * pb + 8 * eta64)
  have hδl1NN : 0 ≤ δl1 := Rat.mul_nonneg Rat.natCast_nonneg
    (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN; have := eta64_pos; grind)
  have hl1Diff : f64ValRat l1Hi ≤ L1 + δl1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hszLeP
      (by
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN; have := eta64_pos; grind :
        0 ≤ 8 * u64 * pb + 8 * eta64)
    grind
  have h8pe : 8 * (P.p : Rat) * eta64 ≤ pow2Z (-1000) := by
    have h1 : 8 * (P.p : Rat) ≤ pow2Z 23 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 8)
      have h23 : (8 : Rat) * pow2Z 20 = pow2Z 23 := by
        rw [show (23 : Int) = ((3 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
      grind
    exact pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) Rat.natCast_nonneg)
      (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z_z (by omega)
  have h1000_le1 : pow2Z (-1000) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have hδl1Ub : δl1 ≤ pb / 8 + 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h8pu hpbNN; dsimp only [δl1]; grind
  have hl1Le122 : f64ValRat l1Hi ≤ pow2Z 122 := by
    have h1 : (1 : Rat) ≤ pow2Z 120 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h122 : pow2Z 122 = 4 * pow2Z 120 := by
      rw [show (122 : Int) = ((2 : Nat) : Int) + 120 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 120; grind
  have hl1Sq950 : (f64ValRat l1Hi * f64ValRat l1Hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.mul_nonneg (by grind) (by grind))]
    exact Rat.le_trans (pow2Z_mul_le_z (by grind) (by grind) hl1Le122 hl1Le122
      (by omega : (122 : Int) + 122 ≤ 244))
      (pow2Z_le_of_le (by omega))
  -- Key tiny-eta absorption: `64 * M_w * (pb + 1) * p * eta64 ≤ u64`!
  have hTinyEta : 64 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 ≤ u64 := by
    have hpb1 : pb + 1 ≤ pow2Z 121 := by
      have h1 : (1 : Rat) ≤ pow2Z 120 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      exact pow2Z_sum_le_z (k := 120) (c := 121) hpb120 h1 (by omega) (by omega) (by omega)
    have hm1 := pow2Z_mul_le_z T2.R.hMw (by grind : 0 ≤ pb + 1) T2.R.hNoOverflow.2.2.2.2.2.1 hpb1
      (by omega : (100 : Int) + 121 ≤ 221)
    have hm2 := pow2Z_mul_le_z (Rat.mul_nonneg T2.R.hMw (by grind)) Rat.natCast_nonneg hm1 hp20
      (by omega : (221 : Int) + 20 ≤ 241)
    have h64 : 64 * (T2.R.M_w * (pb + 1) * (P.p : Rat)) ≤ pow2Z 247 := by
      have := Rat.mul_le_mul_of_nonneg_left hm2 (by decide : (0 : Rat) ≤ 64)
      have h247 : (64 : Rat) * pow2Z 241 = pow2Z 247 := by
        rw [show (247 : Int) = ((6 : Nat) : Int) + 241 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
      grind
    have hfe := pow2Z_mul_le_z
      (by
        have :=
        Rat.mul_nonneg (Rat.mul_nonneg T2.R.hMw (by grind : 0 ≤ pb + 1)) (Rat.natCast_nonneg (a :=
        P.p)); grind)
      (Rat.le_of_lt eta64_pos) h64 eta64_le_pow2Z_z (by omega : (247 : Int) + (-1075) ≤ -828)
    unfold u64; have hle := pow2Z_le_of_le (show (-828 : Int) ≤ -53 by omega); grind
  have hgwHalfDiff : (P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi) ≤
      blk + 40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have hsq1 : f64ValRat l1Hi * f64ValRat l1Hi ≤ ratSq (L1 + δl1) := by
      unfold ratSq; exact rat_mul_le_mul_nn (by grind) (by grind) hl1Diff hl1Diff
    have hexp : ratSq (L1 + δl1) = ratSq L1 + (2 * L1 + δl1) * δl1 := by unfold ratSq; grind
    have hfac : 2 * L1 + δl1 ≤ 3 * pb + 1 := by grind
    have hprod :=
      rat_mul_le_mul_nn (by grind : 0 ≤ 2 * L1 + δl1) hδl1NN hfac (Rat.le_refl : δl1 ≤ δl1)
    have hdist : (3 * pb + 1) * δl1 =
        24 * (P.p : Rat) * u64 * ratSq pb + 8 * (P.p : Rat) * u64 * pb +
        8 * (3 * pb + 1) * (P.p : Rat) * eta64 := by dsimp only [δl1]; unfold ratSq; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hsq1 (by
      grind :
      ratSq (L1 + δl1) ≤ ratSq L1 + 24 * (P.p : Rat) * u64 * ratSq pb +
        8 * (P.p : Rat) * u64 * pb + 8 * (3 * pb + 1) * (P.p : Rat) * eta64))
      (by grind : 0 ≤ P.gWeight gF / 2)
    have h24puNN : 0 ≤ 24 * (P.p : Rat) * u64 :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        24) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)
    have h4puNN : 0 ≤ 4 * (P.p : Rat) * u64 :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        4) Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)
    have htA : (P.gWeight gF / 2) * (24 * (P.p : Rat) * u64 * ratSq pb) ≤
        24 * (P.p : Rat) * u64 * T2.M_reg_t2 := by
      have h1 : (P.gWeight gF / 2) * ratSq pb ≤ T2.M_reg_t2 := by
        have hA :=
          Rat.mul_le_mul_of_nonneg_right (by
          grind : P.gWeight gF / 2 ≤
          T2.R.M_w / 2) (ratSq_nonneg pb)
        have hB := Rat.mul_nonneg T2.R.hMw (by grind : 0 ≤ pb + 1)
        exact Rat.le_trans hA (by grind only)
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 h24puNN
      have heq : (P.gWeight gF / 2) * (24 * (P.p : Rat) * u64 * ratSq pb) =
          (24 * (P.p : Rat) * u64) * ((P.gWeight gF / 2) * ratSq pb) := by grind
      rw [heq]; exact h2
    have htB : (P.gWeight gF / 2) * (8 * (P.p : Rat) * u64 * pb) ≤
        4 * (P.p : Rat) * u64 * T2.M_reg_t2 := by
      have h1 : P.gWeight gF * pb ≤ T2.M_reg_t2 := by
        have hA := rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hpbNN hgwUb (by grind : pb ≤ pb + 1)
        have hB := Rat.mul_nonneg (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w / 2) (ratSq_nonneg pb)
        exact Rat.le_trans hA (by grind only)
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 h4puNN
      have heq : (P.gWeight gF / 2) * (8 * (P.p : Rat) * u64 * pb) =
          (4 * (P.p : Rat) * u64) * (P.gWeight gF * pb) := by grind
      rw [heq]; exact h2
    have htC : (P.gWeight gF / 2) * (8 * (3 * pb + 1) * (P.p : Rat) * eta64) ≤ u64 := by
      have h1 : (P.gWeight gF / 2) * (8 * (3 * pb + 1) * (P.p : Rat) * eta64) ≤
          12 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 := by
        have h3 : 3 * pb + 1 ≤ 3 * (pb + 1) := by grind
        have h4 := rat_mul_le_mul_nn (by grind : 0 ≤ P.gWeight gF / 2) (by grind : 0 ≤ 3 * pb + 1)
          (by grind : P.gWeight gF / 2 ≤ T2.R.M_w / 2) h3
        have h5 := Rat.mul_le_mul_of_nonneg_right h4
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) (Rat.natCast_nonneg (a :=
            P.p)))
            (Rat.le_of_lt eta64_pos))
        grind
      have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg T2.R.hMw (by grind : 0 ≤ pb + 1))
        (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt eta64_pos)
      exact Rat.le_trans h1 (by grind only : 12 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 ≤ u64)
    have hnnU := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.M_reg_t2 + 1)
    have hnnPU := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hnnU
    have h28 : 24 * (P.p : Rat) * u64 * T2.M_reg_t2 + 4 * (P.p : Rat) * u64 * T2.M_reg_t2 + u64 ≤
        40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
      have hA : (P.p : Rat) * u64 * T2.M_reg_t2 ≤ (P.p : Rat) * u64 * (T2.M_reg_t2 + 1) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.le_of_lt u64_pos))
      have hB : u64 ≤ u64 * (T2.M_reg_t2 + 1) := by
        have :=
          Rat.mul_le_mul_of_nonneg_left (by
          grind : (1 : Rat) ≤ T2.M_reg_t2 +
          1) (Rat.le_of_lt u64_pos); grind
      grind only
    have hdist2 : (P.gWeight gF / 2) * (ratSq L1 + 24 * (P.p : Rat) * u64 * ratSq pb +
        8 * (P.p : Rat) * u64 * pb + 8 * (3 * pb + 1) * (P.p : Rat) * eta64) =
        blk + (P.gWeight gF / 2) * (24 * (P.p : Rat) * u64 * ratSq pb) +
        (P.gWeight gF / 2) * (8 * (P.p : Rat) * u64 * pb) +
        (P.gWeight gF / 2) * (8 * (3 * pb + 1) * (P.p : Rat) * eta64) := by dsimp only [blk]; grind
    rw [hdist2] at hm1
    exact Rat.le_trans hm1 (by grind only)
  refine ⟨hl1Sq950, fun l1Sq hl1SqGe hl1SqLe => ?_⟩
  rw [rat_abs_of_nn (Rat.mul_nonneg (by grind) (by grind))] at hl1SqLe
  have hl1SqNN : 0 ≤ f64ValRat l1Sq := by
    have := Rat.mul_nonneg (by grind : 0 ≤ f64ValRat l1Hi) (by grind : 0 ≤ f64ValRat l1Hi); grind
  have hl1Sq246 : f64ValRat l1Sq ≤ pow2Z 246 := by
    have h1 :=
      pow2Z_mul_le_z (by grind) (by grind) hl1Le122 hl1Le122 (by omega : (122 : Int) + 122 ≤ 244)
    have h2 : 4 * u64 ≤ 1 := by
      have := u64_le_half_z;
      have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt u64_pos); grind
    have h3 : 4 * eta64 ≤ pow2Z 244 := by
      unfold eta64; have h := pow2Z_le_of_le (show (-1073 : Int) ≤ 244 by omega)
      have h4 : 4 * pow2Z (-1075) = pow2Z (-1073) := by
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      grind
    have hm :=
      Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg (by
      grind : 0 ≤
      f64ValRat l1Hi) (by grind : 0 ≤ f64ValRat l1Hi))
    have h246 : pow2Z 246 = 4 * pow2Z 244 := by
      rw [show (246 : Int) = ((2 : Nat) : Int) + 244 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 244; grind
  have hgwL1_950 : (f64ValRat gwBit * f64ValRat l1Sq).abs ≤ pow2Z 950 := by
    rw [hgwV, rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hl1SqNN)]
    have hm :=
      pow2Z_mul_le_z (Rat.le_of_lt hgwPos) hl1SqNN (Rat.le_trans hgwUb T2.R.hNoOverflow.2.2.2.2.2.1)
      hl1Sq246 (by omega : (100 : Int) + 246 ≤ 346)
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  refine ⟨hgwL1_950, fun gwL1 hgwL1Ge hgwL1Le => ?_⟩
  rw [hgwV] at hgwL1Ge hgwL1Le
  rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hl1SqNN)] at hgwL1Le
  have hgwL1NN : 0 ≤ f64ValRat gwL1 :=
    Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hl1SqNN) hgwL1Ge
  have hhalf950 : ((1 / 2 : Rat) * f64ValRat gwL1).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (by grind)]
    have h1 := pow2Z_mul_le_z (Rat.le_of_lt hgwPos) hl1SqNN
      (Rat.le_trans hgwUb T2.R.hNoOverflow.2.2.2.2.2.1) hl1Sq246 (by
        omega : (100 : Int) + 246 ≤
        346)
    have h2 : 4 * u64 ≤ 1 := by
      have := u64_le_half_z;
      have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt u64_pos); grind
    have h3 : 4 * eta64 ≤ pow2Z 346 := by
      unfold eta64; have h4 : 4 * pow2Z (-1075) = pow2Z (-1073) := by
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      have h := pow2Z_le_of_le (show (-1073 : Int) ≤ 346 by omega); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hl1SqNN)
    have h348 : pow2Z 348 = 4 * pow2Z 346 := by
      rw [show (348 : Int) = ((2 : Nat) : Int) + 346 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have hle := pow2Z_le_of_le (show (348 : Int) ≤ 950 by omega)
    have := pow2Z_pos 346; grind
  refine ⟨hhalf950, fun halfGw hhalfGe hhalfLe => ?_⟩
  rw [rat_abs_of_nn (by grind : 0 ≤ (1 / 2 : Rat) * f64ValRat gwL1)] at hhalfLe
  -- Bound `halfGw ≤ blk + 64 * (p + 1) * u64 * (M_reg_t2 + 1) + 16 * (M_w + 1) * eta64`
  have h4u18 : 4 * u64 ≤ 1 / 8 := by
    have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt u64_pos); grind
  have hhalfUb : f64ValRat halfGw ≤
      blk + 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 := by
    have h1 : (P.gWeight gF / 2) * f64ValRat l1Sq ≤
        (1 + 4 * u64) * ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) +
        2 * T2.R.M_w * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hl1SqLe (by grind : 0 ≤ P.gWeight gF / 2)
      have hme := Rat.mul_le_mul_of_nonneg_right (by grind : P.gWeight gF / 2 ≤ T2.R.M_w / 2)
        (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
      grind
    have h2 : (1 / 2 : Rat) * f64ValRat gwL1 ≤
        (1 + 4 * u64) * ((P.gWeight gF / 2) * f64ValRat l1Sq) + 2 * eta64 := by grind
    have h12 : (1 + 4 * u64) * (1 + 4 * u64) ≤ 1 + 9 * u64 := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : 16 * u64 ≤ 1) (Rat.le_of_lt u64_pos); grind
    have h123 : (1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64)) ≤ 1 + 16 * u64 := by
      have hA := Rat.mul_le_mul_of_nonneg_left h12 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
      have hB := Rat.mul_le_mul_of_nonneg_right (by grind : 36 * u64 ≤ 3) (Rat.le_of_lt u64_pos)
      grind
    have hbaseUb : (P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi) ≤
        blk + 40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := hgwHalfDiff
    have hbaseM : (P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi) ≤
        (5 / 4) * (T2.M_reg_t2 + 1) := by
      have h40 : 40 * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
        have h1' : (P.p : Rat) + 1 ≤ 2 * (P.p : Rat) := by grind
        have h2' := Rat.mul_le_mul_of_nonneg_left h1' (by decide : (0 : Rat) ≤ 40)
        have h3' : 80 * (P.p : Rat) * u64 ≤ 1 / 4 := by
          have h80 : 80 * (P.p : Rat) ≤ pow2Z 27 := by
            have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 80)
            have h27 : (128 : Rat) * pow2Z 20 = pow2Z 27 := by
              rw [show (27 : Int) = ((7 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 7];
                grind
            have := pow2Z_pos 20; grind
          have h2'' := pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.p); grind)
            (Rat.le_of_lt u64_pos) h80 u64_le_pow2Z_z (by omega : (27 : Int) + (-53) ≤ -26)
          have h3'' : pow2Z (-26) ≤ 1 / 4 := by
            rw [show (1 : Rat) / 4 = pow2Z (-2) by
              rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)];
                grind]
            exact pow2Z_le_of_le (by omega)
          grind
        have := Rat.mul_le_mul_of_nonneg_right h2' (Rat.le_of_lt u64_pos); grind
      have := Rat.mul_le_mul_of_nonneg_right h40 (by grind : 0 ≤ T2.M_reg_t2 + 1); grind
    have hnnBase : 0 ≤ (P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi) :=
      Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))
    have hstep1 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hstep2 := Rat.mul_le_mul_of_nonneg_left (by
      grind : (1 / 2 : Rat) * f64ValRat gwL1 ≤
      (1 + 4 * u64) * ((1 + 4 * u64) * ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) +
        2 * T2.R.M_w * eta64) + 2 * eta64) (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hmul3 := Rat.mul_le_mul_of_nonneg_right h123 hnnBase
    have h16u := Rat.mul_le_mul_of_nonneg_left hbaseM (by have := u64_pos; grind : 0 ≤ 16 * u64)
    have he1 : (1 + 4 * u64) * ((1 + 4 * u64) * (2 * T2.R.M_w * eta64) + 2 * eta64) + 4 * eta64 ≤
        16 * (T2.R.M_w + 1) * eta64 := by
      have hA := Rat.mul_le_mul_of_nonneg_right (by grind : (1 + 4 * u64) * (1 + 4 * u64) ≤ 2)
        (Rat.mul_nonneg (by have := T2.R.hMw; grind : 0 ≤ 2 * T2.R.M_w) (Rat.le_of_lt eta64_pos))
      have hB := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * u64 ≤ 2) (by
        have := eta64_pos;
        grind : 0 ≤ 2 * eta64)
      have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
    have h16p : 20 * u64 * (T2.M_reg_t2 + 1) ≤ 24 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 +
      1) := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.M_reg_t2 + 1)
      have := Rat.mul_le_mul_of_nonneg_right (by grind : (20 : Rat) ≤ 24 * ((P.p : Rat) + 1)) this
      grind
    grind
  have hsmall := t2_reg_err_small T2
  have hhalf_le : f64ValRat halfGw ≤ blk + (1 / 2) * (T2.M_reg_t2 + 1) := by
    have h1 : 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 ≤
        128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β +
          1) * eta64 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p); grind :
        0 ≤ (P.p : Rat) + 1) (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ T2.M_reg_t2 + 1)
      have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 hsmall.1
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hsmall.2.1; grind only
  have hge1 : blk ≤ f64ValRat halfGw := by
    have h1 : ratSq L1 ≤ f64ValRat l1Hi * f64ValRat l1Hi := by
      unfold ratSq; exact rat_mul_le_mul_nn hL1nn hL1nn hl1Lo hl1Lo
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 hl1SqGe) (Rat.le_of_lt hgwPos)
    grind only
  have hsumNN : 0 ≤ f64ValRat regC + f64ValRat halfGw := by
    have hblkNN : 0 ≤ blk := Rat.mul_nonneg (by grind) (ratSq_nonneg _)
    grind only
  have hsumUb : f64ValRat regC + f64ValRat halfGw ≤ 3 * (T2.M_reg_t2 + 1) := by grind only
  have hsum950 : (f64ValRat regC + f64ValRat halfGw).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 363 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h366 : pow2Z 366 = 8 * pow2Z 363 := by
      rw [show (366 : Int) = ((3 : Nat) : Int) + 363 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    exact Rat.le_trans hsumUb (Rat.le_trans (by
      grind only : 3 * (T2.M_reg_t2 + 1) ≤
      pow2Z 366) (pow2Z_le_of_le (by omega)))
  refine ⟨hsum950, fun regAfter hGe hLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hLe
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h12p : 12 * u64 * (T2.M_reg_t2 + 1) ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.M_reg_t2 + 1)
    have := Rat.mul_le_mul_of_nonneg_right (by grind : (12 : Rat) ≤ 64 * ((P.p : Rat) + 1)) this;
      grind only
  have hetaM : 16 * (T2.R.M_w + 1) * eta64 + 4 * eta64 ≤ 128 * (T2.R.M_w + T2.R.M_β +
    1) * eta64 := by
    have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind only
  exact ⟨by grind only, by grind only⟩

private theorem t2_sgl_gwSq_of_s0 {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {sqBit gwSq : BitVec 64} {s0 : Rat}
    (h16pu : 16 * (P.p : Rat) * u64 ≤ 1 / 4)
    (hgwPb : P.gWeight gF * ((P.p : Rat) * T2.R.M_β) ≤ T2.M_reg_t2)
    (hgwTiny : 4 * T2.R.M_w * pow2Z (-500) ≤ u64)
    (hsqS : f64ValRat sqBit ≤ s0 + 20 * ((P.p : Rat) + 1) * u64 * ((P.p : Rat) * T2.R.M_β) +
      2 * pow2Z (-500) + 8 * eta64)
    (hs0Pb : s0 ≤ (P.p : Rat) * T2.R.M_β)
    (hgwSqLe : f64ValRat gwSq ≤ P.gWeight gF * f64ValRat sqBit +
      4 * u64 * (P.gWeight gF * f64ValRat sqBit) + 4 * eta64) :
    f64ValRat gwSq ≤ P.gWeight gF * s0 +
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 := by
  have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  let pb := (P.p : Rat) * T2.R.M_β
  have hm1 := Rat.mul_le_mul_of_nonneg_left hsqS (Rat.le_of_lt hgwPos)
  have h4u : 4 * u64 ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt u64_pos); grind only
  have hgwS0 : P.gWeight gF * s0 ≤ T2.M_reg_t2 := by
    have := Rat.mul_le_mul_of_nonneg_left hs0Pb (Rat.le_of_lt hgwPos); grind only
  have h20puNN : 0 ≤ 20 * ((P.p : Rat) + 1) * u64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 20)
      (by have := Rat.natCast_nonneg (a := P.p); grind)) (Rat.le_of_lt u64_pos)
  have ht1 : P.gWeight gF * (20 * ((P.p : Rat) + 1) * u64 * pb) ≤
      20 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have h1 :=
      Rat.mul_le_mul_of_nonneg_left (by grind only : P.gWeight gF * pb ≤ T2.M_reg_t2 + 1) h20puNN
    have heq : P.gWeight gF * (20 * ((P.p : Rat) + 1) * u64 * pb) =
        (20 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF * pb) := by grind
    rw [heq]; exact h1
  have ht2 : P.gWeight gF * (2 * pow2Z (-500)) ≤ u64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hgwUb (Rat.le_of_lt (pow2Z_pos (-500)))
    have h2 := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt (pow2Z_pos (-500)))
    have heq : P.gWeight gF * (2 * pow2Z (-500)) = 2 * (P.gWeight gF * pow2Z (-500)) := by grind
    rw [heq]; grind only
  have ht3 : P.gWeight gF * (8 * eta64) ≤ 8 * T2.R.M_w * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hgwUb (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
    have heq : P.gWeight gF * (8 * eta64) = P.gWeight gF * (8 * eta64) := rfl
    have heq2 : T2.R.M_w * (8 * eta64) = 8 * T2.R.M_w * eta64 := by grind
    rw [heq2] at h1; exact h1
  have hu1 : u64 ≤ ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have h1 : (1 : Rat) ≤ ((P.p : Rat) + 1) * (T2.M_reg_t2 + 1) := by
      have := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ (P.p : Rat) + 1)
        (by grind : 0 ≤ T2.M_reg_t2 + 1)
      grind only
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
    have heq : ((P.p : Rat) + 1) * (T2.M_reg_t2 + 1) * u64 =
      ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by grind
    rw [heq] at h2; grind only
  have hdist : P.gWeight gF * (s0 + 20 * ((P.p : Rat) + 1) * u64 * pb + 2 * pow2Z (-500) +
    8 * eta64) =
      P.gWeight gF * s0 + P.gWeight gF * (20 * ((P.p : Rat) + 1) * u64 * pb) +
      P.gWeight gF * (2 * pow2Z (-500)) + P.gWeight gF * (8 * eta64) := by grind
  rw [hdist] at hm1
  have hgwSqRaw : P.gWeight gF * f64ValRat sqBit ≤
      P.gWeight gF * s0 + 21 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        8 * T2.R.M_w * eta64 := by grind only
  have hgwRawM : P.gWeight gF * f64ValRat sqBit ≤ 2 * (T2.M_reg_t2 + 1) + 8 * T2.R.M_w * eta64 := by
    have h1 : (P.p : Rat) + 1 ≤ 2 * (P.p : Rat) := by grind only
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
    have h21 : 21 * ((P.p : Rat) + 1) * u64 ≤ 1 := by
      have h3 := Rat.mul_le_mul_of_nonneg_left h16pu (by decide : (0 : Rat) ≤ 3); grind only
    have h4 := Rat.mul_le_mul_of_nonneg_right h21 (by grind : 0 ≤ T2.M_reg_t2 + 1)
    grind only
  have h4raw := Rat.mul_le_mul_of_nonneg_left hgwRawM (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4e : 4 * u64 * (8 * T2.R.M_w * eta64) ≤ 4 * T2.R.M_w * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right h4u (Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos))
    have heq : 4 * u64 * (8 * T2.R.M_w * eta64) = 8 * ((4 * u64) * (T2.R.M_w * eta64)) := by grind
    have hnn := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
    rw [heq]; grind only
  have h8p : 8 * u64 * (T2.M_reg_t2 + 1) ≤ 43 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have h0 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.M_reg_t2 + 1)
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : (8 : Rat) ≤ 43 * ((P.p : Rat) + 1)) h0
    have heq : 43 * ((P.p : Rat) + 1) * (u64 * (T2.M_reg_t2 + 1)) =
        43 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by grind
    rw [heq] at h1; grind only
  have hdist4 : 4 * u64 * (2 * (T2.M_reg_t2 + 1) + 8 * T2.R.M_w * eta64) =
      8 * u64 * (T2.M_reg_t2 + 1) + 4 * u64 * (8 * T2.R.M_w * eta64) := by grind
  rw [hdist4] at h4raw
  have hnnE := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
  have hePos := eta64_pos
  grind only

public theorem t2_sgl_blk_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (gF : Fin P.effNg)
    (_hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {gwBit l2Hi regC : BitVec 64}
    (hgwV : f64ValRat gwBit = P.gWeight gF)
    (hregNN : 0 ≤ f64ValRat regC)
    (hregUb : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hl2Lo : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ f64ValRat l2Hi)
    (hl2Ub : f64ValRat l2Hi ≤
      (1 + 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) +
      16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64) :
    0 ≤ f64ValRat l2Hi ∧ f64ValRat l2Hi ≤ pow2Z 900 ∧
    ∀ sqBit : BitVec 64,
      0 ≤ f64ValRat sqBit →
      f64ValRat l2Hi ≤ ratSq (f64ValRat sqBit) →
      (∀ B : Rat,
        0 ≤ B → f64ValRat l2Hi ≤ ratSq B → f64ValRat sqBit ≤ (1 + 8 * u64) * B + 8 * eta64) →
      (f64ValRat gwBit * f64ValRat sqBit).abs ≤ pow2Z 950 ∧
      ∀ gwSq : BitVec 64,
        f64ValRat gwBit * f64ValRat sqBit ≤ f64ValRat gwSq →
        f64ValRat gwSq ≤ f64ValRat gwBit * f64ValRat sqBit +
          4 * u64 * (f64ValRat gwBit * f64ValRat sqBit).abs + 4 * eta64 →
        (f64ValRat regC + f64ValRat gwSq).abs ≤ pow2Z 950 ∧
        ∀ regAfter : BitVec 64,
          f64ValRat regC + f64ValRat gwSq ≤ f64ValRat regAfter →
          f64ValRat regAfter ≤ f64ValRat regC + f64ValRat gwSq +
            4 * u64 * (f64ValRat regC + f64ValRat gwSq).abs + 4 * eta64 →
          (0 ≤ f64ValRat sqBit ∧
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq (f64ValRat sqBit) ∧
            f64ValRat regC + P.gWeight gF * f64ValRat sqBit ≤ f64ValRat regAfter) ∧
          (∀ s' : Rat, 0 ≤ s' →
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s' →
            f64ValRat regAfter ≤ f64ValRat regC + P.gWeight gF * s' +
              128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
              128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) := by
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  let pb := (P.p : Rat) * T2.R.M_β
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 :=
    pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
  have hpb2_240 : ratSq pb ≤ pow2Z 240 := by
    unfold ratSq; exact pow2Z_mul_le_z hpbNN hpbNN hpb120 hpb120 (by omega)
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (by have := P.g1_le_p gF; omega)
  have hS2nn : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) :=
    rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  have hS2ub : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq pb := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
        finSum (fun _ : Fin P.p => ratSq T2.R.M_β) := by
      unfold rangeSum; refine finSum_le fun c => ?_
      split
      · exact rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMβ];
          exact (t2_pen_coord_bd T2 hBox c).1)
      · exact ratSq_nonneg _
    rw [finSum_const] at h1
    have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
      unfold ratSq; have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p));
        grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hpSq (ratSq_nonneg T2.R.M_β)
    have h3 : ratSq pb = ratSq (P.p : Rat) * ratSq T2.R.M_β := by
      dsimp only [pb]; unfold ratSq;
      grind
    grind
  have h16pu : 16 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have h1 : 16 * (P.p : Rat) ≤ pow2Z 24 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 16)
      have h24 : (16 : Rat) * pow2Z 20 = pow2Z 24 := by
        rw [show (24 : Int) = ((4 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      grind
    have h2 := pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.p); grind)
      (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z_z (by omega : (24 : Int) + (-53) ≤ -29)
    have h3 : pow2Z (-29) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind
  have h16pe : 16 * (P.p : Rat) * eta64 ≤ ratSq (pow2Z (-500)) := by
    have h1 : 16 * (P.p : Rat) ≤ pow2Z 24 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 16)
      have h24 : (16 : Rat) * pow2Z 20 = pow2Z 24 := by
        rw [show (24 : Int) = ((4 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      grind
    have h2 := pow2Z_mul_le_z (by have := Rat.natCast_nonneg (a := P.p); grind)
      (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z_z (by omega : (24 : Int) + (-1075) ≤ -1051)
    unfold ratSq; rw [← pow2Z_add]; exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hl2NN : 0 ≤ f64ValRat l2Hi := by grind
  have hpuNN : 0 ≤ (P.p : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have hl2_s0 : ∀ s0 : Rat, 0 ≤ s0 → rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
    ratSq (β c)) ≤ ratSq s0 →
      f64ValRat l2Hi ≤ ratSq ((1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)) := by
    intro s0 hs0 hS0
    have hszU : 0 ≤ 1 + 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) (Rat.le_of_lt u64_pos);
        grind
    have h1 : (1 + 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
        (1 + 16 * (P.p : Rat) * u64) * ratSq s0 :=
      rat_mul_le_mul_nn hszU hS2nn
        (by have := Rat.mul_le_mul_of_nonneg_right hszLeP (Rat.le_of_lt u64_pos); grind) hS0
    have h2 : 1 + 16 * (P.p : Rat) * u64 ≤ ratSq (1 + 8 * (P.p : Rat) * u64) := by
      have := ratSq_nonneg (8 * (P.p : Rat) * u64); unfold ratSq at this ⊢; grind
    have h3 : (1 + 16 * (P.p : Rat) * u64) * ratSq s0 ≤
      ratSq ((1 + 8 * (P.p : Rat) * u64) * s0) := by
      have hm := Rat.mul_le_mul_of_nonneg_right h2 (ratSq_nonneg s0); unfold ratSq at hm ⊢; grind
    have h4 : 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ ratSq (pow2Z (-500)) := by
      have := Rat.mul_le_mul_of_nonneg_right hszLeP (Rat.le_of_lt eta64_pos); grind
    have hcross : 0 ≤ 2 * ((1 + 8 * (P.p : Rat) * u64) * s0) * pow2Z (-500) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
        (Rat.mul_nonneg (by grind only : 0 ≤ 1 + 8 * (P.p : Rat) * u64) hs0))
        (Rat.le_of_lt (pow2Z_pos (-500)))
    have hsq : ratSq ((1 + 8 * (P.p : Rat) * u64) * s0) + ratSq (pow2Z (-500)) ≤
        ratSq ((1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)) := by
      have heq : ratSq ((1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)) =
          ratSq ((1 + 8 * (P.p : Rat) * u64) * s0) +
          2 * ((1 + 8 * (P.p : Rat) * u64) * s0) * pow2Z (-500) + ratSq (pow2Z (-500)) := by
        unfold ratSq; grind
      grind only
    grind only
  have hl2_900 : f64ValRat l2Hi ≤ pow2Z 900 := by
    have h := hl2_s0 pb hpbNN hS2ub
    have h18pu : 0 ≤ 1 + 8 * (P.p : Rat) * u64 := by grind only
    have hB : (1 + 8 * (P.p : Rat) * u64) * pb + pow2Z (-500) ≤ pow2Z 122 := by
      have h1 : (1 + 8 * (P.p : Rat) * u64) * pb ≤ 2 * pow2Z 120 :=
        rat_mul_le_mul_nn h18pu hpbNN (by grind only) hpb120
      have h2 : pow2Z (-500) ≤ pow2Z 120 := pow2Z_le_of_le (by omega)
      have h122 : pow2Z 122 = 4 * pow2Z 120 := by
        rw [show (122 : Int) = ((2 : Nat) : Int) + 120 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      have hpos := pow2Z_pos 120; grind only
    have hBnn : 0 ≤ (1 + 8 * (P.p : Rat) * u64) * pb + pow2Z (-500) :=
      Rat.add_nonneg (Rat.mul_nonneg h18pu hpbNN) (Rat.le_of_lt (pow2Z_pos (-500)))
    have hsq := pow2Z_mul_le_z hBnn hBnn hB hB (by omega : (122 : Int) + 122 ≤ 244)
    unfold ratSq at h; exact Rat.le_trans (Rat.le_trans h hsq) (pow2Z_le_of_le (by omega))
  have hgwPb : P.gWeight gF * pb ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 Tier2DualGapRegime.M_blk_reg
    have hbr := T2.boxReg.M_reg_nonneg
    have h1 := Rat.mul_nonneg (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w / 2) (ratSq_nonneg pb)
    have h2 := rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hpbNN hgwUb (by grind : pb ≤ pb + 1)
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 (by
      have :=
      Rat.mul_nonneg T2.R.hMw (by grind : 0 ≤ pb + 1); grind :
      0 ≤ (T2.R.M_w / 2) * ratSq pb + T2.R.M_w * (pb + 1))
    dsimp only [pb] at *; grind
  have hgwTiny : 4 * T2.R.M_w * pow2Z (-500) ≤ u64 := by
    have h4 : 4 * T2.R.M_w ≤ pow2Z 102 := by
      have := Rat.mul_le_mul_of_nonneg_left T2.R.hNoOverflow.2.2.2.2.2.1 (by decide : (0 : Rat) ≤ 4)
      have h102 : (4 : Rat) * pow2Z 100 = pow2Z 102 := by
        rw [show (102 : Int) = ((2 : Nat) : Int) + 100 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      grind
    have hm := pow2Z_mul_le_z (by have := T2.R.hMw; grind) (Rat.le_of_lt (pow2Z_pos (-500)))
      h4 (Rat.le_refl) (by omega : (102 : Int) + (-500) ≤ -398)
    unfold u64; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  refine ⟨hl2NN, hl2_900, fun sqBit hsqNN hsqGe hsqUb => ?_⟩
  -- For ANY `s0 ∈ [0, pb]` with `S2 ≤ s0²`, bound `sqBit`:
  have hsqOfS0 : ∀ s0 : Rat, 0 ≤ s0 → s0 ≤ pb →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s0 →
      f64ValRat sqBit ≤ s0 + 20 * ((P.p : Rat) + 1) * u64 * pb + 2 * pow2Z (-500) + 8 * eta64 := by
    intro s0 hs0 hs0Pb hS0
    let B := (1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)
    have hBnn : 0 ≤ B := Rat.add_nonneg
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); have := u64_pos; grind) hs0)
      (Rat.le_of_lt (pow2Z_pos (-500)))
    have hb := hsqUb B hBnn (hl2_s0 s0 hs0 hS0)
    have h8u : 8 * u64 ≤ 1 / 4 := by
      have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt u64_pos); grind
    have hprod : (1 + 8 * u64) * (1 + 8 * (P.p : Rat) * u64) ≤ 1 +
      20 * ((P.p : Rat) + 1) * u64 := by
      have h1 : 64 * (P.p : Rat) * u64 * u64 ≤ 12 * ((P.p : Rat) + 1) * u64 := by
        have hA : 64 * (P.p : Rat) * u64 ≤ 1 := by
          have := Rat.mul_le_mul_of_nonneg_left h16pu (by decide : (0 : Rat) ≤ 4); grind
        have hB := Rat.mul_le_mul_of_nonneg_right hA (Rat.le_of_lt u64_pos)
        have hC : u64 ≤ 12 * ((P.p : Rat) + 1) * u64 := by
          have := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ 12 * ((P.p : Rat) + 1))
            (Rat.le_of_lt u64_pos)
          grind
        grind
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
      have := u64_pos; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right hprod hs0
    have hm2 := Rat.mul_le_mul_of_nonneg_left hs0Pb
      (by
        have := Rat.natCast_nonneg (a := P.p); have := u64_pos;
        grind : 0 ≤ 20 * ((P.p : Rat) + 1) * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 8 * u64 ≤ 2)
      (Rat.le_of_lt (pow2Z_pos (-500)))
    dsimp only [B] at hb; grind
  have hsqPb := hsqOfS0 pb hpbNN Rat.le_refl hS2ub
  have hsq122 : f64ValRat sqBit ≤ pow2Z 122 := by
    have h20 : 20 * ((P.p : Rat) + 1) * u64 ≤ 1 := by
      have h1 : (P.p : Rat) + 1 ≤ 2 * (P.p : Rat) := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
      have h3 : 40 * (P.p : Rat) * u64 ≤ 1 := by
        have := Rat.mul_le_mul_of_nonneg_left h16pu (by decide : (0 : Rat) ≤ 3); grind
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h20 hpbNN
    have h2 : 2 * pow2Z (-500) + 8 * eta64 ≤ pow2Z 120 := by
      have hA : 2 * pow2Z (-500) = pow2Z (-499) := (pow2Z_add_one (-500)).symm
      have hB : 8 * eta64 = pow2Z (-1072) := by
        unfold eta64; rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega,
          pow2Z_add, pow2Z_nat_eq 3]; grind
      have := pow2Z_le_of_le (show (-499 : Int) ≤ 119 by omega)
      have := pow2Z_le_of_le (show (-1072 : Int) ≤ 119 by omega)
      have h120 := pow2Z_add_one 119; grind
    have h122 : pow2Z 122 = 4 * pow2Z 120 := by
      rw [show (122 : Int) = ((2 : Nat) : Int) + 120 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 120; grind
  have hgwSq950 : (f64ValRat gwBit * f64ValRat sqBit).abs ≤ pow2Z 950 := by
    rw [hgwV, rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hsqNN)]
    have hm := pow2Z_mul_le_z (Rat.le_of_lt hgwPos) hsqNN
      (Rat.le_trans hgwUb T2.R.hNoOverflow.2.2.2.2.2.1) hsq122 (by omega : (100 : Int) + 122 ≤ 222)
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  refine ⟨hgwSq950, fun gwSq hgwSqGe hgwSqLe => ?_⟩
  rw [hgwV] at hgwSqGe hgwSqLe
  rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hsqNN)] at hgwSqLe
  have hgwSqNN : 0 ≤ f64ValRat gwSq :=
    Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hgwPos) hsqNN) hgwSqGe
  -- Bound `gwSq` in terms of ANY `s0 ∈ [0, pb]` with `S2 ≤ s0²`:
  have hgwSqOfS0 : ∀ s0 : Rat, 0 ≤ s0 → s0 ≤ pb →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s0 →
      f64ValRat gwSq ≤ P.gWeight gF * s0 +
        64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 :=
    fun s0 hs0 hs0Pb hS0 =>
      t2_sgl_gwSq_of_s0 T2 gF hgwPos h16pu hgwPb hgwTiny (hsqOfS0 s0 hs0 hs0Pb hS0) hs0Pb hgwSqLe
  have hsmall := t2_reg_err_small T2
  have hgwSqPb := hgwSqOfS0 pb hpbNN Rat.le_refl hS2ub
  have hgwSq_le : f64ValRat gwSq ≤ P.gWeight gF * pb + (1 / 2) * (T2.M_reg_t2 + 1) := by
    have h1 : 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 ≤
        128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 128 * (T2.R.M_w + T2.R.M_β +
          1) * eta64 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p); grind :
        0 ≤ (P.p : Rat) + 1) (Rat.le_of_lt u64_pos)) (by grind : 0 ≤ T2.M_reg_t2 + 1)
      have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind only
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 hsmall.1
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hsmall.2.1; grind only
  have hsumNN : 0 ≤ f64ValRat regC + f64ValRat gwSq := by grind only
  have hsumUb : f64ValRat regC + f64ValRat gwSq ≤ 3 * (T2.M_reg_t2 + 1) := by grind only
  have hsum950 : (f64ValRat regC + f64ValRat gwSq).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 363 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h366 : pow2Z 366 = 8 * pow2Z 363 := by
      rw [show (366 : Int) = ((3 : Nat) : Int) + 363 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    exact Rat.le_trans hsumUb (Rat.le_trans (by
      grind only : 3 * (T2.M_reg_t2 + 1) ≤
      pow2Z 366) (pow2Z_le_of_le (by omega)))
  refine ⟨hsum950, fun regAfter hGe hLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hLe
  refine ⟨⟨hsqNN, by grind only, by grind only⟩, fun s' hs' hS' => ?_⟩
  let s0 : Rat := min s' pb
  have hs0NN : 0 ≤ s0 := by dsimp only [s0]; change 0 ≤ if s' ≤ pb then s' else pb; split <;> grind
  have hs0LePb : s0 ≤ pb := by
    dsimp only [s0]; change (if s' ≤ pb then s' else pb) ≤ pb;
    split <;> grind
  have hs0LeS' : s0 ≤ s' := by
    dsimp only [s0]; change (if s' ≤ pb then s' else pb) ≤ s';
    split <;> grind
  have hS0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s0 := by
    dsimp only [s0]; change _ ≤ ratSq (if s' ≤ pb then s' else pb); split
    · exact hS'
    · exact hS2ub
  have hgwS0 := hgwSqOfS0 s0 hs0NN hs0LePb hS0
  have hgwLeS' := Rat.mul_le_mul_of_nonneg_left hs0LeS' (Rat.le_of_lt hgwPos)
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h12p : 12 * u64 * (T2.M_reg_t2 + 1) ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by grind : 0 ≤ T2.M_reg_t2 + 1)
    have := Rat.mul_le_mul_of_nonneg_right (by grind : (12 : Rat) ≤ 64 * ((P.p : Rat) + 1)) this;
      grind only
  have hetaM : 16 * (T2.R.M_w + 1) * eta64 + 4 * eta64 ≤ 128 * (T2.R.M_w + T2.R.M_β +
    1) * eta64 := by
    have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind only
  grind only

#assert_std3 f64_mul_lo_shrink_wp
#assert_std3 f64_sqrt_hi_tight_wp
#assert_std3 bwen_group_is_pure_t2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
