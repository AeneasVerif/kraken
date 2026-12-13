/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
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
# `NumOpt.Proofs.DualGap.Tier2GroupSglActive`: Tight Deterministic `iv64` Specs & Active `GROUP_SGL`

Provides:
1. Deterministic tight outward-rounding contracts (`f64AddHiTightSpec`, `f64MulHiTightSpec`,
   `f64SqrtHiDetTightSpec`) with `(31/10) * u64` error and exact bit-level determinism (so an
   early break in `bwen_group_conj_hi`'s 6-try projection guarantees `unorm_chk = unorm_hi ≤ gw`
   by `rfl`!), plus 2-line monotonicity adapters to the standard `*CompSpec`s.
2. Active `GROUP_SGL` (`sStar gF > 0`, `g1 - g0 ≤ 4`) 6-try projection & Loop 12 completeness
   (`t2_case5a_sgl_wp`, `t2_case5_loop12_wp`, `<= std3`, zero `maxHeartbeats` overrides).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive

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
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Deterministic Tight Outward-Rounding Specs & WPs (`<= std3`) -/

@[expose] public def f64AddHiDet (a b : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d b 0#64 then a
  else if fcmpLeaf .eq .d a 0#64 then b
  else ivNextUp (f64Add a b)

@[expose] public def f64MulHiDet (a b : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d a 0#64 then 0#64
  else if fcmpLeaf .eq .d b 0#64 then 0#64
  else ivNextUp (f64Mul a b)

@[expose] public def f64SqrtHiDet (x : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d x 0#64 then 0#64
  else ivNextUp (f64Sqrt x)

/-- Tight `(31 / 10) * u64` + deterministic word contract for `f64_add_hi`. -/
@[expose] public def f64AddHiTightSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a + f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      r = f64AddHiDet a b →
      f64IsFinite r = true →
      f64ValRat a + f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a + f64ValRat b + (31 / 10) * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

/-- Tight `(31 / 10) * u64` + deterministic word contract for `f64_mul_hi`. -/
@[expose] public def f64MulHiTightSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a * f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      r = f64MulHiDet a b →
      f64IsFinite r = true →
      f64ValRat a * f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a * f64ValRat b + (31 / 10) * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

/-- Tight `(1 + 5 * u64)` + deterministic word contract for `f64_sqrt_hi`. -/
@[expose] public def f64SqrtHiDetTightSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ f64ValRat x ≤ pow2Z 900 ∧
    ∀ r : BitVec 64,
      r = f64SqrtHiDet x →
      f64IsFinite r = true →
      0 ≤ f64ValRat r →
      f64ValRat x ≤ ratSq (f64ValRat r) →
      (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
        f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64) →
      Q (r, ()) m

private theorem ivNextUp_tight_31 {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hmix : MixedRnErr u64 eta64 x (f64ValRat z))
    (hx : x.abs ≤ pow2Z 950) :
    f64IsFinite (ivNextUp z) = true ∧
    x ≤ f64ValRat (ivNextUp z) ∧
    f64ValRat (ivNextUp z) ≤ x + (31 / 10) * u64 * x.abs + 4 * eta64 := by
  have h4 := ivNextUp_of_nearest_bound hnear hmix hx
  refine ⟨h4.1, h4.2.1, ?_⟩
  unfold MixedRnErr at hmix
  have hzAbs : (f64ValRat z).abs ≤ pow2Z 1000 := by
    have htri := rat_abs_add_le x (f64ValRat z - x)
    rw [show x + (f64ValRat z - x) = f64ValRat z by grind] at htri
    have hu : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have he : eta64 ≤ pow2Z 950 := by unfold eta64; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right hu (rat_abs_nonneg x)
    have h952 : pow2Z 952 = 4 * pow2Z 950 := by
      rw [show (952 : Int) = ((2 : Nat) : Int) + 950 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 950
    exact Rat.le_trans htri (Rat.le_trans (by
      grind only : x.abs + (f64ValRat z - x).abs ≤
      pow2Z 952) (pow2Z_le_of_le (by omega)))
  have hup := ivNextUp_finite_and_err hnear.1 hzAbs
  have htri := rat_abs_add_le x (f64ValRat z - x)
  rw [show x + (f64ValRat z - x) = f64ValRat z by grind] at htri
  have hu2 : 2 * (u64 * u64) ≤ (1 / 10) * u64 := by
    have h20 : 20 * u64 ≤ 1 := by
      unfold u64; have h32 : 32 * pow2Z (-53) = pow2Z (-48) := by
        rw [show (-48 : Int) = ((5 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
      have h1 : pow2Z (-48) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_pos (-53); grind
    have := Rat.mul_le_mul_of_nonneg_right h20 (Rat.le_of_lt u64_pos); grind
  have h2u : 2 * u64 ≤ 1 := by
    unfold u64; have h52 := pow2Z_add_one (-53)
    rw [show (2 : Rat) * pow2Z (-53) = pow2Z (-52) by
      rw [show (-52 : Int) = (-53) + 1 by omega,
      h52]]
    rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have hm1 :=
    Rat.mul_le_mul_of_nonneg_left (Rat.le_trans htri (by
    grind only : x.abs +
    (f64ValRat z - x).abs ≤ (1 + u64) * x.abs + eta64))
    (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have hdist : 2 * u64 * ((1 + u64) * x.abs + eta64) = 2 * u64 * x.abs + (2 * (u64 * u64)) * x.abs +
    (2 * u64) * eta64 := by grind
  rw [hdist] at hm1
  have hm2 := Rat.mul_le_mul_of_nonneg_right hu2 (rat_abs_nonneg x)
  have hm3 := Rat.mul_le_mul_of_nonneg_right h2u (Rat.le_of_lt eta64_pos)
  rw [rat_abs_le_iff] at hmix; grind only

public theorem f64_add_hi_tight_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiTightSpec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (r = f64AddHiDet a b ∧ f64IsFinite r = true ∧ f64ValRat a + f64ValRat b ≤ f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a + f64ValRat b + (31 / 10) * u64 * (f64ValRat a +
          f64ValRat b).abs + 4 * eta64) →
      Q (r, ()) mem := fun r ⟨h0, h1, h2, h3⟩ => hQ r h0 h1 h2 h3
  clear hQ; unfold Func.wp f64_add_hi_body
  sym =>
    fsteps
    · tactic =>
        have hcb : fcmpLeaf .eq .d b 0#64 = true := by assumption
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hcb
        have hnn := Rat.add_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ (31 / 10) * u64)
          (rat_abs_nonneg (f64ValRat a + f64ValRat b))) (by
            have := eta64_pos;
            grind : 0 ≤ 4 * eta64)
        exact ⟨by unfold f64AddHiDet; rw [hcb]; rfl, ha, by rw [hb0]; grind, by rw [hb0]; grind⟩
    · tactic =>
        have hcb : fcmpLeaf .eq .d b 0#64 = false := by assumption
        have hca : fcmpLeaf .eq .d a 0#64 = true := by assumption
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp hca
        have hnn := Rat.add_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ (31 / 10) * u64)
          (rat_abs_nonneg (f64ValRat a + f64ValRat b))) (by
            have := eta64_pos;
            grind : 0 ≤ 4 * eta64)
        exact ⟨by unfold f64AddHiDet; rw [hcb, hca]; rfl, hb, by rw [ha0]; grind, by
          rw [ha0];
          grind⟩
    · fcall hUp; fsteps
      tactic =>
        have hcb : fcmpLeaf .eq .d b 0#64 = false := by assumption
        have hca : fcmpLeaf .eq .d a 0#64 = false := by assumption
        obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
        have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hsFin : f64IsFinite (f64Add a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hseq]
        have ht :=
          ivNextUp_tight_31 (fadd_isNearestF64 ha hb hsFin) (fadd_mixedRnErr ha hb hsFin) habs
        exact ⟨by unfold f64AddHiDet; rw [hcb, hca]; rfl, ht.1, ht.2.1, ht.2.2⟩
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_mul_hi_tight_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiTightSpec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (r = f64MulHiDet a b ∧ f64IsFinite r = true ∧ f64ValRat a * f64ValRat b ≤ f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a * f64ValRat b +
          (31 / 10) * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64) →
      Q (r, ()) mem := fun r ⟨h0, h1, h2, h3⟩ => hQ r h0 h1 h2 h3
  clear hQ; unfold Func.wp f64_mul_hi_body
  sym =>
    fsteps
    · tactic =>
        have hca : fcmpLeaf .eq .d a 0#64 = true := by assumption
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp hca
        have hnn := Rat.add_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ (31 / 10) * u64)
          (rat_abs_nonneg (f64ValRat a * f64ValRat b))) (by
            have := eta64_pos;
            grind : 0 ≤ 4 * eta64)
        exact ⟨by
          unfold f64MulHiDet; rw [hca];
          rfl, f64IsFinite_zero, by rw [Iv64ScalarComp.f64ValRat_zero', ha0]; grind,
          by rw [Iv64ScalarComp.f64ValRat_zero', ha0]; grind⟩
    · tactic =>
        have hca : fcmpLeaf .eq .d a 0#64 = false := by assumption
        have hcb : fcmpLeaf .eq .d b 0#64 = true := by assumption
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hcb
        have hnn := Rat.add_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ (31 / 10) * u64)
          (rat_abs_nonneg (f64ValRat a * f64ValRat b))) (by
            have := eta64_pos;
            grind : 0 ≤ 4 * eta64)
        exact ⟨by
          unfold f64MulHiDet; rw [hca, hcb];
          rfl, f64IsFinite_zero, by rw [Iv64ScalarComp.f64ValRat_zero', hb0]; grind,
          by rw [Iv64ScalarComp.f64ValRat_zero', hb0]; grind⟩
    · fcall hUp; fsteps
      tactic =>
        have hca : fcmpLeaf .eq .d a 0#64 = false := by assumption
        have hcb : fcmpLeaf .eq .d b 0#64 = false := by assumption
        obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
        have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        have hpFin : f64IsFinite (f64Mul a b) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))
        rw [hpeq]
        have ht :=
          ivNextUp_tight_31 (fmul_isNearestF64 ha hb hpFin) (fmul_mixedRnErr ha hb hpFin) habs
        exact ⟨by unfold f64MulHiDet; rw [hca, hcb]; rfl, ht.1, ht.2.1, ht.2.2⟩
    · tactic => exact False.elim (not_iv_is_finite_false hb (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false ha (by assumption))

public theorem f64_sqrt_hi_det_tight_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiDetTightSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X ⟨hx, hxNN, hxBd, hQ⟩
  have hQp : ∀ r : BitVec 64,
      (r = f64SqrtHiDet x ∧ f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
        f64ValRat x ≤ ratSq (f64ValRat r) ∧
        (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B → f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64)) →
      Q (r, ()) mem := fun r ⟨h0, h1, h2, h3, h4⟩ => hQ r h0 h1 h2 h3 h4
  clear hQ; unfold Func.wp f64_sqrt_hi_body
  sym =>
    fsteps
    · tactic => have hlt := (fcmpLeaf_lt_zero_iff hx).mp (by assumption); grind
    · tactic =>
        have hcx : fcmpLeaf .eq .d x 0#64 = true := by assumption
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hcx
        refine ⟨by
          unfold f64SqrtHiDet; rw [hcx];
          rfl, f64IsFinite_zero, by rw [Iv64ScalarComp.f64ValRat_zero']; decide,
          by rw [Iv64ScalarComp.f64ValRat_zero', hx0]; unfold ratSq; grind, fun B hB _ => ?_⟩
        rw [Iv64ScalarComp.f64ValRat_zero']
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 5 * u64) hB; have := eta64_pos;
          grind
    · fcall hUp; fsteps
      tactic =>
        have hcx : fcmpLeaf .eq .d x 0#64 = false := by assumption
        obtain ⟨hnan, hsFin⟩ := fsqrt_finite_of_nonneg hx hxNN
        have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        rw [hreq]
        have h5 := ivNextUp_sqrt_5u hx hxNN hxBd hsFin
        exact ⟨by unfold f64SqrtHiDet; rw [hcx]; rfl, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2⟩
    · tactic => exact False.elim (not_iv_is_finite_false hx (by assumption))

public theorem f64AddHiComp_of_tight {Γ : Env} (h : Γ.Has "f64_add_hi" f64AddHiTightSpec) :
    Γ.Has "f64_add_hi" f64AddHiCompSpec := fun (a, b, ()) m Q X ⟨ha, hb, habs, hQ⟩ =>
  h (a, b, ()) m Q X ⟨ha, hb, habs, fun r _ hrF hGe hLe =>
    hQ r hrF hGe (by
      have :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (f64ValRat a + f64ValRat b)); grind)⟩

public theorem f64MulHiComp_of_tight {Γ : Env} (h : Γ.Has "f64_mul_hi" f64MulHiTightSpec) :
    Γ.Has "f64_mul_hi" f64MulHiCompSpec := fun (a, b, ()) m Q X ⟨ha, hb, habs, hQ⟩ =>
  h (a, b, ()) m Q X ⟨ha, hb, habs, fun r _ hrF hGe hLe =>
    hQ r hrF hGe (by
      have :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg (f64ValRat a * f64ValRat b)); grind)⟩

public theorem f64SqrtHiComp_of_det_tight {Γ : Env}
  (h : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec) :
    Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec := fun (x, ()) m Q X ⟨hx, hxNN, hxBd, hQ⟩ =>
  h (x, ()) m Q X ⟨hx, hxNN, hxBd, fun r _ hrF hrNN hGe hUb =>
    hQ r hrF hrNN hGe fun B hB hBsq => by
      have := hUb B hB hBsq; have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hB; grind⟩

#assert_std3 f64_add_hi_tight_wp
#assert_std3 f64_mul_hi_tight_wp
#assert_std3 f64_sqrt_hi_det_tight_wp

/-! ## 2. Active `GROUP_SGL` (`sStar gF > 0`, `g1 - g0 ≤ 4`) Pure Math Helpers (`<= std3`) -/

@[expose] public def t2SglUsqDet (scale : BitVec 64) (betaWs : List (BitVec 64)) (g0 : Nat) :
    Nat → BitVec 64
  | 0 => 0#64
  | k + 1 =>
    let uj := f64Mul scale (betaWs.getD (g0 + k) 0#64)
    f64AddHiDet (t2SglUsqDet scale betaWs g0 k) (f64MulHiDet uj uj)

/-- Rational lower/upper bounds on `S2 = ‖β_g‖₂²` for an active `GROUP_SGL` block (`<= std3`). -/
public theorem t2_sgl_act_S2_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) {β : RVec P.p} (hBox : P.BoxFeas β)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) :
    let S2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
    T2.δ_sc ≤ T2.sStar gF ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = ratSq (T2.sStar gF) ∧
    ratSq ((3 / 4) * T2.sStar gF) ≤ S2 ∧
    pow2Z (-202) ≤ S2 ∧ S2 ≤ ratSq ((P.p : Rat) * T2.R.M_β) ∧ S2 ≤ pow2Z 240 := by
  intro S2
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hsEq : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = ratSq (T2.sStar gF) :=
    hscSgl.1
  have hδLeS : T2.δ_sc ≤ T2.sStar gF := by
    rcases hscSgl.2 with hge | ⟨hs0, _⟩
    · exact hge
    · grind
  have hLge2 : 2 ≤ T2.L_ident := by
    unfold Tier2DualGapRegime.L_ident
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have h1 : 0 ≤ T2.R.L_max := Rat.le_of_lt T2.R.hLmaxPos
    have h2 : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg _)
    have h3 : 0 ≤ (P.p : Rat) * T2.R.M_w := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 (by
      grind : 0 ≤ T2.R.L_max +
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
    grind only
  have hNear1 : rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
    ratSq (β c - T2.βstar c)) ≤ ratSq (T2.sStar gF / 4) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      ratSq (β c - T2.βstar c)) ≤ normSq (vecSub β T2.βstar) := by
      unfold rangeSum normSq vecSub; exact finSum_le fun c => by
        split; exact Rat.le_refl;
        exact ratSq_nonneg _
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
      ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    have hdiv : T2.δ_sc / (4 * T2.L_ident) ≤ T2.sStar gF / 4 := by
      have hδPos := T2.hsc.1
      rw [rat_div_le_iff (by grind : 0 < 4 * T2.L_ident)]
      have hmul :=
        Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ T2.L_ident) (Rat.le_of_lt hsPos)
      grind
    have h2 : ratSq (T2.δ_sc / (4 * T2.L_ident)) ≤ ratSq (T2.sStar gF / 4) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt T2.hsc.1) (by grind)),
          rat_abs_of_nn (by grind)]; exact hdiv)
    exact Rat.le_trans h1 (Rat.le_trans hβNear (Rat.le_trans hmin h2))
  -- Exact rational triangle inequality: `(S2 + (15/16)*s*²)² - 4*S2*s*² = ((9/16)*s*² -
  -- S2)*((25/16)*s*² - S2) > 0`!
  have hS2ge : ratSq ((3 / 4) * T2.sStar gF) ≤ S2 := by
    by_cases hle : ratSq ((3 / 4) * T2.sStar gF) ≤ S2
    · exact hle
    · exfalso
      have hcs := cauchy_schwarz_sq
        (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then β c else 0)
        (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.βstar c else 0)
      have hd : dot (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then β c else 0)
          (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.βstar c else 0) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun c => β c * T2.βstar c) := by
        unfold dot rangeSum; exact finSum_congr fun c => by split <;> grind
      have hn1 : normSq (fun c : Fin P.p =>
        if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then β c else 0) = S2 := by
        unfold normSq S2 rangeSum;
          exact finSum_congr fun c => by split <;> (try unfold ratSq) <;> grind
      have hn2 : normSq (fun c : Fin P.p =>
        if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.βstar c else 0) =
          ratSq (T2.sStar gF) := by
        rw [← hsEq]; unfold normSq rangeSum;
          exact finSum_congr fun c => by split <;> (try unfold ratSq) <;> grind
      rw [hd, hn1, hn2] at hcs
      have hexp : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c - T2.βstar c)) =
          S2 + ratSq (T2.sStar gF) - 2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
            β c * T2.βstar c) := by
        rw [← hsEq]; unfold S2 rangeSum; rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
        exact finSum_congr fun c => by split <;> (try unfold ratSq) <;> grind
      have h2d : S2 + (15 / 16) * ratSq (T2.sStar gF) ≤ 2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
        β c * T2.βstar c) := by
        have hq : ratSq (T2.sStar gF / 4) = (1 / 16) * ratSq (T2.sStar gF) := by unfold ratSq; grind
        grind
      have hS2nn : 0 ≤ S2 := rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
      have hsq2d : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) ≤ 4 * S2 * ratSq (T2.sStar gF) := by
        have h1 : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) ≤
            ratSq (2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c => β c * T2.βstar c)) :=
          rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn (Rat.add_nonneg hS2nn (Rat.mul_nonneg (by
              grind : (0 : Rat) ≤
              15 / 16) (ratSq_nonneg _))),
              rat_abs_of_nn (by
                have :=
                Rat.add_nonneg hS2nn (Rat.mul_nonneg (by
                grind : (0 : Rat) ≤
                15 / 16) (ratSq_nonneg (T2.sStar gF))); grind)]
            exact h2d)
        have h2 : ratSq (2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c => β c * T2.βstar c)) =
            4 * ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => β c * T2.βstar c)) := by
              unfold ratSq;
              grind
        rw [h2] at h1; grind
      have hfac : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) - 4 * S2 * ratSq (T2.sStar gF) =
          ((9 / 16) * ratSq (T2.sStar gF) - S2) * ((25 / 16) * ratSq (T2.sStar gF) - S2) := by
        unfold ratSq; grind
      have hlt1 : 0 < (9 / 16) * ratSq (T2.sStar gF) - S2 := by
        have hq : ratSq ((3 / 4) * T2.sStar gF) = (9 / 16) * ratSq (T2.sStar gF) := by
          unfold ratSq;
          grind
        grind
      have hlt2 : 0 < (25 / 16) * ratSq (T2.sStar gF) - S2 := by
        have := rat_mul_pos hsPos hsPos; unfold ratSq at *; grind
      have hpos := rat_mul_pos hlt1 hlt2; grind
  have hS2_202 : pow2Z (-202) ≤ S2 := by
    have h1 : pow2Z (-101) ≤ (3 / 4) * T2.sStar gF := by
      have hδ := T2.hδ_lo
      have hdiv : pow2Z (-100) / 2 = pow2Z (-101) := by
        rw [show (-100 : Int) = (-101) + 1 by omega, pow2Z_add_one (-101)]; grind
      grind
    have hsq : ratSq (pow2Z (-101)) ≤ ratSq ((3 / 4) * T2.sStar gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-101))),
        rat_abs_of_nn (by grind)]; exact h1)
    have hp : ratSq (pow2Z (-101)) = pow2Z (-202) := by unfold ratSq; rw [← pow2Z_add]; rfl
    rw [hp] at hsq; exact Rat.le_trans hsq hS2ge
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hS2ub : S2 ≤ ratSq ((P.p : Rat) * T2.R.M_β) := by
    have h1 : S2 ≤ finSum (fun _ : Fin P.p => ratSq T2.R.M_β) := by
      unfold S2 rangeSum; exact finSum_le fun c => by
        split; exact rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMβ];
          exact (t2_pen_coord_bd T2 hBox c).1)
        exact ratSq_nonneg _
    rw [finSum_const] at h1
    have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
      unfold ratSq; have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p));
        grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hpSq (ratSq_nonneg T2.R.M_β)
    have h3 : ratSq ((P.p : Rat) * T2.R.M_β) = ratSq (P.p : Rat) * ratSq T2.R.M_β := by
      unfold ratSq; grind
    grind
  have hS2_240 : S2 ≤ pow2Z 240 := by
    have hpb :=
      pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1
      (by omega : (20 : Int) + 100 ≤ 120)
    have hsq : ratSq ((P.p : Rat) * T2.R.M_β) ≤ pow2Z 240 := by
      unfold ratSq; exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ)
        (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ) hpb hpb (by omega)
    exact Rat.le_trans hS2ub hsq
  exact ⟨hδLeS, hsEq, hS2ge, hS2_202, hS2ub, hS2_240⟩

/-- Plain FP `bnorm2 += beta[j] * beta[j]` step for `m ≤ 4` (`<= std3`). -/
public theorem t2_sgl_act_bnorm2_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p) (hk4 : j - g0 <
      4)
    {bn2 bj : BitVec 64} (hbnF : f64IsFinite bn2 = true) (hbnNN : 0 ≤ f64ValRat bn2)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hLo : (1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) -
        4 * ((j - g0 : Nat) : Rat) * eta64 ≤ f64ValRat bn2)
    (hUb : f64ValRat bn2 ≤ (1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c =>
      ratSq (β c)) +
        4 * ((j - g0 : Nat) : Rat) * eta64) :
    let b2 := f64Mul bj bj
    let bn2' := f64Add bn2 b2
    f64IsFinite b2 = true ∧ f64IsFinite bn2' = true ∧ 0 ≤ f64ValRat bn2' ∧
    (1 - 4 * ((j + 1 - g0 : Nat) : Rat) * u64) * rangeSum g0 (j + 1) (fun c => ratSq (β c)) -
        4 * ((j + 1 - g0 : Nat) : Rat) * eta64 ≤ f64ValRat bn2' ∧
    f64ValRat bn2' ≤ (1 + 4 * ((j + 1 - g0 : Nat) : Rat) * u64) * rangeSum g0 (j + 1) (fun c =>
      ratSq (β c)) +
        4 * ((j + 1 - g0 : Nat) : Rat) * eta64 := by
  intro b2 bn2'
  have hbAbs : (β ⟨j, hj⟩).abs ≤ T2.R.M_β := (t2_pen_coord_bd T2 hBox ⟨j, hj⟩).1
  have hb2Le : ratSq (β ⟨j, hj⟩) ≤ pow2Z 200 := by
    have h1 : ratSq (β ⟨j, hj⟩) ≤ ratSq T2.R.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hbAbs)
    have h2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
      unfold ratSq;
        exact pow2Z_mul_le_z T2.R.hMβ T2.R.hMβ T2.R.hNoOverflow.2.2.1 T2.R.hNoOverflow.2.2.1
        (by omega)
    exact Rat.le_trans h1 h2
  have hb2_950 : (f64ValRat bj * f64ValRat bj).abs ≤ pow2Z 950 := by
    rw [hbjV, rat_abs_of_nn (show 0 ≤ β ⟨j, hj⟩ * β ⟨j, hj⟩ from ratSq_nonneg _)]
    exact Rat.le_trans hb2Le (pow2Z_le_of_le (by omega))
  obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow hbjF hbjF
  have hb2F : f64IsFinite b2 = true :=
    f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000 hb2_950 (by omega))
  have hb2Err := fmul_mixedRnErr hbjF hbjF hb2F
  unfold MixedRnErr at hb2Err;
    rw [hbjV, rat_abs_of_nn (show 0 ≤ β ⟨j, hj⟩ * β ⟨j, hj⟩ from ratSq_nonneg _)] at hb2Err
  have hb2NN : 0 ≤ f64ValRat b2 := by
    have hnear := fmul_isNearestF64 hbjF hbjF hb2F
    by_cases hlt : f64ValRat b2 < 0
    · exfalso; have h0 := hnear.2 0#64 f64IsFinite_zero; rw [f64ValRat_zero] at h0
      have hsqNN : 0 ≤ f64ValRat bj * f64ValRat bj := ratSq_nonneg _
      rw [show (0 : Rat) - f64ValRat bj * f64ValRat bj = -(f64ValRat bj * f64ValRat bj) by grind,
        rat_abs_neg, rat_abs_of_nn hsqNN, rat_abs_le_iff] at h0; grind
    · grind
  have hkLe4 : ((j - g0 : Nat) : Rat) ≤ 4 :=
    (show ((4 : Nat) : Rat) = 4 from rfl) ▸ Rat.natCast_le_natCast.mpr (by omega)
  have hS2le : rangeSum g0 j (fun c => ratSq (β c)) ≤ 4 * pow2Z 200 := by
    have aux : ∀ m, g0 ≤ m → m ≤ j → rangeSum g0 m (fun c =>
      ratSq (β c)) ≤ ((m - g0 : Nat) : Rat) * pow2Z 200 := by
      intro m hm0 hmj; induction m with
      | zero =>
        have h0 : g0 = 0 := by omega
        subst h0; rw [rangeSum_empty, show ((0 - 0 : Nat) : Rat) = 0 from rfl]; grind
      | succ m ih =>
        by_cases heq : g0 = m + 1
        · rw [heq, rangeSum_empty,
            show ((m + 1 - (m + 1) : Nat) : Rat) = 0 from by rw [Nat.sub_self]; rfl]; grind
        · rw [rangeSum_step (by omega) (by omega)]
          have hp := ih (by omega) (by omega)
          have hcm : ratSq (β ⟨m, by omega⟩) ≤ pow2Z 200 := by
            have h1 : ratSq (β ⟨m, by omega⟩) ≤ ratSq T2.R.M_β :=
              rat_sq_le_sq_of_abs_le (by
                rw [rat_abs_of_nn T2.R.hMβ];
                exact (t2_pen_coord_bd T2 hBox ⟨m, by omega⟩).1)
            have h2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
              unfold ratSq;
                exact pow2Z_mul_le_z T2.R.hMβ T2.R.hMβ T2.R.hNoOverflow.2.2.1 T2.R.hNoOverflow.2.2.1
                (by omega)
            exact Rat.le_trans h1 h2
          have hsub : ((m + 1 - g0 : Nat) : Rat) = ((m - g0 : Nat) : Rat) + 1 := by
            rw [show m + 1 - g0 = (m - g0) + 1 by omega, Rat.natCast_add]; rfl
          rw [hsub]; grind
    have h1 := aux j hg0 (Nat.le_refl _)
    have h2 := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt (pow2Z_pos 200)); grind only
  have h16u : 16 * u64 ≤ 1 / 4 := by
    unfold u64; rw [show (16 : Rat) * pow2Z (-53) = pow2Z (-49) by
      rw [show (-49 : Int) = ((4 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 4]; grind]
    rw [show (1 : Rat) / 4 = pow2Z (-2) by
      rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have hsum950 : (f64ValRat bn2 + f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.add_nonneg hbnNN hb2NN)]
    have h1 : f64ValRat bn2 ≤ 6 * pow2Z 200 := by
      have hkuNN : 0 ≤ ((j - g0 : Nat) : Rat) * u64 :=
        Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
      have hm1 := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt u64_pos)
      have h4ku : 4 * ((j - g0 : Nat) : Rat) * u64 ≤ 1 / 4 := by
        have := Rat.mul_le_mul_of_nonneg_left hm1 (by decide : (0 : Rat) ≤ 4); grind
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_left hS2le (by grind : 0 ≤ 1 + 4 * ((j - g0 : Nat) : Rat) * u64)
      have hm3 :=
        Rat.mul_le_mul_of_nonneg_right (by grind : 1 + 4 * ((j - g0 : Nat) : Rat) * u64 ≤ 5 / 4)
        (by have := pow2Z_pos 200; grind : 0 ≤ 4 * pow2Z 200)
      have h16e : 4 * ((j - g0 : Nat) : Rat) * eta64 ≤ pow2Z 200 := by
        have h16e1 := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt eta64_pos)
        have h16 : (16 : Rat) * eta64 = pow2Z (-1071) := by
          unfold eta64;
            rw [show (-1071 : Int) = ((4 : Nat) : Int) + (-1075) by omega, pow2Z_add,
            pow2Z_nat_eq 4]; grind
        have hle := pow2Z_le_of_le (show (-1071 : Int) ≤ 200 by omega); grind
      have := pow2Z_pos 200; grind
    have h2 : f64ValRat b2 ≤ 2 * pow2Z 200 := by
      have h1' := rat_abs_le_iff.mp hb2Err
      have he : eta64 ≤ (1 / 2) * pow2Z 200 := by
        unfold eta64;
          rw [show (1 / 2 : Rat) * pow2Z 200 = pow2Z 199 by
          rw [show (200 : Int) = 199 + 1 by omega,
          pow2Z_add_one]; grind]
        exact pow2Z_le_of_le (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_left hb2Le (Rat.le_of_lt u64_pos)
      have h1u : u64 * pow2Z 200 ≤ (1 / 2) * pow2Z 200 := by
        have := Rat.mul_le_mul_of_nonneg_right (by
          have := u64_pos;
          grind : u64 ≤ 1 / 2) (Rat.le_of_lt (pow2Z_pos 200)); grind
      have := pow2Z_pos 200; unfold ratSq at hb2Le hm; grind
    have h203 : pow2Z 203 = 8 * pow2Z 200 := by
      rw [show (203 : Int) = ((3 : Nat) : Int) + 200 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    exact Rat.le_trans (by
      grind only : f64ValRat bn2 + f64ValRat b2 ≤
      pow2Z 203) (pow2Z_le_of_le (by omega))
  obtain ⟨_, haddNO⟩ := fadd_nearestOrOverflow hbnF hb2F
  have hbnF' : f64IsFinite bn2' = true :=
    f64IsFinite_of_nearestOrOverflow_lt haddNO (pow2Z_le_lt_maxFinP_1000 hsum950 (by omega))
  have haddErr := fadd_mixedRnErr hbnF hb2F hbnF'
  unfold MixedRnErr at haddErr; rw [rat_abs_of_nn (Rat.add_nonneg hbnNN hb2NN)] at haddErr
  have hbnNN' : 0 ≤ f64ValRat bn2' := by
    have hnear := fadd_isNearestF64 hbnF hb2F hbnF'
    by_cases hlt : f64ValRat bn2' < 0
    · exfalso; have h0 := hnear.2 0#64 f64IsFinite_zero; rw [f64ValRat_zero] at h0
      rw [show (0 : Rat) - (f64ValRat bn2 + f64ValRat b2) =
        -(f64ValRat bn2 + f64ValRat b2) by grind,
        rat_abs_neg, rat_abs_of_nn (Rat.add_nonneg hbnNN hb2NN), rat_abs_le_iff] at h0; grind
    · grind
  have hstep := rangeSum_step hg0 hj (fun c => ratSq (β c))
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [show j + 1 - g0 = (j - g0) + 1 by omega, Rat.natCast_add]; rfl
  rw [rat_abs_le_iff] at hb2Err haddErr
  have hS2nn : 0 ≤ rangeSum g0 j (fun c => ratSq (β c)) := rangeSum_nonneg fun _ _ _ =>
    ratSq_nonneg _
  have hku : 4 * ((j - g0 : Nat) : Rat) * u64 ≤ 1 / 4 := by
    have := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt u64_pos); grind
  have huProd1 : (1 - u64) * (1 - 4 * ((j - g0 : Nat) : Rat) * u64) ≥ 1 -
    4 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    have :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a :=
      j - g0)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos))
    have := u64_pos; grind
  have huProd2 : (1 + u64) * (1 + 4 * ((j - g0 : Nat) : Rat) * u64) ≤ 1 +
    4 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hku (Rat.le_of_lt u64_pos); have := u64_pos; grind
  have huProd3 : (1 + u64) * (1 + u64) ≤ 1 + 4 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : u64 ≤ 1) (Rat.le_of_lt u64_pos)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j - g0)) (Rat.le_of_lt u64_pos);
      have := u64_pos; grind
  have huProd4 : (1 - u64) * (1 - u64) ≥ 1 - 4 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j - g0)) (Rat.le_of_lt u64_pos);
      have := u64_pos; grind
  have huEta : (1 + u64) * (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) + eta64 ≤
      4 * (((j - g0 : Nat) : Rat) + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hku (Rat.le_of_lt eta64_pos)
    have hm2 := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : u64 ≤ 1) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have hLo1 : (1 - u64) * ((1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c =>
    ratSq (β c)) +
      (1 - u64) * ratSq (β ⟨j,
        hj⟩)) - (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) - eta64 ≤ f64ValRat bn2' := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (by
      unfold ratSq at *; grind :
      (1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c =>
        ratSq (β c)) + (1 - u64) * ratSq (β ⟨j, hj⟩) -
        (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) ≤ f64ValRat bn2 + f64ValRat b2) (by
          have :=
          u64_pos; grind : 0 ≤ 1 - u64)
    have h2 := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : 0 ≤ u64)
      (Rat.add_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := j - g0);
        grind : 0 ≤ 4 * ((j - g0 : Nat) : Rat)) (Rat.le_of_lt eta64_pos)) (Rat.le_of_lt eta64_pos))
    grind
  have hUb1 : f64ValRat bn2' ≤
    (1 + u64) * ((1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
      (1 + u64) * ratSq (β ⟨j,
        hj⟩)) + (1 + u64) * (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) + eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (by
      unfold ratSq at *; grind :
      f64ValRat bn2 + f64ValRat b2 ≤
        (1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
        (1 + u64) * ratSq (β ⟨j, hj⟩) + (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64)) (by
          have :=
          u64_pos; grind : 0 ≤ 1 + u64)
    grind
  have hmL1 := Rat.mul_le_mul_of_nonneg_right huProd1 hS2nn
  have hmL2 := Rat.mul_le_mul_of_nonneg_right huProd4 (ratSq_nonneg (β ⟨j, hj⟩))
  have hmU1 := Rat.mul_le_mul_of_nonneg_right huProd2 hS2nn
  have hmU2 := Rat.mul_le_mul_of_nonneg_right huProd3 (ratSq_nonneg (β ⟨j, hj⟩))
  refine ⟨hb2F, hbnF', hbnNN', ?_, ?_⟩
  · rw [hstep, hsub]; have := eta64_pos; grind
  · rw [hstep, hsub]; grind

/-- Initial active-SGL `scale0 = gw / sqrt(bnorm2)` bounds (`<= std3`). -/
public theorem t2_sgl_act_init_scale {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {S2 : Rat} (hS2lo : pow2Z (-202) ≤ S2) (hS2hi : S2 ≤ pow2Z 240)
    {gw bn2 : BitVec 64} (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hbnF : f64IsFinite bn2 = true)
    (hbnLo : (1 - 16 * u64) * S2 - 16 * eta64 ≤ f64ValRat bn2)
    (hbnUb : f64ValRat bn2 ≤ (1 + 16 * u64) * S2 + 16 * eta64) :
    let bnorm := f64Sqrt bn2
    let sc0 := f64Div gw bnorm
    0 < f64ValRat bn2 ∧ f64IsFinite bnorm = true ∧ 0 < f64ValRat bnorm ∧
    f64IsFinite sc0 = true ∧ pow2Z (-200) ≤ f64ValRat sc0 ∧ f64ValRat sc0 ≤ pow2Z 250 ∧
    (1 - 30 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc0) * S2 ∧
    ratSq (f64ValRat sc0) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) := by
  intro bnorm sc0
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have h16eLe : 16 * eta64 ≤ u64 * S2 := by
    have h1 : 16 * eta64 = pow2Z (-1071) := by
      unfold eta64;
        rw [show (-1071 : Int) = ((4 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 4];
        grind
    have h2 : pow2Z (-255) ≤ u64 * S2 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hS2lo (Rat.le_of_lt u64_pos)
      unfold u64 at hm ⊢; rw [← pow2Z_add] at hm; exact hm
    have h3 : pow2Z (-1071) ≤ pow2Z (-255) := pow2Z_le_of_le (by omega)
    grind
  have hbnLo' : (1 - 17 * u64) * S2 ≤ f64ValRat bn2 := by grind
  have hbnUb' : f64ValRat bn2 ≤ (1 + 17 * u64) * S2 := by grind
  have h32u : 32 * u64 ≤ 1 / 4 := by
    unfold u64; rw [show (32 : Rat) * pow2Z (-53) = pow2Z (-48) by
      rw [show (-48 : Int) = ((5 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 5]; grind]
    rw [show (1 : Rat) / 4 = pow2Z (-2) by
      rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have hS2pos : 0 < S2 := by have := pow2Z_pos (-202); grind
  have hbnPos : 0 < f64ValRat bn2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : (1 / 2 : Rat) ≤ 1 - 17 * u64) (Rat.le_of_lt hS2pos)
    grind
  have hbnFsq : f64IsFinite bnorm = true := (fsqrt_finite_of_nonneg hbnF (Rat.le_of_lt hbnPos)).2
  obtain ⟨hbnNN, hdnSq, hupSq⟩ := sqrt_bracket_rat hbnF (Rat.le_of_lt hbnPos) hbnFsq
  have hbnAbs1000 : (f64ValRat bnorm).abs ≤ pow2Z 1000 := by
    have hbn900 : f64ValRat bn2 ≤ pow2Z 900 := by
      have h1 : (1 + 17 * u64) * S2 ≤ 2 * pow2Z 240 :=
        rat_mul_le_mul_nn (by have := u64_pos; grind) (Rat.le_of_lt hS2pos) (by
          have := u64_pos;
          grind) hS2hi
      have h241 := pow2Z_add_one 240
      exact Rat.le_trans hbnUb' (Rat.le_trans (by
        grind only : (1 + 17 * u64) * S2 ≤
        pow2Z 241) (pow2Z_le_of_le (by omega)))
    have hup := ivNextUp_sqrt_bound hbnF (Rat.le_of_lt hbnPos) hbn900 hbnFsq
    have hB450 : f64ValRat bn2 ≤ ratSq (pow2Z 450) := by
      unfold ratSq; rw [← pow2Z_add];
      exact hbn900
    have hb := hup.2.2.2 (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) hB450
    have hnotNan := isFloatNaN_of_f64IsFinite_true hbnFsq
    have hlt := f64ValRat_lt_nextUp hbnFsq (by
      have h1 := hup.1;
      rwa [f64IsFinite_ivNextUp _ hnotNan] at h1)
    rw [← ivNextUp_valRat_eq_f64NextUp _ hnotNan] at hlt
    have h1 := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : 1 + 8 * u64 ≤ 2) (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 8 * eta64 ≤ pow2Z 450 := by
      unfold eta64; rw [show (8 : Rat) * pow2Z (-1075) = pow2Z (-1072) by
        rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 3];
          grind]
      exact pow2Z_le_of_le (by omega)
    have h452 : pow2Z 452 = 4 * pow2Z 450 := by
      rw [show (452 : Int) = ((2 : Nat) : Int) + 450 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 450; rw [rat_abs_of_nn hbnNN]
    exact Rat.le_trans (by grind only : f64ValRat bnorm ≤ pow2Z 452) (pow2Z_le_of_le (by omega))
  have hnotNan := isFloatNaN_of_f64IsFinite_true hbnFsq
  have hupErr := ivNextUp_finite_and_err hbnFsq hbnAbs1000
  have hdnErr := ivNextDn_finite_and_err hbnFsq hbnAbs1000
  have hupF : f64IsFinite (f64NextUp bnorm) = true := by
    have := hupErr.1;
    rwa [f64IsFinite_ivNextUp _ hnotNan] at this
  have hdnF : f64IsFinite (f64NextDn bnorm) = true := by
    have := hdnErr.1;
    rwa [f64IsFinite_ivNextDn _ hnotNan] at this
  have hupStep : f64ValRat (f64NextUp bnorm) ≤ (1 + 2 * u64) * f64ValRat bnorm + 2 * eta64 := by
    have := hupErr.2.2; rw [ivNextUp_valRat_eq_f64NextUp _ hnotNan, rat_abs_of_nn hbnNN] at this;
      grind
  have hdnStep : (1 - 2 * u64) * f64ValRat bnorm - 2 * eta64 ≤ f64ValRat (f64NextDn bnorm) := by
    have := hdnErr.2.2; rw [ivNextDn_valRat_eq_f64NextDn _ hnotNan, rat_abs_of_nn hbnNN] at this;
      grind
  -- First establish coarse `bnorm ∈ [2^-102, 2^121]` from `hdnSq`/`hupSq` so `2 * eta64 ≤ (1/4) *
  -- u64 * bnorm`!
  have hbnLoCoarse : pow2Z (-102) ≤ f64ValRat bnorm := by
    by_cases hle : pow2Z (-102) ≤ f64ValRat bnorm
    · exact hle
    · exfalso
      have hupLe : f64ValRat (f64NextUp bnorm) ≤ (3 / 2) * pow2Z (-102) := by
        have hm := Rat.mul_le_mul_of_nonneg_right (by
          have := u64_pos;
          grind : 1 + 2 * u64 ≤ 5 / 4) hbnNN
        have he : 2 * eta64 ≤ (1 / 4) * pow2Z (-102) := by
          unfold eta64
          have h1074 : (2 : Rat) * pow2Z (-1075) = pow2Z (-1074) := by
            have := pow2Z_add_one (-1075); rw [show (-1074 : Int) = (-1075) + 1 by omega, this]
          rw [h1074]
          have hq : (1 / 4 : Rat) * pow2Z (-102) = pow2Z (-104) := by
            rw [show (-102 : Int) = ((2 : Nat) : Int) + (-104) by omega, pow2Z_add, pow2Z_nat_eq 2];
              grind
          rw [hq]; exact pow2Z_le_of_le (by omega)
        have := pow2Z_pos (-102); grind
      have hupNN : 0 ≤ f64ValRat (f64NextUp bnorm) := by
        have := hupErr.2.1; rw [ivNextUp_valRat_eq_f64NextUp _ hnotNan] at this; grind
      have hsq : ratSq (f64ValRat (f64NextUp bnorm)) ≤ ratSq ((3 / 2) * pow2Z (-102)) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn hupNN, rat_abs_of_nn (by
          have :=
          pow2Z_pos (-102); grind)]; exact hupLe)
      have hupGe := hupSq hupF
      have hp : ratSq ((3 / 2) * pow2Z (-102)) = (9 / 4) * pow2Z (-204) := by
        unfold ratSq; rw [show ((3 / 2 : Rat) * pow2Z (-102)) * ((3 / 2 : Rat) * pow2Z (-102)) =
          (9 / 4) * (pow2Z (-102) * pow2Z (-102)) by grind, ← pow2Z_add]; rfl
      have h202 : pow2Z (-202) = 4 * pow2Z (-204) := by
        rw [show (-202 : Int) = ((2 : Nat) : Int) + (-204) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      have h1 := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : (3 / 4 : Rat) ≤ 1 - 17 * u64) (Rat.le_of_lt hS2pos)
      have h2 := Rat.mul_le_mul_of_nonneg_left hS2lo (by grind : (0 : Rat) ≤ 3 / 4)
      have := pow2Z_pos (-204); rw [hp] at hsq; grind only
  have h2eLe : 2 * eta64 ≤ (1 / 4) * u64 * f64ValRat bnorm := by
    have hq : (1 / 4 : Rat) * u64 = pow2Z (-55) := by
      unfold u64;
        rw [show (-53 : Int) = ((2 : Nat) : Int) + (-55) by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hbnLoCoarse (show 0 ≤ (1 / 4 : Rat) * u64 by
      rw [hq];
      exact Rat.le_of_lt (pow2Z_pos (-55)))
    have hmulL : (1 / 4 : Rat) * u64 * pow2Z (-102) = pow2Z (-157) := by rw [hq, ← pow2Z_add]; rfl
    rw [hmulL] at hm
    have h1 : 2 * eta64 = pow2Z (-1074) := by
      unfold eta64; have := pow2Z_add_one (-1075);
        rw [show (-1074 : Int) = (-1075) + 1 by omega, this]
    have h2 : pow2Z (-1074) ≤ pow2Z (-157) := pow2Z_le_of_le (by omega)
    grind
  have hbnSqBounds : (1 - 24 * u64) * S2 ≤ ratSq (f64ValRat bnorm) ∧
    ratSq (f64ValRat bnorm) ≤ (1 + 24 * u64) * S2 := by
    have hupLe : f64ValRat (f64NextUp bnorm) ≤ (1 + (9 / 4) * u64) * f64ValRat bnorm := by grind
    have hdnGe : (1 - (9 / 4) * u64) * f64ValRat bnorm ≤ f64ValRat (f64NextDn bnorm) := by grind
    have hdnNN : 0 ≤ f64ValRat (f64NextDn bnorm) := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : (0 : Rat) ≤ 1 - (9 / 4) * u64) hbnNN
      grind only
    have hupNN : 0 ≤ f64ValRat (f64NextUp bnorm) := by
      have := hupErr.2.1; rw [ivNextUp_valRat_eq_f64NextUp _ hnotNan] at this; grind
    have hsqUp : f64ValRat bn2 ≤ ratSq ((1 + (9 / 4) * u64) * f64ValRat bnorm) :=
      Rat.le_trans (hupSq hupF) (rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hupNN, rat_abs_of_nn (Rat.mul_nonneg (by have := u64_pos; grind) hbnNN)];
          exact hupLe))
    have hsqDn : ratSq ((1 - (9 / 4) * u64) * f64ValRat bnorm) ≤ f64ValRat bn2 :=
      Rat.le_trans (rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (by have := u64_pos; grind) hbnNN), rat_abs_of_nn hdnNN];
          exact hdnGe))
        (hdnSq hdnF hdnNN)
    have hu120 : 120 * u64 ≤ 1 := by
      unfold u64; have h128 : (128 : Rat) * pow2Z (-53) = pow2Z (-46) := by
        rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
      have hle := pow2Z_le_of_le (show (-46 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have := pow2Z_pos (-53); grind
    have hu2 : (81 / 16) * (u64 * u64) ≤ (1 / 2) * u64 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : 16 * u64 ≤ 1) (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); grind
    have h1 : ratSq (1 + (9 / 4) * u64) ≤ 1 + 5 * u64 := by unfold ratSq; have := u64_pos; grind
    have h2 : 1 - 5 * u64 ≤ ratSq (1 - (9 / 4) * u64) := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); unfold ratSq; grind
    have hlo : (1 - 24 * u64) * S2 ≤ ratSq (f64ValRat bnorm) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg (f64ValRat bnorm))
      have heq : ratSq ((1 + (9 / 4) * u64) * f64ValRat bnorm) =
        ratSq (1 + (9 / 4) * u64) * ratSq (f64ValRat bnorm) := by
        unfold ratSq; grind
      rw [heq] at hsqUp
      have hfac : (1 - 24 * u64) * (1 + 5 * u64) ≤ 1 - 17 * u64 := by
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos)
        have := u64_pos; grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hfac (Rat.le_of_lt hS2pos)
      have hpos : 0 < 1 + 5 * u64 := by have := u64_pos; grind
      have hle' : (1 + 5 * u64) * ((1 - 24 * u64) * S2) ≤
        (1 + 5 * u64) * ratSq (f64ValRat bnorm) := by grind
      by_cases hlt : ratSq (f64ValRat bnorm) < (1 - 24 * u64) * S2
      · exfalso;
          have := rat_mul_pos hpos (by grind : 0 < (1 - 24 * u64) * S2 - ratSq (f64ValRat bnorm));
          grind
      · grind
    have hhi : ratSq (f64ValRat bnorm) ≤ (1 + 24 * u64) * S2 := by
      have hm2 := Rat.mul_le_mul_of_nonneg_right h2 (ratSq_nonneg (f64ValRat bnorm))
      have heq : ratSq ((1 - (9 / 4) * u64) * f64ValRat bnorm) =
        ratSq (1 - (9 / 4) * u64) * ratSq (f64ValRat bnorm) := by
        unfold ratSq; grind
      rw [heq] at hsqDn
      have hfac : 1 + 17 * u64 ≤ (1 + 24 * u64) * (1 - 5 * u64) := by
        have h120 : 120 * u64 ≤ 1 := by
          unfold u64; have h128 : (128 : Rat) * pow2Z (-53) = pow2Z (-46) := by
            rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 7];
              grind
          have h1' : pow2Z (-46) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have := pow2Z_pos (-53); grind
        have := Rat.mul_le_mul_of_nonneg_right h120 (Rat.le_of_lt u64_pos); have := u64_pos; grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hfac (Rat.le_of_lt hS2pos)
      have hpos : 0 < 1 - 5 * u64 := by have := u64_pos; grind
      have hle' : (1 - 5 * u64) * ratSq (f64ValRat bnorm) ≤
        (1 - 5 * u64) * ((1 + 24 * u64) * S2) := by grind
      by_cases hgt : (1 + 24 * u64) * S2 < ratSq (f64ValRat bnorm)
      · exfalso;
          have := rat_mul_pos hpos (by grind : 0 < ratSq (f64ValRat bnorm) - (1 + 24 * u64) * S2);
          grind
      · grind
    exact ⟨hlo, hhi⟩
  have hbnRange : pow2Z (-102) ≤ f64ValRat bnorm ∧ f64ValRat bnorm ≤ pow2Z 121 := by
    have hhi : ratSq (f64ValRat bnorm) ≤ ratSq (pow2Z 121) := by
      have hp : ratSq (pow2Z 121) = pow2Z 242 := by unfold ratSq; rw [← pow2Z_add]; rfl
      have h242 : 2 * pow2Z 240 ≤ pow2Z 242 := by
        rw [show (242 : Int) = ((2 : Nat) : Int) + 240 by omega, pow2Z_add, pow2Z_nat_eq 2]
        have := pow2Z_pos 240; grind
      have h1 := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : 1 + 24 * u64 ≤ 2) (Rat.le_of_lt hS2pos)
      have h2 := Rat.mul_le_mul_of_nonneg_left hS2hi (by decide : (0 : Rat) ≤ 2)
      rw [hp]; grind only
    exact ⟨hbnLoCoarse, rat_le_of_sq_le hbnNN (Rat.le_of_lt (pow2Z_pos 121)) hhi⟩
  have hbnormPos : 0 < f64ValRat bnorm := by have := pow2Z_pos (-102); grind
  have hdivRange : pow2Z (-171) ≤ f64ValRat gw / f64ValRat bnorm ∧
    f64ValRat gw / f64ValRat bnorm ≤ pow2Z 202 := by
    rw [hgwV]
    have hlo : pow2Z (-171) ≤ P.gWeight gF / f64ValRat bnorm := by
      rw [rat_le_div_iff hbnormPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hbnRange.2 (Rat.le_of_lt (pow2Z_pos (-171)))
      rw [← pow2Z_add] at hm; exact Rat.le_trans hm hgwLo
    have hhi : P.gWeight gF / f64ValRat bnorm ≤ pow2Z 202 := by
      rw [rat_div_le_iff hbnormPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hbnRange.1 (Rat.le_of_lt (pow2Z_pos 202))
      rw [← pow2Z_add] at hm; exact Rat.le_trans hgwHi hm
    exact ⟨hlo, hhi⟩
  have hdiv950 : (f64ValRat gw / f64ValRat bnorm).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (by have := pow2Z_pos (-171); grind)]
    exact Rat.le_trans hdivRange.2 (pow2Z_le_of_le (by omega))
  obtain ⟨_, hdivNO⟩ := fdiv_nearestOrOverflow hgwF hbnFsq (by grind)
  have hsc0F : f64IsFinite sc0 = true :=
    f64IsFinite_of_nearestOrOverflow_lt hdivNO (pow2Z_le_lt_maxFinP_1000 hdiv950 (by omega))
  have hdivErr := fdiv_mixedRnErr hgwF hbnFsq (by grind) hsc0F
  unfold MixedRnErr at hdivErr
  have hdivNN0 : 0 ≤ f64ValRat gw / f64ValRat bnorm := by have := pow2Z_pos (-171); grind
  rw [rat_abs_of_nn hdivNN0, rat_abs_le_iff] at hdivErr
  have heDiv : eta64 ≤ (1 / 4) * u64 * (f64ValRat gw / f64ValRat bnorm) := by
    have h1 : pow2Z (-226) ≤ (1 / 4) * u64 * (f64ValRat gw / f64ValRat bnorm) := by
      have hq : (1 / 4 : Rat) * u64 = pow2Z (-55) := by
        unfold u64;
          rw [show (-53 : Int) = ((2 : Nat) : Int) + (-55) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      have hm := Rat.mul_le_mul_of_nonneg_left hdivRange.1 (show 0 ≤ (1 / 4 : Rat) * u64 by
        rw [hq];
        exact Rat.le_of_lt (pow2Z_pos (-55)))
      have hmulL : (1 / 4 : Rat) * u64 * pow2Z (-171) = pow2Z (-226) := by rw [hq, ← pow2Z_add]; rfl
      rwa [hmulL] at hm
    have h2 : eta64 ≤ pow2Z (-226) := by unfold eta64; exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans h2 h1
  have hscLo : (1 - (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm) ≤ f64ValRat sc0 := by grind
  have hscUb : f64ValRat sc0 ≤ (1 + (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm) := by grind
  have hscRange : pow2Z (-200) ≤ f64ValRat sc0 ∧ f64ValRat sc0 ≤ pow2Z 250 := by
    have h1 : pow2Z (-200) ≤ (1 / 2) * pow2Z (-171) := by
      rw [show (-171 : Int) = (-172) + 1 by omega, pow2Z_add_one (-172)]
      have := pow2Z_le_of_le (show (-200 : Int) ≤ -172 by omega); grind
    have h2 : 2 * pow2Z 202 ≤ pow2Z 250 := by
      rw [← pow2Z_add_one 202]; exact pow2Z_le_of_le (by omega)
    have hA := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : (1 / 2 : Rat) ≤ 1 - (5 / 4) * u64)
      (by have := pow2Z_pos (-171); grind : 0 ≤ f64ValRat gw / f64ValRat bnorm)
    have hB := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : 1 + (5 / 4) * u64 ≤ 2)
      (by have := pow2Z_pos (-171); grind : 0 ≤ f64ValRat gw / f64ValRat bnorm)
    have hC := Rat.mul_le_mul_of_nonneg_left hdivRange.1 (by grind : (0 : Rat) ≤ 1 / 2)
    have hD := Rat.mul_le_mul_of_nonneg_left hdivRange.2 (by decide : (0 : Rat) ≤ 2)
    grind only
  have hsc0NN : 0 ≤ f64ValRat sc0 := by have := pow2Z_pos (-200); grind
  have hdivNN : 0 ≤ f64ValRat gw / f64ValRat bnorm := by have := pow2Z_pos (-171); grind
  have hscSqLo : (1 - 30 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc0) * S2 := by
    have hsq1 : ratSq ((1 - (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm)) ≤
      ratSq (f64ValRat sc0) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (by
          have := u64_pos;
          grind) hdivNN), rat_abs_of_nn hsc0NN]; exact hscLo)
    have hm := Rat.mul_le_mul_of_nonneg_right hsq1 (Rat.le_of_lt hS2pos)
    have heq : ratSq ((1 - (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm)) * S2 =
        ratSq (1 - (5 / 4) * u64) * (ratSq (P.gWeight gF) * (S2 / ratSq (f64ValRat bnorm))) := by
      have aux : ∀ a b c d : Rat,
        c ≠ 0 → (a * (b / c)) * (a * (b / c)) * d = (a * a) * ((b * b) * (d / (c * c))) :=
        fun a b c d hc => by grind
      rw [hgwV]; unfold ratSq;
        exact aux (1 - (5 / 4) * u64) (P.gWeight gF) (f64ValRat bnorm) S2 (by grind)
    rw [heq] at hm
    have hSdiv : 1 / (1 + 24 * u64) ≤ S2 / ratSq (f64ValRat bnorm) := by
      rw [rat_div_le_iff (by have := u64_pos; grind : 0 < 1 + 24 * u64)]
      have h1 :=
        rat_div_le_div_of_nonneg_right hbnSqBounds.2 (show 0 <
        ratSq (f64ValRat bnorm) from rat_mul_pos hbnormPos hbnormPos)
      have hne : ratSq (f64ValRat bnorm) ≠ 0 := by
        have := rat_mul_pos hbnormPos hbnormPos;
        unfold ratSq; grind
      have hcan : ratSq (f64ValRat bnorm) / ratSq (f64ValRat bnorm) = 1 := by grind
      have hdist : (1 + 24 * u64) * S2 / ratSq (f64ValRat bnorm) =
        (S2 / ratSq (f64ValRat bnorm)) * (1 + 24 * u64) := by grind
      rw [hcan, hdist] at h1; exact h1
    have hfrac : (1 - 30 * u64) * (1 + 24 * u64) ≤ ratSq (1 - (5 / 4) * u64) := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos)
      have := u64_pos; unfold ratSq; grind
    have hdivLe : 1 - 30 * u64 ≤ ratSq (1 - (5 / 4) * u64) * (1 / (1 + 24 * u64)) := by
      have hpos : 0 < 1 + 24 * u64 := by have := u64_pos; grind
      have h1 := rat_div_le_div_of_nonneg_right hfrac hpos
      have hne : 1 + 24 * u64 ≠ 0 := by grind
      grind
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_left hSdiv (Rat.mul_nonneg (ratSq_nonneg (1 -
      (5 / 4) * u64)) (ratSq_nonneg (P.gWeight gF)))
    have hm2 := Rat.mul_le_mul_of_nonneg_right hdivLe (ratSq_nonneg (P.gWeight gF))
    grind
  have hscSqUb : ratSq (f64ValRat sc0) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) := by
    have hsq1 : ratSq (f64ValRat sc0) ≤
      ratSq ((1 + (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm)) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hsc0NN, rat_abs_of_nn (Rat.mul_nonneg (by
          have := u64_pos;
          grind) hdivNN)]; exact hscUb)
    have hm := Rat.mul_le_mul_of_nonneg_right hsq1 (Rat.le_of_lt hS2pos)
    have heq : ratSq ((1 + (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm)) * S2 =
        ratSq (1 + (5 / 4) * u64) * (ratSq (P.gWeight gF) * (S2 / ratSq (f64ValRat bnorm))) := by
      have aux : ∀ a b c d : Rat,
        c ≠ 0 → (a * (b / c)) * (a * (b / c)) * d = (a * a) * ((b * b) * (d / (c * c))) :=
        fun a b c d hc => by grind
      rw [hgwV]; unfold ratSq;
        exact aux (1 + (5 / 4) * u64) (P.gWeight gF) (f64ValRat bnorm) S2 (by grind)
    rw [heq] at hm
    have hSdiv : S2 / ratSq (f64ValRat bnorm) ≤ 1 / (1 - 24 * u64) := by
      rw [rat_div_le_iff (show 0 < ratSq (f64ValRat bnorm) from rat_mul_pos hbnormPos hbnormPos)]
      have h1 := rat_div_le_div_of_nonneg_right hbnSqBounds.1 (by
        have := u64_pos;
        grind : 0 < 1 - 24 * u64)
      have hne : 1 - 24 * u64 ≠ 0 := by have := u64_pos; grind
      have hcan : (1 - 24 * u64) * S2 / (1 - 24 * u64) = S2 := by grind
      have hdist : ratSq (f64ValRat bnorm) / (1 - 24 * u64) =
        (1 / (1 - 24 * u64)) * ratSq (f64ValRat bnorm) := by grind
      rw [hcan, hdist] at h1; exact h1
    have hfrac : ratSq (1 + (5 / 4) * u64) ≤ (1 + 30 * u64) * (1 - 24 * u64) := by
      have h800 : 800 * u64 ≤ 1 := by
        unfold u64; have h1024 : (1024 : Rat) * pow2Z (-53) = pow2Z (-43) := by
          rw [show (-43 : Int) = ((10 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 10];
            grind
        have h1 : pow2Z (-43) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have := pow2Z_pos (-53); grind
      have hu2 := Rat.mul_le_mul_of_nonneg_right h800 (Rat.le_of_lt u64_pos)
      have := u64_pos; unfold ratSq; grind
    have hdivLe : ratSq (1 + (5 / 4) * u64) * (1 / (1 - 24 * u64)) ≤ 1 + 30 * u64 := by
      have hpos : 0 < 1 - 24 * u64 := by have := u64_pos; grind
      have h1 := rat_div_le_div_of_nonneg_right hfrac hpos
      have hne : 1 - 24 * u64 ≠ 0 := by grind
      grind
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_left hSdiv (Rat.mul_nonneg (ratSq_nonneg (1 +
      (5 / 4) * u64)) (ratSq_nonneg (P.gWeight gF)))
    have hm2 := Rat.mul_le_mul_of_nonneg_right hdivLe (ratSq_nonneg (P.gWeight gF))
    grind
  exact ⟨hbnPos, hbnFsq, hbnormPos, hsc0F, hscRange.1, hscRange.2, hscSqLo, hscSqUb⟩

/-- Single-step `usq_hi = f64_add_hi(usq_hi, f64_mul_hi(uj, uj))` bound for active `GROUP_SGL`
(`m ≤ 4`) using tight `(31 / 10) * u64` specs (`<= std3`). -/
public theorem t2_sgl_act_usq_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {j : Nat} (hg0 : P.g0 gF ≤ j) (hj : j < P.g1 gF) (hk4 : j - P.g0 gF < 4)
    {sc bj usq : BitVec 64} (hscF : f64IsFinite sc = true)
    (hscLo : pow2Z (-250) ≤ f64ValRat sc) (_hscHi : f64ValRat sc ≤ pow2Z 250)
    (_hS2lo : pow2Z (-202) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)))
    (hScS2 : ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      ratSq (β c)) ≤ 2 * ratSq (P.gWeight gF))
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j,
      Nat.lt_of_lt_of_le hj (P.g1_le_p gF)⟩)
    (husqNN : 0 ≤ f64ValRat usq)
    (husqLo : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c =>
      ratSq (β c))) -
        ((j - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usq)
    (husqUb : f64ValRat usq ≤
        (1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) *
          (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c => ratSq (β c))) +
        ((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)) :
    let uj := f64Mul sc bj
    let _hjP := Nat.lt_of_lt_of_le hj (P.g1_le_p gF)
    f64IsFinite uj = true ∧
    (f64ValRat uj).abs ≤ 2 * P.gWeight gF ∧
    (f64ValRat uj * f64ValRat uj).abs ≤ pow2Z 950 ∧
    ∀ sqj : BitVec 64,
      f64ValRat uj * f64ValRat uj ≤ f64ValRat sqj →
      f64ValRat sqj ≤ f64ValRat uj * f64ValRat uj +
        (31 / 10) * u64 * (f64ValRat uj * f64ValRat uj).abs + 4 * eta64 →
      (f64ValRat usq + f64ValRat sqj).abs ≤ pow2Z 950 ∧
      ∀ usq' : BitVec 64,
        f64ValRat usq + f64ValRat sqj ≤ f64ValRat usq' →
        f64ValRat usq' ≤ f64ValRat usq + f64ValRat sqj +
          (31 / 10) * u64 * (f64ValRat usq + f64ValRat sqj).abs + 4 * eta64 →
        0 ≤ f64ValRat usq' ∧
        (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (j + 1) (fun c =>
          ratSq (β c))) -
            ((j + 1 - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usq' ∧
        f64ValRat usq' ≤
            (1 + ((53 / 10) + (32 / 10) * ((j + 1 - P.g0 gF : Nat) : Rat)) * u64) *
              (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (j + 1) (fun c => ratSq (β c))) +
            ((j + 1 - P.g0 gF : Nat) : Rat) * pow2Z (-968) := by
  intro uj hjP
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hscNN : 0 ≤ f64ValRat sc := by have := pow2Z_pos (-250); grind
  -- `ratSq (sc * β_j) ≤ ratSq sc * S2 ≤ 2 * gw²`, so `|sc * β_j| ≤ (3/2) * gw ≤ 2 * pow2Z 100`!
  have hbjSqLe : ratSq (β ⟨j, hjP⟩) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) := by
    unfold rangeSum
    have := finSum_ite_eq ⟨j, hjP⟩ (ratSq (β ⟨j, hjP⟩))
    rw [← this]; exact finSum_le fun c => by
      split
      · rename_i hc; subst hc; simp only [hg0, hj, and_self, ↓reduceIte]; exact Rat.le_refl
      · split; exact ratSq_nonneg _; exact Rat.le_refl
  have hprodSq : ratSq (f64ValRat sc * f64ValRat bj) ≤ 2 * ratSq (P.gWeight gF) := by
    rw [hbjV, show ratSq (f64ValRat sc * β ⟨j, hjP⟩) = ratSq (f64ValRat sc) * ratSq (β ⟨j,
      hjP⟩) by unfold ratSq; grind]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg _)) hScS2
  have hprodAbs : (f64ValRat sc * f64ValRat bj).abs ≤ (3 / 2) * P.gWeight gF := by
    have h1 : 2 * ratSq (P.gWeight gF) ≤ ratSq ((3 / 2) * P.gWeight gF) := by
      have := ratSq_nonneg (P.gWeight gF); unfold ratSq at this ⊢; grind
    exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by
      rw [rat_abs_sq];
      exact Rat.le_trans hprodSq h1)
  have hprod950 : (f64ValRat sc * f64ValRat bj).abs ≤ pow2Z 950 := by
    have h1 : (3 / 2) * P.gWeight gF ≤ pow2Z 101 := by
      have h101 := pow2Z_add_one 100; have := pow2Z_pos 100; grind
    exact Rat.le_trans hprodAbs (Rat.le_trans h1 (pow2Z_le_of_le (by omega)))
  obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow hscF hbjF
  have hujF : f64IsFinite uj = true :=
    f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000 hprod950 (by omega))
  have hujErr := fmul_mixedRnErr hscF hbjF hujF
  unfold MixedRnErr at hujErr
  have hu32 : 32 * u64 ≤ 1 / 4 := by
    unfold u64; rw [show (32 : Rat) * pow2Z (-53) = pow2Z (-48) by
      rw [show (-48 : Int) = ((5 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 5]; grind]
    rw [show (1 : Rat) / 4 = pow2Z (-2) by
      rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have heTiny : 4 * (f64ValRat sc * f64ValRat bj).abs * eta64 + 8 * eta64 ≤ pow2Z (-970) := by
    have h1 : 4 * (f64ValRat sc * f64ValRat bj).abs ≤ pow2Z 103 := by
      have h103 : pow2Z 103 = 8 * pow2Z 100 := by
        rw [show (103 : Int) = ((3 : Nat) : Int) + 100 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
      have := pow2Z_pos 100; grind only
    have hm := pow2Z_mul_le_z (by have := rat_abs_nonneg (f64ValRat sc * f64ValRat bj); grind)
      (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z_z (by omega : (103 : Int) + (-1075) ≤ -972)
    have h8e : 8 * eta64 ≤ pow2Z (-972) := by
      unfold eta64; have h1' : (8 : Rat) * pow2Z (-1075) = pow2Z (-1072) := by
        rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 3];
          grind
      rw [h1']; exact pow2Z_le_of_le (by omega)
    have h971 := pow2Z_add_one (-972)
    exact Rat.le_trans (by grind only : _ ≤ pow2Z (-971)) (pow2Z_le_of_le (by omega))
  have hujAbs : (f64ValRat uj).abs ≤ 2 * P.gWeight gF := by
    have htri :=
      rat_abs_add_le (f64ValRat sc * f64ValRat bj) (f64ValRat uj - f64ValRat sc * f64ValRat bj)
    rw [show (f64ValRat sc * f64ValRat bj) + (f64ValRat uj - f64ValRat sc * f64ValRat bj) =
      f64ValRat uj by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : u64 ≤ 1 / 4) (rat_abs_nonneg (f64ValRat sc * f64ValRat bj))
    have he : eta64 ≤ (1 / 8) * P.gWeight gF := by
      unfold eta64; have h1 : pow2Z (-1075) ≤ (1 / 8) * pow2Z (-50) := by
        rw [show (-50 : Int) = ((3 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 3]
        have := pow2Z_le_of_le (show (-1075 : Int) ≤ -53 by omega); grind
      grind
    grind only
  have hujSq950 : (f64ValRat uj * f64ValRat uj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (show 0 ≤ f64ValRat uj * f64ValRat uj from ratSq_nonneg _)]
    have h1 : (f64ValRat uj).abs ≤ pow2Z 101 := by
      have h101 := pow2Z_add_one 100; grind
    have hsq : ratSq (f64ValRat uj) ≤ ratSq (pow2Z 101) :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 101))]; exact h1)
    have hp : ratSq (pow2Z 101) = pow2Z 202 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rw [hp] at hsq; exact Rat.le_trans hsq (pow2Z_le_of_le (by omega))
  -- Exact lower & upper bounds on `ratSq (f64ValRat uj)` in terms of `ratSq (sc * β_j)`:
  have hujSqBounds : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j,
    hjP⟩)) - pow2Z (-969) ≤
        f64ValRat uj * f64ValRat uj ∧
      f64ValRat uj * f64ValRat uj ≤
        (1 + (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩)) + pow2Z (-970) := by
    have hPeq : ratSq (f64ValRat sc) * ratSq (β ⟨j,
      hjP⟩) = ratSq (f64ValRat sc * f64ValRat bj) := by
      rw [hbjV]; unfold ratSq; grind
    rw [hPeq]
    have h1 := rat_abs_le_iff.mp hujErr
    have hexp : ratSq (f64ValRat uj) = ratSq (f64ValRat sc * f64ValRat bj) +
        2 * (f64ValRat sc * f64ValRat bj) * (f64ValRat uj - f64ValRat sc * f64ValRat bj) +
        ratSq (f64ValRat uj - f64ValRat sc * f64ValRat bj) := by unfold ratSq; grind
    have hcross : (2 * (f64ValRat sc * f64ValRat bj) * (f64ValRat uj -
      f64ValRat sc * f64ValRat bj)).abs ≤
        2 * u64 * ratSq (f64ValRat sc * f64ValRat bj) +
          2 * (f64ValRat sc * f64ValRat bj).abs * eta64 := by
      rw [rat_abs_mul, rat_abs_mul, rat_abs_of_nn (by decide : (0 : Rat) ≤ 2)]
      have hm := Rat.mul_le_mul_of_nonneg_left hujErr (by
        have :=
        rat_abs_nonneg (f64ValRat sc * f64ValRat bj); grind :
        0 ≤ 2 * (f64ValRat sc * f64ValRat bj).abs)
      have hsq : (f64ValRat sc * f64ValRat bj).abs * (f64ValRat sc * f64ValRat bj).abs =
          ratSq (f64ValRat sc * f64ValRat bj) := rat_abs_sq _
      grind
    have herrSq : ratSq (f64ValRat uj - f64ValRat sc * f64ValRat bj) ≤
        (5 / 1000) * u64 * ratSq (f64ValRat sc * f64ValRat bj) +
          2 * (f64ValRat sc * f64ValRat bj).abs * eta64 + 2 * eta64 := by
      have h2 : ratSq (f64ValRat uj - f64ValRat sc * f64ValRat bj) ≤
          ratSq (u64 * (f64ValRat sc * f64ValRat bj).abs + eta64) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
            (rat_abs_nonneg _)) (Rat.le_of_lt eta64_pos))]
          exact hujErr)
      have hsq : ratSq (u64 * (f64ValRat sc * f64ValRat bj).abs + eta64) =
          (u64 * u64) * ratSq (f64ValRat sc * f64ValRat bj) +
          2 * u64 * (f64ValRat sc * f64ValRat bj).abs * eta64 + eta64 * eta64 := by
        have := rat_abs_sq (f64ValRat sc * f64ValRat bj); unfold ratSq at this ⊢; grind
      have hu2 : u64 * u64 ≤ (5 / 1000) * u64 := by
        have h1000 : 200 * u64 ≤ 1 := by
          unfold u64; have h256 : (256 : Rat) * pow2Z (-53) = pow2Z (-45) := by
            rw [show (-45 : Int) = ((8 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 8];
              grind
          have h1' : pow2Z (-45) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have := pow2Z_pos (-53); grind
        have := Rat.mul_le_mul_of_nonneg_right h1000 (Rat.le_of_lt u64_pos); grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hu2 (ratSq_nonneg (f64ValRat sc * f64ValRat bj))
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : u64 ≤ 1)
        (Rat.mul_nonneg (rat_abs_nonneg (f64ValRat sc * f64ValRat bj)) (Rat.le_of_lt eta64_pos))
      have he2 : eta64 * eta64 ≤ eta64 := by
        have := Rat.mul_le_mul_of_nonneg_right (by
          unfold eta64; rw [← pow2Z_zero];
          exact pow2Z_le_of_le (by omega) : eta64 ≤ 1)
          (Rat.le_of_lt eta64_pos); grind
      rw [hsq] at h2; have := eta64_pos; grind only
    have h969 : pow2Z (-970) ≤ pow2Z (-969) := pow2Z_le_of_le (by omega)
    have haeNN : 0 ≤ (f64ValRat sc * f64ValRat bj).abs * eta64 :=
      Rat.mul_nonneg (rat_abs_nonneg _) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hcross; have := ratSq_nonneg (f64ValRat uj - f64ValRat sc * f64ValRat bj)
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg (f64ValRat sc * f64ValRat bj))
    have := eta64_pos
    change _ ≤ ratSq (f64ValRat uj) ∧ ratSq (f64ValRat uj) ≤ _; grind
  refine ⟨hujF, hujAbs, hujSq950, fun sqj hsqGe hsqLe => ?_⟩
  rw [rat_abs_of_nn (show 0 ≤ f64ValRat uj * f64ValRat uj from ratSq_nonneg _)] at hsqLe
  have hsqNN : 0 ≤ f64ValRat sqj := Rat.le_trans (ratSq_nonneg _) hsqGe
  have hsqUb : f64ValRat sqj ≤ (1 + (52 / 10) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j,
    hjP⟩)) + 2 * pow2Z (-970) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hujSqBounds.2 (by
      have := u64_pos;
      grind : 0 ≤ 1 + (31 / 10) * u64)
    have hprod : (1 + (31 / 10) * u64) * (1 + (2005 / 1000) * u64) ≤ 1 + (52 / 10) * u64 := by
      have hu2 : (31 / 10) * (2005 / 1000) * (u64 * u64) ≤ (95 / 1000) * u64 := by
        have h100 : 100 * u64 ≤ 1 := by
          unfold u64; have h128 : (128 : Rat) * pow2Z (-53) = pow2Z (-46) := by
            rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 7];
              grind
          have h1' : pow2Z (-46) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have := pow2Z_pos (-53); grind
        have := Rat.mul_le_mul_of_nonneg_right h100 (Rat.le_of_lt u64_pos)
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); grind
      grind
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_right hprod (Rat.mul_nonneg (ratSq_nonneg (f64ValRat sc))
      (ratSq_nonneg (β ⟨j, hjP⟩)))
    have h4e : (1 + (31 / 10) * u64) * pow2Z (-970) + 4 * eta64 ≤ 2 * pow2Z (-970) := by
      have h1 : 4 * eta64 ≤ (1 / 2) * pow2Z (-970) := by
        unfold eta64; have h4 : (4 : Rat) * pow2Z (-1075) = pow2Z (-1073) := by
          rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
            grind
        have h2 : (1 / 2 : Rat) * pow2Z (-970) = pow2Z (-971) := by
          rw [show (-970 : Int) = (-971) + 1 by omega, pow2Z_add_one]; grind
        rw [h4, h2]; exact pow2Z_le_of_le (by omega)
      have h2 := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : 1 + (31 / 10) * u64 ≤ 3 / 2) (Rat.le_of_lt (pow2Z_pos (-970)))
      grind only
    grind
  have hsum950 : (f64ValRat usq + f64ValRat sqj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.add_nonneg husqNN hsqNN)]
    have hkLe4 : ((j - P.g0 gF : Nat) : Rat) ≤ 4 :=
      (show ((4 : Nat) : Rat) = 4 from rfl) ▸ Rat.natCast_le_natCast.mpr (by omega)
    have hrgLe : rangeSum (P.g0 gF) j (fun c =>
      ratSq (β c)) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) := by
      unfold rangeSum; exact finSum_le fun c => by
        by_cases h1 : P.g0 gF ≤ c.val ∧ c.val < j
        · simp only [h1, and_self, show c.val < P.g1 gF by omega, ↓reduceIte]; exact Rat.le_refl
        · simp only [h1, ↓reduceIte]; split; exact ratSq_nonneg _; exact Rat.le_refl
    have hA : f64ValRat usq ≤ 4 * ratSq (P.gWeight gF) + 4 * pow2Z (-968) := by
      have h1 : 1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64 ≤ 2 := by
        have hm := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt u64_pos); have := u64_pos;
          grind
      have h2 := Rat.mul_le_mul_of_nonneg_left hrgLe (ratSq_nonneg (f64ValRat sc))
      have h3 := rat_mul_le_mul_nn (by
        have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := j - P.g0 gF)) (Rat.le_of_lt u64_pos);
        have := u64_pos; grind :
          0 ≤ 1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64)
        (Rat.mul_nonneg (ratSq_nonneg _) (rangeSum_nonneg fun _ _ _ =>
          ratSq_nonneg _)) h1 (Rat.le_trans h2 hScS2)
      have h4 := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt (pow2Z_pos (-968)))
      grind only
    have hB : f64ValRat sqj ≤ 4 * ratSq (P.gWeight gF) + 2 * pow2Z (-970) := by
      have h1 : 1 + (52 / 10) * u64 ≤ 2 := by have := u64_pos; grind
      have h2 := Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg (f64ValRat sc))
      have h3 := rat_mul_le_mul_nn (by
        have := u64_pos;
        grind : 0 ≤ 1 +
        (52 / 10) *
        u64) (Rat.mul_nonneg (ratSq_nonneg _) (ratSq_nonneg _)) h1 (Rat.le_trans h2 hScS2)
      grind only
    have hgw2 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
      have h1 : ratSq (P.gWeight gF) ≤ ratSq (pow2Z 100) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.le_of_lt hgwPos),
          rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
      unfold ratSq at h1 ⊢; rw [← pow2Z_add] at h1; exact h1
    have hp1 : 4 * pow2Z (-968) + 2 * pow2Z (-970) ≤ pow2Z 200 := by
      have := pow2Z_le_of_le (show (-968 : Int) ≤ 196 by omega);
        have := pow2Z_le_of_le (show (-970 : Int) ≤ 196 by omega)
      have h200 : pow2Z 200 = 16 * pow2Z 196 := by
        rw [show (200 : Int) = ((4 : Nat) : Int) + 196 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      have := pow2Z_pos 196; grind
    have h204 : pow2Z 204 = 16 * pow2Z 200 := by
      rw [show (204 : Int) = ((4 : Nat) : Int) + 200 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
    have := pow2Z_pos 200
    exact Rat.le_trans (by
      grind only : f64ValRat usq + f64ValRat sqj ≤
      pow2Z 204) (pow2Z_le_of_le (by omega))
  refine ⟨hsum950, fun usq' hGe hLe => ?_⟩
  rw [rat_abs_of_nn (Rat.add_nonneg husqNN hsqNN)] at hLe
  have hstep := rangeSum_step hg0 hjP (fun c => ratSq (β c))
  have hsub : ((j + 1 - P.g0 gF : Nat) : Rat) = ((j - P.g0 gF : Nat) : Rat) + 1 := by
    rw [show j + 1 - P.g0 gF = (j - P.g0 gF) + 1 by omega, Rat.natCast_add]; rfl
  refine ⟨Rat.le_trans (Rat.add_nonneg husqNN hsqNN) hGe, ?_, ?_⟩
  · rw [hstep, hsub]; grind
  · have hkLe4 : ((j - P.g0 gF : Nat) : Rat) ≤ 4 :=
      (show ((4 : Nat) : Rat) = 4 from rfl) ▸ Rat.natCast_le_natCast.mpr (by omega)
    have hS2jNN : 0 ≤ ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c => ratSq (β c)) :=
      Rat.mul_nonneg (ratSq_nonneg _) (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    have hbjNN : 0 ≤ ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩) :=
      Rat.mul_nonneg (ratSq_nonneg _) (ratSq_nonneg _)
    have hcf1 : (1 + (31 / 10) * u64) * (1 +
      ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) ≤
        1 + ((53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1)) * u64 := by
      have hprod : (31 / 10) * ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64 ≤
        1 / 10 := by
        have h1 : (53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat) ≤ 20 := by grind
        have h2 : 1000 * u64 ≤ 1 := by
          unfold u64; have h1024 : (1024 : Rat) * pow2Z (-53) = pow2Z (-43) := by
            rw [show (-43 : Int) = ((10 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 10];
              grind
          have h1' : pow2Z (-43) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have := pow2Z_pos (-53); grind
        have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos); grind
      have := Rat.mul_le_mul_of_nonneg_right hprod (Rat.le_of_lt u64_pos); grind
    have hcf2 : (1 + (31 / 10) * u64) * (1 + (52 / 10) * u64) ≤
        1 + ((53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1)) * u64 := by
      have hprod : (31 / 10) * (52 / 10) * u64 ≤ 1 / 10 := by
        have h200 : 200 * u64 ≤ 1 := by
          unfold u64; have h256 : (256 : Rat) * pow2Z (-53) = pow2Z (-45) := by
            rw [show (-45 : Int) = ((8 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 8];
              grind
          have h1' : pow2Z (-45) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have := pow2Z_pos (-53); grind
        have := u64_pos; grind
      have := Rat.mul_le_mul_of_nonneg_right hprod (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j - P.g0 gF)) (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); grind
    have htail : (1 + (31 / 10) * u64) * (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968) +
      2 * pow2Z (-970)) + 4 * eta64 ≤
        (((j - P.g0 gF : Nat) : Rat) + 1) * pow2Z (-968) := by
      have h1 : (31 / 10) * u64 * (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)) ≤
        (1 / 8) * pow2Z (-968) := by
        have hm := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt (pow2Z_pos (-968)))
        have hm2 := Rat.mul_le_mul_of_nonneg_left hm (by
          have := u64_pos;
          grind : 0 ≤ (31 / 10) * u64)
        have hm3 := Rat.mul_le_mul_of_nonneg_right (by
          have := u64_pos;
          grind : (31 / 10) * u64 * 4 ≤ 1 / 8)
          (Rat.le_of_lt (pow2Z_pos (-968)))
        grind
      have h2 : (1 + (31 / 10) * u64) * (2 * pow2Z (-970)) ≤ (3 / 4) * pow2Z (-968) := by
        have h968 : pow2Z (-968) = 4 * pow2Z (-970) := by
          rw [show (-968 : Int) = ((2 : Nat) : Int) + (-970) by omega, pow2Z_add, pow2Z_nat_eq 2];
            grind
        have hm := Rat.mul_le_mul_of_nonneg_right (by
          have := u64_pos;
          grind : 1 + (31 / 10) * u64 ≤ 3 / 2)
          (by have := pow2Z_pos (-970); grind : 0 ≤ 2 * pow2Z (-970))
        rw [h968]; grind only
      have h3 : 4 * eta64 ≤ (1 / 8) * pow2Z (-968) := by
        unfold eta64; have h4 : (4 : Rat) * pow2Z (-1075) = pow2Z (-1073) := by
          rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
            grind
        have h8 : (1 / 8 : Rat) * pow2Z (-968) = pow2Z (-971) := by
          rw [show (-968 : Int) = ((3 : Nat) : Int) + (-971) by omega, pow2Z_add, pow2Z_nat_eq 3];
            grind
        rw [h4, h8]; exact pow2Z_le_of_le (by omega)
      grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left (by
      grind : f64ValRat usq + f64ValRat sqj ≤
      ((1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) *
        (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c =>
          ratSq (β c))) + ((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)) +
      ((1 + (52 / 10) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩)) + 2 * pow2Z (-970)))
      (by have := u64_pos; grind : 0 ≤ 1 + (31 / 10) * u64)
    have hmA := Rat.mul_le_mul_of_nonneg_right hcf1 hS2jNN
    have hmB := Rat.mul_le_mul_of_nonneg_right hcf2 hbjNN
    rw [hstep, hsub]; grind


#assert_std3 t2_sgl_act_S2_bounds
#assert_std3 t2_sgl_act_bnorm2_step
#assert_std3 t2_sgl_act_init_scale
#assert_std3 t2_sgl_act_usq_step

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
