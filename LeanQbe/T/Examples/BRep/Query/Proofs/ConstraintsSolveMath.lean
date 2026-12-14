/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Spec.ConstraintsSolve
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Query.Proofs.ValidRangeBridge
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Algebraic, Geometric, Sturm, & IVT Soundness Math (`BRep/Query/Proofs/ConstraintsSolveMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) pure mathematical soundness and completeness
theorems linking every pure model in `BRep/Query/Spec/ConstraintsSolve.lean` to exact `CReal`
geometry, `Query.Ref.Pred2D.holds`, `Query.Ref.evalZPolyReal`, `Flint.Spec.sturmVarList`,
`qPolyDivremSpec`, and constructive `CReal` IVT:
1. `quadSgnRat_sound`: exact 3-way sign characterization of `a + b * √d` on `CReal`.
2. `lineLineSolRat_sound_unique` & `lineLineSolRat_pred2D_iff`: exact Cramer uniqueness & `Pred2D`.
3. `lineCircleSolRat_sound_complete` & `lineCircleSolRat_pred2D_iff`: exact `0/1/2` point locus
   & distinctness of `.two` branches.
4. `circleCircleSolRat_sound_complete` & `circleCircleSolRat_pred2D_iff`: radical-axis reduction.
5. `evalLineSgnQuadRat_sound` & halfspace/orientation `Pred2D.holds` bridges.
6. `qPolyRem_divrem`, `qPolyNegRem_sturm_identity`, `qPolyNegRem_eval_eq`,
   `qSturmVarList_eq_sturmVarList_ofZPoly`, & incremental `sturmVarAux` append lemma.
7. `evalQPolyCReal_ivt`, `isoBisectStepRat_exactRoot_sound`, `isoBisectStepRat_narrowed_sound`,
   & `isoBisectStepRat_unique_root_stays_in`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Spec

/-! ## 0. Public `CReal` Polynomial Evaluation & Private `CReal` Helpers -/

/-- Exact Horner evaluation of a rational polynomial `p : FmpqPoly` at `x : CReal`. -/
@[expose] public def evalQPolyCReal : FmpqPoly → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => CReal.ofRat c + x * evalQPolyCReal cs x

private theorem evalQPolyCReal_eq_flint (p : FmpqPoly) (x : CReal) :
    evalQPolyCReal p x = Flint.Proofs.evalQPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalQPolyCReal, Flint.Proofs.evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [ih]

private theorem cReal_ofRat_div {p q : Rat} (hq : q ≠ 0) :
    CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  have hqR : CReal.ofRat q ≠ (0 : CReal) := fun h =>
    hq (CReal.ofRat_inj.mp (by simpa [CReal.ofRat_zero] using h))
  have hm : CReal.ofRat (p / q) * CReal.ofRat q = CReal.ofRat p := by
    rw [← CReal.ofRat_mul, Rat.div_mul_cancel hq]
  rw [CReal.div_eq_mul_inv, ← hm, CReal.mul_assoc, CReal.mul_inv_cancel hqR, CReal.mul_one]

private theorem cReal_sq_eq_iff {u v : CReal} :
    u * u = v * v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have h0 : (u - v) * (u + v) = (0 : CReal) := by grind
    rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
    · exact Or.inl (by grind)
    · exact Or.inr (by grind)
  · rintro (rfl | rfl)
    · rfl
    · grind

private theorem cSqrt_eq_zero_of_zero : cSqrt (0 : CReal) = (0 : CReal) := by
  have h := cSqrt_mul_self (CReal.le_refl (0 : CReal))
  rcases CReal.mul_eq_zero_iff.mp h with h0 | h0 <;> exact h0

private theorem cSqrt_pos_of_pos {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x := by
  have hnn : (0 : CReal) ≤ cSqrt x := cSqrt_nonneg x
  have hne : cSqrt x ≠ (0 : CReal) := by
    intro h0
    have hsq := cSqrt_mul_self hx.1
    rw [h0, CReal.zero_mul] at hsq
    grind
  exact ⟨hnn, fun h => hne h.symm⟩

/-! ## 1. `ratSgn` & `quadSgnRat` Soundness on `CReal` -/

public theorem ratSgn_cases (q : Rat) :
    ratSgn q = -1 ∨ ratSgn q = 0 ∨ ratSgn q = 1 := by
  unfold ratSgn
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

public theorem ratSgn_eq_neg_one_iff (q : Rat) : ratSgn q = -1 ↔ q < 0 := by
  unfold ratSgn
  split
  · simp [*]
  · split <;> grind

public theorem ratSgn_eq_zero_iff (q : Rat) : ratSgn q = 0 ↔ q = 0 := by
  unfold ratSgn
  split
  · grind
  · split <;> grind

public theorem ratSgn_eq_one_iff (q : Rat) : ratSgn q = 1 ↔ 0 < q := by
  unfold ratSgn
  split
  · grind
  · split <;> grind

public theorem quadSgnRat_cases (a b d : Rat) :
    quadSgnRat a b d = -1 ∨ quadSgnRat a b d = 0 ∨ quadSgnRat a b d = 1 := by
  unfold quadSgnRat
  dsimp only
  split
  · exact ratSgn_cases a
  · split
    · exact ratSgn_cases b
    · split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact ratSgn_cases b
        · exact ratSgn_cases a

public theorem quadSgnRat_sound {a b d : Rat} (hd : 0 ≤ d) :
    let v : CReal := CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d)
    (quadSgnRat a b d = -1 ↔ v < (0 : CReal)) ∧
    (quadSgnRat a b d = 0 ↔ v = (0 : CReal)) ∧
    (quadSgnRat a b d = 1 ↔ (0 : CReal) < v) := by
  intro v
  have hsd_sq : cSqrt (CReal.ofRat d) * cSqrt (CReal.ofRat d) = CReal.ofRat d :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 d).mpr hd)
  have h_imp :
      (quadSgnRat a b d = -1 → v < (0 : CReal)) ∧
      (quadSgnRat a b d = 0 → v = (0 : CReal)) ∧
      (quadSgnRat a b d = 1 → (0 : CReal) < v) := by
    by_cases hdb : d ≤ 0 ∨ b = 0
    · have hzero : CReal.ofRat b * cSqrt (CReal.ofRat d) = (0 : CReal) := by
        rcases hdb with hd0 | hb0
        · have hd_eq : d = 0 := by grind
          subst hd_eq
          change CReal.ofRat b * cSqrt (0 : CReal) = (0 : CReal)
          rw [cSqrt_eq_zero_of_zero, CReal.mul_zero]
        · subst hb0
          change (0 : CReal) * cSqrt (CReal.ofRat d) = (0 : CReal)
          rw [CReal.zero_mul]
      have hv : v = CReal.ofRat a := by dsimp only [v]; rw [hzero, CReal.add_zero]
      have hq : quadSgnRat a b d = ratSgn a := by unfold quadSgnRat; simp [hdb]
      rw [hq, hv]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact (CReal.ofRat_lt_iff a 0).mpr ((ratSgn_eq_neg_one_iff a).mp h)
      · rw [(ratSgn_eq_zero_iff a).mp h]; rfl
      · exact (CReal.ofRat_lt_iff 0 a).mpr ((ratSgn_eq_one_iff a).mp h)
    · have hd_pos : 0 < d := by grind
      have hb_ne : b ≠ 0 := by grind
      have hs_pos : (0 : CReal) < cSqrt (CReal.ofRat d) :=
        cSqrt_pos_of_pos ((CReal.ofRat_lt_iff 0 d).mpr hd_pos)
      have hq_unfold : quadSgnRat a b d =
          if ratSgn a = 0 ∨ ratSgn a = ratSgn b then ratSgn b
          else
            let diff := a * a - b * b * d
            if diff = 0 then 0 else if diff < 0 then ratSgn b else ratSgn a := by
        unfold quadSgnRat; simp [hdb]
      rw [hq_unfold]
      by_cases hsame : ratSgn a = 0 ∨ ratSgn a = ratSgn b
      · simp only [hsame, ite_true]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hblt : b < 0 := (ratSgn_eq_neg_one_iff b).mp h
          have hbR : CReal.ofRat b < (0 : CReal) := (CReal.ofRat_lt_iff b 0).mpr hblt
          have haR : CReal.ofRat a ≤ (0 : CReal) := by
            rcases hsame with ha0 | hab
            · rw [(ratSgn_eq_zero_iff a).mp ha0]; exact CReal.le_refl _
            · rw [h] at hab
              exact ((CReal.ofRat_lt_iff a 0).mpr ((ratSgn_eq_neg_one_iff a).mp hab)).1
          have hprod : CReal.ofRat b * cSqrt (CReal.ofRat d) < (0 : CReal) := by
            have := cReal_mul_pos (show (0 : CReal) < -CReal.ofRat b by grind) hs_pos
            grind
          dsimp only [v]; grind
        · exact absurd ((ratSgn_eq_zero_iff b).mp h) hb_ne
        · have hbgt : 0 < b := (ratSgn_eq_one_iff b).mp h
          have hbR : (0 : CReal) < CReal.ofRat b := (CReal.ofRat_lt_iff 0 b).mpr hbgt
          have haR : (0 : CReal) ≤ CReal.ofRat a := by
            rcases hsame with ha0 | hab
            · rw [(ratSgn_eq_zero_iff a).mp ha0]; exact CReal.le_refl _
            · rw [h] at hab
              exact ((CReal.ofRat_lt_iff 0 a).mpr ((ratSgn_eq_one_iff a).mp hab)).1
          have hprod : (0 : CReal) < CReal.ofRat b * cSqrt (CReal.ofRat d) :=
            cReal_mul_pos hbR hs_pos
          dsimp only [v]; grind
      · simp only [hsame, ite_false]
        let diff : Rat := a * a - b * b * d
        let w : CReal := CReal.ofRat a - CReal.ofRat b * cSqrt (CReal.ofRat d)
        have hvw : v * w = CReal.ofRat diff := by
          dsimp only [v, w, diff]
          rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
          have hmul : (CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d)) *
              (CReal.ofRat a - CReal.ofRat b * cSqrt (CReal.ofRat d)) =
              CReal.ofRat a * CReal.ofRat a -
              (CReal.ofRat b * CReal.ofRat b) *
                (cSqrt (CReal.ofRat d) * cSqrt (CReal.ofRat d)) := by grind
          rw [hmul, hsd_sq]
        have hcases_ab : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
          rcases ratSgn_cases a with ha | ha | ha <;> rcases ratSgn_cases b with hb | hb | hb
          · exact absurd (Or.inr (ha.trans hb.symm)) hsame
          · exact absurd ((ratSgn_eq_zero_iff b).mp hb) hb_ne
          · exact Or.inr ⟨(ratSgn_eq_neg_one_iff a).mp ha, (ratSgn_eq_one_iff b).mp hb⟩
          · exact absurd (Or.inl ha) hsame
          · exact absurd (Or.inl ha) hsame
          · exact absurd (Or.inl ha) hsame
          · exact Or.inl ⟨(ratSgn_eq_one_iff a).mp ha, (ratSgn_eq_neg_one_iff b).mp hb⟩
          · exact absurd ((ratSgn_eq_zero_iff b).mp hb) hb_ne
          · exact absurd (Or.inr (ha.trans hb.symm)) hsame
        rcases hcases_ab with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
        · have hsa : ratSgn a = 1 := (ratSgn_eq_one_iff a).mpr ha_pos
          have hsb : ratSgn b = -1 := (ratSgn_eq_neg_one_iff b).mpr hb_neg
          have hw_pos : (0 : CReal) < w := by
            have haR : (0 : CReal) < CReal.ofRat a := (CReal.ofRat_lt_iff 0 a).mpr ha_pos
            have hmbR : (0 : CReal) < -CReal.ofRat b := by
              have := (CReal.ofRat_lt_iff b 0).mpr hb_neg; grind
            have hp := cReal_mul_pos hmbR hs_pos
            dsimp only [w]; grind
          rw [hsa, hsb]
          change ((if diff = 0 then (0 : Int) else if diff < 0 then -1 else 1) = -1 → v < 0) ∧
            ((if diff = 0 then (0 : Int) else if diff < 0 then -1 else 1) = 0 → v = 0) ∧
            ((if diff = 0 then (0 : Int) else if diff < 0 then -1 else 1) = 1 → 0 < v)
          by_cases hd0 : diff = 0
          · simp only [hd0, ite_true]
            refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩
            rw [hd0, CReal.ofRat_zero] at hvw
            rcases CReal.mul_eq_zero_iff.mp hvw with hv0 | hw0
            · exact hv0
            · grind
          · by_cases hdn : diff < 0
            · simp only [hd0, hdn, ite_false, ite_true]
              refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
              have hdR : CReal.ofRat diff < (0 : CReal) := (CReal.ofRat_lt_iff diff 0).mpr hdn
              rw [← hvw] at hdR
              apply Classical.byContradiction; intro hge
              have hnn : (0 : CReal) ≤ v := by grind
              have := CReal.mul_nonneg hnn hw_pos.1
              grind
            · simp only [hd0, hdn, ite_false]
              refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
              have hdR : (0 : CReal) < CReal.ofRat diff :=
                (CReal.ofRat_lt_iff 0 diff).mpr (by grind)
              rw [← hvw] at hdR
              apply Classical.byContradiction; intro hle
              have hnp : (0 : CReal) ≤ -v := by grind
              have := CReal.mul_nonneg hnp hw_pos.1
              grind
        · have hsa : ratSgn a = -1 := (ratSgn_eq_neg_one_iff a).mpr ha_neg
          have hsb : ratSgn b = 1 := (ratSgn_eq_one_iff b).mpr hb_pos
          have hw_neg : w < (0 : CReal) := by
            have haR : CReal.ofRat a < (0 : CReal) := (CReal.ofRat_lt_iff a 0).mpr ha_neg
            have hbR : (0 : CReal) < CReal.ofRat b := (CReal.ofRat_lt_iff 0 b).mpr hb_pos
            have hp := cReal_mul_pos hbR hs_pos
            dsimp only [w]; grind
          rw [hsa, hsb]
          change ((if diff = 0 then (0 : Int) else if diff < 0 then 1 else -1) = -1 → v < 0) ∧
            ((if diff = 0 then (0 : Int) else if diff < 0 then 1 else -1) = 0 → v = 0) ∧
            ((if diff = 0 then (0 : Int) else if diff < 0 then 1 else -1) = 1 → 0 < v)
          by_cases hd0 : diff = 0
          · simp only [hd0, ite_true]
            refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩
            rw [hd0, CReal.ofRat_zero] at hvw
            rcases CReal.mul_eq_zero_iff.mp hvw with hv0 | hw0
            · exact hv0
            · grind
          · by_cases hdn : diff < 0
            · simp only [hd0, hdn, ite_false, ite_true]
              refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
              have hdR : CReal.ofRat diff < (0 : CReal) := (CReal.ofRat_lt_iff diff 0).mpr hdn
              rw [← hvw] at hdR
              apply Classical.byContradiction; intro hle
              have hnn : (0 : CReal) ≤ (-v) * (-w) :=
                CReal.mul_nonneg (by grind) (by grind)
              grind
            · simp only [hd0, hdn, ite_false]
              refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
              have hdR : (0 : CReal) < CReal.ofRat diff :=
                (CReal.ofRat_lt_iff 0 diff).mpr (by grind)
              rw [← hvw] at hdR
              apply Classical.byContradiction; intro hge
              have hnn : (0 : CReal) ≤ v * (-w) := CReal.mul_nonneg (by grind) (by grind)
              grind
  refine ⟨⟨h_imp.1, fun hlt => ?_⟩, ⟨h_imp.2.1, fun heq => ?_⟩, ⟨h_imp.2.2, fun hgt => ?_⟩⟩
  · rcases quadSgnRat_cases a b d with h | h | h
    · exact h
    · have := h_imp.2.1 h; grind
    · have := h_imp.2.2 h; grind
  · rcases quadSgnRat_cases a b d with h | h | h
    · have := h_imp.1 h; grind
    · exact h
    · have := h_imp.2.2 h; grind
  · rcases quadSgnRat_cases a b d with h | h | h
    · have := h_imp.1 h; grind
    · have := h_imp.2.1 h; grind
    · exact h

/-! ## 2. `lineLineSolRat` Soundness, Uniqueness, & `Pred2D.holds` Bridge -/

public theorem lineLineSolRat_eq_none_iff (a1 b1 c1 a2 b2 c2 : Rat) :
    lineLineSolRat a1 b1 c1 a2 b2 c2 = none ↔ a1 * b2 - a2 * b1 = 0 := by
  unfold lineLineSolRat; dsimp only; split <;> simp [*]

public theorem lineLineSolRat_sound_unique {a1 b1 c1 a2 b2 c2 x y : Rat}
    (hsol : lineLineSolRat a1 b1 c1 a2 b2 c2 = some (x, y)) (p : CReal × CReal) :
    (CReal.ofRat a1 * p.1 + CReal.ofRat b1 * p.2 + CReal.ofRat c1 = (0 : CReal) ∧
     CReal.ofRat a2 * p.1 + CReal.ofRat b2 * p.2 + CReal.ofRat c2 = (0 : CReal)) ↔
    p = (CReal.ofRat x, CReal.ofRat y) := by
  unfold lineLineSolRat at hsol
  dsimp only at hsol
  split at hsol
  · cases hsol
  · rename_i hdet
    simp only [Option.some.injEq, Prod.mk.injEq] at hsol
    rcases hsol with ⟨rfl, rfl⟩
    have hdetR : CReal.ofRat (a1 * b2 - a2 * b1) ≠ (0 : CReal) := fun h =>
      hdet (CReal.ofRat_inj.mp (by simpa [CReal.ofRat_zero] using h))
    have hxR : CReal.ofRat ((b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1)) =
        (CReal.ofRat b1 * CReal.ofRat c2 - CReal.ofRat b2 * CReal.ofRat c1) /
        (CReal.ofRat a1 * CReal.ofRat b2 - CReal.ofRat a2 * CReal.ofRat b1) := by
      rw [cReal_ofRat_div hdet, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul,
        CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul]
    have hyR : CReal.ofRat ((c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1)) =
        (CReal.ofRat c1 * CReal.ofRat a2 - CReal.ofRat c2 * CReal.ofRat a1) /
        (CReal.ofRat a1 * CReal.ofRat b2 - CReal.ofRat a2 * CReal.ofRat b1) := by
      rw [cReal_ofRat_div hdet, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul,
        CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul]
    have hdetR' : CReal.ofRat a1 * CReal.ofRat b2 - CReal.ofRat a2 * CReal.ofRat b1 ≠
        (0 : CReal) := by
      rwa [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul] at hdetR
    constructor
    · rintro ⟨h1, h2⟩
      rcases p with ⟨px, py⟩
      dsimp only at h1 h2
      have hpx : (CReal.ofRat a1 * CReal.ofRat b2 - CReal.ofRat a2 * CReal.ofRat b1) * px =
          CReal.ofRat b1 * CReal.ofRat c2 - CReal.ofRat b2 * CReal.ofRat c1 := by grind
      have hpy : (CReal.ofRat a1 * CReal.ofRat b2 - CReal.ofRat a2 * CReal.ofRat b1) * py =
          CReal.ofRat c1 * CReal.ofRat a2 - CReal.ofRat c2 * CReal.ofRat a1 := by grind
      rw [hxR, hyR]
      ext <;> dsimp only
      · rw [CReal.div_eq_mul_inv, ← hpx, CReal.mul_comm _ px, CReal.mul_assoc,
          CReal.mul_inv_cancel hdetR', CReal.mul_one]
      · rw [CReal.div_eq_mul_inv, ← hpy, CReal.mul_comm _ py, CReal.mul_assoc,
          CReal.mul_inv_cancel hdetR', CReal.mul_one]
    · intro hp
      subst hp
      dsimp only
      rw [hxR, hyR, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      have hcan := CReal.mul_inv_cancel hdetR'
      constructor <;> grind

public theorem lineLineSolRat_pred2D_iff {a1 b1 c1 a2 b2 c2 x y : Rat}
    (hsol : lineLineSolRat a1 b1 c1 a2 b2 c2 = some (x, y)) (p : CReal × CReal) :
    ((Pred2D.lineEq (.rat a1) (.rat b1) (.rat c1)).holds p ∧
     (Pred2D.lineEq (.rat a2) (.rat b2) (.rat c2)).holds p) ↔
    p = (CReal.ofRat x, CReal.ofRat y) := by
  simpa [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval] using
    lineLineSolRat_sound_unique hsol p

/-! ## 3. `lineCircleSolRat` Soundness, Completeness, & Distinctness -/

public theorem lineCircleSolRat_eq_none_iff (a b c cx cy r2 : Rat) :
    lineCircleSolRat a b c cx cy r2 = none ↔ (a = 0 ∧ b = 0) := by
  unfold lineCircleSolRat
  split
  · simp [*]
  · split
    · simp [*]
    · dsimp only
      split
      · simp [*]
      · split <;> simp [*]

public theorem lineCircleSolRat_rad_pos {a b c cx cy r2 : Rat} {base : QuadPt2Rat}
    (hsol : lineCircleSolRat a b c cx cy r2 = some (.two base)) :
    0 < base.rad ∧ QuadPt2CReal base ≠ QuadPt2CReal base.conj := by
  unfold lineCircleSolRat at hsol
  split at hsol
  · cases hsol
  · rename_i hne
    split at hsol
    · cases hsol
    · dsimp only at hsol
      split at hsol
      · cases hsol
      · rename_i hdn
        split at hsol
        · cases hsol
        · rename_i hd0
          simp only [Option.some.injEq, QuadPairRat.two.injEq] at hsol
          subst hsol
          let delta : Rat := (a * a + b * b) * r2 - (a * cx + b * cy + c) * (a * cx + b * cy + c)
          have hrad : 0 < delta := by dsimp only [delta]; grind
          refine ⟨hrad, ?_⟩
          intro heq
          have hn_pos : 0 < a * a + b * b := by
            by_cases ha : a = 0
            · have hb : b ≠ 0 := fun h => hne ⟨ha, h⟩
              have : 0 < b * b := by
                by_cases hbp : 0 < b
                · exact Rat.mul_pos hbp hbp
                · have hbn : 0 < -b := by grind
                  have := Rat.mul_pos hbn hbn; grind
              grind
            · have ha2 : 0 < a * a := by
                by_cases hap : 0 < a
                · exact Rat.mul_pos hap hap
                · have han : 0 < -a := by grind
                  have := Rat.mul_pos han han; grind
              have hb2 : 0 ≤ b * b := by
                by_cases hbp : 0 ≤ b
                · exact Rat.mul_nonneg hbp hbp
                · have hbn : 0 ≤ -b := by grind
                  have := Rat.mul_nonneg hbn hbn; grind
              grind
          have hs_pos : (0 : CReal) < cSqrt (CReal.ofRat delta) :=
            cSqrt_pos_of_pos ((CReal.ofRat_lt_iff 0 delta).mpr hrad)
          simp only [QuadPt2CReal, QuadPt2Rat.conj, Prod.mk.injEq] at heq
          rcases heq with ⟨hx, hy⟩
          rw [CReal.ofRat_neg] at hx hy
          have hx0 : CReal.ofRat (-b / (a * a + b * b)) * cSqrt (CReal.ofRat delta) =
              (0 : CReal) := by dsimp only [delta]; grind
          have hy0 : CReal.ofRat (a / (a * a + b * b)) * cSqrt (CReal.ofRat delta) =
              (0 : CReal) := by dsimp only [delta]; grind
          rcases CReal.mul_eq_zero_iff.mp hx0 with hbx | hs0
          · rcases CReal.mul_eq_zero_iff.mp hy0 with hay | hs0'
            · have hb0 : -b / (a * a + b * b) = 0 :=
                CReal.ofRat_inj.mp (by simpa [CReal.ofRat_zero] using hbx)
              have ha0 : a / (a * a + b * b) = 0 :=
                CReal.ofRat_inj.mp (by simpa [CReal.ofRat_zero] using hay)
              have hneN : a * a + b * b ≠ 0 := Rat.ne_of_gt hn_pos
              have hb' : b = 0 := by
                have := congrArg (· * (a * a + b * b)) hb0
                rw [Rat.div_mul_cancel hneN, Rat.zero_mul] at this; grind
              have ha' : a = 0 := by
                have := congrArg (· * (a * a + b * b)) ha0
                rw [Rat.div_mul_cancel hneN, Rat.zero_mul] at this; exact this
              exact hne ⟨ha', hb'⟩
            · grind
          · grind

public theorem lineCircleSolRat_sound_complete {a b c cx cy r2 : Rat} {res : QuadPairRat}
    (hsol : lineCircleSolRat a b c cx cy r2 = some res) (p : CReal × CReal) :
    QuadPairCRealSet res p ↔
      (CReal.ofRat a * p.1 + CReal.ofRat b * p.2 + CReal.ofRat c = (0 : CReal) ∧
       (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
       (p.2 - CReal.ofRat cy) * (p.2 - CReal.ofRat cy) = CReal.ofRat r2) := by
  unfold lineCircleSolRat at hsol
  split at hsol
  · cases hsol
  · rename_i hne
    have hn_pos : 0 < a * a + b * b := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun h => hne ⟨ha, h⟩
        by_cases hbp : 0 < b
        · have := Rat.mul_pos hbp hbp; grind
        · have := Rat.mul_pos (show 0 < -b by grind) (show 0 < -b by grind); grind
      · have ha2 : 0 < a * a := by
          by_cases hap : 0 < a
          · exact Rat.mul_pos hap hap
          · have := Rat.mul_pos (show 0 < -a by grind) (show 0 < -a by grind); grind
        have hb2 : 0 ≤ b * b := by
          by_cases hbp : 0 ≤ b
          · exact Rat.mul_nonneg hbp hbp
          · have := Rat.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -b by grind); grind
        grind
    split at hsol
    · rename_i hr2_neg
      simp only [Option.some.injEq] at hsol; subst hsol
      simp only [QuadPairCRealSet, false_iff, not_and]
      intro _ hcirc
      have hnn : (0 : CReal) ≤
          (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
          (p.2 - CReal.ofRat cy) * (p.2 - CReal.ofRat cy) :=
        CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _)
      have hlt : CReal.ofRat r2 < (0 : CReal) := (CReal.ofRat_lt_iff r2 0).mpr hr2_neg
      grind
    · rename_i hr2_nn
      dsimp only at hsol
      let n : Rat := a * a + b * b
      let cv : Rat := a * cx + b * cy + c
      let delta : Rat := n * r2 - cv * cv
      have hn_ne : n ≠ 0 := Rat.ne_of_gt hn_pos
      have hnR_pos : (0 : CReal) < CReal.ofRat n := (CReal.ofRat_lt_iff 0 n).mpr hn_pos
      have hnR_ne : CReal.ofRat n ≠ (0 : CReal) := hnR_pos.2.symm
      have hnR_eq :
          CReal.ofRat n = CReal.ofRat a * CReal.ofRat a + CReal.ofRat b * CReal.ofRat b := by
        dsimp only [n]; rw [CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul]
      have hcvR_eq : CReal.ofRat cv =
          CReal.ofRat a * CReal.ofRat cx + CReal.ofRat b * CReal.ofRat cy + CReal.ofRat c := by
        dsimp only [cv]; rw [CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul]
      have hdeltaR_eq : CReal.ofRat delta =
          CReal.ofRat n * CReal.ofRat r2 - CReal.ofRat cv * CReal.ofRat cv := by
        dsimp only [delta]; rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul]
      let xf : Rat := cx - a * cv / n
      let yf : Rat := cy - b * cv / n
      have hxfR :
          CReal.ofRat xf = CReal.ofRat cx - CReal.ofRat a * CReal.ofRat cv / CReal.ofRat n := by
        dsimp only [xf]; rw [CReal.ofRat_sub, cReal_ofRat_div hn_ne, CReal.ofRat_mul]
      have hyfR :
          CReal.ofRat yf = CReal.ofRat cy - CReal.ofRat b * CReal.ofRat cv / CReal.ofRat n := by
        dsimp only [yf]; rw [CReal.ofRat_sub, cReal_ofRat_div hn_ne, CReal.ofRat_mul]
      have hNinv : CReal.ofRat n * (CReal.ofRat n)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel hnR_ne
      -- Parametric characterization on line & circle:
      -- `∃ t : CReal, p = (xf - b/n*t, yf + a/n*t) ∧ t^2 = delta`.
      have hparam :
          (CReal.ofRat a * p.1 + CReal.ofRat b * p.2 + CReal.ofRat c = (0 : CReal) ∧
           (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
           (p.2 - CReal.ofRat cy) * (p.2 - CReal.ofRat cy) = CReal.ofRat r2) ↔
          ∃ t : CReal,
            p = (CReal.ofRat xf + CReal.ofRat (-b / n) * t,
                 CReal.ofRat yf + CReal.ofRat (a / n) * t) ∧
            t * t = CReal.ofRat delta := by
        have hbnR : CReal.ofRat (-b / n) = -(CReal.ofRat b) * (CReal.ofRat n)⁻¹ := by
          rw [cReal_ofRat_div hn_ne, CReal.ofRat_neg, CReal.div_eq_mul_inv]
        have hanR : CReal.ofRat (a / n) = CReal.ofRat a * (CReal.ofRat n)⁻¹ := by
          rw [cReal_ofRat_div hn_ne, CReal.div_eq_mul_inv]
        rw [hbnR, hanR]
        constructor
        · rintro ⟨hline, hcirc⟩
          let t : CReal :=
            CReal.ofRat a * (p.2 - CReal.ofRat yf) - CReal.ofRat b * (p.1 - CReal.ofRat xf)
          refine ⟨t, ?_, ?_⟩
          · rcases p with ⟨px, py⟩
            dsimp only [t] at hline hcirc ⊢
            rw [hxfR, hyfR, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv] at ⊢
            have hlin_f :
                CReal.ofRat a *
                  (px - (CReal.ofRat cx - CReal.ofRat a * CReal.ofRat cv * (CReal.ofRat n)⁻¹)) +
                CReal.ofRat b *
                  (py - (CReal.ofRat cy - CReal.ofRat b * CReal.ofRat cv * (CReal.ofRat n)⁻¹)) =
                (0 : CReal) := by grind
            ext <;> dsimp only <;> grind
          · rcases p with ⟨px, py⟩
            dsimp only [t] at hline hcirc ⊢
            rw [hxfR, hyfR, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv] at ⊢
            grind
        · rintro ⟨t, rfl, htsq⟩
          dsimp only
          rw [hxfR, hyfR, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
          constructor <;> grind
      rw [hparam]
      change (if delta < 0 then some .empty
              else if delta = 0 then some (.one xf yf)
              else some (.two ⟨xf, -b / n, yf, a / n, delta⟩)) = some res at hsol
      by_cases hd_neg : delta < 0
      · simp only [hd_neg, ite_true] at hsol
        simp only [Option.some.injEq] at hsol; subst hsol
        simp only [QuadPairCRealSet, false_iff, not_exists, not_and]
        intro t _ htsq
        have hnn : (0 : CReal) ≤ t * t := CReal.sq_nonneg t
        have hlt : CReal.ofRat delta < (0 : CReal) := (CReal.ofRat_lt_iff delta 0).mpr hd_neg
        grind
      · simp only [hd_neg, ite_false] at hsol
        by_cases hd_zero : delta = 0
        · simp only [hd_zero, ite_true] at hsol
          simp only [Option.some.injEq] at hsol; subst hsol
          simp only [QuadPairCRealSet]
          constructor
          · intro hp
            refine ⟨(0 : CReal), ?_, ?_⟩
            · rw [hp, CReal.mul_zero, CReal.mul_zero, CReal.add_zero, CReal.add_zero]
            · rw [hd_zero, CReal.ofRat_zero, CReal.zero_mul]
          · rintro ⟨t, hp, htsq⟩
            rw [hd_zero, CReal.ofRat_zero] at htsq
            have ht0 : t = (0 : CReal) := by
              rcases CReal.mul_eq_zero_iff.mp htsq with h | h <;> exact h
            rw [hp, ht0, CReal.mul_zero, CReal.mul_zero, CReal.add_zero, CReal.add_zero]
        · simp only [hd_zero, ite_false] at hsol
          simp only [Option.some.injEq] at hsol; subst hsol
          have hd_nn : (0 : CReal) ≤ CReal.ofRat delta :=
            (CReal.ofRat_le_iff 0 delta).mpr (by grind)
          have hsq : cSqrt (CReal.ofRat delta) * cSqrt (CReal.ofRat delta) = CReal.ofRat delta :=
            cSqrt_mul_self hd_nn
          simp only [QuadPairCRealSet, QuadPt2CReal, QuadPt2Rat.conj, CReal.ofRat_neg]
          constructor
          · rintro (hp | hp)
            · exact ⟨cSqrt (CReal.ofRat delta), hp, hsq⟩
            · refine ⟨-cSqrt (CReal.ofRat delta), ?_, by grind⟩
              rw [hp]; ext <;> dsimp only <;> grind
          · rintro ⟨t, hp, htsq⟩
            rw [← hsq] at htsq
            rcases cReal_sq_eq_iff.mp htsq with rfl | rfl
            · exact Or.inl hp
            · refine Or.inr ?_
              rw [hp]; ext <;> dsimp only <;> grind

public theorem lineCircleSolRat_pred2D_iff {a b c cx cy r : Rat} {res : QuadPairRat}
    (hr : 0 ≤ r) (hsol : lineCircleSolRat a b c cx cy (r * r) = some res) (p : CReal × CReal) :
    QuadPairCRealSet res p ↔
      ((Pred2D.lineEq (.rat a) (.rat b) (.rat c)).holds p ∧
       (Pred2D.circleEq (.rat cx) (.rat cy) (.rat r)).holds p) := by
  have hrR : (0 : CReal) ≤ CReal.ofRat r := (CReal.ofRat_le_iff 0 r).mpr hr
  have hrr : CReal.ofRat (r * r) = CReal.ofRat r * CReal.ofRat r := CReal.ofRat_mul r r
  simpa [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, hrR, hrr] using
    lineCircleSolRat_sound_complete hsol p

/-! ## 4. `circleCircleSolRat` Soundness, Completeness, & Distinctness -/

public theorem circleCircleSolRat_eq_none_iff (cx1 cy1 r21 cx2 cy2 r22 : Rat) :
    circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = none ↔ (cx1 = cx2 ∧ cy1 = cy2) := by
  unfold circleCircleSolRat
  dsimp only
  have hiff : ((2 : Rat) * (cx2 - cx1) = 0 ∧ (2 : Rat) * (cy2 - cy1) = 0) ↔
      (cx1 = cx2 ∧ cy1 = cy2) := by grind
  split
  · rename_i h; simp [hiff.mp h]
  · rename_i h
    have hne : ¬(cx1 = cx2 ∧ cy1 = cy2) := fun hc => h (hiff.mpr hc)
    split
    · simp [hne]
    · simp [lineCircleSolRat_eq_none_iff, h, hne]

public theorem circleCircleSolRat_rad_pos {cx1 cy1 r21 cx2 cy2 r22 : Rat} {base : QuadPt2Rat}
    (hsol : circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = some (.two base)) :
    0 < base.rad ∧ QuadPt2CReal base ≠ QuadPt2CReal base.conj := by
  unfold circleCircleSolRat at hsol
  dsimp only at hsol
  split at hsol
  · cases hsol
  · split at hsol
    · cases hsol
    · exact lineCircleSolRat_rad_pos hsol

public theorem circleCircleSolRat_sound_complete {cx1 cy1 r21 cx2 cy2 r22 : Rat}
    {res : QuadPairRat}
    (hsol : circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = some res) (p : CReal × CReal) :
    QuadPairCRealSet res p ↔
      ((p.1 - CReal.ofRat cx1) * (p.1 - CReal.ofRat cx1) +
       (p.2 - CReal.ofRat cy1) * (p.2 - CReal.ofRat cy1) = CReal.ofRat r21 ∧
       (p.1 - CReal.ofRat cx2) * (p.1 - CReal.ofRat cx2) +
       (p.2 - CReal.ofRat cy2) * (p.2 - CReal.ofRat cy2) = CReal.ofRat r22) := by
  unfold circleCircleSolRat at hsol
  dsimp only at hsol
  split at hsol
  · cases hsol
  · split at hsol
    · rename_i hneg
      simp only [Option.some.injEq] at hsol; subst hsol
      simp only [QuadPairCRealSet, false_iff, not_and]
      intro hc1 hc2
      rcases hneg with h1 | h2
      · have hnn := CReal.add_nonneg (CReal.sq_nonneg (p.1 - CReal.ofRat cx1))
          (CReal.sq_nonneg (p.2 - CReal.ofRat cy1))
        have hlt := (CReal.ofRat_lt_iff r21 0).mpr h1
        grind
      · have hnn := CReal.add_nonneg (CReal.sq_nonneg (p.1 - CReal.ofRat cx2))
          (CReal.sq_nonneg (p.2 - CReal.ofRat cy2))
        have hlt := (CReal.ofRat_lt_iff r22 0).mpr h2
        grind
    · rw [lineCircleSolRat_sound_complete hsol p]
      have hra : CReal.ofRat ((2 : Rat) * (cx2 - cx1)) =
          (2 : CReal) * (CReal.ofRat cx2 - CReal.ofRat cx1) := by
        rw [CReal.ofRat_mul, CReal.ofRat_sub]; rfl
      have hrb : CReal.ofRat ((2 : Rat) * (cy2 - cy1)) =
          (2 : CReal) * (CReal.ofRat cy2 - CReal.ofRat cy1) := by
        rw [CReal.ofRat_mul, CReal.ofRat_sub]; rfl
      have hrc : CReal.ofRat ((cx1 * cx1 + cy1 * cy1 - r21) - (cx2 * cx2 + cy2 * cy2 - r22)) =
          (CReal.ofRat cx1 * CReal.ofRat cx1 +
            CReal.ofRat cy1 * CReal.ofRat cy1 - CReal.ofRat r21) -
          (CReal.ofRat cx2 * CReal.ofRat cx2 +
            CReal.ofRat cy2 * CReal.ofRat cy2 - CReal.ofRat r22) := by
        rw [CReal.ofRat_sub, CReal.ofRat_sub, CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_add,
          CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
      rw [hra, hrb, hrc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by grind, by grind⟩

public theorem circleCircleSolRat_pred2D_iff {cx1 cy1 r1 cx2 cy2 r2 : Rat} {res : QuadPairRat}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hsol : circleCircleSolRat cx1 cy1 (r1 * r1) cx2 cy2 (r2 * r2) = some res)
    (p : CReal × CReal) :
    QuadPairCRealSet res p ↔
      ((Pred2D.circleEq (.rat cx1) (.rat cy1) (.rat r1)).holds p ∧
       (Pred2D.circleEq (.rat cx2) (.rat cy2) (.rat r2)).holds p) := by
  have hr1R : (0 : CReal) ≤ CReal.ofRat r1 := (CReal.ofRat_le_iff 0 r1).mpr hr1
  have hr2R : (0 : CReal) ≤ CReal.ofRat r2 := (CReal.ofRat_le_iff 0 r2).mpr hr2
  have h1 : CReal.ofRat (r1 * r1) = CReal.ofRat r1 * CReal.ofRat r1 := CReal.ofRat_mul r1 r1
  have h2 : CReal.ofRat (r2 * r2) = CReal.ofRat r2 * CReal.ofRat r2 := CReal.ofRat_mul r2 r2
  simpa [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval,
    hr1R, hr2R, h1, h2] using circleCircleSolRat_sound_complete hsol p

/-! ## 5. `evalLineSgnQuadRat` Soundness & Halfspace `Pred2D.holds` Bridges -/

public theorem evalLineSgnQuadRat_sound {pt : QuadPt2Rat} (hrad : 0 ≤ pt.rad) (a b c : Rat) :
    let p := QuadPt2CReal pt
    let val : CReal := CReal.ofRat a * p.1 + CReal.ofRat b * p.2 + CReal.ofRat c
    (evalLineSgnQuadRat pt a b c = -1 ↔ val < (0 : CReal)) ∧
    (evalLineSgnQuadRat pt a b c = 0 ↔ val = (0 : CReal)) ∧
    (evalLineSgnQuadRat pt a b c = 1 ↔ (0 : CReal) < val) := by
  intro p val
  have hval : val = CReal.ofRat (a * pt.x0 + b * pt.y0 + c) +
      CReal.ofRat (a * pt.x1 + b * pt.y1) * cSqrt (CReal.ofRat pt.rad) := by
    dsimp only [val, p, QuadPt2CReal]
    rw [CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_add,
      CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
    grind
  rw [hval]
  exact quadSgnRat_sound hrad

public theorem evalLineSgnQuadRat_halfspaceGt_iff {pt : QuadPt2Rat} (hrad : 0 ≤ pt.rad)
    (a b c : Rat) :
    evalLineSgnQuadRat pt a b c = 1 ↔
      (Pred2D.halfspaceGt (.rat a) (.rat b) (.rat c)).holds (QuadPt2CReal pt) := by
  simpa [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval] using
    (evalLineSgnQuadRat_sound hrad a b c).2.2

public theorem evalLineSgnQuadRat_halfspaceGe_iff {pt : QuadPt2Rat} (hrad : 0 ≤ pt.rad)
    (a b c : Rat) :
    evalLineSgnQuadRat pt a b c ≠ -1 ↔
      (Pred2D.halfspaceGe (.rat a) (.rat b) (.rat c)).holds (QuadPt2CReal pt) := by
  have hs := evalLineSgnQuadRat_sound hrad a b c
  simp only [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
  constructor
  · intro hne
    have hnotlt : ¬ (CReal.ofRat a * (QuadPt2CReal pt).1 + CReal.ofRat b * (QuadPt2CReal pt).2 +
        CReal.ofRat c < (0 : CReal)) := fun h => hne (hs.1.mpr h)
    grind
  · intro hge heq
    have hlt := hs.1.mp heq
    grind

public theorem evalLineSgnQuadRat_halfspaceLt_iff {pt : QuadPt2Rat} (hrad : 0 ≤ pt.rad)
    (a b c : Rat) :
    evalLineSgnQuadRat pt a b c = -1 ↔
      (Pred2D.halfspaceLt (.rat a) (.rat b) (.rat c)).holds (QuadPt2CReal pt) := by
  simpa [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval] using
    (evalLineSgnQuadRat_sound hrad a b c).1

public theorem evalLineSgnQuadRat_halfspaceLe_iff {pt : QuadPt2Rat} (hrad : 0 ≤ pt.rad)
    (a b c : Rat) :
    evalLineSgnQuadRat pt a b c ≠ 1 ↔
      (Pred2D.halfspaceLe (.rat a) (.rat b) (.rat c)).holds (QuadPt2CReal pt) := by
  have hs := evalLineSgnQuadRat_sound hrad a b c
  simp only [Pred2D.holds, Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
  constructor
  · intro hne
    have hnotgt : ¬ ((0 : CReal) < CReal.ofRat a * (QuadPt2CReal pt).1 +
        CReal.ofRat b * (QuadPt2CReal pt).2 + CReal.ofRat c) := fun h => hne (hs.2.2.mpr h)
    grind
  · intro hle heq
    have hgt := hs.2.2.mp heq
    grind

public theorem evalLineSgnQuadRat_leftOf_iff {pt : QuadPt2Rat} (hrad : 0 ≤ pt.rad)
    (px py qx qy : Rat) :
    evalLineSgnQuadRat pt (py - qy) (qx - px) (px * qy - py * qx) = 1 ↔
      (Pred2D.leftOf (.rat px, .rat py) (.rat qx, .rat qy)).holds (QuadPt2CReal pt) := by
  have hs := (evalLineSgnQuadRat_sound hrad (py - qy) (qx - px) (px * qy - py * qx)).2.2
  simp only [Pred2D.holds, Pred2D.WellDefined, Pt2Expr.WellDefined, RealExpr.WellDefined,
    Pt2Expr.eval, RealExpr.eval, orient2d, true_and]
  have heq : CReal.ofRat (py - qy) * (QuadPt2CReal pt).1 +
      CReal.ofRat (qx - px) * (QuadPt2CReal pt).2 + CReal.ofRat (px * qy - py * qx) =
      (CReal.ofRat qx - CReal.ofRat px) * ((QuadPt2CReal pt).2 - CReal.ofRat py) -
      (CReal.ofRat qy - CReal.ofRat py) * ((QuadPt2CReal pt).1 - CReal.ofRat px) := by
    rw [CReal.ofRat_sub, CReal.ofRat_sub, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul]
    grind
  rwa [heq] at hs

/-! ## 6. Polynomial Evaluation, `qPolyRem` / `qPolyNegRem`, & Sturm Chain Soundness -/

public theorem evalQPolyCReal_ofRat (p : FmpqPoly) (q : Rat) :
    evalQPolyCReal p (CReal.ofRat q) = CReal.ofRat (evalQPoly p q) := by
  rw [evalQPolyCReal_eq_flint, evalQPolyReal_ofRat]

public theorem evalQPolyCReal_ofZPoly (p : FmpzPoly) (x : CReal) :
    evalQPolyCReal (p.map fun (c : Int) => (c : Rat)) x = Query.Ref.evalZPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, evalQPolyCReal, Query.Ref.evalZPolyReal] at ih ⊢
    rw [ih]

public theorem evalQPolyCReal_normalise (p : FmpqPoly) (x : CReal) :
    evalQPolyCReal (qPolyNormalise p) x = evalQPolyCReal p x := by
  rw [evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint, evalQPolyReal_normalise]

public theorem evalQPolyCReal_add (a b : FmpqPoly) (x : CReal) :
    evalQPolyCReal (qPolyAdd a b) x = evalQPolyCReal a x + evalQPolyCReal b x := by
  rw [evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint,
    evalQPolyReal_add]

public theorem evalQPolyCReal_sub (a b : FmpqPoly) (x : CReal) :
    evalQPolyCReal (qPolySub a b) x = evalQPolyCReal a x - evalQPolyCReal b x := by
  rw [evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint,
    evalQPolyReal_sub]

public theorem evalQPolyCReal_neg (p : FmpqPoly) (x : CReal) :
    evalQPolyCReal (qPolyNeg p) x = -evalQPolyCReal p x := by
  rw [evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint, evalQPolyReal_neg]

public theorem evalQPolyCReal_mul (a b : FmpqPoly) (x : CReal) :
    evalQPolyCReal (qPolyMul a b) x = evalQPolyCReal a x * evalQPolyCReal b x := by
  rw [evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint, evalQPolyCReal_eq_flint,
    evalQPolyReal_mul]

private theorem polyLastD_cons_cons {α : Type} (a b : α) (xs : List α) (d : α) :
    polyLastD (a :: b :: xs) d = polyLastD (b :: xs) d := rfl

private theorem polyLastD_eq_getD (p : FmpqPoly) (hne : p ≠ []) :
    polyLastD p 0 = p.getD (p.length - 1) 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c2 rest =>
      rw [polyLastD_cons_cons, ih (by simp)]
      simp

private theorem qPolyNormalise_getD_loc (p : FmpqPoly) (i : Nat) :
    (qPolyNormalise p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise cs with
    | nil =>
      have hcs0 : ∀ j, cs.getD j 0 = 0 := fun j => by
        have := ih j; rw [hcs] at this; simpa using this.symm
      by_cases hc : c = 0
      · subst hc
        simp only [ite_true]
        cases i with
        | zero => simp
        | succ j => simpa using (hcs0 j).symm
      · simp only [hc, ite_false]
        cases i with
        | zero => simp
        | succ j => simpa using (hcs0 j).symm
    | cons d ds =>
      cases i with
      | zero => simp
      | succ j =>
        have := ih j
        rw [hcs] at this
        simpa using this

private theorem qPolyNormalise_length_le_loc (p : FmpqPoly) :
    (qPolyNormalise p).length ≤ p.length := by
  induction p with
  | nil => simp [qPolyNormalise]
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0 <;> simp [hc]
    | cons d ds =>
      rw [hcs] at ih; simp only [List.length_cons] at ih ⊢; omega

private theorem list_length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

private theorem qPolyNormalise_idemp_loc (p : FmpqPoly) :
    qPolyNormalise (qPolyNormalise p) = qPolyNormalise p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · simp [hc, qPolyNormalise]
      · simp [hc, qPolyNormalise]
    | cons d ds =>
      rw [hcs] at ih
      conv => lhs; unfold qPolyNormalise
      rw [ih]

private theorem qPolyIsNormal_last_ne_zero_loc {p : FmpqPoly}
    (hn : qPolyIsNormal p) (hne : p ≠ []) : p.getD (p.length - 1) 0 ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    unfold qPolyIsNormal at hn
    simp only [qPolyNormalise] at hn
    cases hcs : qPolyNormalise cs with
    | nil =>
      rw [hcs] at hn
      by_cases hc : c = 0
      · simp only [hc, ite_true] at hn; cases hn
      · simp only [hc, ite_false] at hn
        have hnil : cs = [] := by
          have := congrArg List.tail hn; simpa using this
        subst hnil
        simpa using hc
    | cons d ds =>
      rw [hcs] at hn
      have hcs_eq : cs = d :: ds := by
        have := congrArg List.tail hn; simpa using this
      have hcs_norm : qPolyIsNormal cs := by unfold qPolyIsNormal; rw [hcs, hcs_eq]
      have hcs_ne : cs ≠ [] := by rw [hcs_eq]; simp
      have hih := ih hcs_norm hcs_ne
      rw [hcs_eq] at hih ⊢
      simpa using hih

private theorem qPolyIsNormal_of_last_ne_zero_loc {p : FmpqPoly}
    (hne : p ≠ []) (hlast : p.getD (p.length - 1) 0 ≠ 0) : qPolyIsNormal p := by
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      unfold qPolyIsNormal; simp only [qPolyNormalise]
      have hc : c ≠ 0 := by simpa using hlast
      simp [hc]
    | cons d ds =>
      have hcs_last : (d :: ds).getD ((d :: ds).length - 1) 0 ≠ 0 := by simpa using hlast
      have hcs_norm : qPolyIsNormal (d :: ds) := ih (by simp) hcs_last
      unfold qPolyIsNormal at hcs_norm ⊢
      conv => rhs; unfold qPolyNormalise
      rw [← hcs_norm]

public theorem qPolyIsNormal_iff_last_ne_zero {p : FmpqPoly} (hne : p ≠ []) :
    qPolyIsNormal p ↔ polyLastD p 0 ≠ 0 := by
  rw [polyLastD_eq_getD p hne]
  exact ⟨fun h => qPolyIsNormal_last_ne_zero_loc h hne,
         fun h => qPolyIsNormal_of_last_ne_zero_loc hne h⟩

private theorem qPoly_eq_of_normal_getD_loc {a b : FmpqPoly}
    (ha : qPolyIsNormal a) (hb : qPolyIsNormal b)
    (hget : ∀ i, a.getD i 0 = b.getD i 0) : a = b := by
  have hlen : a.length = b.length := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro hgt
      have ha_ne : a ≠ [] := by intro h; subst h; simp at hgt
      have hnz := qPolyIsNormal_last_ne_zero_loc ha ha_ne
      have heq := hget (a.length - 1)
      have hb0 : b.getD (a.length - 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show b.length ≤ a.length - 1 by omega)]
      rw [hb0] at heq; exact hnz heq
    · apply Classical.byContradiction; intro hgt
      have hb_ne : b ≠ [] := by intro h; subst h; simp at hgt
      have hnz := qPolyIsNormal_last_ne_zero_loc hb hb_ne
      have heq := (hget (b.length - 1)).symm
      have ha0 : a.getD (b.length - 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show a.length ≤ b.length - 1 by omega)]
      rw [ha0] at heq; exact hnz heq
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have := hget i
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2] using this

private theorem qPolyAddRaw_getD_loc (a b : FmpqPoly) (i : Nat) :
    (qPolyAddRaw a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [qPolyAddRaw]; grind
  | cons x xs ih =>
    cases b with
    | nil => simp [qPolyAddRaw]; grind
    | cons y ys =>
      cases i with
      | zero => simp [qPolyAddRaw]
      | succ j => simpa [qPolyAddRaw] using ih ys j

private theorem qPolyAdd_getD_loc (a b : FmpqPoly) (i : Nat) :
    (qPolyAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  unfold qPolyAdd; rw [qPolyNormalise_getD_loc, qPolyAddRaw_getD_loc]

private theorem qPolyNeg_getD_loc (p : FmpqPoly) (i : Nat) :
    (qPolyNeg p).getD i 0 = -p.getD i 0 := by
  unfold qPolyNeg; rw [qPolyNormalise_getD_loc]
  by_cases hi : i < p.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · have h1 : p.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1]

private theorem qPolySub_getD_loc (a b : FmpqPoly) (i : Nat) :
    (qPolySub a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  unfold qPolySub; rw [qPolyAdd_getD_loc, qPolyNeg_getD_loc]; grind

private theorem qPolyMulRaw_monomial_getD (shift : Nat) (qTerm : Rat) (b : FmpqPoly) (i : Nat) :
    (qPolyMulRaw (List.replicate shift (0 : Rat) ++ [qTerm]) b).getD i 0 =
      (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).getD i 0 := by
  induction shift generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, qPolyMulRaw]
    rw [qPolyAddRaw_getD_loc]
    cases i with
    | zero => simp; grind
    | succ j => simp; grind
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, qPolyMulRaw]
    rw [qPolyAddRaw_getD_loc]
    have hmap0 : (b.map fun x => (0 : Rat) * x).getD i 0 = 0 := by
      by_cases hi : i < b.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      · simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show (b.map _).length ≤ i by simp; omega)]
    rw [hmap0, Rat.zero_add]
    cases i with
    | zero => simp
    | succ j => simpa using ih j

private theorem qPolyRemStep_isNormal {r b : FmpqPoly} (hn_r : qPolyIsNormal r) :
    qPolyIsNormal (qPolyRemStep r b) := by
  unfold qPolyRemStep
  split
  · exact hn_r
  · unfold qPolySub qPolyAdd qPolyIsNormal
    exact (qPolyNormalise_idemp_loc _).symm

private theorem qPolyRemStep_length_lt {r b : FmpqPoly}
    (hn_r : qPolyIsNormal r) (hn_b : qPolyIsNormal b) (hb : b ≠ []) (hlen : b.length ≤ r.length) :
    (qPolyRemStep r b).length < r.length := by
  unfold qPolyRemStep
  simp only [show ¬ r.length < b.length by omega, ite_false]
  let shift := r.length - b.length
  let qTerm := qPolyLead r / qPolyLead b
  let sub := List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)
  let next := qPolySub r sub
  change next.length < r.length
  have hbpos : 0 < b.length := list_length_pos_of_ne_nil hb
  have hn_next : qPolyIsNormal next := by
    unfold next qPolySub qPolyAdd qPolyIsNormal
    exact (qPolyNormalise_idemp_loc _).symm
  have hr_ne : r ≠ [] := by intro h; subst h; simp only [List.length_nil] at hlen; omega
  have hlb_ne : qPolyLead b ≠ 0 := by
    unfold qPolyLead
    rw [← hn_b, polyLastD_eq_getD b hb]
    exact qPolyIsNormal_last_ne_zero_loc hn_b hb
  have hlr_eq : qPolyLead r = r.getD (r.length - 1) 0 := by
    unfold qPolyLead; rw [← hn_r, polyLastD_eq_getD r hr_ne]
  have hlb_eq : qPolyLead b = b.getD (b.length - 1) 0 := by
    unfold qPolyLead; rw [← hn_b, polyLastD_eq_getD b hb]
  have hzero_ge : ∀ i, r.length - 1 ≤ i → next.getD i 0 = 0 := by
    intro i hi
    dsimp only [next]; rw [qPolySub_getD_loc]
    by_cases heq : i = r.length - 1
    · subst heq
      have hlen_sub : sub.length = r.length := by
        dsimp only [sub, shift]; simp; omega
      have hidx : r.length - 1 = shift + (b.length - 1) := by
        dsimp only [shift]; omega
      have hsub_val : sub.getD (r.length - 1) 0 = qTerm * b.getD (b.length - 1) 0 := by
        have hlt_b : b.length - 1 < b.length := by omega
        have hlt_sub : shift + (b.length - 1) < sub.length := by
          rw [hlen_sub]; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_sub]
        dsimp only [sub]
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getElem_map]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_b]
      rw [hsub_val, ← hlr_eq, ← hlb_eq]
      dsimp only [qTerm]
      rw [Rat.div_mul_cancel hlb_ne, Rat.sub_self]
    · have hgt : r.length ≤ i := by omega
      have hlen_sub : sub.length = r.length := by
        dsimp only [sub, shift]; simp; omega
      have hr0 : r.getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt]
      have hs0 : sub.getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show sub.length ≤ i by omega)]
      rw [hr0, hs0, Rat.sub_self]
  by_cases hnil : next = []
  · rw [hnil]; simp; omega
  · have hnz := qPolyIsNormal_last_ne_zero_loc hn_next hnil
    apply Classical.byContradiction; intro hge
    exact hnz (hzero_ge (next.length - 1) (by omega))

private theorem qPolyRemStep_eq_add {r b : FmpqPoly}
    (hn_r : qPolyIsNormal r) (hlen : b.length ≤ r.length) :
    ∃ q : FmpqPoly, qPolyIsNormal q ∧ r = qPolyAdd (qPolyMul q b) (qPolyRemStep r b) := by
  let shift := r.length - b.length
  let qTerm := qPolyLead r / qPolyLead b
  let q := qPolyNormalise (List.replicate shift (0 : Rat) ++ [qTerm])
  refine ⟨q, (qPolyNormalise_idemp_loc _).symm, ?_⟩
  have hn_rhs : qPolyIsNormal (qPolyAdd (qPolyMul q b) (qPolyRemStep r b)) := by
    unfold qPolyAdd qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm
  apply qPoly_eq_of_normal_getD_loc hn_r hn_rhs
  intro i
  rw [qPolyAdd_getD_loc]
  unfold qPolyRemStep
  simp only [show ¬ r.length < b.length by omega, ite_false]
  rw [qPolySub_getD_loc]
  have hmul : (qPolyMul q b).getD i 0 =
      (List.replicate shift (0 : Rat) ++ b.map (fun c => qTerm * c)).getD i 0 := by
    let mon := List.replicate shift (0 : Rat) ++ [qTerm]
    have hqb : qPolyMul q b = qPolyMul mon b := by
      have hn2 : qPolyIsNormal (qPolyMul mon b) := by
        unfold qPolyMul qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm
      by_cases hqt : qTerm = 0
      · have hq0 : q = [] := by
          dsimp only [q]; rw [hqt]
          have hnorm0 : ∀ s : Nat,
              qPolyNormalise (List.replicate s (0 : Rat) ++ [(0 : Rat)]) = [] := by
            intro s
            induction s with
            | zero => simp [qPolyNormalise]
            | succ k ih => simp [List.replicate_succ, qPolyNormalise, ih]
          exact hnorm0 shift
        have hmon0 : qPolyMul mon b = [] := by
          apply qPoly_eq_of_normal_getD_loc hn2 (by rfl : qPolyIsNormal [])
          intro j
          unfold qPolyMul; rw [qPolyNormalise_getD_loc, qPolyMulRaw_monomial_getD, hqt]
          by_cases hj : j < shift
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)]
            simp
          · by_cases hjb : j < shift + b.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            · simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none
                  (show (List.replicate shift (0 : Rat) ++ b.map _).length ≤ j by simp; omega)]
        rw [hq0, hmon0]; rfl
      · have hmon_norm : qPolyIsNormal mon := by
          apply qPolyIsNormal_of_last_ne_zero_loc (by dsimp only [mon]; simp)
          dsimp only [mon]
          have hlen_m : (List.replicate shift (0 : Rat) ++ [qTerm]).length = shift + 1 := by simp
          rw [hlen_m, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp), List.getElem_append_right (by simp)]
          simpa using hqt
        have hq_eq : q = mon := by dsimp only [q]; exact hmon_norm.symm
        rw [hq_eq]
    rw [hqb]
    unfold qPolyMul
    rw [qPolyNormalise_getD_loc, qPolyMulRaw_monomial_getD]
  rw [hmul]; grind

private theorem qPolyRemAux_spec {b : FmpqPoly} (hn_b : qPolyIsNormal b) (hb : b ≠ []) :
    ∀ (fuel : Nat) (r : FmpqPoly), qPolyIsNormal r →
      qPolyIsNormal (qPolyRemAux b fuel r) ∧
      (qPolyRemAux b fuel r).length ≤ r.length ∧
      (r.length ≤ fuel → (qPolyRemAux b fuel r).length < b.length) ∧
      ∃ q : FmpqPoly, qPolyIsNormal q ∧ r = qPolyAdd (qPolyMul q b) (qPolyRemAux b fuel r)
  | 0, r, hn_r => by
    simp only [qPolyRemAux]
    refine ⟨hn_r, Nat.le_refl _, fun hle => ?_, [], rfl, ?_⟩
    · have hbpos := list_length_pos_of_ne_nil hb; omega
    · apply qPoly_eq_of_normal_getD_loc hn_r
        (by unfold qPolyAdd qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm)
      intro i
      rw [qPolyAdd_getD_loc]
      change r.getD i 0 = (qPolyNormalise []).getD i 0 + r.getD i 0
      simp [qPolyNormalise]; grind
  | fuel + 1, r, hn_r => by
    simp only [qPolyRemAux]
    by_cases hlt : r.length < b.length
    · simp only [hlt, ite_true]
      refine ⟨hn_r, Nat.le_refl _, fun _ => trivial, [], rfl, ?_⟩
      apply qPoly_eq_of_normal_getD_loc hn_r
        (by unfold qPolyAdd qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm)
      intro i; rw [qPolyAdd_getD_loc]
      change r.getD i 0 = (qPolyNormalise []).getD i 0 + r.getD i 0
      simp [qPolyNormalise]; grind
    · simp only [hlt, ite_false]
      have hge : b.length ≤ r.length := by omega
      have hn_step : qPolyIsNormal (qPolyRemStep r b) := qPolyRemStep_isNormal hn_r
      have hstep_lt : (qPolyRemStep r b).length < r.length :=
        qPolyRemStep_length_lt hn_r hn_b hb hge
      obtain ⟨q1, hq1_norm, hr_eq⟩ := qPolyRemStep_eq_add hn_r hge
      obtain ⟨hn_res, hres_le, hres_lt, q2, hq2_norm, hstep_eq⟩ :=
        qPolyRemAux_spec hn_b hb fuel (qPolyRemStep r b) hn_step
      refine ⟨hn_res, Nat.le_trans hres_le (Nat.le_of_lt hstep_lt),
        fun hrf => hres_lt (by omega), qPolyAdd q1 q2,
        by unfold qPolyAdd qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm, ?_⟩
      have hn_rhs : qPolyIsNormal (qPolyAdd (qPolyMul (qPolyAdd q1 q2) b)
          (qPolyRemAux b fuel (qPolyRemStep r b))) := by
        unfold qPolyAdd qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm
      have hmul_add : ∀ (u v w : FmpqPoly) (i : Nat),
          (qPolyMul (qPolyAdd u v) w).getD i 0 =
            (qPolyMul u w).getD i 0 + (qPolyMul v w).getD i 0 := by
        intro u v w i
        have hraw_add : ∀ (x y : FmpqPoly) (k : Nat),
            (qPolyMulRaw (qPolyAddRaw x y) w).getD k 0 =
              (qPolyMulRaw x w).getD k 0 + (qPolyMulRaw y w).getD k 0 := by
          intro x
          induction x with
          | nil => intro y k; simp [qPolyAddRaw, qPolyMulRaw]; grind
          | cons a as iha =>
            intro y k
            cases y with
            | nil => simp [qPolyAddRaw, qPolyMulRaw]; grind
            | cons c cs =>
              simp only [qPolyAddRaw, qPolyMulRaw]
              rw [qPolyAddRaw_getD_loc, qPolyAddRaw_getD_loc, qPolyAddRaw_getD_loc]
              have hmap_add : (w.map fun z => (a + c) * z).getD k 0 =
                  (w.map fun z => a * z).getD k 0 + (w.map fun z => c * z).getD k 0 := by
                by_cases hk : k < w.length
                · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp; omega),
                    List.getElem?_eq_getElem (by simp; omega),
                    List.getElem?_eq_getElem (by simp; omega)]
                  simp only [List.getElem_map, Option.getD_some]
                  grind
                · simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (show (w.map _).length ≤ k by simp; omega)]; grind
              have htail : ((0 : Rat) :: qPolyMulRaw (qPolyAddRaw as cs) w).getD k 0 =
                  ((0 : Rat) :: qPolyMulRaw as w).getD k 0 +
                  ((0 : Rat) :: qPolyMulRaw cs w).getD k 0 := by
                cases k with
                | zero => simp; grind
                | succ j => simpa using iha cs j
              rw [hmap_add, htail]; grind
        have hraw_norm : ∀ (x : FmpqPoly) (k : Nat),
            (qPolyMulRaw (qPolyNormalise x) w).getD k 0 = (qPolyMulRaw x w).getD k 0 := by
          intro x
          induction x with
          | nil => intro k; rfl
          | cons a as iha =>
            intro k
            simp only [qPolyNormalise]
            cases hcs : qPolyNormalise as with
            | nil =>
              have has0 : ∀ j, (qPolyMulRaw as w).getD j 0 = 0 := fun j => by
                have := iha j; rw [hcs] at this; simpa [qPolyMulRaw] using this.symm
              by_cases ha : a = 0
              · subst ha
                simp only [ite_true, qPolyMulRaw]
                rw [qPolyAddRaw_getD_loc]
                have hmap0 : (w.map fun z => (0 : Rat) * z).getD k 0 = 0 := by
                  by_cases hk : k < w.length
                  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
                  · simp [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_none (show (w.map _).length ≤ k by simp; omega)]
                rw [hmap0, Rat.zero_add]
                cases k with
                | zero => simp
                | succ j => simpa using (has0 j).symm
              · simp only [ha, ite_false, qPolyMulRaw]
                rw [qPolyAddRaw_getD_loc, qPolyAddRaw_getD_loc]
                cases k with
                | zero => simp
                | succ j =>
                  have h0 : ((0 : Rat) :: qPolyMulRaw as w).getD (j + 1) 0 = 0 := by
                    simpa using has0 j
                  have h1 : ((0 : Rat) :: ([] : FmpqPoly)).getD (j + 1) 0 = 0 := by simp
                  rw [h0, h1]
            | cons d ds =>
              simp only [qPolyMulRaw]
              rw [qPolyAddRaw_getD_loc, qPolyAddRaw_getD_loc]
              cases k with
              | zero => simp
              | succ j =>
                have hj := iha j
                rw [hcs] at hj
                have h1 : ((0 : Rat) :: qPolyAddRaw (w.map fun x => d * x)
                      ((0 : Rat) :: qPolyMulRaw ds w)).getD (j + 1) 0 =
                    ((0 : Rat) :: qPolyMulRaw as w).getD (j + 1) 0 := by
                  simpa [qPolyMulRaw] using hj
                rw [h1]
        unfold qPolyMul qPolyAdd
        rw [qPolyNormalise_getD_loc, qPolyNormalise_getD_loc, qPolyNormalise_getD_loc,
          hraw_norm, hraw_add]
      apply qPoly_eq_of_normal_getD_loc hn_r hn_rhs
      intro i
      have h1 := congrArg (fun p : FmpqPoly => p.getD i 0) hr_eq
      have h2 := congrArg (fun p : FmpqPoly => p.getD i 0) hstep_eq
      rw [qPolyAdd_getD_loc] at h1 h2 ⊢
      rw [hmul_add q1 q2 b i]
      grind

public theorem qPolyRem_isNormal (a b : FmpqPoly) : qPolyIsNormal (qPolyRem a b) := by
  unfold qPolyRem
  dsimp only
  split
  · rfl
  · rename_i hne
    exact (qPolyRemAux_spec (qPolyNormalise_idemp_loc b).symm hne
      (qPolyNormalise a).length (qPolyNormalise a) (qPolyNormalise_idemp_loc a).symm).1

public theorem qPolyRem_length_le (a b : FmpqPoly) : (qPolyRem a b).length ≤ a.length := by
  unfold qPolyRem
  dsimp only
  split
  · simp
  · rename_i hne
    have h1 := (qPolyRemAux_spec (qPolyNormalise_idemp_loc b).symm hne
      (qPolyNormalise a).length (qPolyNormalise a) (qPolyNormalise_idemp_loc a).symm).2.1
    exact Nat.le_trans h1 (qPolyNormalise_length_le_loc a)

public theorem qPolyRem_divrem {a b : FmpqPoly} (hb : qPolyNormalise b ≠ []) :
    ∃ q : FmpqPoly, qPolyDivremSpec q (qPolyRem a b) a b := by
  have hn_b : qPolyIsNormal (qPolyNormalise b) := (qPolyNormalise_idemp_loc b).symm
  have hn_a : qPolyIsNormal (qPolyNormalise a) := (qPolyNormalise_idemp_loc a).symm
  obtain ⟨hn_r, _, hlt, q, hq_norm, hdiv⟩ :=
    qPolyRemAux_spec hn_b hb (qPolyNormalise a).length (qPolyNormalise a) hn_a
  refine ⟨q, hb, hq_norm, ?_, ?_, ?_⟩
  · unfold qPolyRem; simp only [hb, ite_false]; exact hn_r
  · unfold qPolyRem; simp only [hb, ite_false]; exact Or.inr (hlt (Nat.le_refl _))
  · unfold qPolyRem; simp only [hb, ite_false]; exact hdiv

public theorem qPolyNegRem_isNormal (a b : FmpqPoly) : qPolyIsNormal (qPolyNegRem a b) := by
  unfold qPolyNegRem qPolyNeg qPolyIsNormal
  exact (qPolyNormalise_idemp_loc _).symm

public theorem qPolyNegRem_length_le (a b : FmpqPoly) : (qPolyNegRem a b).length ≤ a.length := by
  unfold qPolyNegRem qPolyNeg
  have h1 := qPolyNormalise_length_le_loc ((qPolyRem a b).map fun c => -c)
  rw [List.length_map] at h1
  exact Nat.le_trans h1 (qPolyRem_length_le a b)

public theorem qPolyNegRem_length_lt {a b : FmpqPoly} (hb : qPolyNormalise b ≠ []) :
    (qPolyNegRem a b).length < (qPolyNormalise b).length := by
  obtain ⟨_, _, _, _, hlt, _⟩ := qPolyRem_divrem (a := a) hb
  unfold qPolyNegRem qPolyNeg
  have h1 := qPolyNormalise_length_le_loc ((qPolyRem a b).map fun c => -c)
  rw [List.length_map] at h1
  rcases hlt with hnil | hlt'
  · rw [hnil]
    simp only [List.map_nil, qPolyNormalise, List.length_nil]
    exact list_length_pos_of_ne_nil hb
  · exact Nat.lt_of_le_of_lt h1 hlt'

public theorem qPolyNegRem_sturm_identity {a b : FmpqPoly} (hb : qPolyNormalise b ≠ []) :
    ∃ q : FmpqPoly,
      qPolyIsNormal q ∧
      qPolyNormalise a = qPolySub (qPolyMul q (qPolyNormalise b)) (qPolyNegRem a b) ∧
      (∀ x : CReal,
        evalQPolyCReal a x =
          evalQPolyCReal q x * evalQPolyCReal b x - evalQPolyCReal (qPolyNegRem a b) x) ∧
      (∀ x : Rat,
        evalQPoly a x =
          evalQPoly q x * evalQPoly b x - evalQPoly (qPolyNegRem a b) x) := by
  obtain ⟨q, _, hq_norm, _, _, hdiv⟩ := qPolyRem_divrem (a := a) hb
  have hneg_neg : qPolyNeg (qPolyNegRem a b) = qPolyRem a b := by
    apply qPoly_eq_of_normal_getD_loc
      (by unfold qPolyNeg qPolyIsNormal; exact (qPolyNormalise_idemp_loc _).symm)
      (qPolyRem_isNormal a b)
    intro i
    unfold qPolyNegRem
    rw [qPolyNeg_getD_loc, qPolyNeg_getD_loc]; grind
  have hsub_eq : qPolyNormalise a = qPolySub (qPolyMul q (qPolyNormalise b)) (qPolyNegRem a b) := by
    unfold qPolySub
    rw [hneg_neg]
    exact hdiv
  have heval_real : ∀ x : CReal,
      evalQPolyCReal a x =
        evalQPolyCReal q x * evalQPolyCReal b x - evalQPolyCReal (qPolyNegRem a b) x := by
    intro x
    rw [← evalQPolyCReal_normalise a x, hsub_eq, evalQPolyCReal_sub, evalQPolyCReal_mul,
      evalQPolyCReal_normalise b x]
  have heval_rat : ∀ x : Rat,
      evalQPoly a x = evalQPoly q x * evalQPoly b x - evalQPoly (qPolyNegRem a b) x := by
    intro x
    have hR := heval_real (CReal.ofRat x)
    rw [evalQPolyCReal_ofRat, evalQPolyCReal_ofRat, evalQPolyCReal_ofRat, evalQPolyCReal_ofRat,
      ← CReal.ofRat_mul, ← CReal.ofRat_sub] at hR
    exact CReal.ofRat_inj.mp hR
  exact ⟨q, hq_norm, hsub_eq, heval_real, heval_rat⟩

public theorem qPoly_sturm_local_sign_opposite {a b q r : FmpqPoly} {x : CReal}
    (hstep : evalQPolyCReal a x = evalQPolyCReal q x * evalQPolyCReal b x - evalQPolyCReal r x)
    (hzero : evalQPolyCReal b x = (0 : CReal)) :
    evalQPolyCReal a x = -evalQPolyCReal r x := by
  rw [hstep, hzero, CReal.mul_zero, CReal.zero_sub]

/-- Last nonzero sign accumulated across a sign list (helper for incremental `sturmVarAux`). -/
@[expose] public def sturmLastSgn (last : Int) : List Int → Int
  | [] => last
  | s :: rest => if s = 0 then sturmLastSgn last rest else sturmLastSgn s rest

public theorem sturmVarAux_append (last : Int) (xs ys : List Int) :
    sturmVarAux last (xs ++ ys) =
      sturmVarAux last xs + sturmVarAux (sturmLastSgn last xs) ys := by
  induction xs generalizing last with
  | nil => simp [sturmVarAux, sturmLastSgn]
  | cons s rest ih =>
    simp only [List.cons_append, sturmVarAux, sturmLastSgn]
    split
    · exact ih last
    · rw [ih s]; omega

public theorem sturmLastSgn_append (last : Int) (xs ys : List Int) :
    sturmLastSgn last (xs ++ ys) = sturmLastSgn (sturmLastSgn last xs) ys := by
  induction xs generalizing last with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, sturmLastSgn]
    split
    · exact ih last
    · exact ih s

public theorem qSturmVarList_eq_sturmVarList_ofZPoly (S : List FmpzPoly) (x : Rat) :
    qSturmVarList (S.map fun P => P.map fun (c : Int) => (c : Rat)) x = sturmVarList S x := by
  have heval : ∀ P : FmpzPoly, evalQPoly (P.map fun (c : Int) => (c : Rat)) x = evalZPoly P x := by
    intro P
    induction P with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, evalQPoly, evalZPoly, ih]
  unfold qSturmVarList sturmVarList
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro P _
  dsimp only [Function.comp_def, qPolySgnRat, zPolySgnRat, ratSgn]
  rw [heval P]

/-! ## 7. `isoBisectStepRat` & Constructive `CReal` IVT Root Certification -/

public theorem evalQPolyCReal_ivt (P : FmpqPoly) {a b : Rat} (hab : a < b)
    (hopp : evalQPoly P a * evalQPoly P b < 0) :
    ∃ r : CReal, CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ evalQPolyCReal P r = (0 : CReal) := by
  have hcases : (evalQPoly P a < 0 ∧ 0 < evalQPoly P b) ∨
      (0 < evalQPoly P a ∧ evalQPoly P b < 0) := by
    by_cases ha : evalQPoly P a < 0
    · left; refine ⟨ha, ?_⟩
      apply Classical.byContradiction; intro hb
      have := Rat.mul_nonneg (show 0 ≤ -evalQPoly P a by grind) (show 0 ≤ -evalQPoly P b by grind)
      grind
    · by_cases ha0 : evalQPoly P a = 0
      · rw [ha0, Rat.zero_mul] at hopp; exact absurd hopp (by decide)
      · right; refine ⟨by grind, ?_⟩
        apply Classical.byContradiction; intro hb
        have := Rat.mul_nonneg (show 0 ≤ evalQPoly P a by grind) (show 0 ≤ evalQPoly P b by grind)
        grind
  obtain ⟨r, hra, hrb, hroot⟩ :
      ∃ r : CReal, CReal.ofRat a ≤ r ∧ r ≤ CReal.ofRat b ∧ evalQPolyCReal P r = (0 : CReal) := by
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨r, h1, h2, h3⟩ := poly_ivt_exists_root P hab (Rat.le_of_lt ha) (Rat.le_of_lt hb)
      exact ⟨r, h1, h2, by rwa [evalQPolyCReal_eq_flint]⟩
    · obtain ⟨r, h1, h2, h3⟩ := poly_ivt_exists_root_rev P hab (Rat.le_of_lt ha) (Rat.le_of_lt hb)
      exact ⟨r, h1, h2, by rwa [evalQPolyCReal_eq_flint]⟩
  have hne_a : r ≠ CReal.ofRat a := by
    intro heq; subst heq
    rw [evalQPolyCReal_ofRat] at hroot
    have h0 : evalQPoly P a = 0 := CReal.ofRat_inj.mp (by simpa [CReal.ofRat_zero] using hroot)
    rw [h0, Rat.zero_mul] at hopp; exact absurd hopp (by decide)
  have hne_b : r ≠ CReal.ofRat b := by
    intro heq; subst heq
    rw [evalQPolyCReal_ofRat] at hroot
    have h0 : evalQPoly P b = 0 := CReal.ofRat_inj.mp (by simpa [CReal.ofRat_zero] using hroot)
    rw [h0, Rat.mul_zero] at hopp; exact absurd hopp (by decide)
  exact ⟨r, ⟨hra, fun h => hne_a h.symm⟩, ⟨hrb, hne_b⟩, hroot⟩

public theorem isoBisectStepRat_exactRoot_sound {P : FmpqPoly} {lo hi r : Rat}
    (hstep : isoBisectStepRat P lo hi = .exactRoot r) :
    lo ≤ r ∧ r ≤ hi ∧ evalQPoly P r = 0 ∧ evalQPolyCReal P (CReal.ofRat r) = (0 : CReal) := by
  unfold isoBisectStepRat at hstep
  by_cases hlt : hi ≤ lo
  · simp only [hlt, ite_true] at hstep; cases hstep
  · simp only [hlt, ite_false] at hstep
    by_cases hlo0 : evalQPoly P lo = 0
    · simp only [hlo0, ite_true, IsoBisectRes.exactRoot.injEq] at hstep; subst hstep
      refine ⟨Rat.le_refl, by grind, hlo0, ?_⟩
      rw [evalQPolyCReal_ofRat, hlo0]; rfl
    · simp only [hlo0, ite_false] at hstep
      by_cases hhi0 : evalQPoly P hi = 0
      · simp only [hhi0, ite_true, IsoBisectRes.exactRoot.injEq] at hstep; subst hstep
        refine ⟨by grind, Rat.le_refl, hhi0, ?_⟩
        rw [evalQPolyCReal_ofRat, hhi0]; rfl
      · simp only [hhi0, ite_false] at hstep
        by_cases hsame : ratSgn (evalQPoly P lo) = ratSgn (evalQPoly P hi)
        · simp only [hsame, ite_true] at hstep; cases hstep
        · simp only [hsame, ite_false] at hstep
          by_cases hmid0 : evalQPoly P ((lo + hi) / (2 : Rat)) = 0
          · simp only [hmid0, ite_true, IsoBisectRes.exactRoot.injEq] at hstep; subst hstep
            refine ⟨by grind, by grind, hmid0, ?_⟩
            rw [evalQPolyCReal_ofRat, hmid0]; rfl
          · simp only [hmid0, ite_false] at hstep
            by_cases hms : ratSgn (evalQPoly P ((lo + hi) / (2 : Rat))) = ratSgn (evalQPoly P lo)
            · simp only [hms, ite_true] at hstep; cases hstep
            · simp only [hms, ite_false] at hstep; cases hstep

public theorem isoBisectStepRat_narrowed_sound {P : FmpqPoly} {lo hi lo' hi' : Rat}
    (hstep : isoBisectStepRat P lo hi = .narrowed lo' hi') :
    lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧
    hi' - lo' = (hi - lo) / (2 : Rat) ∧
    evalQPoly P lo' * evalQPoly P hi' < 0 ∧
    (∃ r : CReal,
      CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' ∧ evalQPolyCReal P r = (0 : CReal)) := by
  have hopp_of_sgn : ∀ u v : Rat, u ≠ 0 → v ≠ 0 → ratSgn u ≠ ratSgn v → u * v < 0 := by
    intro u v hu hv hne
    rcases ratSgn_cases u with su | su | su <;> rcases ratSgn_cases v with sv | sv | sv
    · exact absurd (su.trans sv.symm) hne
    · exact absurd ((ratSgn_eq_zero_iff v).mp sv) hv
    · have h1 := (ratSgn_eq_neg_one_iff u).mp su
      have h2 := (ratSgn_eq_one_iff v).mp sv
      have := Rat.mul_pos (show 0 < -u by grind) h2; grind
    · exact absurd ((ratSgn_eq_zero_iff u).mp su) hu
    · exact absurd ((ratSgn_eq_zero_iff u).mp su) hu
    · exact absurd ((ratSgn_eq_zero_iff u).mp su) hu
    · have h1 := (ratSgn_eq_one_iff u).mp su
      have h2 := (ratSgn_eq_neg_one_iff v).mp sv
      have := Rat.mul_pos h1 (show 0 < -v by grind); grind
    · exact absurd ((ratSgn_eq_zero_iff v).mp sv) hv
    · exact absurd (su.trans sv.symm) hne
  unfold isoBisectStepRat at hstep
  by_cases hlt : hi ≤ lo
  · simp only [hlt, ite_true] at hstep; cases hstep
  · simp only [hlt, ite_false] at hstep
    by_cases hlo0 : evalQPoly P lo = 0
    · simp only [hlo0, ite_true] at hstep; cases hstep
    · simp only [hlo0, ite_false] at hstep
      by_cases hhi0 : evalQPoly P hi = 0
      · simp only [hhi0, ite_true] at hstep; cases hstep
      · simp only [hhi0, ite_false] at hstep
        by_cases hsame : ratSgn (evalQPoly P lo) = ratSgn (evalQPoly P hi)
        · simp only [hsame, ite_true] at hstep; cases hstep
        · simp only [hsame, ite_false] at hstep
          by_cases hmid0 : evalQPoly P ((lo + hi) / (2 : Rat)) = 0
          · simp only [hmid0, ite_true] at hstep; cases hstep
          · simp only [hmid0, ite_false] at hstep
            by_cases hmid_lo :
                ratSgn (evalQPoly P ((lo + hi) / (2 : Rat))) = ratSgn (evalQPoly P lo)
            · simp only [hmid_lo, ite_true, IsoBisectRes.narrowed.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hlt' : (lo + hi) / (2 : Rat) < hi := by grind
              have hopp : evalQPoly P ((lo + hi) / (2 : Rat)) * evalQPoly P hi < 0 :=
                hopp_of_sgn _ _ hmid0 hhi0 (by rwa [hmid_lo])
              exact ⟨by grind, hlt', Rat.le_refl, by grind, hopp,
                evalQPolyCReal_ivt P hlt' hopp⟩
            · simp only [hmid_lo, ite_false, IsoBisectRes.narrowed.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hlt' : lo < (lo + hi) / (2 : Rat) := by grind
              have hopp : evalQPoly P lo * evalQPoly P ((lo + hi) / (2 : Rat)) < 0 :=
                hopp_of_sgn _ _ hlo0 hmid0 (Ne.symm hmid_lo)
              exact ⟨Rat.le_refl, hlt', by grind, by grind, hopp,
                evalQPolyCReal_ivt P hlt' hopp⟩

public theorem isoBisectStepRat_unique_root_stays_in {P : FmpqPoly} {lo hi lo' hi' : Rat}
    {r : CReal}
    (hstep : isoBisectStepRat P lo hi = .narrowed lo' hi')
    (huniq : ∀ x : CReal, CReal.ofRat lo ≤ x → x ≤ CReal.ofRat hi →
      evalQPolyCReal P x = (0 : CReal) → x = r) :
    CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' := by
  obtain ⟨hlo_le, _, hhi_le, _, _, ⟨r', hr'lo, hr'hi, hr'0⟩⟩ :=
    isoBisectStepRat_narrowed_sound hstep
  have hloR : CReal.ofRat lo ≤ CReal.ofRat lo' := (CReal.ofRat_le_iff lo lo').mpr hlo_le
  have hhiR : CReal.ofRat hi' ≤ CReal.ofRat hi := (CReal.ofRat_le_iff hi' hi).mpr hhi_le
  have heq : r' = r := huniq r' (CReal.le_trans hloR hr'lo.1) (CReal.le_trans hr'hi.1 hhiR) hr'0
  subst heq
  exact ⟨hr'lo, hr'hi⟩

public theorem isoBisectStepRat_zPoly_bridge (f : FmpzPoly) {lo hi lo' hi' : Rat}
    (hstep : isoBisectStepRat (f.map fun (c : Int) => (c : Rat)) lo hi = .narrowed lo' hi') :
    ∃ r : CReal, CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' ∧
      Query.Ref.evalZPolyReal f r = (0 : CReal) := by
  obtain ⟨_, _, _, _, _, ⟨r, h1, h2, h3⟩⟩ := isoBisectStepRat_narrowed_sound hstep
  rw [evalQPolyCReal_ofZPoly] at h3
  exact ⟨r, h1, h2, h3⟩

/-! ## 8. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 ratSgn_cases
#assert_std3 ratSgn_eq_neg_one_iff
#assert_std3 ratSgn_eq_zero_iff
#assert_std3 ratSgn_eq_one_iff
#assert_std3 quadSgnRat_cases
#assert_std3 quadSgnRat_sound
#assert_std3 lineLineSolRat_eq_none_iff
#assert_std3 lineLineSolRat_sound_unique
#assert_std3 lineLineSolRat_pred2D_iff
#assert_std3 lineCircleSolRat_eq_none_iff
#assert_std3 lineCircleSolRat_rad_pos
#assert_std3 lineCircleSolRat_sound_complete
#assert_std3 lineCircleSolRat_pred2D_iff
#assert_std3 circleCircleSolRat_eq_none_iff
#assert_std3 circleCircleSolRat_rad_pos
#assert_std3 circleCircleSolRat_sound_complete
#assert_std3 circleCircleSolRat_pred2D_iff
#assert_std3 evalLineSgnQuadRat_sound
#assert_std3 evalLineSgnQuadRat_halfspaceGt_iff
#assert_std3 evalLineSgnQuadRat_halfspaceGe_iff
#assert_std3 evalLineSgnQuadRat_halfspaceLt_iff
#assert_std3 evalLineSgnQuadRat_halfspaceLe_iff
#assert_std3 evalLineSgnQuadRat_leftOf_iff
#assert_std3 evalQPolyCReal_ofRat
#assert_std3 evalQPolyCReal_ofZPoly
#assert_std3 evalQPolyCReal_normalise
#assert_std3 evalQPolyCReal_add
#assert_std3 evalQPolyCReal_sub
#assert_std3 evalQPolyCReal_neg
#assert_std3 evalQPolyCReal_mul
#assert_std3 qPolyIsNormal_iff_last_ne_zero
#assert_std3 qPolyRem_isNormal
#assert_std3 qPolyRem_length_le
#assert_std3 qPolyRem_divrem
#assert_std3 qPolyNegRem_isNormal
#assert_std3 qPolyNegRem_length_le
#assert_std3 qPolyNegRem_length_lt
#assert_std3 qPolyNegRem_sturm_identity
#assert_std3 qPoly_sturm_local_sign_opposite
#assert_std3 sturmVarAux_append
#assert_std3 sturmLastSgn_append
#assert_std3 qSturmVarList_eq_sturmVarList_ofZPoly
#assert_std3 evalQPolyCReal_ivt
#assert_std3 isoBisectStepRat_exactRoot_sound
#assert_std3 isoBisectStepRat_narrowed_sound
#assert_std3 isoBisectStepRat_unique_root_stays_in
#assert_std3 isoBisectStepRat_zPoly_bridge

end LeanQbe.T.Examples.BRep.Query.Proofs
