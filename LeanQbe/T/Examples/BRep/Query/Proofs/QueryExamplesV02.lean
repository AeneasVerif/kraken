/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.Decompose
public import LeanQbe.T.Examples.BRep.Query.Ref.DemosV02
import LeanQbe.T.Examples.BRep.Query.Proofs.QueryExamples
import LeanQbe.T.Examples.BRep.Query.Proofs.DecomposeSound
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Formal `CReal` Uniqueness, Soundness, & Fail-Closed Proofs for v0.2 CAD Demos
  (`BRep/Query/Proofs/QueryExamplesV02.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) formal verification of all four
flagship v0.2 semi-algebraic CAD demo systems in `DemosV02.lean`:
1. **Degree-8 3-Radical Truss (`truss3RadicalSys`)**: `truss3Radical_sys_unique`,
   `truss3Radical_theSolve_sound`, and `truss3Radical_decompose_sound`.
2. **Apollonius 3-Tangent Pocket (`apolloniusSys`)**: `apollonius_sys_unique`,
   `apollonius_theSolve_sound`, and fail-closed `apollonius_without_rpos_ambiguous_unsat`.
3. **Degree-4 Regular Pentagon Flange (`pentagonSys`)**: `pentagon_sys_unique`,
   `pentagon_unit_circle`, `pentagon_double_angle_unit`, and `pentagon_theSolve_sound`.
4. **Coupled 3D Tripod Boss (`tripodSys`)**: `tripod_sys_unique`, `tripod_theSolve_sound`,
   fail-closed `tripod_without_zpos_ambiguous_unsat`, `tripod_decompose_sound`, and
   `tripod_decompose_wp_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. Private Polynomial-Evaluation, `WellDefined`, & `cSqrt` Helpers -/

private theorem cRealPow_add_v02 (x : CReal) (m n : Nat) :
    cRealPow x (m + n) = cRealPow x m * cRealPow x n := by
  induction m with
  | zero => simp [cRealPow, CReal.one_mul]
  | succ m ih =>
    simp only [Nat.succ_add, cRealPow, ih, CReal.mul_assoc]

private theorem monomialEval_insertExp_v02 {k : Nat} (i : Fin k) (e : Nat)
    (exps : List (Fin k × Nat)) (xs : (gVecR k).denote) :
    monomialEval (insertExp i e exps) xs =
      cRealPow (vecRGet xs i) e * monomialEval exps xs := by
  induction exps with
  | nil =>
    unfold insertExp
    by_cases he : e = 0
    · subst he
      simp [monomialEval, cRealPow, CReal.one_mul]
    · have hbe : (e == 0) = false := beq_false_of_ne he
      simp [hbe, monomialEval, CReal.mul_one]
  | cons head rest ih =>
    rcases head with ⟨j, e'⟩
    unfold insertExp
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ite_true]
      by_cases hs : e + e' = 0
      · have he0 : e = 0 := Nat.eq_zero_of_add_eq_zero_right hs
        have he'0 : e' = 0 := Nat.eq_zero_of_add_eq_zero_left hs
        subst he0; subst he'0
        simp [monomialEval, cRealPow, CReal.one_mul]
      · have hbs : (e + e' == 0) = false := beq_false_of_ne hs
        simp only [hbs, Bool.false_eq_true, ite_false, monomialEval]
        rw [cRealPow_add_v02, CReal.mul_assoc]
    · have hbij : (i == j) = false := beq_false_of_ne hij
      simp only [hbij, Bool.false_eq_true, ite_false, monomialEval, ih]
      grind

private theorem monomialEval_mulExps_v02 {k : Nat} (e1 e2 : List (Fin k × Nat))
    (xs : (gVecR k).denote) :
    monomialEval (mulExps e1 e2) xs = monomialEval e1 xs * monomialEval e2 xs := by
  unfold mulExps
  induction e2 generalizing e1 with
  | nil => simp [monomialEval, CReal.mul_one]
  | cons pair rest ih =>
    rcases pair with ⟨i, e⟩
    simp only [List.foldl_cons, monomialEval, ih, monomialEval_insertExp_v02]
    grind

private theorem polyExpr_eval_append_v02 {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (p ++ q) xs = PolyExpr.eval p xs + PolyExpr.eval q xs := by
  induction p with
  | nil => simp [PolyExpr.eval, CReal.zero_add]
  | cons t ts ih => simp only [List.cons_append, PolyExpr.eval, ih]; grind

private theorem polyExpr_eval_polyRat_v02 {k : Nat} (q : Rat) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyRat (V := GTy.denote) (k := k) q) xs = CReal.ofRat q := by
  simp [polyRat, polyConst, PolyExpr.eval, PolyTerm.eval, RealExpr.eval, monomialEval,
    CReal.mul_one, CReal.add_zero]

private theorem polyExpr_eval_polyVar_v02 {k : Nat} (i : Fin k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyVar (V := GTy.denote) i) xs = vecRGet xs i := by
  simp only [polyVar, PolyExpr.eval, PolyTerm.eval, RealExpr.eval, monomialEval, cRealPow]
  have h1 : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
  rw [h1]; grind

private theorem polyExpr_eval_polyNeg_v02 {k : Nat} (p : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyNeg p) xs = -PolyExpr.eval p xs := by
  induction p with
  | nil => simp [polyNeg, PolyExpr.eval, CReal.neg_zero]
  | cons t ts ih =>
    simp only [polyNeg, List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval] at ih ⊢
    rw [ih]; grind

private theorem polyExpr_eval_polyScale_v02 {k : Nat} (c : RealExpr GTy.denote)
    (p : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (polyScale c p) xs = c.eval * PolyExpr.eval p xs := by
  induction p with
  | nil => simp [polyScale, PolyExpr.eval, CReal.mul_zero]
  | cons t ts ih =>
    simp only [polyScale, List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval] at ih ⊢
    rw [ih]; grind

private theorem polyExpr_eval_polyAdd_v02 {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyAdd p q) xs = PolyExpr.eval p xs + PolyExpr.eval q xs :=
  polyExpr_eval_append_v02 p q xs

private theorem polyExpr_eval_polySub_v02 {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polySub p q) xs = PolyExpr.eval p xs - PolyExpr.eval q xs := by
  rw [polySub, polyExpr_eval_append_v02, polyExpr_eval_polyNeg_v02, CReal.sub_eq_add_neg]

private theorem polyExpr_eval_polyMul_v02 {k : Nat} (p q : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polyMul p q) xs = PolyExpr.eval p xs * PolyExpr.eval q xs := by
  unfold polyMul
  induction p with
  | nil => simp [PolyExpr.eval, CReal.zero_mul]
  | cons t1 ts1 ih =>
    simp only [List.flatMap_cons, polyExpr_eval_append_v02, PolyExpr.eval, ih]
    have hrow : PolyExpr.eval
        (q.map fun t2 => ⟨.mul t1.coeff t2.coeff, mulExps t1.exps t2.exps⟩) xs =
        t1.eval xs * PolyExpr.eval q xs := by
      clear ih
      induction q with
      | nil => simp [PolyExpr.eval, CReal.mul_zero]
      | cons t2 ts2 ihq =>
        simp only [List.map_cons, PolyExpr.eval, PolyTerm.eval, RealExpr.eval,
          monomialEval_mulExps_v02] at ihq ⊢
        rw [ihq]; grind
    rw [hrow]; grind

private theorem polyExpr_eval_polySq_v02 {k : Nat} (p : PolyExpr GTy.denote k)
    (xs : (gVecR k).denote) :
    PolyExpr.eval (polySq p) xs = PolyExpr.eval p xs * PolyExpr.eval p xs :=
  polyExpr_eval_polyMul_v02 p p xs

private theorem polyExpr_eval_distSq2D_v02 {k : Nat}
    (px py qx qy : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (distSq2D px py qx qy) xs =
      (PolyExpr.eval px xs - PolyExpr.eval qx xs) *
        (PolyExpr.eval px xs - PolyExpr.eval qx xs) +
      (PolyExpr.eval py xs - PolyExpr.eval qy xs) *
        (PolyExpr.eval py xs - PolyExpr.eval qy xs) := by
  simp only [distSq2D, polyExpr_eval_polyAdd_v02, polyExpr_eval_polySq_v02,
    polyExpr_eval_polySub_v02]

private theorem polyExpr_eval_distSq3D_v02 {k : Nat}
    (px py pz qx qy qz : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (distSq3D px py pz qx qy qz) xs =
      (PolyExpr.eval px xs - PolyExpr.eval qx xs) *
        (PolyExpr.eval px xs - PolyExpr.eval qx xs) +
      (PolyExpr.eval py xs - PolyExpr.eval qy xs) *
        (PolyExpr.eval py xs - PolyExpr.eval qy xs) +
      (PolyExpr.eval pz xs - PolyExpr.eval qz xs) *
        (PolyExpr.eval pz xs - PolyExpr.eval qz xs) := by
  simp only [distSq3D, polyExpr_eval_polyAdd_v02, polyExpr_eval_polySq_v02,
    polyExpr_eval_polySub_v02]

private theorem polyExpr_eval_tangentCC_v02 {k : Nat}
    (x1 y1 r1 x2 y2 r2 : PolyExpr GTy.denote k) (xs : (gVecR k).denote) :
    PolyExpr.eval (tangentCircleCircleEq x1 y1 r1 x2 y2 r2 false) xs =
      (PolyExpr.eval x1 xs - PolyExpr.eval x2 xs) *
        (PolyExpr.eval x1 xs - PolyExpr.eval x2 xs) +
      (PolyExpr.eval y1 xs - PolyExpr.eval y2 xs) *
        (PolyExpr.eval y1 xs - PolyExpr.eval y2 xs) -
      (PolyExpr.eval r1 xs + PolyExpr.eval r2 xs) *
        (PolyExpr.eval r1 xs + PolyExpr.eval r2 xs) := by
  simp only [tangentCircleCircleEq, Bool.false_eq_true, ite_false, polyExpr_eval_polySub_v02,
    polyExpr_eval_distSq2D_v02, polyExpr_eval_polySq_v02, polyExpr_eval_polyAdd_v02]

private theorem polyExpr_wd_polyRat_v02 {k : Nat} (q : Rat) :
    PolyExpr.WellDefined (polyRat (V := GTy.denote) (k := k) q) := by
  intro t ht
  simp only [polyRat, polyConst, List.mem_singleton] at ht
  subst ht; trivial

private theorem polyExpr_wd_polyVar_v02 {k : Nat} (i : Fin k) :
    PolyExpr.WellDefined (polyVar (V := GTy.denote) i) := by
  intro t ht
  simp only [polyVar, List.mem_singleton] at ht
  subst ht; trivial

private theorem polyExpr_wd_polyNeg_v02 {k : Nat} {p : PolyExpr GTy.denote k}
    (hp : PolyExpr.WellDefined p) : PolyExpr.WellDefined (polyNeg p) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact hp u hu

private theorem polyExpr_wd_polyScale_v02 {k : Nat} {c : RealExpr GTy.denote}
    {p : PolyExpr GTy.denote k} (hc : c.WellDefined) (hp : PolyExpr.WellDefined p) :
    PolyExpr.WellDefined (polyScale c p) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact ⟨hc, hp u hu⟩

private theorem polyExpr_wd_polyAdd_v02 {k : Nat} {p q : PolyExpr GTy.denote k}
    (hp : PolyExpr.WellDefined p) (hq : PolyExpr.WellDefined q) :
    PolyExpr.WellDefined (polyAdd p q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

private theorem polyExpr_wd_polySub_v02 {k : Nat} {p q : PolyExpr GTy.denote k}
    (hp : PolyExpr.WellDefined p) (hq : PolyExpr.WellDefined q) :
    PolyExpr.WellDefined (polySub p q) :=
  polyExpr_wd_polyAdd_v02 hp (polyExpr_wd_polyNeg_v02 hq)

private theorem polyExpr_wd_polyMul_v02 {k : Nat} {p q : PolyExpr GTy.denote k}
    (hp : PolyExpr.WellDefined p) (hq : PolyExpr.WellDefined q) :
    PolyExpr.WellDefined (polyMul p q) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨t1, ht1, ht2⟩
  rcases List.mem_map.mp ht2 with ⟨t2, ht2', rfl⟩
  exact ⟨hp t1 ht1, hq t2 ht2'⟩

private theorem polyExpr_wd_polySq_v02 {k : Nat} {p : PolyExpr GTy.denote k}
    (hp : PolyExpr.WellDefined p) : PolyExpr.WellDefined (polySq p) :=
  polyExpr_wd_polyMul_v02 hp hp

private theorem polyExpr_wd_distSq2D_v02 {k : Nat}
    {px py qx qy : PolyExpr GTy.denote k}
    (hpx : PolyExpr.WellDefined px) (hpy : PolyExpr.WellDefined py)
    (hqx : PolyExpr.WellDefined qx) (hqy : PolyExpr.WellDefined qy) :
    PolyExpr.WellDefined (distSq2D px py qx qy) :=
  polyExpr_wd_polyAdd_v02
    (polyExpr_wd_polySq_v02 (polyExpr_wd_polySub_v02 hpx hqx))
    (polyExpr_wd_polySq_v02 (polyExpr_wd_polySub_v02 hpy hqy))

private theorem polyExpr_wd_distSq3D_v02 {k : Nat}
    {px py pz qx qy qz : PolyExpr GTy.denote k}
    (hpx : PolyExpr.WellDefined px) (hpy : PolyExpr.WellDefined py)
    (hpz : PolyExpr.WellDefined pz) (hqx : PolyExpr.WellDefined qx)
    (hqy : PolyExpr.WellDefined qy) (hqz : PolyExpr.WellDefined qz) :
    PolyExpr.WellDefined (distSq3D px py pz qx qy qz) :=
  polyExpr_wd_polyAdd_v02
    (polyExpr_wd_polyAdd_v02
      (polyExpr_wd_polySq_v02 (polyExpr_wd_polySub_v02 hpx hqx))
      (polyExpr_wd_polySq_v02 (polyExpr_wd_polySub_v02 hpy hqy)))
    (polyExpr_wd_polySq_v02 (polyExpr_wd_polySub_v02 hpz hqz))

private theorem polyExpr_wd_tangentCC_v02 {k : Nat}
    {x1 y1 r1 x2 y2 r2 : PolyExpr GTy.denote k}
    (hx1 : PolyExpr.WellDefined x1) (hy1 : PolyExpr.WellDefined y1)
    (hr1 : PolyExpr.WellDefined r1) (hx2 : PolyExpr.WellDefined x2)
    (hy2 : PolyExpr.WellDefined y2) (hr2 : PolyExpr.WellDefined r2) :
    PolyExpr.WellDefined (tangentCircleCircleEq x1 y1 r1 x2 y2 r2 false) :=
  polyExpr_wd_polySub_v02
    (polyExpr_wd_distSq2D_v02 hx1 hy1 hx2 hy2)
    (polyExpr_wd_polySq_v02 (polyExpr_wd_polyAdd_v02 hr1 hr2))

private theorem cSqrt_pos_v02 {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x := by
  refine ⟨cSqrt_nonneg x, fun h0 => ?_⟩
  have hsq : cSqrt x * cSqrt x = x := cSqrt_mul_self hx.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hx.2 hsq

private theorem eq_cSqrt_of_sq_eq_pos {a x : CReal} (ha : (0 : CReal) < a)
    (hx : (0 : CReal) < x) (hsq : x * x = a) : x = cSqrt a :=
  CReal.eq_of_sq_eq hx.1 (cSqrt_nonneg a) (hsq.trans (cSqrt_mul_self ha.1).symm)

private theorem cReal_lt_of_sq_lt {a b : CReal} (hb : (0 : CReal) ≤ b)
    (hlt : a * a < b * b) : a < b := by
  apply Classical.byContradiction
  intro hnot
  have hba : b ≤ a := by
    rcases CReal.le_total a b with hab | hba
    · by_cases heq : a = b
      · rw [heq]; exact CReal.le_refl b
      · exact absurd ⟨hab, heq⟩ hnot
    · exact hba
  have hmul1 : b * b ≤ b * a := CReal.mul_le_mul_of_nonneg_left hba hb
  have hmul2 : b * a ≤ a * a := CReal.mul_le_mul_of_nonneg_right hba (CReal.le_trans hb hba)
  have hle : b * b ≤ a * a := CReal.le_trans hmul1 hmul2
  grind

private theorem cReal_pos_of_mul_pos {c x : CReal} (hc : (0 : CReal) < c)
    (hcx : (0 : CReal) < c * x) : (0 : CReal) < x := by
  apply Classical.byContradiction
  intro hnot
  have hle : x ≤ (0 : CReal) := by
    rcases CReal.le_total (0 : CReal) x with h0x | hx0
    · by_cases heq : (0 : CReal) = x
      · rw [← heq]; exact CReal.le_refl _
      · exact absurd ⟨h0x, heq⟩ hnot
    · exact hx0
  have hmul : c * x ≤ c * (0 : CReal) := CReal.mul_le_mul_of_nonneg_left hle hc.1
  grind

private theorem cReal_mul_pos_v02 {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  refine ⟨CReal.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  rcases CReal.mul_eq_zero_iff.mp h0.symm with ha0 | hb0
  · exact ha.2 ha0.symm
  · exact hb.2 hb0.symm

private theorem cReal_mul_left_cancel {c a b : CReal} (hc : c ≠ (0 : CReal))
    (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = (0 : CReal) := by
    rw [CReal.mul_sub, h, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hsub with hc0 | hab
  · exact absurd hc0 hc
  · exact CReal.sub_eq_zero_iff.mp hab

private theorem ofRat_mul_eq {a b c : Rat} (h : a * b = c) :
    CReal.ofRat a * CReal.ofRat b = CReal.ofRat c := by
  rw [← CReal.ofRat_mul, h]

private theorem ofRat_add_eq {a b c : Rat} (h : a + b = c) :
    CReal.ofRat a + CReal.ofRat b = CReal.ofRat c := by
  rw [← CReal.ofRat_add, h]

private theorem vecR3_eq {a1 b1 c1 a2 b2 c2 : CReal} {u1 u2 : PUnit}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) :
    ((a1, (b1, (c1, u1))) : (gVecR 3).denote) = (a2, (b2, (c2, u2))) := by
  cases u1; cases u2; rw [ha, hb, hc]; rfl

private theorem vecR2_eq {a1 b1 a2 b2 : CReal} {u1 u2 : PUnit}
    (ha : a1 = a2) (hb : b1 = b2) :
    ((a1, (b1, u1)) : (gVecR 2).denote) = (a2, (b2, u2)) := by
  cases u1; cases u2; rw [ha, hb]; rfl

/-! ## 2. Demo 1: Degree-8 3-Radical Truss (`ℚ(√2, √3, √5)`) -/

/-- Exact canonical `CReal` witness `(√2, √3, √5)` for `truss3RadicalSys`. -/
@[expose] public def truss3RadicalSol : (gVecR 3).denote :=
  (cSqrt (CReal.ofRat 2), (cSqrt (CReal.ofRat 3), (cSqrt (CReal.ofRat 5), PUnit.unit)))

/-- Exact uniqueness characterization of `truss3RadicalSys` over `CReal³`. -/
public theorem truss3Radical_sys_unique (xs : (gVecR 3).denote) :
    (truss3RadicalSys (V := GTy.denote)).holds xs ↔ xs = truss3RadicalSol := by
  have h2pos : (0 : CReal) < CReal.ofRat 2 := by grind
  have h3pos : (0 : CReal) < CReal.ofRat 3 := by grind
  have h5pos : (0 : CReal) < CReal.ofRat 5 := by grind
  let ia : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let ib : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let ic : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  constructor
  · rintro ⟨_, heqs, hiqs⟩
    have ha2 := heqs (polySub (polySq (polyVar ia)) (polyRat 2)) (by simp [truss3RadicalSys, ia])
    have hb2 := heqs (polySub (polySq (polyVar ib)) (polyRat 3)) (by simp [truss3RadicalSys, ib])
    have hc2 := heqs (polySub (polySq (polyVar ic)) (polyRat 5)) (by simp [truss3RadicalSys, ic])
    have hapos := (hiqs ⟨polyVar ia, .gt⟩ (by simp [truss3RadicalSys, ia])).2
    have hbpos := (hiqs ⟨polyVar ib, .gt⟩ (by simp [truss3RadicalSys, ib])).2
    have hcpos := (hiqs ⟨polyVar ic, .gt⟩ (by simp [truss3RadicalSys, ic])).2
    simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polySq_v02,
      polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02] at ha2 hb2 hc2
    simp only [IneqKind.holds, polyExpr_eval_polyVar_v02] at hapos hbpos hcpos
    rcases xs with ⟨a, b, c, u⟩
    dsimp only [ia, ib, ic, vecRGet] at ha2 hb2 hc2 hapos hbpos hcpos
    have ha : a = cSqrt (CReal.ofRat 2) := eq_cSqrt_of_sq_eq_pos h2pos hapos (by grind)
    have hb : b = cSqrt (CReal.ofRat 3) := eq_cSqrt_of_sq_eq_pos h3pos hbpos (by grind)
    have hc : c = cSqrt (CReal.ofRat 5) := eq_cSqrt_of_sq_eq_pos h5pos hcpos (by grind)
    exact vecR3_eq ha hb hc
  · intro heq
    rw [heq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro eq heq'
      simp only [truss3RadicalSys, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl | rfl <;>
        exact polyExpr_wd_polySub_v02 (polyExpr_wd_polySq_v02 (polyExpr_wd_polyVar_v02 _))
          (polyExpr_wd_polyRat_v02 _)
    · intro iq hiq
      simp only [truss3RadicalSys, List.mem_cons, List.not_mem_nil, or_false] at hiq
      rcases hiq with rfl | rfl | rfl <;> exact polyExpr_wd_polyVar_v02 _
    · intro eq heq'
      simp only [truss3RadicalSys, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl | rfl
      · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polySq_v02,
          polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02]
        dsimp only [truss3RadicalSol, vecRGet]
        rw [cSqrt_mul_self h2pos.1]; grind
      · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polySq_v02,
          polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02]
        dsimp only [truss3RadicalSol, vecRGet]
        rw [cSqrt_mul_self h3pos.1]; grind
      · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polySq_v02,
          polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02]
        dsimp only [truss3RadicalSol, vecRGet]
        rw [cSqrt_mul_self h5pos.1]; grind
    · intro iq hiq
      simp only [truss3RadicalSys, List.mem_cons, List.not_mem_nil, or_false] at hiq
      rcases hiq with rfl | rfl | rfl
      · refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
        simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
        exact cSqrt_pos_v02 h2pos
      · refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
        simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
        exact cSqrt_pos_v02 h3pos
      · refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
        simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
        exact cSqrt_pos_v02 h5pos

/-- Exact `theSolve` soundness for `truss3RadicalSys`. -/
public theorem truss3Radical_theSolve_sound {b : GTy}
    (kCont : (gVecR 3).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve truss3RadicalSys kCont) Q ↔ wp (kCont truss3RadicalSol) Q :=
  theSolve_unique_sound truss3RadicalSys truss3RadicalSol truss3Radical_sys_unique kCont Q

/-- Instantiation of `DecomposeSound` on the 3-radical degree-8 system:
block-triangular decomposition preserves the exact unique solution `(√2, √3, √5)`. -/
public theorem truss3Radical_decompose_sound (xs : (gVecR 3).denote) :
    (decomposeSystem (truss3RadicalSys (V := GTy.denote))).reconstructSys.holds xs ↔
      xs = truss3RadicalSol :=
  (decompose_reconstructSys_holds_iff truss3RadicalSys xs).symm.trans (truss3Radical_sys_unique xs)

/-! ## 3. Demo 2: Apollonius 3-Tangent Pocket (`ℚ(√2)`) -/

/-- Exact Apollonius pocket radius `r = (-33 + 105√2) / 17`. -/
@[expose] public def apolloniusR : CReal :=
  CReal.ofRat (-33 / 17) + CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2)

/-- Exact Apollonius pocket center coordinate `cx = cy = 105/17 + (35/34)√2`. -/
@[expose] public def apolloniusC : CReal :=
  CReal.ofRat (105 / 17) + CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2)

/-- Exact canonical `CReal` solution tuple `(cx, cy, r)` for `apolloniusSys`. -/
@[expose] public def apolloniusSol : (gVecR 3).denote :=
  (apolloniusC, (apolloniusC, (apolloniusR, PUnit.unit)))

/-- Negative-radius conjugate branch `r' = (-33 - 105√2) / 17` of `apolloniusSysNoPos`. -/
@[expose] public def apolloniusSolNeg : (gVecR 3).denote :=
  let cNeg : CReal := CReal.ofRat (105 / 17) - CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2)
  let rNeg : CReal := CReal.ofRat (-33 / 17) - CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2)
  (cNeg, (cNeg, (rNeg, PUnit.unit)))

private theorem apolloniusSysNoPos_wd :
    (apolloniusSysNoPos (V := GTy.denote)).WellDefined := by
  refine ⟨?_, by simp [apolloniusSysNoPos]⟩
  intro eq heq
  simp only [apolloniusSysNoPos, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with rfl | rfl | rfl <;>
    exact polyExpr_wd_tangentCC_v02 (polyExpr_wd_polyVar_v02 _) (polyExpr_wd_polyVar_v02 _)
      (polyExpr_wd_polyVar_v02 _) (polyExpr_wd_polyRat_v02 _) (polyExpr_wd_polyRat_v02 _)
      (polyExpr_wd_polyRat_v02 _)

private theorem apollonius_branch_holds (sgn : CReal) (hsgn : sgn * sgn = (1 : CReal)) :
    let r0 : CReal := CReal.ofRat (-33 / 17) + sgn * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2)
    let c0 : CReal := CReal.ofRat (105 / 17) + sgn * CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2)
    let xs0 : (gVecR 3).denote := (c0, (c0, (r0, PUnit.unit)))
    (apolloniusSysNoPos (V := GTy.denote)).holds xs0 := by
  intro r0 c0 xs0
  have h2pos : (0 : CReal) < CReal.ofRat 2 := by grind
  have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = (2 : CReal) :=
    cSqrt_mul_self h2pos.1
  have hr_eq : (17 : CReal) * r0 + (33 : CReal) =
      sgn * (105 : CReal) * cSqrt (CReal.ofRat 2) := by
    dsimp only [r0]
    have h1 : (17 : CReal) * CReal.ofRat (-33 / 17) = CReal.ofRat (-33) :=
      ofRat_mul_eq (by grind)
    have h2 : (17 : CReal) * CReal.ofRat (105 / 17) = (105 : CReal) :=
      ofRat_mul_eq (by grind)
    have h3 : CReal.ofRat (-33) + (33 : CReal) = (0 : CReal) :=
      ofRat_add_eq (by grind)
    calc
      (17 : CReal) * (CReal.ofRat (-33 / 17) +
          sgn * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2)) + (33 : CReal)
          = ((17 : CReal) * CReal.ofRat (-33 / 17) + (33 : CReal)) +
              sgn * ((17 : CReal) * CReal.ofRat (105 / 17)) * cSqrt (CReal.ofRat 2) := by grind
      _ = sgn * (105 : CReal) * cSqrt (CReal.ofRat 2) := by rw [h1, h2, h3]; grind
  have hc_eq : (6 : CReal) * c0 = r0 + (39 : CReal) := by
    dsimp only [c0, r0]
    have h1a : (6 : CReal) * CReal.ofRat (105 / 17) = CReal.ofRat (630 / 17) :=
      ofRat_mul_eq (by grind)
    have h1b : CReal.ofRat (-33 / 17) + (39 : CReal) = CReal.ofRat (630 / 17) :=
      ofRat_add_eq (by grind)
    have h2 : (6 : CReal) * CReal.ofRat (35 / 34) = CReal.ofRat (105 / 17) :=
      ofRat_mul_eq (by grind)
    calc
      (6 : CReal) * (CReal.ofRat (105 / 17) +
          sgn * CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2))
          = (6 : CReal) * CReal.ofRat (105 / 17) +
              sgn * ((6 : CReal) * CReal.ofRat (35 / 34)) * cSqrt (CReal.ofRat 2) := by grind
      _ = (CReal.ofRat (-33 / 17) + (39 : CReal)) +
            sgn * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2) := by rw [h1a, ← h1b, h2]
      _ = r0 + (39 : CReal) := by dsimp only [r0]; grind
  have hsq : ((17 : CReal) * r0 + (33 : CReal)) * ((17 : CReal) * r0 + (33 : CReal)) =
      (22050 : CReal) := by
    rw [hr_eq]
    calc
      (sgn * (105 : CReal) * cSqrt (CReal.ofRat 2)) *
          (sgn * (105 : CReal) * cSqrt (CReal.ofRat 2))
          = (sgn * sgn) * ((105 : CReal) * (105 : CReal) *
              (cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2))) := by grind
      _ = (22050 : CReal) := by rw [hsgn, hs2]; grind
  have hquad : (17 : CReal) * (r0 * r0) + (66 : CReal) * r0 - (1233 : CReal) = (0 : CReal) := by
    have h17ne : (17 : CReal) ≠ (0 : CReal) := by grind
    apply cReal_mul_left_cancel h17ne
    grind
  have he1 : c0 * c0 + c0 * c0 - (r0 + (4 : CReal)) * (r0 + (4 : CReal)) = (0 : CReal) := by
    have h36ne : (36 : CReal) ≠ (0 : CReal) := by grind
    apply cReal_mul_left_cancel h36ne
    have h36c : (36 : CReal) * (c0 * c0) = (r0 + (39 : CReal)) * (r0 + (39 : CReal)) := by
      calc
        (36 : CReal) * (c0 * c0) = ((6 : CReal) * c0) * ((6 : CReal) * c0) := by grind
        _ = (r0 + (39 : CReal)) * (r0 + (39 : CReal)) := by rw [hc_eq]
    grind
  refine ⟨apolloniusSysNoPos_wd, ?_, by simp [apolloniusSysNoPos]⟩
  intro eq heq
  simp only [apolloniusSysNoPos, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with rfl | rfl | rfl <;>
    · simp only [polyExpr_eval_tangentCC_v02, polyExpr_eval_polyVar_v02,
        polyExpr_eval_polyRat_v02]
      dsimp only [xs0, vecRGet]
      have h0 : CReal.ofRat 0 = (0 : CReal) := rfl
      have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
      have h4 : CReal.ofRat 4 = (4 : CReal) := rfl
      have h12 : CReal.ofRat 12 = (12 : CReal) := rfl
      rw [h0, h2, h4, h12] at *
      grind

/-- Exact uniqueness characterization of `apolloniusSys` over `CReal³` (`r > 0`). -/
public theorem apollonius_sys_unique (xs : (gVecR 3).denote) :
    (apolloniusSys (V := GTy.denote)).holds xs ↔ xs = apolloniusSol := by
  have h2pos : (0 : CReal) < CReal.ofRat 2 := by grind
  have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = (2 : CReal) :=
    cSqrt_mul_self h2pos.1
  have h105sq : ((105 : CReal) * cSqrt (CReal.ofRat 2)) *
      ((105 : CReal) * cSqrt (CReal.ofRat 2)) = (22050 : CReal) := by
    calc
      ((105 : CReal) * cSqrt (CReal.ofRat 2)) *
          ((105 : CReal) * cSqrt (CReal.ofRat 2))
          = ((105 : CReal) * (105 : CReal)) *
              (cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2)) := by grind
      _ = (22050 : CReal) := by rw [hs2]; grind
  have hrpos : (0 : CReal) < apolloniusR := by
    have h105nn : (0 : CReal) ≤ (105 : CReal) * cSqrt (CReal.ofRat 2) :=
      CReal.mul_nonneg (by grind) (cSqrt_nonneg _)
    have hlt : (33 : CReal) < (105 : CReal) * cSqrt (CReal.ofRat 2) := by
      apply cReal_lt_of_sq_lt h105nn
      rw [h105sq]; grind
    have h17r : (0 : CReal) < (17 : CReal) * apolloniusR := by
      dsimp only [apolloniusR]
      have h1 : (17 : CReal) * CReal.ofRat (-33 / 17) = -(33 : CReal) := by
        have hm : CReal.ofRat 17 * CReal.ofRat (-33 / 17) = CReal.ofRat (-33) :=
          ofRat_mul_eq (by grind)
        have hn : CReal.ofRat (-33) = -(33 : CReal) := CReal.ofRat_neg 33
        exact hm.trans hn
      have h2 : (17 : CReal) * CReal.ofRat (105 / 17) = (105 : CReal) :=
        ofRat_mul_eq (by grind)
      calc
        (0 : CReal) < (105 : CReal) * cSqrt (CReal.ofRat 2) - (33 : CReal) := by grind
        _ = (17 : CReal) * CReal.ofRat (-33 / 17) +
              (17 : CReal) * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2) := by
            rw [h1, h2]; grind
        _ = (17 : CReal) * (CReal.ofRat (-33 / 17) +
              CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2)) := by grind
    exact cReal_pos_of_mul_pos (by grind) h17r
  let ix : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let iy : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let ir : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  constructor
  · rintro ⟨_, heqs, hiqs⟩
    have he1 := heqs
      (tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
        (polyRat 0) (polyRat 0) (polyRat 4))
      (by simp [apolloniusSys, apolloniusSysNoPos, ix, iy, ir])
    have he2 := heqs
      (tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
        (polyRat 12) (polyRat 0) (polyRat 2))
      (by simp [apolloniusSys, apolloniusSysNoPos, ix, iy, ir])
    have he3 := heqs
      (tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
        (polyRat 0) (polyRat 12) (polyRat 2))
      (by simp [apolloniusSys, apolloniusSysNoPos, ix, iy, ir])
    have hrgt := (hiqs ⟨polyVar ir, .gt⟩ (by simp [apolloniusSys, ir])).2
    simp only [polyExpr_eval_tangentCC_v02, polyExpr_eval_polyVar_v02,
      polyExpr_eval_polyRat_v02] at he1 he2 he3
    simp only [IneqKind.holds, polyExpr_eval_polyVar_v02] at hrgt
    rcases xs with ⟨cx, cy, r, u⟩
    dsimp only [ix, iy, ir, vecRGet] at he1 he2 he3 hrgt
    have h0 : CReal.ofRat 0 = (0 : CReal) := rfl
    have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
    have h4 : CReal.ofRat 4 = (4 : CReal) := rfl
    have h12 : CReal.ofRat 12 = (12 : CReal) := rfl
    rw [h0, h4] at he1
    rw [h0, h2, h12] at he2 he3
    have hcx6 : (6 : CReal) * cx = r + (39 : CReal) := by
      have h24 : (24 : CReal) * cx = (4 : CReal) * (r + (39 : CReal)) := by grind
      have h4ne : (4 : CReal) ≠ (0 : CReal) := by grind
      apply cReal_mul_left_cancel h4ne
      grind
    have hcy6 : (6 : CReal) * cy = r + (39 : CReal) := by
      have h24 : (24 : CReal) * cy = (4 : CReal) * (r + (39 : CReal)) := by grind
      have h4ne : (4 : CReal) ≠ (0 : CReal) := by grind
      apply cReal_mul_left_cancel h4ne
      grind
    have hsq : ((17 : CReal) * r + (33 : CReal)) * ((17 : CReal) * r + (33 : CReal)) =
        ((105 : CReal) * cSqrt (CReal.ofRat 2)) *
          ((105 : CReal) * cSqrt (CReal.ofRat 2)) := by
      rw [h105sq]
      have hsqx : (36 : CReal) * (cx * cx) = (r + (39 : CReal)) * (r + (39 : CReal)) := by
        calc
          (36 : CReal) * (cx * cx) = ((6 : CReal) * cx) * ((6 : CReal) * cx) := by grind
          _ = (r + (39 : CReal)) * (r + (39 : CReal)) := by rw [hcx6]
      have hsqy : (36 : CReal) * (cy * cy) = (r + (39 : CReal)) * (r + (39 : CReal)) := by
        calc
          (36 : CReal) * (cy * cy) = ((6 : CReal) * cy) * ((6 : CReal) * cy) := by grind
          _ = (r + (39 : CReal)) * (r + (39 : CReal)) := by rw [hcy6]
      have h36 : (36 : CReal) * (cx * cx + cy * cy - (r + (4 : CReal)) * (r + (4 : CReal))) =
          (0 : CReal) := by
        have hsum : cx * cx + cy * cy - (r + (4 : CReal)) * (r + (4 : CReal)) = 0 := by grind
        rw [hsum, CReal.mul_zero]
      have hquad2 : (2 : CReal) * ((17 : CReal) * (r * r) + (66 : CReal) * r - (1233 : CReal)) =
          (0 : CReal) := by grind
      have hquad : (17 : CReal) * (r * r) + (66 : CReal) * r - (1233 : CReal) = (0 : CReal) :=
        cReal_mul_left_cancel (c := (2 : CReal)) (by grind) (by rw [hquad2, CReal.mul_zero])
      grind
    have h17r_eq : (17 : CReal) * r + (33 : CReal) =
        (105 : CReal) * cSqrt (CReal.ofRat 2) :=
      CReal.eq_of_sq_eq (by grind) (CReal.mul_nonneg (by grind) (cSqrt_nonneg _)) hsq
    have hr : r = apolloniusR := by
      have h17_ap : (17 : CReal) * apolloniusR + (33 : CReal) =
          (105 : CReal) * cSqrt (CReal.ofRat 2) := by
        dsimp only [apolloniusR]
        have h1 : (17 : CReal) * CReal.ofRat (-33 / 17) = CReal.ofRat (-33) :=
          ofRat_mul_eq (by grind)
        have h2 : (17 : CReal) * CReal.ofRat (105 / 17) = (105 : CReal) :=
          ofRat_mul_eq (by grind)
        have h3 : CReal.ofRat (-33) + (33 : CReal) = (0 : CReal) :=
          ofRat_add_eq (by grind)
        calc
          (17 : CReal) * (CReal.ofRat (-33 / 17) +
              CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2)) + (33 : CReal)
              = ((17 : CReal) * CReal.ofRat (-33 / 17) + (33 : CReal)) +
                  ((17 : CReal) * CReal.ofRat (105 / 17)) * cSqrt (CReal.ofRat 2) := by grind
          _ = (105 : CReal) * cSqrt (CReal.ofRat 2) := by rw [h1, h2, h3]; grind
      exact cReal_mul_left_cancel (c := (17 : CReal)) (by grind) (by grind)
    have h6c_ap : (6 : CReal) * apolloniusC = apolloniusR + (39 : CReal) := by
      dsimp only [apolloniusC, apolloniusR]
      have h1a : (6 : CReal) * CReal.ofRat (105 / 17) = CReal.ofRat (630 / 17) :=
        ofRat_mul_eq (by grind)
      have h1b : CReal.ofRat (-33 / 17) + (39 : CReal) = CReal.ofRat (630 / 17) :=
        ofRat_add_eq (by grind)
      have h2 : (6 : CReal) * CReal.ofRat (35 / 34) = CReal.ofRat (105 / 17) :=
        ofRat_mul_eq (by grind)
      calc
        (6 : CReal) * (CReal.ofRat (105 / 17) +
            CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2))
            = (6 : CReal) * CReal.ofRat (105 / 17) +
                ((6 : CReal) * CReal.ofRat (35 / 34)) * cSqrt (CReal.ofRat 2) := by grind
        _ = (CReal.ofRat (-33 / 17) + (39 : CReal)) +
              CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2) := by rw [h1a, ← h1b, h2]
        _ = CReal.ofRat (-33 / 17) + CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2) +
              (39 : CReal) := by grind
    have hcx : cx = apolloniusC := cReal_mul_left_cancel (c := (6 : CReal)) (by grind) (by grind)
    have hcy : cy = apolloniusC := cReal_mul_left_cancel (c := (6 : CReal)) (by grind) (by grind)
    exact vecR3_eq hcx hcy hr
  · intro heq
    rw [heq]
    have hbr := apollonius_branch_holds (1 : CReal) (by grind)
    have hsol_eq : ((CReal.ofRat (105 / 17) + (1 : CReal) * CReal.ofRat (35 / 34) *
        cSqrt (CReal.ofRat 2),
        (CReal.ofRat (105 / 17) + (1 : CReal) * CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2),
          (CReal.ofRat (-33 / 17) + (1 : CReal) * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2),
            PUnit.unit))) : (gVecR 3).denote) = apolloniusSol := by
      exact vecR3_eq (by dsimp only [apolloniusC]; rw [CReal.one_mul])
        (by dsimp only [apolloniusC]; rw [CReal.one_mul])
        (by dsimp only [apolloniusR]; rw [CReal.one_mul])
    have hbr' : (apolloniusSysNoPos (V := GTy.denote)).holds apolloniusSol := by
      simpa only [hsol_eq] using hbr
    refine ⟨⟨apolloniusSysNoPos_wd.1, ?_⟩, hbr'.2.1, ?_⟩
    · intro iq hiq
      simp only [apolloniusSys, List.mem_singleton] at hiq
      subst hiq
      exact polyExpr_wd_polyVar_v02 _
    · intro iq hiq
      simp only [apolloniusSys, List.mem_singleton] at hiq
      subst hiq
      refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
      simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
      exact hrpos

/-- Exact `theSolve` soundness for `apolloniusSys`. -/
public theorem apollonius_theSolve_sound {b : GTy}
    (kCont : (gVecR 3).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve apolloniusSys kCont) Q ↔ wp (kCont apolloniusSol) Q :=
  theSolve_unique_sound apolloniusSys apolloniusSol apollonius_sys_unique kCont Q

/-- Fail-closed negative proof for Apollonius without branch guard `r > 0`:
both positive-radius and negative-radius branches satisfy `apolloniusSysNoPos`,
so `theSolve apolloniusSysNoPos` fails closed. -/
public theorem apollonius_without_rpos_ambiguous_unsat {b : GTy}
    (kCont : (gVecR 3).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    ¬ wp (.theSolve apolloniusSysNoPos kCont) Q := by
  have hpos : (apolloniusSysNoPos (V := GTy.denote)).holds apolloniusSol := by
    have hbr := apollonius_branch_holds (1 : CReal) (by grind)
    have hsol_eq : ((CReal.ofRat (105 / 17) + (1 : CReal) * CReal.ofRat (35 / 34) *
        cSqrt (CReal.ofRat 2),
        (CReal.ofRat (105 / 17) + (1 : CReal) * CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2),
          (CReal.ofRat (-33 / 17) + (1 : CReal) * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2),
            PUnit.unit))) : (gVecR 3).denote) = apolloniusSol :=
      vecR3_eq (by dsimp only [apolloniusC]; rw [CReal.one_mul])
        (by dsimp only [apolloniusC]; rw [CReal.one_mul])
        (by dsimp only [apolloniusR]; rw [CReal.one_mul])
    simpa only [hsol_eq] using hbr
  have hneg : (apolloniusSysNoPos (V := GTy.denote)).holds apolloniusSolNeg := by
    have hbr := apollonius_branch_holds (-1 : CReal) (by grind)
    have heq : ((CReal.ofRat (105 / 17) + (-1 : CReal) * CReal.ofRat (35 / 34) *
        cSqrt (CReal.ofRat 2),
        (CReal.ofRat (105 / 17) + (-1 : CReal) * CReal.ofRat (35 / 34) * cSqrt (CReal.ofRat 2),
          (CReal.ofRat (-33 / 17) + (-1 : CReal) * CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2),
            PUnit.unit))) : (gVecR 3).denote) = apolloniusSolNeg :=
      vecR3_eq (by grind) (by grind) (by grind)
    simpa only [heq] using hbr
  have hne : apolloniusSol ≠ apolloniusSolNeg := by
    intro h
    have hr : vecRGet apolloniusSol ⟨2, Nat.lt_succ_self 2⟩ =
        vecRGet apolloniusSolNeg ⟨2, Nat.lt_succ_self 2⟩ :=
      congrArg (fun v => vecRGet v ⟨2, Nat.lt_succ_self 2⟩) h
    dsimp only [apolloniusSol, apolloniusSolNeg, apolloniusR, vecRGet] at hr
    have hs2p : (0 : CReal) < cSqrt (CReal.ofRat 2) := cSqrt_pos_v02 (by grind)
    have h105 : CReal.ofRat (105 / 17) ≠ (0 : CReal) := by
      intro h0
      have hrat : ((105 / 17 : Rat) = (0 : Rat)) := CReal.ofRat_inj.mp h0
      grind
    have hprod : CReal.ofRat (105 / 17) * cSqrt (CReal.ofRat 2) = (0 : CReal) := by grind
    rcases CReal.mul_eq_zero_iff.mp hprod with h1 | h2
    · exact h105 h1
    · exact hs2p.2 h2.symm
  exact theSolve_ambiguous_unsat apolloniusSysNoPos apolloniusSol apolloniusSolNeg
    hpos hneg hne kCont Q

/-! ## 4. Demo 3: Degree-4 Regular Pentagon Flange (`ℚ(sin(2π/5))`) -/

/-- Exact `cos(2π/5) = (-1 + √5) / 4`. -/
@[expose] public def pentagonC : CReal :=
  CReal.ofRat (-1 / 4) + CReal.ofRat (1 / 4) * cSqrt (CReal.ofRat 5)

/-- Exact `sin(2π/5) = √((5 + √5) / 8)`. -/
@[expose] public def pentagonS : CReal :=
  cSqrt (CReal.ofRat (5 / 8) + CReal.ofRat (1 / 8) * cSqrt (CReal.ofRat 5))

/-- Exact canonical `CReal` solution tuple `(cos(2π/5), sin(2π/5))` for `pentagonSys`. -/
@[expose] public def pentagonSol : (gVecR 2).denote :=
  (pentagonC, (pentagonS, PUnit.unit))

private theorem pentagon_radicand_pos :
    (0 : CReal) < CReal.ofRat (5 / 8) + CReal.ofRat (1 / 8) * cSqrt (CReal.ofRat 5) := by
  have h5p : (0 : CReal) < CReal.ofRat 5 := by grind
  have hs5 : (0 : CReal) < cSqrt (CReal.ofRat 5) := cSqrt_pos_v02 h5p
  have h18 : (0 : CReal) < CReal.ofRat (1 / 8) := (CReal.ofRat_lt_iff 0 (1 / 8)).mpr (by grind)
  have h58 : (0 : CReal) < CReal.ofRat (5 / 8) := (CReal.ofRat_lt_iff 0 (5 / 8)).mpr (by grind)
  have hm : (0 : CReal) ≤ CReal.ofRat (1 / 8) * cSqrt (CReal.ofRat 5) :=
    CReal.mul_nonneg h18.1 hs5.1
  grind

private theorem pentagon_4c_plus_1 :
    (4 : CReal) * pentagonC + (1 : CReal) = cSqrt (CReal.ofRat 5) := by
  dsimp only [pentagonC]
  have h1 : (4 : CReal) * CReal.ofRat (-1 / 4) = CReal.ofRat (-1) := ofRat_mul_eq (by grind)
  have h2 : (4 : CReal) * CReal.ofRat (1 / 4) = (1 : CReal) := ofRat_mul_eq (by grind)
  have h3 : CReal.ofRat (-1) + (1 : CReal) = (0 : CReal) := ofRat_add_eq (by grind)
  calc
    (4 : CReal) * (CReal.ofRat (-1 / 4) + CReal.ofRat (1 / 4) * cSqrt (CReal.ofRat 5)) +
        (1 : CReal)
        = ((4 : CReal) * CReal.ofRat (-1 / 4) + (1 : CReal)) +
            ((4 : CReal) * CReal.ofRat (1 / 4)) * cSqrt (CReal.ofRat 5) := by grind
    _ = cSqrt (CReal.ofRat 5) := by rw [h1, h2, h3]; grind

private theorem pentagonC_eq_poly :
    CReal.ofRat 4 * (pentagonC * pentagonC) + CReal.ofRat 2 * pentagonC - CReal.ofRat 1 =
      (0 : CReal) := by
  have h5p : (0 : CReal) < CReal.ofRat 5 := by grind
  have hs5 : cSqrt (CReal.ofRat 5) * cSqrt (CReal.ofRat 5) = (5 : CReal) :=
    cSqrt_mul_self h5p.1
  have hsq : ((4 : CReal) * pentagonC + (1 : CReal)) *
      ((4 : CReal) * pentagonC + (1 : CReal)) = (5 : CReal) := by
    rw [pentagon_4c_plus_1, hs5]
  have h4 : CReal.ofRat 4 = (4 : CReal) := rfl
  have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
  have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
  rw [h4, h2, h1]; grind

/-- Exact unit-circle identity `cos(2π/5)^2 + sin(2π/5)^2 = 1`. -/
public theorem pentagon_unit_circle :
    pentagonC * pentagonC + pentagonS * pentagonS = (1 : CReal) := by
  have h5p : (0 : CReal) < CReal.ofRat 5 := by grind
  have hs5 : cSqrt (CReal.ofRat 5) * cSqrt (CReal.ofRat 5) = (5 : CReal) :=
    cSqrt_mul_self h5p.1
  have hssq : pentagonS * pentagonS =
      CReal.ofRat (5 / 8) + CReal.ofRat (1 / 8) * cSqrt (CReal.ofRat 5) :=
    cSqrt_mul_self pentagon_radicand_pos.1
  rw [hssq]
  have h4c : (4 : CReal) * pentagonC = cSqrt (CReal.ofRat 5) - (1 : CReal) := by
    have := pentagon_4c_plus_1; grind
  have h16c : (16 : CReal) * (pentagonC * pentagonC) =
      (6 : CReal) - (2 : CReal) * cSqrt (CReal.ofRat 5) := by
    calc
      (16 : CReal) * (pentagonC * pentagonC)
          = ((4 : CReal) * pentagonC) * ((4 : CReal) * pentagonC) := by grind
      _ = (cSqrt (CReal.ofRat 5) - (1 : CReal)) *
            (cSqrt (CReal.ofRat 5) - (1 : CReal)) := by rw [h4c]
      _ = (cSqrt (CReal.ofRat 5) * cSqrt (CReal.ofRat 5)) -
            (2 : CReal) * cSqrt (CReal.ofRat 5) + (1 : CReal) := by grind
      _ = (6 : CReal) - (2 : CReal) * cSqrt (CReal.ofRat 5) := by rw [hs5]; grind
  have h16s : (16 : CReal) *
      (CReal.ofRat (5 / 8) + CReal.ofRat (1 / 8) * cSqrt (CReal.ofRat 5)) =
      (10 : CReal) + (2 : CReal) * cSqrt (CReal.ofRat 5) := by
    have h1 : (16 : CReal) * CReal.ofRat (5 / 8) = (10 : CReal) := ofRat_mul_eq (by grind)
    have h2 : (16 : CReal) * CReal.ofRat (1 / 8) = (2 : CReal) := ofRat_mul_eq (by grind)
    calc
      (16 : CReal) * (CReal.ofRat (5 / 8) + CReal.ofRat (1 / 8) * cSqrt (CReal.ofRat 5))
          = (16 : CReal) * CReal.ofRat (5 / 8) +
              ((16 : CReal) * CReal.ofRat (1 / 8)) * cSqrt (CReal.ofRat 5) := by grind
      _ = (10 : CReal) + (2 : CReal) * cSqrt (CReal.ofRat 5) := by rw [h1, h2]
  apply cReal_mul_left_cancel (show (16 : CReal) ≠ (0 : CReal) by grind)
  rw [CReal.mul_add, h16c, h16s]
  grind

/-- Exact double-angle unit-circle identity `(2 c^2 - 1)^2 + (2 c s)^2 = 1`, certifying
that the derived vertices `v2, v3` of `pentagonFlangeDemo` lie on the exact circumcircle. -/
public theorem pentagon_double_angle_unit :
    let c2 : CReal := CReal.ofRat 2 * (pentagonC * pentagonC) - (1 : CReal)
    let s2 : CReal := CReal.ofRat 2 * (pentagonC * pentagonS)
    c2 * c2 + s2 * s2 = (1 : CReal) := by
  have hu := pentagon_unit_circle
  grind

/-- Exact uniqueness characterization of `pentagonSys` over `CReal²`. -/
public theorem pentagon_sys_unique (xs : (gVecR 2).denote) :
    (pentagonSys (V := GTy.denote)).holds xs ↔ xs = pentagonSol := by
  have h5p : (0 : CReal) < CReal.ofRat 5 := by grind
  have hs5 : cSqrt (CReal.ofRat 5) * cSqrt (CReal.ofRat 5) = (5 : CReal) :=
    cSqrt_mul_self h5p.1
  have hcpos : (0 : CReal) < pentagonC := by
    have hgt1 : (1 : CReal) < cSqrt (CReal.ofRat 5) := by
      apply cReal_lt_of_sq_lt (cSqrt_nonneg _)
      rw [hs5]; grind
    have h4pos : (0 : CReal) < (4 : CReal) * pentagonC := by
      have := pentagon_4c_plus_1; grind
    exact cReal_pos_of_mul_pos (by grind) h4pos
  let ic : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let is_ : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  let eqCos : PolyExpr GTy.denote 2 :=
    polySub
      (polyAdd (polyScale (.rat 4) (polySq (polyVar ic)))
        (polyScale (.rat 2) (polyVar ic)))
      (polyRat 1)
  let eqUnit : PolyExpr GTy.denote 2 :=
    polySub (polyAdd (polySq (polyVar is_)) (polySq (polyVar ic))) (polyRat 1)
  constructor
  · rintro ⟨_, heqs, hiqs⟩
    have he1 := heqs eqCos (by simp [pentagonSys, eqCos, ic])
    have he2 := heqs eqUnit (by simp [pentagonSys, eqUnit, ic, is_])
    have hcgt := (hiqs ⟨polyVar ic, .gt⟩ (by simp [pentagonSys, ic])).2
    have hsgt := (hiqs ⟨polyVar is_, .gt⟩ (by simp [pentagonSys, is_])).2
    dsimp only [eqCos, eqUnit] at he1 he2
    simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polyAdd_v02,
      polyExpr_eval_polyScale_v02, polyExpr_eval_polySq_v02, polyExpr_eval_polyVar_v02,
      polyExpr_eval_polyRat_v02, RealExpr.eval] at he1 he2
    simp only [IneqKind.holds, polyExpr_eval_polyVar_v02] at hcgt hsgt
    rcases xs with ⟨c, s, u⟩
    dsimp only [ic, is_, vecRGet] at he1 he2 hcgt hsgt
    have h4 : CReal.ofRat 4 = (4 : CReal) := rfl
    have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
    have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
    rw [h4, h2, h1] at he1
    rw [h1] at he2
    have h4c_sq : ((4 : CReal) * c + (1 : CReal)) * ((4 : CReal) * c + (1 : CReal)) =
        cSqrt (CReal.ofRat 5) * cSqrt (CReal.ofRat 5) := by
      rw [hs5]; grind
    have h4c_eq : (4 : CReal) * c + (1 : CReal) = cSqrt (CReal.ofRat 5) :=
      CReal.eq_of_sq_eq (by grind) (cSqrt_nonneg _) h4c_sq
    have hc : c = pentagonC :=
      cReal_mul_left_cancel (show (4 : CReal) ≠ (0 : CReal) by grind)
        (by have := pentagon_4c_plus_1; grind)
    have hs : s = pentagonS := by
      have hu := pentagon_unit_circle
      rw [hc] at he2
      have hssq : s * s = pentagonS * pentagonS := by grind
      exact CReal.eq_of_sq_eq hsgt.1 (cSqrt_nonneg _) hssq
    exact vecR2_eq hc hs
  · intro heq
    rw [heq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro eq heq'
      simp only [pentagonSys, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl
      · exact polyExpr_wd_polySub_v02
          (polyExpr_wd_polyAdd_v02
            (polyExpr_wd_polyScale_v02 trivial (polyExpr_wd_polySq_v02 (polyExpr_wd_polyVar_v02 _)))
            (polyExpr_wd_polyScale_v02 trivial (polyExpr_wd_polyVar_v02 _)))
          (polyExpr_wd_polyRat_v02 _)
      · exact polyExpr_wd_polySub_v02
          (polyExpr_wd_polyAdd_v02 (polyExpr_wd_polySq_v02 (polyExpr_wd_polyVar_v02 _))
            (polyExpr_wd_polySq_v02 (polyExpr_wd_polyVar_v02 _)))
          (polyExpr_wd_polyRat_v02 _)
    · intro iq hiq
      simp only [pentagonSys, List.mem_cons, List.not_mem_nil, or_false] at hiq
      rcases hiq with rfl | rfl <;> exact polyExpr_wd_polyVar_v02 _
    · intro eq heq'
      simp only [pentagonSys, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl
      · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polyAdd_v02,
          polyExpr_eval_polyScale_v02, polyExpr_eval_polySq_v02, polyExpr_eval_polyVar_v02,
          polyExpr_eval_polyRat_v02, RealExpr.eval]
        dsimp only [pentagonSol, vecRGet]
        exact pentagonC_eq_poly
      · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_polyAdd_v02,
          polyExpr_eval_polySq_v02, polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02]
        dsimp only [pentagonSol, vecRGet]
        have hu := pentagon_unit_circle
        grind
    · intro iq hiq
      simp only [pentagonSys, List.mem_cons, List.not_mem_nil, or_false] at hiq
      rcases hiq with rfl | rfl
      · refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
        simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
        exact hcpos
      · refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
        simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
        exact cSqrt_pos_v02 pentagon_radicand_pos

/-- Exact `theSolve` soundness for `pentagonSys`. -/
public theorem pentagon_theSolve_sound {b : GTy}
    (kCont : (gVecR 2).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve pentagonSys kCont) Q ↔ wp (kCont pentagonSol) Q :=
  theSolve_unique_sound pentagonSys pentagonSol pentagon_sys_unique kCont Q

/-! ## 5. Demo 4: Coupled 3D Tripod Boss (`ℝ³` 3-Sphere Intersection) -/

/-- Exact canonical `CReal` apex `(12, 13, 8√2)` for `tripodSys`. -/
@[expose] public def tripodSol : (gVecR 3).denote :=
  (CReal.ofRat 12, (CReal.ofRat 13, (CReal.ofRat 8 * cSqrt (CReal.ofRat 2), PUnit.unit)))

/-- Lower-hemisphere mirror apex `(12, 13, -8√2)` satisfying `tripodSysNoZPos`. -/
@[expose] public def tripodSolNeg : (gVecR 3).denote :=
  (CReal.ofRat 12, (CReal.ofRat 13, (-(CReal.ofRat 8 * cSqrt (CReal.ofRat 2)), PUnit.unit)))

private theorem tripodSysNoZPos_wd :
    (tripodSysNoZPos (V := GTy.denote)).WellDefined := by
  refine ⟨?_, by simp [tripodSysNoZPos]⟩
  intro eq heq
  simp only [tripodSysNoZPos, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with rfl | rfl | rfl <;>
    exact polyExpr_wd_polySub_v02
      (polyExpr_wd_distSq3D_v02 (polyExpr_wd_polyVar_v02 _) (polyExpr_wd_polyVar_v02 _)
        (polyExpr_wd_polyVar_v02 _) (polyExpr_wd_polyRat_v02 _) (polyExpr_wd_polyRat_v02 _)
        (polyExpr_wd_polyRat_v02 _))
      (polyExpr_wd_polyRat_v02 _)

private theorem tripod_8sqrt2_sq :
    (CReal.ofRat 8 * cSqrt (CReal.ofRat 2)) * (CReal.ofRat 8 * cSqrt (CReal.ofRat 2)) =
      CReal.ofRat 128 := by
  have h2pos : (0 : CReal) < CReal.ofRat 2 := by grind
  have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = (2 : CReal) :=
    cSqrt_mul_self h2pos.1
  have h8 : CReal.ofRat 8 = (8 : CReal) := rfl
  have h128 : CReal.ofRat 128 = (128 : CReal) := rfl
  rw [h8, h128]
  calc
    ((8 : CReal) * cSqrt (CReal.ofRat 2)) * ((8 : CReal) * cSqrt (CReal.ofRat 2))
        = ((8 : CReal) * (8 : CReal)) *
            (cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2)) := by grind
    _ = (128 : CReal) := by rw [hs2]; grind

/-- Exact uniqueness characterization of `tripodSys` over `CReal³` (`z > 0`). -/
public theorem tripod_sys_unique (xs : (gVecR 3).denote) :
    (tripodSys (V := GTy.denote)).holds xs ↔ xs = tripodSol := by
  have h2pos : (0 : CReal) < CReal.ofRat 2 := by grind
  have hzpos : (0 : CReal) < CReal.ofRat 8 * cSqrt (CReal.ofRat 2) :=
    cReal_mul_pos_v02 (by grind) (cSqrt_pos_v02 h2pos)
  let ix : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let iy : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let iz : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let x := polyVar (V := GTy.denote) ix
  let y := polyVar (V := GTy.denote) iy
  let z := polyVar (V := GTy.denote) iz
  constructor
  · rintro ⟨_, heqs, hiqs⟩
    have he1 := heqs
      (polySub (distSq3D x y z (polyRat 0) (polyRat 0) (polyRat 0)) (polyRat 441))
      (by simp [tripodSys, tripodSysNoZPos, x, y, z, ix, iy, iz])
    have he2 := heqs
      (polySub (distSq3D x y z (polyRat 20) (polyRat 0) (polyRat 0)) (polyRat 361))
      (by simp [tripodSys, tripodSysNoZPos, x, y, z, ix, iy, iz])
    have he3 := heqs
      (polySub (distSq3D x y z (polyRat 8) (polyRat 18) (polyRat 0)) (polyRat 169))
      (by simp [tripodSys, tripodSysNoZPos, x, y, z, ix, iy, iz])
    have hzgt := (hiqs ⟨polyVar iz, .gt⟩ (by simp [tripodSys, iz])).2
    dsimp only [x, y, z] at he1 he2 he3
    simp only [polyExpr_eval_polySub_v02, polyExpr_eval_distSq3D_v02,
      polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02] at he1 he2 he3
    simp only [IneqKind.holds, polyExpr_eval_polyVar_v02] at hzgt
    rcases xs with ⟨vx, vy, vz, u⟩
    dsimp only [ix, iy, iz, vecRGet] at he1 he2 he3 hzgt
    have hx : vx = CReal.ofRat 12 := by grind
    have hy : vy = CReal.ofRat 13 := by grind
    have hzsq : vz * vz = (CReal.ofRat 8 * cSqrt (CReal.ofRat 2)) *
        (CReal.ofRat 8 * cSqrt (CReal.ofRat 2)) := by
      rw [tripod_8sqrt2_sq]; grind
    have hz : vz = CReal.ofRat 8 * cSqrt (CReal.ofRat 2) :=
      CReal.eq_of_sq_eq hzgt.1 hzpos.1 hzsq
    exact vecR3_eq hx hy hz
  · intro heq
    rw [heq]
    refine ⟨⟨tripodSysNoZPos_wd.1, ?_⟩, ?_, ?_⟩
    · intro iq hiq
      simp only [tripodSys, List.mem_singleton] at hiq
      subst hiq
      exact polyExpr_wd_polyVar_v02 _
    · intro eq heq'
      simp only [tripodSys, tripodSysNoZPos, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl | rfl <;>
        · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_distSq3D_v02,
            polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02]
          dsimp only [tripodSol, vecRGet]
          have h128 := tripod_8sqrt2_sq
          grind
    · intro iq hiq
      simp only [tripodSys, List.mem_singleton] at hiq
      subst hiq
      refine ⟨polyExpr_wd_polyVar_v02 _, ?_⟩
      simp only [IneqKind.holds, polyExpr_eval_polyVar_v02]
      exact hzpos

/-- Exact `theSolve` soundness for `tripodSys`. -/
public theorem tripod_theSolve_sound {b : GTy}
    (kCont : (gVecR 3).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve tripodSys kCont) Q ↔ wp (kCont tripodSol) Q :=
  theSolve_unique_sound tripodSys tripodSol tripod_sys_unique kCont Q

/-- Fail-closed negative proof for the 3D tripod without `z > 0`:
both `(12, 13, 8√2)` and `(12, 13, -8√2)` satisfy all 3 sphere equations,
so `theSolve tripodSysNoZPos` fails closed. -/
public theorem tripod_without_zpos_ambiguous_unsat {b : GTy}
    (kCont : (gVecR 3).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    ¬ wp (.theSolve tripodSysNoZPos kCont) Q := by
  have h2pos : (0 : CReal) < CReal.ofRat 2 := by grind
  have h128 := tripod_8sqrt2_sq
  have hpos : (tripodSysNoZPos (V := GTy.denote)).holds tripodSol := by
    have hfull := (tripod_sys_unique tripodSol).mpr rfl
    exact ⟨tripodSysNoZPos_wd, hfull.2.1, by simp [tripodSysNoZPos]⟩
  have hneg : (tripodSysNoZPos (V := GTy.denote)).holds tripodSolNeg := by
    refine ⟨tripodSysNoZPos_wd, ?_, by simp [tripodSysNoZPos]⟩
    intro eq heq
    simp only [tripodSysNoZPos, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl | rfl <;>
      · simp only [polyExpr_eval_polySub_v02, polyExpr_eval_distSq3D_v02,
          polyExpr_eval_polyVar_v02, polyExpr_eval_polyRat_v02]
        dsimp only [tripodSolNeg, vecRGet]
        grind
  have hne : tripodSol ≠ tripodSolNeg := by
    intro h
    have hz : vecRGet tripodSol ⟨2, Nat.lt_succ_self 2⟩ =
        vecRGet tripodSolNeg ⟨2, Nat.lt_succ_self 2⟩ :=
      congrArg (fun v => vecRGet v ⟨2, Nat.lt_succ_self 2⟩) h
    dsimp only [tripodSol, tripodSolNeg, vecRGet] at hz
    have hzpos : (0 : CReal) < CReal.ofRat 8 * cSqrt (CReal.ofRat 2) :=
      cReal_mul_pos_v02 (by grind) (cSqrt_pos_v02 h2pos)
    have hzero : CReal.ofRat 8 * cSqrt (CReal.ofRat 2) = (0 : CReal) := by grind
    exact hzpos.2 hzero.symm
  exact theSolve_ambiguous_unsat tripodSysNoZPos tripodSol tripodSolNeg
    hpos hneg hne kCont Q

/-- Instantiation of `DecomposeSound` on the 3D tripod system:
block-triangular decomposition preserves the exact unique apex `(12, 13, 8√2)`. -/
public theorem tripod_decompose_sound (xs : (gVecR 3).denote) :
    (decomposeSystem (tripodSys (V := GTy.denote))).reconstructSys.holds xs ↔
      xs = tripodSol :=
  (decompose_reconstructSys_holds_iff tripodSys xs).symm.trans (tripod_sys_unique xs)

/-- End-to-end `wp` soundness of solving the decomposed 3D tripod system via
`DecomposeSound.wp_theSolve_decompose_iff`. -/
public theorem tripod_decompose_wp_sound {b : GTy}
    (kCont : (gVecR 3).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve (decomposeSystem (tripodSys (V := GTy.denote))).reconstructSys kCont) Q ↔
      wp (kCont tripodSol) Q :=
  (wp_theSolve_decompose_iff tripodSys kCont Q).symm.trans (tripod_theSolve_sound kCont Q)

/-! ## 6. `<= std3` Compile-Time Axiom Guards (100% of Public Theorems) -/

#assert_std3 truss3Radical_sys_unique
#assert_std3 truss3Radical_theSolve_sound
#assert_std3 truss3Radical_decompose_sound
#assert_std3 apollonius_sys_unique
#assert_std3 apollonius_theSolve_sound
#assert_std3 apollonius_without_rpos_ambiguous_unsat
#assert_std3 pentagon_unit_circle
#assert_std3 pentagon_double_angle_unit
#assert_std3 pentagon_sys_unique
#assert_std3 pentagon_theSolve_sound
#assert_std3 tripod_sys_unique
#assert_std3 tripod_theSolve_sound
#assert_std3 tripod_without_zpos_ambiguous_unsat
#assert_std3 tripod_decompose_sound
#assert_std3 tripod_decompose_wp_sound

end LeanQbe.T.Examples.BRep.Query.Proofs
