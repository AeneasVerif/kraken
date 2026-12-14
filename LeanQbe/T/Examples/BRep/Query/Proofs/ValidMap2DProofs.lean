/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.ValidMap2D
import LeanQbe.T.Examples.BRep.Query.Proofs.ValidRangeBridge
import LeanQbe.T.Examples.BRep.Query.Proofs.BarrierTheory
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `#validMap2D` Bivariate IVT, Rectangular Sign Invariance, & Cell Lifting Proofs
  (`BRep/Query/Proofs/ValidMap2DProofs.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) 2D parametric CAD validity theory:
1. Bivariate polynomial evaluation homomorphisms (`evalBivZPolyReal_ofRat`,
   `evalBivZPolyReal_add`, `evalBivZPolyReal_neg`, `evalBivZPolyReal_sub`,
   `evalBivZPolyReal_mul`, `evalBivZPolyReal_transpose`) and Collins/McCallum
   projection soundness (`biv_no_common_root_of_resU_ne_zero`,
   `biv_no_double_root_of_discU_ne_zero`).
2. Constructive bisection IVT for arbitrary real-coefficient polynomials
   (`evalSlicePoly_ivt`, `evalSlicePoly_same_sign_of_no_zero`), horizontal and vertical
   1D slice homomorphisms (`evalBivZPolyReal_fixU`, `evalBivZPolyReal_fixV`), and full
   2D rectangular sign invariance (`evalBivZPolyReal_sign_invariant_rect`).
3. General 2D Boolean-formula lifting (`bivBoolFormula_invariant_rect`,
   `barrierOk2D_of_biv_bool_formula`, `barrierOk2D_of_biv_poly_pos_conj`) and
   rectangular invariance (`validAt2D_rect_invariant_of_barrierOk2D`).
4. Certified cylindrical cell-sample lifting (`validMap2D_cell_iff_sample`,
   `validMap2DCert_sound`).
5. Concrete end-to-end 2-parameter CAD example (`pocket2DParamProg` on `(0, 20)²`
   with `0 < v < u` and `u + v < 20`: `pocket2D_validDomain_iff`, `pocket2D_barrierOk2D`,
   `pocket2D_valid_cell_certified`, `pocket2D_invalid_cell_certified`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. Slice Evaluators, Bivariate Homomorphisms, Transpose, & CAD Projection -/

@[expose] public section

/-- Exact Horner evaluation of a real-coefficient univariate slice polynomial `List CReal`. -/
def evalSlicePoly : List CReal → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => c + x * evalSlicePoly cs x

/-- Vertical 1D slice of `P(u, v)` at fixed `u0 : CReal` (coefficients in `v`). -/
def slicePolyU (P : BivZPoly) (u0 : CReal) : List CReal :=
  P.map fun a => Query.Ref.evalZPolyReal a u0

/-- Horizontal 1D slice of `P(u, v)` at fixed `v0 : CReal` (coefficients in `u`). -/
def slicePolyV (P : BivZPoly) (v0 : CReal) : List CReal :=
  (bivTranspose P).map fun b => Query.Ref.evalZPolyReal b v0

/-- Arbitrary Boolean combinations of bivariate polynomial sign predicates in `(u, v)`. -/
inductive BivBoolFormula where
  | pos    (f : BivZPoly)
  | neg    (f : BivZPoly)
  | nonneg (f : BivZPoly)
  | nonpos (f : BivZPoly)
  | neZero (f : BivZPoly)
  | eqZero (f : BivZPoly)
  | and    (a b : BivBoolFormula)
  | or     (a b : BivBoolFormula)
  | not    (a : BivBoolFormula)

/-- Collect all bivariate polynomials referenced in a `BivBoolFormula`. -/
def BivBoolFormula.polys : BivBoolFormula → List BivZPoly
  | .pos f => [f]
  | .neg f => [f]
  | .nonneg f => [f]
  | .nonpos f => [f]
  | .neZero f => [f]
  | .eqZero f => [f]
  | .and a b => a.polys ++ b.polys
  | .or a b => a.polys ++ b.polys
  | .not a => a.polys

/-- Exact truth semantics of `BivBoolFormula` at `(u, v) ∈ ℝ²`. -/
def BivBoolFormula.holds : BivBoolFormula → CReal → CReal → Prop
  | .pos f, u, v => (0 : CReal) < evalBivZPolyReal f u v
  | .neg f, u, v => evalBivZPolyReal f u v < (0 : CReal)
  | .nonneg f, u, v => (0 : CReal) ≤ evalBivZPolyReal f u v
  | .nonpos f, u, v => evalBivZPolyReal f u v ≤ (0 : CReal)
  | .neZero f, u, v => evalBivZPolyReal f u v ≠ (0 : CReal)
  | .eqZero f, u, v => evalBivZPolyReal f u v = (0 : CReal)
  | .and a b, u, v => a.holds u v ∧ b.holds u v
  | .or a b, u, v => a.holds u v ∨ b.holds u v
  | .not a, u, v => ¬ a.holds u v

end

private theorem evalBivZPolyReal_eq_param (P : BivZPoly) (u v : CReal) :
    evalBivZPolyReal P u v = evalParamPoly P u v := by
  induction P with
  | nil => rfl
  | cons a as ih => simp only [evalBivZPolyReal, evalParamPoly, ih]

public theorem evalBivZPolyReal_ofRat (P : BivZPoly) (u v : Rat) :
    evalBivZPolyReal P (CReal.ofRat u) (CReal.ofRat v) =
      CReal.ofRat (evalBivZPolyRat P u v) := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    simp only [evalBivZPolyReal, evalBivZPolyRat, queryEvalZPolyReal_ofRat, ih]
    rw [← CReal.ofRat_mul, ← CReal.ofRat_add]

public theorem evalBivZPolyReal_add (P Q : BivZPoly) (u v : CReal) :
    evalBivZPolyReal (bivZPolyAdd P Q) u v =
      evalBivZPolyReal P u v + evalBivZPolyReal Q u v := by
  rw [evalBivZPolyReal_eq_param, evalBivZPolyReal_eq_param, evalBivZPolyReal_eq_param]
  have h : bivZPolyAdd P Q = paramPolyAdd P Q := by
    induction P generalizing Q with
    | nil => cases Q <;> rfl
    | cons a as ih =>
      cases Q with
      | nil => rfl
      | cons b bs => simp only [bivZPolyAdd, paramPolyAdd, ih bs]
  rw [h, evalParamPoly_add]

public theorem evalBivZPolyReal_neg (P : BivZPoly) (u v : CReal) :
    evalBivZPolyReal (bivZPolyNeg P) u v = -evalBivZPolyReal P u v := by
  rw [evalBivZPolyReal_eq_param, evalBivZPolyReal_eq_param]
  exact evalParamPoly_neg P u v

public theorem evalBivZPolyReal_sub (P Q : BivZPoly) (u v : CReal) :
    evalBivZPolyReal (bivZPolySub P Q) u v =
      evalBivZPolyReal P u v - evalBivZPolyReal Q u v := by
  rw [bivZPolySub, evalBivZPolyReal_add, evalBivZPolyReal_neg, CReal.sub_eq_add_neg]

public theorem evalBivZPolyReal_mul (P Q : BivZPoly) (u v : CReal) :
    evalBivZPolyReal (bivZPolyMul P Q) u v =
      evalBivZPolyReal P u v * evalBivZPolyReal Q u v := by
  induction P with
  | nil => simp [bivZPolyMul, evalBivZPolyReal, CReal.zero_mul]
  | cons a as ih =>
    simp only [bivZPolyMul, evalBivZPolyReal_add, evalBivZPolyReal, queryEvalZPolyReal_zero, ih]
    have hsc : evalBivZPolyReal (bivZPolyScaleU a Q) u v =
        Query.Ref.evalZPolyReal a u * evalBivZPolyReal Q u v := by
      rw [evalBivZPolyReal_eq_param, evalBivZPolyReal_eq_param]
      exact evalParamPoly_scale a Q u v
    rw [hsc]; grind

private theorem cRealSum_congr_loc {f g : Nat → CReal} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : cRealSum f n = cRealSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [cRealSum]
    rw [ih (fun k hk => h k (by omega)), h m (Nat.lt_succ_self m)]

private theorem cRealSum_zero_loc (n : Nat) :
    cRealSum (fun _ => (0 : CReal)) n = (0 : CReal) := by
  induction n with
  | zero => rfl
  | succ m ih => simp [cRealSum, ih, CReal.add_zero]

private theorem cRealSum_add_loc (f g : Nat → CReal) (n : Nat) :
    cRealSum (fun k => f k + g k) n = cRealSum f n + cRealSum g n := by
  induction n with
  | zero => simp [cRealSum, CReal.add_zero]
  | succ m ih => simp only [cRealSum, ih]; grind

private theorem cRealSum_scale_loc (c : CReal) (f : Nat → CReal) (n : Nat) :
    cRealSum (fun k => c * f k) n = c * cRealSum f n := by
  induction n with
  | zero => simp [cRealSum, CReal.mul_zero]
  | succ m ih => simp only [cRealSum, ih]; grind

private theorem cRealSum_comm_loc (f : Nat → Nat → CReal) (m n : Nat) :
    cRealSum (fun i => cRealSum (fun j => f i j) n) m =
      cRealSum (fun j => cRealSum (fun i => f i j) m) n := by
  induction m with
  | zero => simp [cRealSum, cRealSum_zero_loc]
  | succ k ih => simp only [cRealSum, ih, ← cRealSum_add_loc]

private theorem cRealSum_shift_loc (m : Nat) (f : Nat → CReal) :
    cRealSum f (m + 1) = f 0 + cRealSum (fun k => f (k + 1)) m := by
  induction m with
  | zero => simp [cRealSum, CReal.zero_add, CReal.add_zero]
  | succ k ih =>
    change cRealSum f (k + 1) + f (k + 1) = f 0 + (cRealSum (fun i => f (i + 1)) k + f (k + 1))
    rw [ih]; grind

private theorem evalZPolyReal_eq_cRealSum_ge (a : FmpzPoly) {N : Nat} (hN : a.length ≤ N)
    (u : CReal) :
    Query.Ref.evalZPolyReal a u =
      cRealSum (fun k => cRealPow u k * CReal.ofRat ((a.getD k 0 : Int) : Rat)) N := by
  induction N generalizing a with
  | zero =>
    cases a with
    | nil => rfl
    | cons _ _ => simp at hN
  | succ m ih =>
    rw [cRealSum_shift_loc]
    cases a with
    | nil =>
      simp only [Query.Ref.evalZPolyReal, List.getD_nil, cRealPow, CReal.one_mul,
        Rat.intCast_zero, CReal.ofRat_zero, CReal.zero_add]
      exact Eq.trans (cRealSum_zero_loc m).symm
        (cRealSum_congr_loc fun _ _ => (CReal.mul_zero _).symm)
    | cons c cs =>
      simp only [List.length_cons] at hN
      simp only [Query.Ref.evalZPolyReal, List.getD_cons_zero, List.getD_cons_succ, cRealPow,
        CReal.one_mul]
      rw [ih cs (by omega), ← cRealSum_scale_loc]
      congr 1
      apply cRealSum_congr_loc
      intro k _
      grind

private theorem evalBivZPolyReal_eq_cRealSum_loc (P : BivZPoly) (u v : CReal) :
    evalBivZPolyReal P u v =
      cRealSum (fun i => cRealPow v i * Query.Ref.evalZPolyReal (P.getD i zPolyZero) u)
        P.length := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, evalBivZPolyReal, ih]
    rw [cRealSum_shift_loc]
    simp only [cRealPow, CReal.one_mul, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    rw [← cRealSum_scale_loc]
    apply cRealSum_congr_loc
    intro k _
    grind

private theorem bivMaxULen_ge_getD (P : BivZPoly) (i : Nat) :
    (P.getD i zPolyZero).length ≤ bivMaxULen P := by
  induction P generalizing i with
  | nil => simp [bivMaxULen, zPolyZero]
  | cons a as ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero, bivMaxULen]; omega
    | succ j =>
      simp only [List.getD_cons_succ, bivMaxULen]
      have := ih j; omega

private theorem bivExtractUCoeff_length (k : Nat) (P : BivZPoly) :
    (bivExtractUCoeff k P).length = P.length := by
  induction P with
  | nil => rfl
  | cons a as ih => simp [bivExtractUCoeff, ih]

private theorem bivExtractUCoeff_getD (k i : Nat) (P : BivZPoly) :
    (bivExtractUCoeff k P).getD i 0 = (P.getD i zPolyZero).getD k 0 := by
  induction P generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem polyMapRangeAux_len_loc {α : Type} (f : Nat → α) (s n : Nat) :
    (polyMapRangeAux f s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => simp [polyMapRangeAux, ih]

private theorem polyMapRangeAux_getD_loc {α : Type} (f : Nat → α) (s n idx : Nat) (d : α)
    (h : idx < n) : (polyMapRangeAux f s n).getD idx d = f (s + idx) := by
  induction n generalizing s idx with
  | zero => omega
  | succ k ih =>
    cases idx with
    | zero => simp [polyMapRangeAux]
    | succ j =>
      simp only [polyMapRangeAux, List.getD_cons_succ]
      rw [ih (s + 1) j (by omega)]
      congr 1; omega

/-- **Exact Bivariate Transpose Symmetry**: `evalBivZPolyReal (bivTranspose P) v u = P(u, v)`. -/
public theorem evalBivZPolyReal_transpose (P : BivZPoly) (u v : CReal) :
    evalBivZPolyReal (bivTranspose P) v u = evalBivZPolyReal P u v := by
  rw [evalBivZPolyReal_eq_cRealSum_loc (bivTranspose P) v u,
      evalBivZPolyReal_eq_cRealSum_loc P u v]
  have hlen : (bivTranspose P).length = bivMaxULen P :=
    polyMapRangeAux_len_loc _ 0 (bivMaxULen P)
  rw [hlen]
  have hlhs : cRealSum (fun k =>
      cRealPow u k * Query.Ref.evalZPolyReal ((bivTranspose P).getD k zPolyZero) v)
      (bivMaxULen P) =
      cRealSum (fun k => cRealSum (fun i =>
        cRealPow u k * (cRealPow v i *
          CReal.ofRat (((P.getD i zPolyZero).getD k 0 : Int) : Rat))) P.length)
      (bivMaxULen P) := by
    apply cRealSum_congr_loc
    intro k hk
    have hget : (bivTranspose P).getD k zPolyZero = bivExtractUCoeff k P := by
      unfold bivTranspose polyMapRange
      simpa using polyMapRangeAux_getD_loc (fun j => bivExtractUCoeff j P)
        0 (bivMaxULen P) k zPolyZero hk
    rw [hget, evalZPolyReal_eq_cRealSum_ge (bivExtractUCoeff k P)
      (by rw [bivExtractUCoeff_length]; exact Nat.le_refl _) v, ← cRealSum_scale_loc]
    apply cRealSum_congr_loc
    intro i _
    rw [bivExtractUCoeff_getD]
  have hrhs : cRealSum (fun i =>
      cRealPow v i * Query.Ref.evalZPolyReal (P.getD i zPolyZero) u) P.length =
      cRealSum (fun i => cRealSum (fun k =>
        cRealPow u k * (cRealPow v i *
          CReal.ofRat (((P.getD i zPolyZero).getD k 0 : Int) : Rat))) (bivMaxULen P))
      P.length := by
    apply cRealSum_congr_loc
    intro i _
    rw [evalZPolyReal_eq_cRealSum_ge (P.getD i zPolyZero) (bivMaxULen_ge_getD P i) u,
      ← cRealSum_scale_loc]
    apply cRealSum_congr_loc
    intro k _
    grind
  rw [hlhs, hrhs, cRealSum_comm_loc]

/-- **Vertical 1D Slice Homomorphism**: fixing `u = u0` reduces `evalBivZPolyReal P u0 v`
to univariate evaluation `evalSlicePoly (slicePolyU P u0) v`. -/
public theorem evalBivZPolyReal_fixU (P : BivZPoly) (u0 v : CReal) :
    evalBivZPolyReal P u0 v = evalSlicePoly (slicePolyU P u0) v := by
  induction P with
  | nil => rfl
  | cons a as ih => simp only [evalBivZPolyReal, slicePolyU, List.map_cons, evalSlicePoly, ih]

/-- **Horizontal 1D Slice Homomorphism**: fixing `v = v0` reduces `evalBivZPolyReal P u v0`
to univariate evaluation `evalSlicePoly (slicePolyV P v0) u`. -/
public theorem evalBivZPolyReal_fixV (P : BivZPoly) (u v0 : CReal) :
    evalBivZPolyReal P u v0 = evalSlicePoly (slicePolyV P v0) u := by
  rw [← evalBivZPolyReal_transpose P u v0, evalBivZPolyReal_fixU]
  rfl

private theorem bivZPolyMatDetFn_eq_zPolyMatDetFn (n : Nat) (M : Nat → Nat → FmpzPoly) :
    bivZPolyMatDetFn n M = zPolyMatDetFn n M := by
  induction n generalizing M with
  | zero => rfl
  | succ m ih =>
    simp only [bivZPolyMatDetFn, zPolyMatDetFn]
    have hsum : ∀ (f g : Nat → FmpzPoly) (k : Nat), (∀ j, j < k → f j = g j) →
        bivZPolySum f k = zPolySum g k := by
      intro f g k hfg
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [bivZPolySum, zPolySum, ihr (fun j hj => hfg j (by omega)),
          hfg r (Nat.lt_succ_self r)]
    apply hsum
    intro j _
    have hmin : bivMatMinorFn M 0 j = matMinorFn M 0 j := rfl
    rw [hmin, ih (matMinorFn M 0 j)]

private theorem bivResU_eq_paramResultant (P Q : BivZPoly) :
    bivResU P Q = paramResultant P Q := by
  cases P with
  | nil => rfl
  | cons a as =>
    cases Q with
    | nil => rfl
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil => rfl
        | cons _ _ => exact bivZPolyMatDetFn_eq_zPolyMatDetFn _ _
      | cons _ _ =>
        cases bs with
        | nil => exact bivZPolyMatDetFn_eq_zPolyMatDetFn _ _
        | cons _ _ => exact bivZPolyMatDetFn_eq_zPolyMatDetFn _ _

private theorem bivZPolyDerivV_eq_paramPolyDeriv (P : BivZPoly) :
    bivZPolyDerivV P = paramPolyDeriv P := by
  have haux : ∀ (idx : Nat) (Q : BivZPoly),
      bivZPolyDerivVAux idx Q = paramPolyDerivAux idx Q := by
    intro idx Q
    induction Q generalizing idx with
    | nil => rfl
    | cons a as ih => simp only [bivZPolyDerivVAux, paramPolyDerivAux, ih]
  cases P with
  | nil => rfl
  | cons _ as => exact haux 1 as

/-- **Collins/McCallum Resultant Projection Soundness**: if `Res_v(P, Q)(u) ≠ 0`, then
`P(u, ·)` and `Q(u, ·)` have NO common real root `v : CReal`. -/
public theorem biv_no_common_root_of_resU_ne_zero
    (P Q : BivZPoly) (hP : P ≠ []) (hQ : Q ≠ [])
    (hdeg : 1 ≤ (P.length - 1) + (Q.length - 1)) {u : CReal}
    (hRes : Query.Ref.evalZPolyReal (bivResU P Q) u ≠ (0 : CReal)) :
    ∀ v : CReal,
      ¬ (evalBivZPolyReal P u v = (0 : CReal) ∧ evalBivZPolyReal Q u v = (0 : CReal)) := by
  rw [bivResU_eq_paramResultant] at hRes
  intro v ⟨hPv, hQv⟩
  rw [evalBivZPolyReal_eq_param] at hPv hQv
  exact no_common_root_of_resultant_ne_zero P Q hP hQ hdeg hRes v ⟨hPv, hQv⟩

/-- **Collins/McCallum Discriminant Projection Soundness**: if `2 ≤ P.length` and
`bivDiscU P` is nonzero at `u`, then `P(u, ·)` has NO double real root in `v`. -/
public theorem biv_no_double_root_of_discU_ne_zero
    (P : BivZPoly) (hP : 2 ≤ P.length) {u : CReal}
    (hDisc : Query.Ref.evalZPolyReal (bivDiscU P) u ≠ (0 : CReal)) :
    ∀ v : CReal, evalBivZPolyReal P u v = (0 : CReal) →
      evalBivZPolyReal (bivZPolyDerivV P) u v ≠ (0 : CReal) := by
  unfold bivDiscU at hDisc
  rw [bivZPolyDerivV_eq_paramPolyDeriv, bivResU_eq_paramResultant] at hDisc
  intro v hPv hDv
  rw [evalBivZPolyReal_eq_param] at hPv
  rw [bivZPolyDerivV_eq_paramPolyDeriv, evalBivZPolyReal_eq_param] at hDv
  exact no_double_root_of_paramDisc_ne_zero P hP hDisc v hPv hDv

/-! ## 2. Real-Slice Lipschitz Continuity, Constructive IVT, & 2D Rectangular Sign Invariance -/

private theorem twoPowInv_pos_2d (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_nonneg_2d (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (twoPowInv_pos_2d n)

private theorem twoPowInv_zero_2d : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]

private theorem twoPowInv_succ_2d (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

private theorem twoPowInv_mul_pow_2d (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, twoPowInv_succ_2d, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc
      (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by grind
      _ = twoPowInv n := by rw [ih, h2, Rat.mul_one]

private theorem rat_le_two_pow_2d (r : Rat) (hr : 0 ≤ r) : ∃ s : Nat, r ≤ (2 : Rat) ^ s := by
  have nat_lt : ∀ n : Nat, n < 2 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega
  refine ⟨r.num.natAbs + 1, ?_⟩
  have h1 : r ≤ (r.num.natAbs : Rat) := by
    have hnum : r.num ≤ (r.num.natAbs : Int) := by omega
    have hden : (1 : Rat) ≤ (r.den : Rat) := Rat.natCast_le_natCast.mpr r.den_pos
    have hmul : r * (r.den : Rat) = (r.num : Rat) := by
      have hne : (r.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr r.den_pos)
      conv => lhs; arg 1; rw [← Rat.mkRat_self r, Rat.mkRat_eq_div]
      exact Rat.div_mul_cancel hne
    have hle1 : r ≤ r * (r.den : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hden hr; rwa [Rat.mul_one] at this
    have hle2 : (r.num : Rat) ≤ (r.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hnum
    grind
  have h2 : (r.num.natAbs : Rat) ≤ (2 : Rat) ^ (r.num.natAbs + 1) := by
    have hlt := nat_lt (r.num.natAbs + 1)
    have hle := Rat.natCast_le_natCast.mpr (show r.num.natAbs ≤ 2 ^ (r.num.natAbs + 1) by omega)
    rwa [Rat.natCast_pow] at hle
  exact Rat.le_trans h1 h2

private theorem creal_exists_abs_bound (x : CReal) :
    ∃ B : Rat, (0 : Rat) ≤ B ∧ CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B := by
  obtain ⟨n1, hn1⟩ := cReal_archimedean x
  obtain ⟨n2, hn2⟩ := cReal_archimedean (-x)
  let B : Rat := ((max n1 n2 : Nat) : Rat)
  refine ⟨B, Rat.natCast_nonneg, ?_, ?_⟩
  · have h2 : (n2 : Rat) ≤ B := Rat.natCast_le_natCast.mpr (Nat.le_max_right n1 n2)
    have hR : CReal.ofRat (n2 : Rat) ≤ CReal.ofRat B := (CReal.ofRat_le_iff _ _).mpr h2
    rw [CReal.ofRat_neg]; grind
  · have h1 : (n1 : Rat) ≤ B := Rat.natCast_le_natCast.mpr (Nat.le_max_left n1 n2)
    have hR : CReal.ofRat (n1 : Rat) ≤ CReal.ofRat B := (CReal.ofRat_le_iff _ _).mpr h1
    grind

private theorem creal_abs_bound_mul_2d {x y : CReal} {A B : Rat} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : CReal.ofRat (-A) ≤ x ∧ x ≤ CReal.ofRat A)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B) :
    CReal.ofRat (-(A * B)) ≤ x * y ∧ x * y ≤ CReal.ofRat (A * B) := by
  have hB0 : (0 : CReal) ≤ CReal.ofRat B := (CReal.ofRat_le_iff 0 B).mpr hB
  cases CReal.le_total 0 x with
  | inl hx0 =>
    have hlo : CReal.ofRat (-(A * B)) ≤ x * y := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hy.1 hx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hx.2 hB0
      have h3 := CReal.neg_le_neg h2
      rw [← CReal.mul_neg, ← CReal.mul_neg, ← CReal.ofRat_neg B,
        ← CReal.ofRat_mul, show A * -B = -(A * B) by grind] at h3
      exact CReal.le_trans h3 h1
    have hhi : x * y ≤ CReal.ofRat (A * B) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hy.2 hx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hx.2 hB0
      rw [← CReal.ofRat_mul] at h2
      exact CReal.le_trans h1 h2
    exact ⟨hlo, hhi⟩
  | inr hx0 =>
    have hnx0 : 0 ≤ -x := by grind
    have hnxA : -x ≤ CReal.ofRat A := by rw [CReal.ofRat_neg] at hx; grind
    have hlo : CReal.ofRat (-(A * B)) ≤ x * y := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hy.2 hnx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hnxA hB0
      have h3 := CReal.neg_le_neg (CReal.le_trans h1 h2)
      rwa [CReal.neg_mul, CReal.neg_neg, ← CReal.ofRat_mul, ← CReal.ofRat_neg] at h3
    have hhi : x * y ≤ CReal.ofRat (A * B) := by
      have hny : -y ≤ CReal.ofRat B := by rw [CReal.ofRat_neg] at hy; grind
      have h1 := CReal.mul_le_mul_of_nonneg_left hny hnx0
      have h2 := CReal.mul_le_mul_of_nonneg_right hnxA hB0
      have h3 := CReal.le_trans h1 h2
      rwa [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, ← CReal.ofRat_mul] at h3
    exact ⟨hlo, hhi⟩

private theorem creal_abs_bound_add_2d {x y : CReal} {A B : Rat}
    (hx : CReal.ofRat (-A) ≤ x ∧ x ≤ CReal.ofRat A)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B) :
    CReal.ofRat (-(A + B)) ≤ x + y ∧ x + y ≤ CReal.ofRat (A + B) := by
  rw [CReal.ofRat_neg] at hx hy ⊢
  rw [CReal.ofRat_add]
  exact ⟨by grind, by grind⟩

private theorem evalSlicePoly_exists_abs_bound (p : List CReal) {M : Rat} (hM : 0 ≤ M) :
    ∃ K : Rat, 0 ≤ K ∧ ∀ x : CReal, CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M →
      CReal.ofRat (-K) ≤ evalSlicePoly p x ∧ evalSlicePoly p x ≤ CReal.ofRat K := by
  induction p with
  | nil =>
    exact ⟨0, Rat.le_refl, fun _ _ => ⟨CReal.le_refl _, CReal.le_refl _⟩⟩
  | cons c cs ih =>
    obtain ⟨B, hB0, hBlo, hBhi⟩ := creal_exists_abs_bound c
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨B + M * K, Rat.add_nonneg hB0 (Rat.mul_nonneg hM hK0), fun x hx => ?_⟩
    simp only [evalSlicePoly]
    exact creal_abs_bound_add_2d ⟨hBlo, hBhi⟩ (creal_abs_bound_mul_2d hM hK0 hx (hK x hx))

private theorem evalSlicePoly_exists_lipschitz (p : List CReal) {M : Rat} (hM : 0 ≤ M) :
    ∃ L : Rat, (0 : Rat) < L ∧
      ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
        (CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M) →
        (CReal.ofRat (-M) ≤ y ∧ y ≤ CReal.ofRat M) →
        (CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) →
        CReal.ofRat (-(L * δ)) ≤ evalSlicePoly p x - evalSlicePoly p y ∧
        evalSlicePoly p x - evalSlicePoly p y ≤ CReal.ofRat (L * δ) := by
  suffices h : ∃ L : Rat, 0 ≤ L ∧
      ∀ {x y : CReal} {δ : Rat}, 0 ≤ δ →
        (CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M) →
        (CReal.ofRat (-M) ≤ y ∧ y ≤ CReal.ofRat M) →
        (CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) →
        CReal.ofRat (-(L * δ)) ≤ evalSlicePoly p x - evalSlicePoly p y ∧
        evalSlicePoly p x - evalSlicePoly p y ≤ CReal.ofRat (L * δ) by
    obtain ⟨L, hL0, hLip⟩ := h
    refine ⟨L + 1, by grind, fun {x y δ} hδ hx hy hd => ?_⟩
    have h1 := hLip hδ hx hy hd
    have hle : L * δ ≤ (L + 1) * δ := by
      have := Rat.mul_le_mul_of_nonneg_right (show L ≤ L + 1 by grind) hδ; exact this
    have hR1 : CReal.ofRat (L * δ) ≤ CReal.ofRat ((L + 1) * δ) := (CReal.ofRat_le_iff _ _).mpr hle
    have hR2 : CReal.ofRat (-((L + 1) * δ)) ≤ CReal.ofRat (-(L * δ)) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    exact ⟨CReal.le_trans hR2 h1.1, CReal.le_trans h1.2 hR1⟩
  induction p with
  | nil =>
    refine ⟨0, Rat.le_refl, fun {_ _ _} _ _ _ _ => ?_⟩
    simp only [evalSlicePoly, CReal.sub_self, Rat.zero_mul, Rat.neg_zero, CReal.ofRat_zero]
    exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  | cons c cs ih =>
    obtain ⟨K, hK0, hK⟩ := evalSlicePoly_exists_abs_bound cs hM
    obtain ⟨L, hL0, hL⟩ := ih
    refine ⟨K + M * L, Rat.add_nonneg hK0 (Rat.mul_nonneg hM hL0), fun {x y δ} hδ hx hy hd => ?_⟩
    simp only [evalSlicePoly]
    have hsplit : (c + x * evalSlicePoly cs x) - (c + y * evalSlicePoly cs y) =
        (x - y) * evalSlicePoly cs x + y * (evalSlicePoly cs x - evalSlicePoly cs y) := by grind
    rw [hsplit]
    have h1 := creal_abs_bound_mul_2d hδ hK0 hd (hK x hx)
    have h2 := creal_abs_bound_mul_2d hM (Rat.mul_nonneg hL0 hδ) hy (hL hδ hx hy hd)
    have hsum := creal_abs_bound_add_2d h1 h2
    have heq : (K + M * L) * δ = δ * K + M * (L * δ) := by grind
    rw [heq]; exact hsum

private noncomputable def bisectRealStep (p : List CReal) (iv : Rat × Rat) : Rat × Rat :=
  haveI := Classical.propDecidable
  let mid := (iv.1 + iv.2) / 2
  if evalSlicePoly p (CReal.ofRat mid) ≤ (0 : CReal) then (mid, iv.2) else (iv.1, mid)

private noncomputable def bisectRealIter (p : List CReal) (a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | n + 1 => bisectRealStep p (bisectRealIter p a b n)

private theorem bisectRealIter_width (p : List CReal) (a b : Rat) (n : Nat) :
    (bisectRealIter p a b n).2 - (bisectRealIter p a b n).1 = (b - a) * twoPowInv n := by
  induction n with
  | zero => simp [bisectRealIter, twoPowInv_zero_2d]
  | succ k ih =>
    simp only [bisectRealIter, bisectRealStep]
    split <;> rw [twoPowInv_succ_2d]
    · have : (bisectRealIter p a b k).2 -
          ((bisectRealIter p a b k).1 + (bisectRealIter p a b k).2) / 2 =
          ((bisectRealIter p a b k).2 - (bisectRealIter p a b k).1) / 2 := by grind
      rw [this, ih, Rat.div_def, Rat.div_def]; grind
    · have : ((bisectRealIter p a b k).1 + (bisectRealIter p a b k).2) / 2 -
          (bisectRealIter p a b k).1 =
          ((bisectRealIter p a b k).2 - (bisectRealIter p a b k).1) / 2 := by grind
      rw [this, ih, Rat.div_def, Rat.div_def]; grind

private theorem bisectRealIter_inv (p : List CReal) {a b : Rat} (hab : a ≤ b)
    (ha : evalSlicePoly p (CReal.ofRat a) ≤ (0 : CReal))
    (hb : (0 : CReal) ≤ evalSlicePoly p (CReal.ofRat b)) (n : Nat) :
    (bisectRealIter p a b n).1 ≤ (bisectRealIter p a b n).2 ∧
    evalSlicePoly p (CReal.ofRat (bisectRealIter p a b n).1) ≤ (0 : CReal) ∧
    (0 : CReal) ≤ evalSlicePoly p (CReal.ofRat (bisectRealIter p a b n).2) := by
  induction n with
  | zero => exact ⟨hab, ha, hb⟩
  | succ k ih =>
    obtain ⟨hle, hlo, hhi⟩ := ih
    simp only [bisectRealIter, bisectRealStep]
    split
    · rename_i hmid; exact ⟨by grind, hmid, hhi⟩
    · rename_i hmid; exact ⟨by grind, hlo, by grind⟩

private theorem bisectRealIter_nested (p : List CReal) {a b : Rat} (hab : a ≤ b)
    {m n : Nat} (hmn : m ≤ n) :
    (bisectRealIter p a b m).1 ≤ (bisectRealIter p a b n).1 ∧
    (bisectRealIter p a b n).2 ≤ (bisectRealIter p a b m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k _ ih =>
    have hw : 0 ≤ (bisectRealIter p a b k).2 - (bisectRealIter p a b k).1 := by
      rw [bisectRealIter_width]; exact Rat.mul_nonneg (by grind) (twoPowInv_nonneg_2d k)
    simp only [bisectRealIter, bisectRealStep]
    split
    · exact ⟨by grind, ih.2⟩
    · exact ⟨ih.1, by grind⟩

private theorem evalSlicePoly_ivt_rat (p : List CReal) {a b : Rat} (hab : a < b)
    (ha : evalSlicePoly p (CReal.ofRat a) ≤ (0 : CReal))
    (hb : (0 : CReal) ≤ evalSlicePoly p (CReal.ofRat b)) :
    ∃ r : CReal, CReal.ofRat a ≤ r ∧ r ≤ CReal.ofRat b ∧ evalSlicePoly p r = (0 : CReal) := by
  have hab_le : a ≤ b := Rat.le_of_lt hab
  obtain ⟨s, hs⟩ := rat_le_two_pow_2d (b - a) (by grind)
  have rat_abs_le_iff_2d : ∀ {x y : Rat}, x.abs ≤ y ↔ -y ≤ x ∧ x ≤ y := by
    intro x y; unfold Rat.abs; split <;> grind
  let seq : RegSeq := {
    approx := fun n => (bisectRealIter p a b (n + s)).1
    regular := fun m n => by
      have hpair : ∀ i j : Nat, i ≤ j →
          ((bisectRealIter p a b (i + s)).1 - (bisectRealIter p a b (j + s)).1).abs ≤
            twoPowInv i + twoPowInv j := by
        intro i j hij
        have hnest := bisectRealIter_nested p hab_le (show i + s ≤ j + s by omega)
        have hinv_j := bisectRealIter_inv p hab_le ha hb (j + s)
        have hle_diff : (bisectRealIter p a b (j + s)).1 - (bisectRealIter p a b (i + s)).1 ≤
            (b - a) * twoPowInv (i + s) := by
          have hw := bisectRealIter_width p a b (i + s); grind
        have hbd : (b - a) * twoPowInv (i + s) ≤ twoPowInv i := by
          have h1 := Rat.mul_le_mul_of_nonneg_right hs (twoPowInv_nonneg_2d (i + s))
          rwa [twoPowInv_mul_pow_2d] at h1
        have habs : ((bisectRealIter p a b (i + s)).1 - (bisectRealIter p a b (j + s)).1).abs =
            (bisectRealIter p a b (j + s)).1 - (bisectRealIter p a b (i + s)).1 := by
          rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (by grind)]
        have hj0 := twoPowInv_nonneg_2d j
        rw [habs]; grind
      cases Nat.le_total m n with
      | inl h => exact hpair m n h
      | inr h => rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h
  }
  let r : CReal := Quotient.mk RegSeq.setoid seq
  have hbounds : ∀ k : Nat,
      CReal.ofRat (bisectRealIter p a b k).1 ≤ r ∧ r ≤ CReal.ofRat (bisectRealIter p a b k).2 := by
    intro k
    let lo := (bisectRealIter p a b k).1
    let hi := (bisectRealIter p a b k).2
    have hinvk := bisectRealIter_inv p hab_le ha hb k
    let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, by grind⟩
    have hball : CReal.inBall r bk := by
      apply CReal.inBall_of_approx seq bk
      intro n
      dsimp only [bk, seq]
      have hnn := twoPowInv_nonneg_2d n
      cases Nat.le_total k (n + s) with
      | inl hle =>
        have hnest := bisectRealIter_nested p hab_le hle
        have hinvn := bisectRealIter_inv p hab_le ha hb (n + s)
        have h1 : lo ≤ (bisectRealIter p a b (n + s)).1 := hnest.1
        have h2 : (bisectRealIter p a b (n + s)).1 ≤ hi := Rat.le_trans hinvn.1 hnest.2
        rw [rat_abs_le_iff_2d]; grind
      | inr hle =>
        have hnest := bisectRealIter_nested p hab_le hle
        have hinvn := bisectRealIter_inv p hab_le ha hb (n + s)
        have hw := bisectRealIter_width p a b (n + s)
        have hbd : (b - a) * twoPowInv (n + s) ≤ twoPowInv n := by
          have := Rat.mul_le_mul_of_nonneg_right hs (twoPowInv_nonneg_2d (n + s))
          rwa [twoPowInv_mul_pow_2d] at this
        rw [rat_abs_le_iff_2d]; grind
    have hlo_eq : bk.mid - bk.rad = lo := by dsimp [bk]; grind
    have hhi_eq : bk.mid + bk.rad = hi := by dsimp [bk]; grind
    exact ⟨by simpa [hlo_eq] using hball.1, by simpa [hhi_eq] using hball.2⟩
  have hlo_le : ∀ k : Nat, CReal.ofRat (bisectRealIter p a b k).1 ≤ r := fun k => (hbounds k).1
  have hle_hi : ∀ k : Nat, r ≤ CReal.ofRat (bisectRealIter p a b k).2 := fun k => (hbounds k).2
  refine ⟨r, hlo_le 0, hle_hi 0, ?_⟩
  let M : Rat := max a.abs b.abs
  have hM : 0 ≤ M := by have := Rat.abs_nonneg (x := a); grind
  have hM_in : ∀ q : Rat, a ≤ q → q ≤ b →
      CReal.ofRat (-M) ≤ CReal.ofRat q ∧ CReal.ofRat q ≤ CReal.ofRat M := by
    intro q hqa hqb
    have ha' := rat_abs_le_iff_2d.mp (Rat.le_refl (a := a.abs))
    have hb' := rat_abs_le_iff_2d.mp (Rat.le_refl (a := b.abs))
    exact ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩
  have hrM : CReal.ofRat (-M) ≤ r ∧ r ≤ CReal.ofRat M :=
    ⟨CReal.le_trans (hM_in a Rat.le_refl hab_le).1 (hlo_le 0),
     CReal.le_trans (hle_hi 0) (hM_in b hab_le Rat.le_refl).2⟩
  obtain ⟨L0, hL0pos, hLip⟩ := evalSlicePoly_exists_lipschitz p hM
  let L := L0 * (b - a)
  have hL : 0 ≤ L := Rat.mul_nonneg (Rat.le_of_lt hL0pos) (by grind)
  have hle0 : evalSlicePoly p r ≤ (0 : CReal) := by
    apply CReal.le_of_forall_add_twoPowInv hL
    intro n
    let iv := bisectRealIter p a b n
    have hnest := bisectRealIter_nested p hab_le (Nat.zero_le n)
    have hinv := bisectRealIter_inv p hab_le ha hb n
    have hloM := hM_in iv.1 hnest.1 (Rat.le_trans hinv.1 hnest.2)
    let δ := (b - a) * twoPowInv n
    have hδ : 0 ≤ δ := Rat.mul_nonneg (by grind) (twoPowInv_nonneg_2d n)
    have hd : CReal.ofRat (-δ) ≤ r - CReal.ofRat iv.1 ∧ r - CReal.ofRat iv.1 ≤ CReal.ofRat δ := by
      have h1 : 0 ≤ r - CReal.ofRat iv.1 := CReal.sub_nonneg_iff.mpr (hlo_le n)
      have h2 : r - CReal.ofRat iv.1 ≤ CReal.ofRat iv.2 - CReal.ofRat iv.1 := by
        have := hle_hi n; grind
      rw [← CReal.ofRat_sub, bisectRealIter_width] at h2
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff (-δ) 0).mpr (by grind)) h1, h2⟩
    have hlip := (hLip hδ hrM hloM hd).2
    have hmul_eq : L0 * δ = L * twoPowInv n := by dsimp [L, δ]; grind
    rw [hmul_eq] at hlip
    have h_ev := hinv.2.1
    grind
  have hge0 : (0 : CReal) ≤ evalSlicePoly p r := by
    apply CReal.le_of_forall_add_twoPowInv hL
    intro n
    let iv := bisectRealIter p a b n
    have hnest := bisectRealIter_nested p hab_le (Nat.zero_le n)
    have hinv := bisectRealIter_inv p hab_le ha hb n
    have hhiM := hM_in iv.2 (Rat.le_trans hnest.1 hinv.1) hnest.2
    let δ := (b - a) * twoPowInv n
    have hδ : 0 ≤ δ := Rat.mul_nonneg (by grind) (twoPowInv_nonneg_2d n)
    have hd : CReal.ofRat (-δ) ≤ CReal.ofRat iv.2 - r ∧ CReal.ofRat iv.2 - r ≤ CReal.ofRat δ := by
      have h1 : 0 ≤ CReal.ofRat iv.2 - r := CReal.sub_nonneg_iff.mpr (hle_hi n)
      have h2 : CReal.ofRat iv.2 - r ≤ CReal.ofRat iv.2 - CReal.ofRat iv.1 := by
        have := hlo_le n; grind
      rw [← CReal.ofRat_sub, bisectRealIter_width] at h2
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff (-δ) 0).mpr (by grind)) h1, h2⟩
    have hlip := (hLip hδ hhiM hrM hd).2
    have hmul_eq : L0 * δ = L * twoPowInv n := by dsimp [L, δ]; grind
    rw [hmul_eq] at hlip
    have h_ev := hinv.2.2
    grind
  exact CReal.le_antisymm hle0 hge0

/-- **Constructive IVT for Arbitrary Real-Coefficient Slice Polynomials** (`-` to `+`). -/
public theorem evalSlicePoly_ivt (p : List CReal) {a b : CReal} (hab : a < b)
    (ha : evalSlicePoly p a < (0 : CReal)) (hb : (0 : CReal) < evalSlicePoly p b) :
    ∃ r : CReal, a ≤ r ∧ r ≤ b ∧ evalSlicePoly p r = (0 : CReal) := by
  let mid : CReal := (a + b) / (2 : CReal)
  have hmid_a : a < mid := by
    dsimp only [mid]
    have hsub : (0 : CReal) < (b - a) / (2 : CReal) := cReal_half_pos (by grind)
    have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
    have heq : (a + b) / (2 : CReal) - a = (b - a) / (2 : CReal) := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      calc
        (a + b) * (2 : CReal)⁻¹ - a
            = (a + b) * (2 : CReal)⁻¹ - a * ((2 : CReal) * (2 : CReal)⁻¹) := by rw [hcan]; grind
        _ = (b - a) * (2 : CReal)⁻¹ := by grind
    grind
  have hmid_b : mid < b := by
    dsimp only [mid]
    have hsub : (0 : CReal) < (b - a) / (2 : CReal) := cReal_half_pos (by grind)
    have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
    have heq : b - (a + b) / (2 : CReal) = (b - a) / (2 : CReal) := by
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      calc
        b - (a + b) * (2 : CReal)⁻¹
            = b * ((2 : CReal) * (2 : CReal)⁻¹) - (a + b) * (2 : CReal)⁻¹ := by rw [hcan]; grind
        _ = (b - a) * (2 : CReal)⁻¹ := by grind
    grind
  obtain ⟨n1, hn1⟩ := cReal_archimedean (-a)
  obtain ⟨n2, hn2⟩ := cReal_archimedean b
  let M : Rat := ((max n1 n2 : Nat) : Rat)
  have hM : (0 : Rat) ≤ M := Rat.natCast_nonneg
  have hInM : ∀ x : CReal, a ≤ x → x ≤ b → CReal.ofRat (-M) ≤ x ∧ x ≤ CReal.ofRat M := by
    intro x hax hxb
    have h1 : (n1 : Rat) ≤ M := Rat.natCast_le_natCast.mpr (Nat.le_max_left n1 n2)
    have h2 : (n2 : Rat) ≤ M := Rat.natCast_le_natCast.mpr (Nat.le_max_right n1 n2)
    have hR1 : CReal.ofRat (n1 : Rat) ≤ CReal.ofRat M := (CReal.ofRat_le_iff _ _).mpr h1
    have hR2 : CReal.ofRat (n2 : Rat) ≤ CReal.ofRat M := (CReal.ofRat_le_iff _ _).mpr h2
    rw [CReal.ofRat_neg]; exact ⟨by grind, by grind⟩
  obtain ⟨L, hLpos, hLip⟩ := evalSlicePoly_exists_lipschitz p hM
  have hLposR : (0 : CReal) < CReal.ofRat L := (CReal.ofRat_lt_iff 0 L).mpr hLpos
  have minPos : ∀ {x y : CReal}, (0 : CReal) < x → (0 : CReal) < y →
      ∃ e : CReal, (0 : CReal) < e ∧ e ≤ x ∧ e ≤ y := fun {x y} hx hy =>
    match CReal.le_total x y with
    | Or.inl h => ⟨x, hx, CReal.le_refl x, h⟩
    | Or.inr h => ⟨y, hy, h, CReal.le_refl y⟩
  obtain ⟨εa, hεa_pos, hεa_mid, hεa_lip⟩ :=
    minPos (show (0 : CReal) < mid - a by grind)
      (cReal_div_pos (show (0 : CReal) < -evalSlicePoly p a by grind) hLposR)
  obtain ⟨δa, hδa_posR, hδa_lt⟩ := cReal_exists_rat_between hεa_pos
  have hδa_pos : (0 : Rat) < δa := (CReal.ofRat_lt_iff 0 δa).mp hδa_posR
  obtain ⟨qa, hqa_lo, hqa_hi⟩ :=
    cReal_exists_rat_between (show a < a + CReal.ofRat δa by grind)
  have hqa_lt_mid : CReal.ofRat qa < mid := by grind
  have hda : CReal.ofRat (-δa) ≤ CReal.ofRat qa - a ∧ CReal.ofRat qa - a ≤ CReal.ofRat δa := by
    rw [CReal.ofRat_neg]; grind
  have hlip_a := (hLip (Rat.le_of_lt hδa_pos)
    (hInM (CReal.ofRat qa) hqa_lo.1 (CReal.le_trans hqa_lt_mid.1 hmid_b.1))
    (hInM a (CReal.le_refl a) hab.1) hda).2
  have hLδa_lt : CReal.ofRat (L * δa) < -evalSlicePoly p a := by
    rw [CReal.ofRat_mul]
    have h1 := CReal.mul_lt_mul_of_pos_left hδa_lt hLposR
    have h2 : CReal.ofRat L * εa ≤ -evalSlicePoly p a := by
      rw [CReal.mul_comm]; exact (cReal_le_div_iff hLposR).mp hεa_lip
    grind
  have hqa_neg : evalSlicePoly p (CReal.ofRat qa) ≤ (0 : CReal) := by grind
  obtain ⟨εb, hεb_pos, hεb_mid, hεb_lip⟩ :=
    minPos (show (0 : CReal) < b - mid by grind) (cReal_div_pos hb hLposR)
  obtain ⟨δb, hδb_posR, hδb_lt⟩ := cReal_exists_rat_between hεb_pos
  have hδb_pos : (0 : Rat) < δb := (CReal.ofRat_lt_iff 0 δb).mp hδb_posR
  obtain ⟨qb, hqb_lo, hqb_hi⟩ :=
    cReal_exists_rat_between (show b - CReal.ofRat δb < b by grind)
  have hmid_lt_qb : mid < CReal.ofRat qb := by grind
  have hdb : CReal.ofRat (-δb) ≤ b - CReal.ofRat qb ∧ b - CReal.ofRat qb ≤ CReal.ofRat δb := by
    rw [CReal.ofRat_neg]; grind
  have hlip_b := (hLip (Rat.le_of_lt hδb_pos)
    (hInM b hab.1 (CReal.le_refl b))
    (hInM (CReal.ofRat qb) (CReal.le_trans hmid_a.1 hmid_lt_qb.1) hqb_hi.1) hdb).2
  have hLδb_lt : CReal.ofRat (L * δb) < evalSlicePoly p b := by
    rw [CReal.ofRat_mul]
    have h1 := CReal.mul_lt_mul_of_pos_left hδb_lt hLposR
    have h2 : CReal.ofRat L * εb ≤ evalSlicePoly p b := by
      rw [CReal.mul_comm]; exact (cReal_le_div_iff hLposR).mp hεb_lip
    grind
  have hqb_pos : (0 : CReal) ≤ evalSlicePoly p (CReal.ofRat qb) := by grind
  have hqa_lt_qb : qa < qb := (CReal.ofRat_lt_iff qa qb).mp (by grind)
  obtain ⟨r, hqa_r, hr_qb, hroot⟩ := evalSlicePoly_ivt_rat p hqa_lt_qb hqa_neg hqb_pos
  exact ⟨r, CReal.le_trans hqa_lo.1 hqa_r, CReal.le_trans hr_qb hqb_hi.1, hroot⟩

private theorem evalSlicePoly_neg (p : List CReal) (x : CReal) :
    evalSlicePoly (p.map (- ·)) x = -evalSlicePoly p x := by
  induction p with
  | nil => simp [evalSlicePoly, CReal.neg_zero]
  | cons c cs ih => simp only [List.map_cons, evalSlicePoly, ih]; grind

/-- Zero-free sign constancy for arbitrary real-coefficient slice polynomials `List CReal`. -/
public theorem evalSlicePoly_same_sign_of_no_zero (p : List CReal) {a b : CReal} (hab : a ≤ b)
    (hno : ∀ x : CReal, a ≤ x → x ≤ b → evalSlicePoly p x ≠ (0 : CReal)) :
    ((0 : CReal) < evalSlicePoly p a ↔ (0 : CReal) < evalSlicePoly p b) ∧
    (evalSlicePoly p a < (0 : CReal) ↔ evalSlicePoly p b < (0 : CReal)) := by
  by_cases heq : a = b
  · subst heq; exact ⟨Iff.rfl, Iff.rfl⟩
  · have hlt : a < b := ⟨hab, heq⟩
    have hna := hno a (CReal.le_refl a) hab
    have hnb := hno b hab (CReal.le_refl b)
    have hpos : (0 : CReal) < evalSlicePoly p a ↔ (0 : CReal) < evalSlicePoly p b := by
      constructor
      · intro hfa
        apply Classical.byContradiction; intro hnbp
        have hfb_lt : evalSlicePoly p b < (0 : CReal) := by grind
        have hfa' : evalSlicePoly (p.map (- ·)) a < (0 : CReal) := by
          rw [evalSlicePoly_neg]; grind
        have hfb' : (0 : CReal) < evalSlicePoly (p.map (- ·)) b := by
          rw [evalSlicePoly_neg]; grind
        obtain ⟨r, har, hrb, hrt⟩ := evalSlicePoly_ivt (p.map (- ·)) hlt hfa' hfb'
        rw [evalSlicePoly_neg] at hrt
        exact hno r har hrb (by grind)
      · intro hfb
        apply Classical.byContradiction; intro hnap
        have hfa_lt : evalSlicePoly p a < (0 : CReal) := by grind
        obtain ⟨r, har, hrb, hrt⟩ := evalSlicePoly_ivt p hlt hfa_lt hfb
        exact hno r har hrb hrt
    exact ⟨hpos, ⟨fun h => by grind, fun h => by grind⟩⟩

/-- **2D Axis-Aligned Rectangle Sign Invariance**: if `P(u, v) ≠ 0` everywhere on the closed
rectangle `[u0, u1] × [v0, v1]`, then `P` keeps strict constant nonzero sign (`> 0`, `< 0`,
`≥ 0`, `≤ 0`) across all pairs of points in `[u0, u1] × [v0, v1]`. -/
public theorem evalBivZPolyReal_sign_invariant_rect (P : BivZPoly)
    {u0 u1 v0 v1 : CReal} (hu01 : u0 ≤ u1) (hv01 : v0 ≤ v1)
    (hno : ∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 →
      evalBivZPolyReal P u v ≠ (0 : CReal))
    {u v u' v' : CReal}
    (hu : u0 ≤ u) (hu' : u ≤ u1) (hv : v0 ≤ v) (hv' : v ≤ v1)
    (hu2 : u0 ≤ u') (hu2' : u' ≤ u1) (hv2 : v0 ≤ v') (hv2' : v' ≤ v1) :
    evalBivZPolyReal P u v ≠ (0 : CReal) ∧
    evalBivZPolyReal P u' v' ≠ (0 : CReal) ∧
    ((0 : CReal) < evalBivZPolyReal P u v ↔ (0 : CReal) < evalBivZPolyReal P u' v') ∧
    (evalBivZPolyReal P u v < (0 : CReal) ↔ evalBivZPolyReal P u' v' < (0 : CReal)) ∧
    ((0 : CReal) ≤ evalBivZPolyReal P u v ↔ (0 : CReal) ≤ evalBivZPolyReal P u' v') ∧
    (evalBivZPolyReal P u v ≤ (0 : CReal) ↔ evalBivZPolyReal P u' v' ≤ (0 : CReal)) := by
  have _ := hu01
  have _ := hv01
  have hHoriz : ((0 : CReal) < evalBivZPolyReal P u v ↔ (0 : CReal) < evalBivZPolyReal P u' v) ∧
      (evalBivZPolyReal P u v < (0 : CReal) ↔ evalBivZPolyReal P u' v < (0 : CReal)) := by
    rcases CReal.le_total u u' with hle | hge
    · have hs := evalSlicePoly_same_sign_of_no_zero (slicePolyV P v) hle (fun x hux hxu' => by
        rw [← evalBivZPolyReal_fixV]
        exact hno x v (CReal.le_trans hu hux) (CReal.le_trans hxu' hu2') hv hv')
      simpa [← evalBivZPolyReal_fixV] using hs
    · have hs := evalSlicePoly_same_sign_of_no_zero (slicePolyV P v) hge (fun x hu'x hxu => by
        rw [← evalBivZPolyReal_fixV]
        exact hno x v (CReal.le_trans hu2 hu'x) (CReal.le_trans hxu hu') hv hv')
      have hs' : ((0 : CReal) < evalBivZPolyReal P u' v ↔ (0 : CReal) < evalBivZPolyReal P u v) ∧
          (evalBivZPolyReal P u' v < (0 : CReal) ↔ evalBivZPolyReal P u v < (0 : CReal)) := by
        simpa [← evalBivZPolyReal_fixV] using hs
      exact ⟨hs'.1.symm, hs'.2.symm⟩
  have hVert : ((0 : CReal) < evalBivZPolyReal P u' v ↔ (0 : CReal) < evalBivZPolyReal P u' v') ∧
      (evalBivZPolyReal P u' v < (0 : CReal) ↔ evalBivZPolyReal P u' v' < (0 : CReal)) := by
    rcases CReal.le_total v v' with hle | hge
    · have hs := evalSlicePoly_same_sign_of_no_zero (slicePolyU P u') hle (fun y hvy hyv' => by
        rw [← evalBivZPolyReal_fixU]
        exact hno u' y hu2 hu2' (CReal.le_trans hv hvy) (CReal.le_trans hyv' hv2'))
      simpa [← evalBivZPolyReal_fixU] using hs
    · have hs := evalSlicePoly_same_sign_of_no_zero (slicePolyU P u') hge (fun y hv'y hyv => by
        rw [← evalBivZPolyReal_fixU]
        exact hno u' y hu2 hu2' (CReal.le_trans hv2 hv'y) (CReal.le_trans hyv hv'))
      have hs' : ((0 : CReal) < evalBivZPolyReal P u' v' ↔ (0 : CReal) < evalBivZPolyReal P u' v) ∧
          (evalBivZPolyReal P u' v' < (0 : CReal) ↔ evalBivZPolyReal P u' v < (0 : CReal)) := by
        simpa [← evalBivZPolyReal_fixU] using hs
      exact ⟨hs'.1.symm, hs'.2.symm⟩
  have hne1 := hno u v hu hu' hv hv'
  have hne2 := hno u' v' hu2 hu2' hv2 hv2'
  have hpos := hHoriz.1.trans hVert.1
  have hneg := hHoriz.2.trans hVert.2
  refine ⟨hne1, hne2, hpos, hneg, ?_, ?_⟩
  · constructor <;> intro h <;> grind
  · constructor <;> intro h <;> grind

/-! ## 3. 2D Boolean-Formula Invariance & `BarrierOk2D` Lifting -/

/-- Truth-invariance of arbitrary Boolean combinations of bivariate polynomial inequalities
across any barrier-free closed rectangle `[u0, u1] × [v0, v1]`. -/
public theorem bivBoolFormula_invariant_rect
    (φ : BivBoolFormula) (barriers : List BivZPoly)
    (hSub : ∀ f ∈ φ.polys, f ∈ barriers)
    {u0 u1 v0 v1 : CReal} (hu01 : u0 ≤ u1) (hv01 : v0 ≤ v1)
    (hno : ∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 → ¬ BivPolyZeros barriers u v)
    {u v u' v' : CReal}
    (hu : u0 ≤ u) (hu' : u ≤ u1) (hv : v0 ≤ v) (hv' : v ≤ v1)
    (hu2 : u0 ≤ u') (hu2' : u' ≤ u1) (hv2 : v0 ≤ v') (hv2' : v' ≤ v1) :
    φ.holds u v ↔ φ.holds u' v' := by
  induction φ with
  | pos f =>
    have hf := hSub f (by simp [BivBoolFormula.polys])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
  | neg f =>
    have hf := hSub f (by simp [BivBoolFormula.polys])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.1
  | nonneg f =>
    have hf := hSub f (by simp [BivBoolFormula.polys])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.2.1
  | nonpos f =>
    have hf := hSub f (by simp [BivBoolFormula.polys])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.2.2
  | neZero f =>
    have hf := hSub f (by simp [BivBoolFormula.polys])
    have hs := evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2'
    exact ⟨fun _ => hs.2.1, fun _ => hs.1⟩
  | eqZero f =>
    have hf := hSub f (by simp [BivBoolFormula.polys])
    have hs := evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2'
    exact ⟨fun h => absurd h hs.1, fun h => absurd h hs.2.1⟩
  | and a b iha ihb =>
    have ha := iha (fun f hf => hSub f (by simp [BivBoolFormula.polys, hf]))
    have hb := ihb (fun f hf => hSub f (by simp [BivBoolFormula.polys, hf]))
    exact ⟨fun ⟨h1, h2⟩ => ⟨ha.mp h1, hb.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ha.mpr h1, hb.mpr h2⟩⟩
  | or a b iha ihb =>
    have ha := iha (fun f hf => hSub f (by simp [BivBoolFormula.polys, hf]))
    have hb := ihb (fun f hf => hSub f (by simp [BivBoolFormula.polys, hf]))
    exact ⟨fun h => h.elim (fun h1 => Or.inl (ha.mp h1)) (fun h2 => Or.inr (hb.mp h2)),
           fun h => h.elim (fun h1 => Or.inl (ha.mpr h1)) (fun h2 => Or.inr (hb.mpr h2))⟩
  | not a iha =>
    have ha := iha (fun f hf => hSub f (by simp [BivBoolFormula.polys, hf]))
    exact ⟨fun h h2 => h (ha.mpr h2), fun h h1 => h (ha.mp h1)⟩

/-- **Unconditional `BarrierOk2D` for Arbitrary Bivariate Boolean Formulas**. -/
public theorem barrierOk2D_of_biv_bool_formula
    (φ : BivBoolFormula) (barriers : List BivZPoly)
    (prog : CReal → CReal → GExpr GTy.denote .set)
    (hSub : ∀ f ∈ φ.polys, f ∈ barriers)
    (hChar : ∀ u v : CReal, ValidAt2D prog u v ↔ φ.holds u v) :
    BarrierOk2D barriers prog := by
  intro u0 u1 v0 v1 hu01 hv01 hno u v u' v' hu hu' hv hv' hu2 hu2' hv2 hv2'
  rw [hChar u v, hChar u' v']
  exact bivBoolFormula_invariant_rect φ barriers hSub hu01 hv01 hno
    hu hu' hv hv' hu2 hu2' hv2 hv2'

/-- **Unconditional `BarrierOk2D` for Bivariate Positivity Conjunctions**:
if `ValidAt2D prog u v ↔ ∀ f ∈ barriers, 0 < evalBivZPolyReal f u v`, then
`BarrierOk2D barriers prog` holds unconditionally. -/
public theorem barrierOk2D_of_biv_poly_pos_conj
    (barriers : List BivZPoly) (prog : CReal → CReal → GExpr GTy.denote .set)
    (hChar : ∀ u v : CReal,
      ValidAt2D prog u v ↔ ∀ f ∈ barriers, (0 : CReal) < evalBivZPolyReal f u v) :
    BarrierOk2D barriers prog := by
  intro u0 u1 v0 v1 hu01 hv01 hno u v u' v' hu hu' hv hv' hu2 hu2' hv2 hv2'
  rw [hChar u v, hChar u' v']
  constructor
  · intro h f hf
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1.mp (h f hf)
  · intro h f hf
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1.mpr (h f hf)

/-- Open-rectangle invariance lifting from `BarrierOk2D`. -/
public theorem validAt2D_rect_invariant_of_barrierOk2D
    {barriers : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    (hB : BarrierOk2D barriers prog) {uLo uHi vLo vHi : CReal}
    (hno : ∀ u v : CReal, uLo < u → u < uHi → vLo < v → v < vHi → ¬ BivPolyZeros barriers u v)
    {u v u' v' : CReal}
    (hu : uLo < u) (hu' : u < uHi) (hv : vLo < v) (hv' : v < vHi)
    (hu2 : uLo < u') (hu2' : u' < uHi) (hv2 : vLo < v') (hv2' : v' < vHi) :
    ValidAt2D prog u v ↔ ValidAt2D prog u' v' := by
  have minMax : ∀ x y : CReal, ∃ lo hi : CReal,
      lo ≤ hi ∧ lo ≤ x ∧ x ≤ hi ∧ lo ≤ y ∧ y ≤ hi ∧
      (∀ z : CReal, lo ≤ z → z ≤ hi → (x ≤ z ∨ y ≤ z) ∧ (z ≤ x ∨ z ≤ y)) := fun x y =>
    match CReal.le_total x y with
    | Or.inl h => ⟨x, y, h, CReal.le_refl x, h, h, CReal.le_refl y,
        fun _ h1 h2 => ⟨Or.inl h1, Or.inr h2⟩⟩
    | Or.inr h => ⟨y, x, h, h, CReal.le_refl x, CReal.le_refl y, h,
        fun _ h1 h2 => ⟨Or.inr h1, Or.inl h2⟩⟩
  obtain ⟨ua, ub, huab, hua1, hub1, hua2, hub2, hubd⟩ := minMax u u'
  obtain ⟨va, vb, hvab, hva1, hvb1, hva2, hvb2, hvbd⟩ := minMax v v'
  apply hB ua ub va vb huab hvab _ u v u' v' hua1 hub1 hva1 hvb1 hua2 hub2 hva2 hvb2
  intro x y hx1 hx2 hy1 hy2
  obtain ⟨hxl, hxr⟩ := hubd x hx1 hx2
  obtain ⟨hyl, hyr⟩ := hvbd y hy1 hy2
  exact hno x y
    (hxl.elim (fun h => by grind) (fun h => by grind))
    (hxr.elim (fun h => by grind) (fun h => by grind))
    (hyl.elim (fun h => by grind) (fun h => by grind))
    (hyr.elim (fun h => by grind) (fun h => by grind))

/-! ## 4. Certified Cylindrical 2D Cell & Certificate Lifting -/

/-- **Certified 2D Cell Soundness**: inside any barrier-free certified open cell `c`,
`ValidAt2D prog u v` holds iff `c.valid = true` for EVERY `(u, v) ∈ c.ContainsOpen`. -/
public theorem validMap2D_cell_iff_sample
    (barriers : List BivZPoly) (prog : CReal → CReal → GExpr GTy.denote .set)
    (hB : BarrierOk2D barriers prog) (c : ValidMap2DCell)
    (hCert : c.Certified barriers prog) :
    ∀ u v : CReal, c.ContainsOpen u v → (ValidAt2D prog u v ↔ c.valid = true) := by
  obtain ⟨⟨hsULo, hsUHi, hsVLo, hsVHi⟩, hFree, hSamp⟩ := hCert
  intro u v ⟨huLo, huHi, hvLo, hvHi⟩
  have hS_in : c.ContainsOpen (CReal.ofRat c.uSample) (CReal.ofRat c.vSample) :=
    ⟨(CReal.ofRat_lt_iff _ _).mpr hsULo, (CReal.ofRat_lt_iff _ _).mpr hsUHi,
     (CReal.ofRat_lt_iff _ _).mpr hsVLo, (CReal.ofRat_lt_iff _ _).mpr hsVHi⟩
  have hiff := validAt2D_rect_invariant_of_barrierOk2D hB
    (fun a b ha1 ha2 hb1 hb2 => hFree a b ⟨ha1, ha2, hb1, hb2⟩)
    huLo huHi hvLo hvHi hS_in.1 hS_in.2.1 hS_in.2.2.1 hS_in.2.2.2
  exact hiff.trans hSamp.symm

/-- **Full `#validMap2D` Certificate Soundness**: every cell `c ∈ cert.allCells` of a
certified `ValidMap2DCert` decides `ValidAt2D prog u v` uniformly across its entire open box. -/
public theorem validMap2DCert_sound
    (barriers : List BivZPoly) (projBarriers : List FmpzPoly)
    (prog : CReal → CReal → GExpr GTy.denote .set)
    (hB : BarrierOk2D barriers prog) (cert : ValidMap2DCert)
    (hCert : cert.Certified barriers projBarriers prog) :
    ∀ c ∈ cert.allCells, ∀ u v : CReal, c.ContainsOpen u v →
      (ValidAt2D prog u v ↔ c.valid = true) := by
  intro c hc u v huv
  rcases List.mem_flatMap.mp hc with ⟨f, hf, hcf⟩
  have hfc := (hCert.2.2 f hf).2.2.2.2.2 c hcf
  exact validMap2D_cell_iff_sample barriers prog hB c hfc.2.2 u v huv

/-! ## 5. Concrete 2-Parameter CAD Example: `pocket2DParamProg` -/

@[expose] public section

/-- Concrete 2-parameter CAD program `(u, v)` combining three parametric boxes:
valid iff `0 < v ∧ v < u ∧ u + v < 20`. -/
def pocket2DParamProg (V : GTy → Type) (u v : V .real) : GExpr V .set :=
  .csg .union
    (.box3 (.rat 0) (.rat 0) (.rat 0) (.var v) (.var v) (.rat 10))
    (.csg .union
      (.box3 (.var v) (.rat 0) (.rat 0) (.var u) (.rat 10) (.rat 10))
      (.box3 (.add (.var u) (.var v)) (.rat 0) (.rat 0) (.rat 20) (.rat 10) (.rat 10)))

/-- Exact bivariate barrier polynomials `[v, u - v, 20 - u - v]` for `pocket2DParamProg`. -/
def pocket2DBarriers : List BivZPoly :=
  [ [[], [1]]
  , [[0, 1], [-1]]
  , [[20, -1], [-1]] ]

/-- Concrete certified valid open cell `(4, 6) × (1, 3)` sampled at `(5, 2)`. -/
def pocket2DValidCell : ValidMap2DCell :=
  { uLo := 4, uHi := 6, vLo := 1, vHi := 3, uSample := 5, vSample := 2, valid := true }

/-- Concrete certified invalid open cell `(12, 14) × (8, 10)` sampled at `(13, 9)`. -/
def pocket2DInvalidCell : ValidMap2DCell :=
  { uLo := 12, uHi := 14, vLo := 8, vHi := 10, uSample := 13, vSample := 9, valid := false }

end

private theorem sq_lt_sq_bounds_2d {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ -x := by grind
    have hsq : r * r ≤ (-x) * (-x) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    grind
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ x := by grind
    have hsq : r * r ≤ x * x :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    grind

private theorem ball_coord_diff_2d {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    (-r < p.1 - q.1 ∧ p.1 - q.1 < r) ∧
    (-r < p.2.1 - q.2.1 ∧ p.2.1 - q.2.1 < r) ∧
    (-r < p.2.2 - q.2.2 ∧ p.2.2 - q.2.2 < r) := by
  unfold Ball distSq at hq
  have hx := CReal.sq_nonneg (p.1 - q.1)
  have hy := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz := CReal.sq_nonneg (p.2.2 - q.2.2)
  exact ⟨sq_lt_sq_bounds_2d hr (by grind),
         sq_lt_sq_bounds_2d hr (by grind),
         sq_lt_sq_bounds_2d hr (by grind)⟩

/-- Exact algebraic 2D validity domain of `pocket2DParamProg`:
valid iff `0 < v ∧ v < u ∧ u + v < 20`. -/
public theorem pocket2D_validDomain_iff (u v : CReal) :
    ValidAt2D (pocket2DParamProg GTy.denote) u v ↔
      ((0 : CReal) < v ∧ v < u ∧ u + v < CReal.ofRat 20) := by
  unfold ValidAt2D pocket2DParamProg
  simp only [wp, RealExpr.eval, RealExpr.WellDefined, CReal.ofRat_zero]
  constructor
  · rintro ⟨_, _, _, _, _, _, hv0, _, _, _, _, _, _, _, _, hvu, _, _, _, _, _, _, _, _, huv20, _, _⟩
    exact ⟨hv0, hvu, huv20⟩
  · rintro ⟨hv0, hvu, huv20⟩
    have h10 : (0 : CReal) < CReal.ofRat 10 := (CReal.ofRat_lt_iff 0 10).mpr (by decide)
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, hv0, hv0, h10,
            trivial, trivial, trivial, trivial, trivial, trivial, hvu, h10, h10,
            ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, huv20, h10, h10, ?_⟩
    let vh := v / (2 : CReal)
    have hvh_pos : (0 : CReal) < vh := cReal_half_pos hv0
    have hvh_lt : vh < v := by
      dsimp only [vh]
      have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
      rw [CReal.div_eq_mul_inv]
      have : v - v * (2 : CReal)⁻¹ = v * (2 : CReal)⁻¹ := by
        calc
          v - v * (2 : CReal)⁻¹ = v * ((2 : CReal) * (2 : CReal)⁻¹) - v * (2 : CReal)⁻¹ := by
            rw [hcan]; grind
          _ = v * (2 : CReal)⁻¹ := by grind
      grind
    have hr_ex : ∃ r : CReal, (0 : CReal) < r ∧ r ≤ vh ∧ r ≤ (1 : CReal) :=
      match CReal.le_total vh 1 with
      | Or.inl h => ⟨vh, hvh_pos, CReal.le_refl vh, h⟩
      | Or.inr h => ⟨1, CReal.zero_lt_one, h, CReal.le_refl 1⟩
    obtain ⟨r, hr_pos, hr_vh, hr_1⟩ := hr_ex
    refine ⟨(vh, vh, CReal.ofRat 5), r, hr_pos, fun q hq => ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := cReal_ball_sub_ball hr_pos hq
    intro rad hrad
    refine ⟨q, cReal_ball_self hrad, δ, hδ, fun w hw => Or.inl ?_⟩
    rcases ball_coord_diff_2d hr_pos (hsub w hw) with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
    dsimp only [BoxSet3Real]
    have h2vh : vh + vh = v := by
      dsimp only [vh]; rw [CReal.div_eq_mul_inv]
      have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
      calc
        v * (2 : CReal)⁻¹ + v * (2 : CReal)⁻¹ = v * ((2 : CReal) * (2 : CReal)⁻¹) := by grind
        _ = v := by rw [hcan]; grind
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem pocket2D_barrier_evals (u v : CReal) :
    evalBivZPolyReal [[], [1]] u v = v ∧
    evalBivZPolyReal [[0, 1], [-1]] u v = u - v ∧
    evalBivZPolyReal [[20, -1], [-1]] u v = CReal.ofRat 20 - u - v := by
  have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have hm1 : CReal.ofRat ((-1 : Int) : Rat) = (-1 : CReal) := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have h20 : CReal.ofRat ((20 : Int) : Rat) = CReal.ofRat 20 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h1]; grind
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h0, h1, hm1]; grind
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h20, hm1]; grind

/-- **Unconditional `BarrierOk2D` for `pocket2DParamProg`**
via `barrierOk2D_of_biv_poly_pos_conj`. -/
public theorem pocket2D_barrierOk2D :
    BarrierOk2D pocket2DBarriers (pocket2DParamProg GTy.denote) := by
  apply barrierOk2D_of_biv_poly_pos_conj
  intro u v
  rw [pocket2D_validDomain_iff]
  have he := pocket2D_barrier_evals u v
  constructor
  · rintro ⟨hv0, hvu, huv20⟩ f hf
    simp only [pocket2DBarriers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [he.1]; exact hv0
    · rw [he.2.1]; grind
    · rw [he.2.2]; grind
  · intro hall
    have h1 := hall [[], [1]] (by simp [pocket2DBarriers])
    have h2 := hall [[0, 1], [-1]] (by simp [pocket2DBarriers])
    have h3 := hall [[20, -1], [-1]] (by simp [pocket2DBarriers])
    rw [he.1] at h1; rw [he.2.1] at h2; rw [he.2.2] at h3
    exact ⟨h1, by grind, by grind⟩

/-- **End-to-End Certified Valid 2D Cell**: every `(u, v) ∈ (4, 6) × (1, 3)` satisfies
`ValidAt2D (pocket2DParamProg GTy.denote) u v`, lifted from single rational sample `(5, 2)`. -/
public theorem pocket2D_valid_cell_certified :
    ∀ u v : CReal, pocket2DValidCell.ContainsOpen u v →
      ValidAt2D (pocket2DParamProg GTy.denote) u v := by
  have hCert : pocket2DValidCell.Certified pocket2DBarriers (pocket2DParamProg GTy.denote) := by
    refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
    · intro u v ⟨huLo, huHi, hvLo, hvHi⟩ ⟨f, hf, h0⟩
      have he := pocket2D_barrier_evals u v
      simp only [pocket2DBarriers, List.mem_cons, List.not_mem_nil, or_false] at hf
      dsimp only [pocket2DValidCell] at huLo huHi hvLo hvHi
      rcases hf with rfl | rfl | rfl
      · rw [he.1] at h0; grind
      · rw [he.2.1] at h0; grind
      · rw [he.2.2] at h0; grind
    · unfold ValidMap2DCell.SampleCertified
      rw [pocket2D_validDomain_iff]
      dsimp only [pocket2DValidCell]
      exact ⟨fun _ => ⟨(CReal.ofRat_lt_iff 0 2).mpr (by decide),
                       (CReal.ofRat_lt_iff 2 5).mpr (by decide),
                       by grind⟩,
             fun _ => rfl⟩
  intro u v huv
  exact (validMap2D_cell_iff_sample pocket2DBarriers (pocket2DParamProg GTy.denote)
    pocket2D_barrierOk2D pocket2DValidCell hCert u v huv).mpr rfl

/-- **End-to-End Certified Invalid 2D Cell**: every `(u, v) ∈ (12, 14) × (8, 10)` violates
`ValidAt2D (pocket2DParamProg GTy.denote) u v`, lifted from single rational sample `(13, 9)`. -/
public theorem pocket2D_invalid_cell_certified :
    ∀ u v : CReal, pocket2DInvalidCell.ContainsOpen u v →
      ¬ ValidAt2D (pocket2DParamProg GTy.denote) u v := by
  have hCert : pocket2DInvalidCell.Certified pocket2DBarriers (pocket2DParamProg GTy.denote) := by
    refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
    · intro u v ⟨huLo, huHi, hvLo, hvHi⟩ ⟨f, hf, h0⟩
      have he := pocket2D_barrier_evals u v
      simp only [pocket2DBarriers, List.mem_cons, List.not_mem_nil, or_false] at hf
      dsimp only [pocket2DInvalidCell] at huLo huHi hvLo hvHi
      rcases hf with rfl | rfl | rfl
      · rw [he.1] at h0; grind
      · rw [he.2.1] at h0; grind
      · rw [he.2.2] at h0; grind
    · unfold ValidMap2DCell.SampleCertified
      rw [pocket2D_validDomain_iff]
      dsimp only [pocket2DInvalidCell]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨_, _, huv20⟩
        grind
  intro u v huv hVal
  have h := (validMap2D_cell_iff_sample pocket2DBarriers (pocket2DParamProg GTy.denote)
    pocket2D_barrierOk2D pocket2DInvalidCell hCert u v huv).mp hVal
  exact absurd h (by decide)

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 evalBivZPolyReal_ofRat
#assert_std3 evalBivZPolyReal_add
#assert_std3 evalBivZPolyReal_neg
#assert_std3 evalBivZPolyReal_sub
#assert_std3 evalBivZPolyReal_mul
#assert_std3 evalBivZPolyReal_transpose
#assert_std3 evalBivZPolyReal_fixU
#assert_std3 evalBivZPolyReal_fixV
#assert_std3 biv_no_common_root_of_resU_ne_zero
#assert_std3 biv_no_double_root_of_discU_ne_zero
#assert_std3 evalSlicePoly_ivt
#assert_std3 evalSlicePoly_same_sign_of_no_zero
#assert_std3 evalBivZPolyReal_sign_invariant_rect
#assert_std3 bivBoolFormula_invariant_rect
#assert_std3 barrierOk2D_of_biv_bool_formula
#assert_std3 barrierOk2D_of_biv_poly_pos_conj
#assert_std3 validAt2D_rect_invariant_of_barrierOk2D
#assert_std3 validMap2D_cell_iff_sample
#assert_std3 validMap2DCert_sound
#assert_std3 pocket2D_validDomain_iff
#assert_std3 pocket2D_barrierOk2D
#assert_std3 pocket2D_valid_cell_certified
#assert_std3 pocket2D_invalid_cell_certified

end LeanQbe.T.Examples.BRep.Query.Proofs
