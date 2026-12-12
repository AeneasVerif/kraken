/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auxiliary Pure Math for FLINT `qqbar` WP Proofs (`Flint/Proofs/QqbarAuxMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical bridge complementing `QqbarMath.lean` and
`QqbarNewtonMath.lean` for all `75` functions in `Flint/Src/Qqbar.lean`:
1. Reference bridges: `evalZPolyC = evalZPolyComplex`, `caComplex* = cComplex*`.
2. Layer 1 ball-geometry soundness (`qqbar_arb_contains`, `qqbar_arb_hull`, `qqbar_arb_intersect`).
3. Layer 2 Horner evaluation (`hornerSuffix`), `CReal` Cauchy completeness, zero-calculus Banach
   fixed-point theorem on complex boxes, full existence+uniqueness of `qqbar_krawczyk_cert`, and
   interval-Newton containment (`qqbar_interval_newton_step`).
4. Layer 3–4 linear/quadratic root uniqueness, conjugate realness (`qqbar_poly_cert_real_sound`),
   squarefree radical root equivalence (`zPoly_sqfree_rad_root_iff`), factor verification
   (`qqbar_verify_factor_div_sound`), and generalized Horner-derivative equality.
5. Layer 5–7 `QqbarTrigLaws` & De Moivre root-of-unity soundness, scaling/unscaling
   (`qqbar_poly_smart_scale`, `qqbar_poly_make_monic_scaled`, `qqbar_poly_unscale`), rational
   shift/scale, composed-op bridges, and derived `sub`/`div`/`abs2`/`abs` identities.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Reference Definition Bridges (`Ref/Ca` ↔ `Ref/Poly` / `Spec/Arb`) -/

public section

theorem evalZPolyC_eq_evalZPolyComplex (P : FmpzPoly) (z : CComplex) :
    evalZPolyC P z = evalZPolyComplex P z := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    unfold evalZPolyC evalZPolyComplex evalComplexPoly
    simp only [List.map_cons]
    rw [ih]; rfl

theorem evalQPolyC_eq_evalQPolyComplex (P : FmpqPoly) (z : CComplex) :
    evalQPolyC P z = evalQPolyComplex P z := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    unfold evalQPolyC evalQPolyComplex evalComplexPoly
    simp only [List.map_cons]
    rw [ih]; rfl

theorem caComplexInv_eq_cComplexInv (z : CComplex) : caComplexInv z = cComplexInv z := by
  unfold caComplexInv cComplexInv
  simp only [CReal.div_eq_mul_inv]

theorem caComplexDiv_eq_cComplexDiv (z w : CComplex) : caComplexDiv z w = cComplexDiv z w := by
  unfold caComplexDiv cComplexDiv
  rw [caComplexInv_eq_cComplexInv]

theorem caComplexAbs_eq_cComplexAbs (z : CComplex) : caComplexAbs z = cComplexAbs z := rfl

theorem caComplexSqrt_eq_cComplexSqrt (z : CComplex) : caComplexSqrt z = cComplexSqrt z := rfl

theorem cComplexPow_eq_cPow (z : CComplex) (n : Nat) : cComplexPow z n = z ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change CComplex.cMul (cComplexPow z k) z = z * z ^ k
    rw [ih]; grind

theorem cComplexInv_eq_cInv (z : CComplex) : cComplexInv z = CComplex.cInv z := by
  unfold cComplexInv CComplex.cInv CComplex.normSq
  simp only [CReal.div_eq_mul_inv]

theorem cComplexDiv_eq_cDiv (z w : CComplex) : cComplexDiv z w = CComplex.cDiv z w := by
  unfold cComplexDiv CComplex.cDiv
  rw [cComplexInv_eq_cInv]

theorem zPolyPrimitivePart_root_iff {P : FmpzPoly} (z : CComplex) :
    evalZPolyComplex (zPolyPrimitivePart P) z = (0, 0) ↔ evalZPolyComplex P z = (0, 0) := by
  by_cases hN : zPolyNormalise P = []
  · have hP0 : evalZPolyComplex P z = (0, 0) := by
      rw [← evalZPolyComplex_normalise, hN]; rfl
    have hpp : zPolyPrimitivePart P = [] := by unfold zPolyPrimitivePart; rw [hN]
    rw [hpp, hP0]; rfl
  · have hsc := zPolyScale_content_primitivePart P
    dsimp only at hsc
    let d : Int := if zPolyLead P < 0 then -(zPolyContent P : Int) else (zPolyContent P : Int)
    have hcpos : 0 < zPolyContent P := zPolyContent_pos hN
    have hdnz : d ≠ 0 := by dsimp only [d]; split <;> omega
    have hev : CComplex.ofRat (d : Rat) * evalZPolyComplex (zPolyPrimitivePart P) z =
        evalZPolyComplex P z := by
      rw [← evalZPolyComplex_scale, hsc, evalZPolyComplex_normalise]
    have hdC : CComplex.ofRat (d : Rat) ≠ (0, 0) := by
      intro h0
      have h1 := congrArg Prod.fst h0
      change CReal.ofRat (d : Rat) = CReal.ofRat 0 at h1
      exact hdnz
        (Rat.intCast_inj.mp (show (d : Rat) = ((0 : Int) : Rat) from CReal.ofRat_inj.mp h1))
    constructor
    · intro h0; rw [← hev, h0]; change CComplex.ofRat (d : Rat) * (0 : CComplex) = 0; grind
    · intro h0; rw [← hev] at h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact absurd h1 hdC
      · exact h2

theorem zPolyPrimitivePart_ne_nil {P : FmpzPoly} (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    zPolyPrimitivePart P ≠ [] :=
  (zPolyPrimitivePart_props (by rw [← hnorm]; exact hne)).1.2.1

/-! ## 2. Layer 1 Ball-Geometry Soundness -/

theorem qqbar_arb_contains_sound {bo bi : RatBall} {dm em rad1 : Rat}
    (hcov : ArfRatErrCovers (bi.mid - bo.mid) (.finite dm) (some em))
    (hr1 : dm.abs + em + bi.rad ≤ rad1) (hle : rad1 ≤ bo.rad) :
    ∀ r : CReal, CReal.inBall r bi → CReal.inBall r bo := by
  obtain ⟨_, hlo, hhi⟩ := hcov
  have hdiff : -(dm.abs + em) ≤ bi.mid - bo.mid ∧ bi.mid - bo.mid ≤ dm.abs + em := by
    unfold Rat.abs; split <;> grind
  intro r ⟨hrlo, hrhi⟩
  have h1 : bo.mid - bo.rad ≤ bi.mid - bi.rad := by grind
  have h2 : bi.mid + bi.rad ≤ bo.mid + bo.rad := by grind
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hrlo,
         CReal.le_trans hrhi ((CReal.ofRat_le_iff _ _).mpr h2)⟩

theorem qqbar_arb_hull_sound {bx by_ : RatBall} {sVal dVal eSum eDiff rOut : Rat}
    (hSum : ArfRatErrCovers (bx.mid + by_.mid) (.finite sVal) (some eSum))
    (hDiff : ArfRatErrCovers (bx.mid - by_.mid) (.finite dVal) (some eDiff))
    (hr : max bx.rad by_.rad + (dVal.abs + eDiff) * (1 / 2) + eSum * (1 / 2) ≤ rOut)
    (hr_nn : 0 ≤ rOut) :
    let bOut : RatBall := ⟨sVal * (1 / 2), rOut, hr_nn⟩
    (∀ r : CReal, CReal.inBall r bx → CReal.inBall r bOut) ∧
    (∀ r : CReal, CReal.inBall r by_ → CReal.inBall r bOut) := by
  obtain ⟨_, hsLo, hsHi⟩ := hSum
  obtain ⟨_, hdLo, hdHi⟩ := hDiff
  have h1 : -(dVal.abs + eDiff) ≤ bx.mid - by_.mid ∧ bx.mid - by_.mid ≤ dVal.abs + eDiff := by
    unfold Rat.abs; split <;> grind
  have hm1 : bx.rad ≤ max bx.rad by_.rad := by grind
  have hm2 : by_.rad ≤ max bx.rad by_.rad := by grind
  dsimp only
  constructor
  · intro r ⟨hlo, hhi⟩
    have hL : sVal * (1 / 2) - rOut ≤ bx.mid - bx.rad := by grind
    have hU : bx.mid + bx.rad ≤ sVal * (1 / 2) + rOut := by grind
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hL) hlo,
           CReal.le_trans hhi ((CReal.ofRat_le_iff _ _).mpr hU)⟩
  · intro r ⟨hlo, hhi⟩
    have hL : sVal * (1 / 2) - rOut ≤ by_.mid - by_.rad := by grind
    have hU : by_.mid + by_.rad ≤ sVal * (1 / 2) + rOut := by grind
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hL) hlo,
           CReal.le_trans hhi ((CReal.ofRat_le_iff _ _).mpr hU)⟩

theorem qqbar_arb_intersect_sound {bx by_ : RatBall}
    {loM hiM eLo eHi mid2 dif2 eMid eDif rCand : Rat}
    (hlo : loM - eLo ≤ bx.mid - bx.rad ∨ loM - eLo ≤ by_.mid - by_.rad)
    (hhi : bx.mid + bx.rad ≤ hiM + eHi ∨ by_.mid + by_.rad ≤ hiM + eHi)
    (heLo : 0 ≤ eLo) (heHi : 0 ≤ eHi)
    (hSum : ArfRatErrCovers (loM + hiM) (.finite mid2) (some eMid))
    (hDif : ArfRatErrCovers (hiM - loM) (.finite dif2) (some eDif))
    (hr : (dif2.abs + eDif) * (1 / 2) + eLo + eHi + eMid * (1 / 2) ≤ rCand)
    (hr_nn : 0 ≤ rCand) :
    let bCand : RatBall := ⟨mid2 * (1 / 2), rCand, hr_nn⟩
    ∀ r : CReal, CReal.inBall r bx → CReal.inBall r by_ → CReal.inBall r bCand := by
  obtain ⟨_, hsLo, hsHi⟩ := hSum
  obtain ⟨_, hdLo, hdHi⟩ := hDif
  have h1 : -(dif2.abs + eDif) ≤ hiM - loM ∧ hiM - loM ≤ dif2.abs + eDif := by
    unfold Rat.abs; split <;> grind
  dsimp only
  intro r ⟨hxl, hxu⟩ ⟨hyl, hyu⟩
  have hrLo : CReal.ofRat (loM - eLo) ≤ r := by
    rcases hlo with h | h
    · exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h) hxl
    · exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h) hyl
  have hrHi : r ≤ CReal.ofRat (hiM + eHi) := by
    rcases hhi with h | h
    · exact CReal.le_trans hxu ((CReal.ofRat_le_iff _ _).mpr h)
    · exact CReal.le_trans hyu ((CReal.ofRat_le_iff _ _).mpr h)
  have hL : mid2 * (1 / 2) - rCand ≤ loM - eLo := by grind
  have hU : hiM + eHi ≤ mid2 * (1 / 2) + rCand := by grind
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hL) hrLo,
         CReal.le_trans hrHi ((CReal.ofRat_le_iff _ _).mpr hU)⟩

/-! ## 3. Layer 2 Horner Top-Down Evaluation, Cauchy Completeness, & Krawczyk Banach Proof -/

/-- Exact top-down Horner suffix accumulator `∑_{j=i}^{d} c_j' z^{j-i}` matching
`qqbar_eval_poly_core` (`isDeriv = false` for `P`, `isDeriv = true` for `P'`). -/
@[expose] def hornerSuffix (P : FmpzPoly) (isDeriv : Bool) (i : Nat) (z : CComplex) : CComplex :=
  match P.drop i with
  | [] => (0, 0)
  | cs =>
    if isDeriv then evalZPolyComplex (zPolyDerivAux i cs) z
    else evalZPolyComplex cs z

theorem hornerSuffix_top {P : FmpzPoly} {isDeriv : Bool} {z : CComplex}
    (hlen : (if isDeriv then 1 else 0) < P.length) :
    let d := P.length - 1
    let c := P.getD d 0
    hornerSuffix P isDeriv d z =
      if isDeriv then CComplex.ofRat (((c * (d : Int)) : Int) : Rat)
      else CComplex.ofRat (c : Rat) := by
  dsimp only
  have hlt : P.length - 1 < P.length := by cases isDeriv <;> simp at hlen <;> omega
  have hdrop : P.drop (P.length - 1) = [P.getD (P.length - 1) 0] := by
    rw [list_getD_lt hlt]
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk0 : k = 0 := by simp at hk2; omega
    subst hk0; simp
  unfold hornerSuffix; rw [hdrop]
  cases isDeriv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) + z * 0 = _; grind
  · simp only [↓reduceIte, zPolyDerivAux]
    change CComplex.ofRat (((((P.length - 1 : Nat) : Int) * P.getD (P.length - 1) 0) : Int) : Rat)
      + z * 0 = _
    rw [Int.mul_comm]; grind

theorem hornerSuffix_step {P : FmpzPoly} {isDeriv : Bool} {i : Nat} {z : CComplex}
    (hi : i + 1 < P.length) :
    let ci := P.getD i 0
    let cTerm : Int := if isDeriv then ci * (i : Int) else ci
    hornerSuffix P isDeriv i z =
      hornerSuffix P isDeriv (i + 1) z * z + CComplex.ofRat (cTerm : Rat) := by
  dsimp only
  have hilt : i < P.length := by omega
  have hdrop : P.drop i = P.getD i 0 :: P.drop (i + 1) := by
    rw [list_getD_lt hilt, List.drop_eq_getElem_cons hilt]
  have hdropNe : P.drop (i + 1) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  unfold hornerSuffix; rw [hdrop]
  cases hrest : P.drop (i + 1) with
  | nil => exact absurd hrest hdropNe
  | cons b bs =>
    cases isDeriv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change CComplex.ofRat ((P.getD i 0 : Int) : Rat) + z * evalZPolyComplex (b :: bs) z =
        evalZPolyComplex (b :: bs) z * z + CComplex.ofRat ((P.getD i 0 : Int) : Rat)
      grind
    · simp only [↓reduceIte, zPolyDerivAux]
      change CComplex.ofRat ((((i : Int) * P.getD i 0) : Int) : Rat) +
          z * evalZPolyComplex (zPolyDerivAux (i + 1) (b :: bs)) z =
        evalZPolyComplex (zPolyDerivAux (i + 1) (b :: bs)) z * z +
          CComplex.ofRat (((P.getD i 0 * (i : Int)) : Int) : Rat)
      rw [Int.mul_comm (P.getD i 0) (i : Int)]; grind

theorem hornerSuffix_zero_false (P : FmpzPoly) (z : CComplex) :
    hornerSuffix P false 0 z = evalZPolyComplex P z := by
  unfold hornerSuffix; simp only [List.drop_zero, Bool.false_eq_true, ↓reduceIte]
  cases P <;> rfl

theorem hornerSuffix_one_true (P : FmpzPoly) (z : CComplex) :
    hornerSuffix P true 1 z = evalZPolyComplex (zPolyDeriv P) z := by
  unfold hornerSuffix
  cases P with
  | nil => rfl
  | cons _ cs =>
    simp only [List.drop_succ_cons, List.drop_zero, zPolyDeriv, evalZPolyComplex_normalise]
    cases cs with
    | nil => rfl
    | cons _ _ => simp only [↓reduceIte]

/-! ### Shared `twoPowInv`, Boundedness, Continuity, & Banach Fixed-Point Helpers -/

private theorem twoPowInv_zero_aux : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def]; grind

private theorem twoPowInv_pos_aux (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_succ_aux (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind

private theorem twoPowInv_add_self_aux (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  rw [twoPowInv_succ_aux]; grind

private theorem twoPowInv_anti_aux {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have := twoPowInv_add_self_aux k; have := Rat.le_of_lt (twoPowInv_pos_aux (k + 1)); grind

private theorem cComplex_exists_rat_bound (x : CComplex) :
    ∃ B : Rat, 0 ≤ B ∧
      CReal.ofRat (-B) ≤ x.1 ∧ x.1 ≤ CReal.ofRat B ∧
      CReal.ofRat (-B) ≤ x.2 ∧ x.2 ≤ CReal.ofRat B := by
  obtain ⟨u1, hu1⟩ := Quotient.exists_rep x.1
  obtain ⟨u2, hu2⟩ := Quotient.exists_rep x.2
  have hb1 := CReal.inBall_of_approx u1 ⟨u1.approx 0, 1, by decide⟩
    fun j => by dsimp only; rw [← twoPowInv_zero_aux, Rat.add_comm]; exact u1.regular j 0
  have hb2 := CReal.inBall_of_approx u2 ⟨u2.approx 0, 1, by decide⟩
    fun j => by dsimp only; rw [← twoPowInv_zero_aux, Rat.add_comm]; exact u2.regular j 0
  rw [hu1] at hb1; rw [hu2] at hb2
  let B : Rat := max ((u1.approx 0).abs + 1) ((u2.approx 0).abs + 1)
  refine ⟨B, by dsimp only [B]; unfold Rat.abs; split <;> split <;> grind, ?_, ?_, ?_, ?_⟩
  · exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by
      dsimp only [B]; unfold Rat.abs; split <;> split <;> grind)) hb1.1
  · exact CReal.le_trans hb1.2 ((CReal.ofRat_le_iff _ _).mpr (by
      dsimp only [B]; unfold Rat.abs; split <;> split <;> grind))
  · exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by
      dsimp only [B]; unfold Rat.abs; split <;> split <;> grind)) hb2.1
  · exact CReal.le_trans hb2.2 ((CReal.ofRat_le_iff _ _).mpr (by
      dsimp only [B]; unfold Rat.abs; split <;> split <;> grind))

private theorem creal_mul_abs_bound {u v : CReal} {Bu Bv : Rat}
    (hu : CReal.ofRat (-Bu) ≤ u ∧ u ≤ CReal.ofRat Bu)
    (hv : CReal.ofRat (-Bv) ≤ v ∧ v ≤ CReal.ofRat Bv) :
    CReal.ofRat (-(Bu * Bv)) ≤ u * v ∧ u * v ≤ CReal.ofRat (Bu * Bv) := by
  have p1 := CReal.mul_nonneg (show 0 ≤ u + CReal.ofRat Bu by grind)
    (show 0 ≤ v + CReal.ofRat Bv by grind)
  have p2 := CReal.mul_nonneg (show 0 ≤ CReal.ofRat Bu - u by grind)
    (show 0 ≤ CReal.ofRat Bv - v by grind)
  have p3 := CReal.mul_nonneg (show 0 ≤ u + CReal.ofRat Bu by grind)
    (show 0 ≤ CReal.ofRat Bv - v by grind)
  have p4 := CReal.mul_nonneg (show 0 ≤ CReal.ofRat Bu - u by grind)
    (show 0 ≤ v + CReal.ofRat Bv by grind)
  exact ⟨by grind, by grind⟩

private theorem evalComplexPoly_bound_near (l : List CComplex) (z : CComplex) :
    ∃ B : Rat, 0 ≤ B ∧ ∀ n : Nat,
      let v := evalComplexPoly l (z + (CReal.ofRat (twoPowInv n), 0))
      CReal.ofRat (-B) ≤ v.1 ∧ v.1 ≤ CReal.ofRat B ∧
      CReal.ofRat (-B) ≤ v.2 ∧ v.2 ≤ CReal.ofRat B := by
  obtain ⟨Bz, hBz, hz1, hz2, hz3, hz4⟩ := cComplex_exists_rat_bound z
  induction l with
  | nil =>
    refine ⟨0, Rat.le_refl, fun _ => ?_⟩
    change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0 ∧
      CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
    exact ⟨by grind, by grind, by grind, by grind⟩
  | cons a as ihas =>
    obtain ⟨Ba, hBa, ha1, ha2, ha3, ha4⟩ := cComplex_exists_rat_bound a
    obtain ⟨Bs, hBs, hs⟩ := ihas
    refine ⟨Ba + 2 * (Bz + 1) * Bs,
      Rat.add_nonneg hBa (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (by grind)) hBs),
      fun n => ?_⟩
    have hsn := hs n; dsimp only at hsn ⊢
    have ht : (0 : Rat) ≤ twoPowInv n ∧ twoPowInv n ≤ 1 :=
      ⟨Rat.le_of_lt (twoPowInv_pos_aux n), twoPowInv_zero_aux ▸ twoPowInv_anti_aux (Nat.zero_le n)⟩
    have h1 : CReal.ofRat (-(Bz + 1)) ≤ z.1 + CReal.ofRat (twoPowInv n) ∧
        z.1 + CReal.ofRat (twoPowInv n) ≤ CReal.ofRat (Bz + 1) := by
      have := (CReal.ofRat_le_iff _ _).mpr ht.1; have := (CReal.ofRat_le_iff _ _).mpr ht.2
      exact ⟨by grind, by grind⟩
    have h2 : CReal.ofRat (-(Bz + 1)) ≤ z.2 + 0 ∧ z.2 + 0 ≤ CReal.ofRat (Bz + 1) :=
      ⟨by grind, by grind⟩
    have m1 := creal_mul_abs_bound h1 ⟨hsn.1, hsn.2.1⟩
    have m2 := creal_mul_abs_bound h2 ⟨hsn.2.2.1, hsn.2.2.2⟩
    have m3 := creal_mul_abs_bound h1 ⟨hsn.2.2.1, hsn.2.2.2⟩
    have m4 := creal_mul_abs_bound h2 ⟨hsn.1, hsn.2.1⟩
    have hsum1 : CReal.ofRat (Ba + 2 * (Bz + 1) * Bs) =
        CReal.ofRat Ba + CReal.ofRat ((Bz + 1) * Bs) + CReal.ofRat ((Bz + 1) * Bs) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
    have hsum2 : CReal.ofRat (-(Ba + 2 * (Bz + 1) * Bs)) = -CReal.ofRat (Ba + 2 * (Bz + 1) * Bs) :=
      CReal.ofRat_neg _
    change CReal.ofRat (-(Ba + 2 * (Bz + 1) * Bs)) ≤
        a.1 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ - (z.2 + 0) * _) ∧
      a.1 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ - (z.2 + 0) * _) ≤
        CReal.ofRat (Ba + 2 * (Bz + 1) * Bs) ∧
      CReal.ofRat (-(Ba + 2 * (Bz + 1) * Bs)) ≤
        a.2 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ + (z.2 + 0) * _) ∧
      a.2 + ((z.1 + CReal.ofRat (twoPowInv n)) * _ + (z.2 + 0) * _) ≤
        CReal.ofRat (Ba + 2 * (Bz + 1) * Bs)
    rw [hsum2, hsum1]
    exact ⟨by grind, by grind, by grind, by grind⟩

private def cRuffini : List CComplex → CComplex → List CComplex
  | [], _ => []
  | [_], _ => []
  | _ :: d :: ds, r => evalComplexPoly (d :: ds) r :: cRuffini (d :: ds) r

private theorem cRuffini_length (p : List CComplex) (r : CComplex) :
    (cRuffini p r).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds => simp only [cRuffini, List.length_cons, ih]; omega

private theorem cRuffini_eval (p : List CComplex) (r z : CComplex) :
    evalComplexPoly p z =
      (z - r) * evalComplexPoly (cRuffini p r) z + evalComplexPoly p r := by
  induction p with
  | nil => change (0 : CComplex) = (z - r) * 0 + 0; grind
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [cRuffini, evalComplexPoly]
      change c + z * 0 = (z - r) * 0 + (c + r * 0); grind
    | cons d ds =>
      simp only [cRuffini, evalComplexPoly]
      change c + z * evalComplexPoly (d :: ds) z =
        (z - r) * (evalComplexPoly (d :: ds) r + z * evalComplexPoly (cRuffini (d :: ds) r) z) +
          (c + r * evalComplexPoly (d :: ds) r)
      rw [ih]; grind

private theorem evalComplexPoly_zero_at_limit {p : List CComplex} {z : CComplex}
    (h : ∀ n : Nat, evalComplexPoly p (z + (CReal.ofRat (twoPowInv n), 0)) = (0, 0)) :
    evalComplexPoly p z = (0, 0) := by
  obtain ⟨B, hB, hbd⟩ := evalComplexPoly_bound_near (cRuffini p z) z
  have hle : ∀ n : Nat,
      CReal.ofRat (-(B * twoPowInv n)) ≤ (evalComplexPoly p z).1 ∧
      (evalComplexPoly p z).1 ≤ CReal.ofRat (B * twoPowInv n) ∧
      CReal.ofRat (-(B * twoPowInv n)) ≤ (evalComplexPoly p z).2 ∧
      (evalComplexPoly p z).2 ≤ CReal.ofRat (B * twoPowInv n) := fun n => by
    have hrf := cRuffini_eval p z (z + (CReal.ofRat (twoPowInv n), 0))
    rw [h n] at hrf
    have hsub : z + (CReal.ofRat (twoPowInv n), 0) - z = (CReal.ofRat (twoPowInv n), 0) := by grind
    rw [hsub] at hrf
    have hre := congrArg Prod.fst hrf; have him := congrArg Prod.snd hrf
    change 0 = (CReal.ofRat (twoPowInv n) * _ - 0 * _) + (evalComplexPoly p z).1 at hre
    change 0 = (CReal.ofRat (twoPowInv n) * _ + 0 * _) + (evalComplexPoly p z).2 at him
    have h2 := hbd n; dsimp only at h2
    have ht := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))
    have m1 := CReal.mul_le_mul_of_nonneg_left h2.1 ht
    have m2 := CReal.mul_le_mul_of_nonneg_left h2.2.1 ht
    have m3 := CReal.mul_le_mul_of_nonneg_left h2.2.2.1 ht
    have m4 := CReal.mul_le_mul_of_nonneg_left h2.2.2.2 ht
    have hmul : CReal.ofRat (B * twoPowInv n) = CReal.ofRat (twoPowInv n) * CReal.ofRat B := by
      rw [← CReal.ofRat_mul, Rat.mul_comm]
    have hmulN : CReal.ofRat (-(B * twoPowInv n)) =
        CReal.ofRat (twoPowInv n) * CReal.ofRat (-B) := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    rw [hmul, hmulN]
    exact ⟨by grind, by grind, by grind, by grind⟩
  apply Prod.ext
  · exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv hB fun n => by have := (hle n).2.1; grind)
      (CReal.le_of_forall_add_twoPowInv hB fun n => by have := (hle n).1; grind)
  · exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv hB fun n => by have := (hle n).2.2.2; grind)
      (CReal.le_of_forall_add_twoPowInv hB fun n => by have := (hle n).2.2.1; grind)

theorem creal_approx_rat (x : CReal) (n : Nat) :
    ∃ q : Rat, CReal.ofRat (-twoPowInv n) ≤ x - CReal.ofRat q ∧
      x - CReal.ofRat q ≤ CReal.ofRat (twoPowInv n) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  refine ⟨u.approx n, ?_⟩
  have hb : CReal.inBall x ⟨u.approx n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_aux n)⟩ := by
    rw [← hu]
    exact CReal.inBall_of_approx u _ fun m => by rw [Rat.add_comm]; exact u.regular m n
  exact ⟨by have := hb.1; grind, by have := hb.2; grind⟩

/-- **Cauchy Completeness of `CReal`:** any `twoPowInv`-Cauchy sequence converges in `CReal`. -/
theorem creal_cauchy_complete (x : Nat → CReal)
    (hcauchy : ∀ m n : Nat,
      CReal.ofRat (-(twoPowInv m + twoPowInv n)) ≤ x m - x n ∧
      x m - x n ≤ CReal.ofRat (twoPowInv m + twoPowInv n)) :
    ∃ L : CReal, ∀ n : Nat,
      CReal.ofRat (-(4 * twoPowInv n)) ≤ x n - L ∧
      x n - L ≤ CReal.ofRat (4 * twoPowInv n) := by
  let q : Nat → Rat := fun n => Classical.choose (creal_approx_rat (x (n + 1)) (n + 1))
  have hq : ∀ n : Nat,
      CReal.ofRat (-twoPowInv (n + 1)) ≤ x (n + 1) - CReal.ofRat (q n) ∧
      x (n + 1) - CReal.ofRat (q n) ≤ CReal.ofRat (twoPowInv (n + 1)) :=
    fun n => Classical.choose_spec (creal_approx_rat (x (n + 1)) (n + 1))
  let seq : RegSeq :=
    { approx := q
      regular := fun m n => by
        have hm := hq m; have hn := hq n; have hc := hcauchy (m + 1) (n + 1)
        have h1 : CReal.ofRat (-(twoPowInv (m + 1) + twoPowInv (m + 1) +
            (twoPowInv (n + 1) + twoPowInv (n + 1)))) ≤ CReal.ofRat (q m - q n) := by grind
        have h2 : CReal.ofRat (q m - q n) ≤ CReal.ofRat (twoPowInv (m + 1) + twoPowInv (m + 1) +
            (twoPowInv (n + 1) + twoPowInv (n + 1))) := by grind
        rw [CReal.ofRat_le_iff] at h1 h2
        rw [twoPowInv_add_self_aux m, twoPowInv_add_self_aux n] at h1 h2
        unfold Rat.abs; split <;> grind }
  refine ⟨Quotient.mk RegSeq.setoid seq, fun n => ?_⟩
  have hLn : CReal.ofRat (-twoPowInv n) ≤ Quotient.mk RegSeq.setoid seq - CReal.ofRat (q n) ∧
      Quotient.mk RegSeq.setoid seq - CReal.ofRat (q n) ≤ CReal.ofRat (twoPowInv n) := by
    have hb : CReal.inBall (Quotient.mk RegSeq.setoid seq)
        ⟨q n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_aux n)⟩ :=
      CReal.inBall_of_approx seq _ fun m => by rw [Rat.add_comm]; exact seq.regular m n
    exact ⟨by have := hb.1; grind, by have := hb.2; grind⟩
  have hqn := hq n; have hcn := hcauchy n (n + 1)
  have ha : CReal.ofRat (twoPowInv (n + 1)) ≤ CReal.ofRat (twoPowInv n) :=
    (CReal.ofRat_le_iff _ _).mpr (twoPowInv_anti_aux (show n ≤ n + 1 by omega))
  have hpos : (0 : CReal) ≤ CReal.ofRat (twoPowInv n) :=
    (CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))
  have h4 : CReal.ofRat (4 * twoPowInv n) = (4 : CReal) * CReal.ofRat (twoPowInv n) :=
    CReal.ofRat_mul 4 (twoPowInv n)
  have h4n : CReal.ofRat (-(4 * twoPowInv n)) = -CReal.ofRat (4 * twoPowInv n) :=
    CReal.ofRat_neg _
  have hsum : CReal.ofRat (twoPowInv n + twoPowInv (n + 1)) =
      CReal.ofRat (twoPowInv n) + CReal.ofRat (twoPowInv (n + 1)) := CReal.ofRat_add _ _
  have hsumN : CReal.ofRat (-(twoPowInv n + twoPowInv (n + 1))) =
      -(CReal.ofRat (twoPowInv n) + CReal.ofRat (twoPowInv (n + 1))) := by
    rw [CReal.ofRat_neg, hsum]
  have hnN : CReal.ofRat (-twoPowInv n) = -CReal.ofRat (twoPowInv n) := CReal.ofRat_neg _
  have hn1N : CReal.ofRat (-twoPowInv (n + 1)) = -CReal.ofRat (twoPowInv (n + 1)) :=
    CReal.ofRat_neg _
  rw [hsum, hsumN] at hcn; rw [hnN] at hLn; rw [hn1N] at hqn
  rw [h4n, h4]
  exact ⟨by grind, by grind⟩

theorem rat_pow_lt_of_lt_one {q C ε : Rat} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) : ∃ k : Nat, C * q ^ k ≤ ε := by
  by_cases hqZ : q = 0
  · subst hqZ; refine ⟨1, ?_⟩; simp; exact Rat.le_of_lt hε
  have hqp : 0 < q := Rat.lt_of_le_of_ne hq0 (Ne.symm hqZ)
  let δ : Rat := (1 - q) / q
  have hδp : 0 < δ := by
    dsimp only [δ]; rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hqp)
  have hbern : ∀ k : Nat, 1 + (k : Rat) * δ ≤ (1 + δ) ^ k := fun k => by
    induction k with
    | zero => simp [Rat.pow_zero]; grind
    | succ j ih =>
      rw [Rat.pow_succ, Rat.natCast_add]
      have h1 := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + δ by grind)
      have h2 := Rat.mul_nonneg (Rat.mul_nonneg (@Rat.natCast_nonneg j) (Rat.le_of_lt hδp))
        (Rat.le_of_lt hδp)
      grind
  have h1d : (1 + δ) * q = 1 := by
    dsimp only [δ]; rw [Rat.div_def]; have hne := Rat.ne_of_gt hqp; grind
  have hpowMul : ∀ k : Nat, (1 + δ) ^ k * q ^ k = 1 := fun k => by
    induction k with
    | zero => simp
    | succ j ih => rw [Rat.pow_succ, Rat.pow_succ]; grind
  let target : Rat := C / (ε * δ)
  have htnn : 0 ≤ target := by
    dsimp only [target]; rw [Rat.div_def]
    exact Rat.mul_nonneg hC (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hε hδp)))
  let k : Nat := target.num.natAbs + 1
  have hk_ge : target ≤ (k : Rat) := by
    have hden : (1 : Rat) ≤ (target.den : Rat) := Rat.natCast_le_natCast.mpr target.den_pos
    have hmul : target * (target.den : Rat) = (target.num : Rat) := by
      have hne : (target.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr target.den_pos)
      conv => lhs; arg 1; rw [← Rat.mkRat_self target, Rat.mkRat_eq_div]
      exact Rat.div_mul_cancel hne
    have h1 : target ≤ target * (target.den : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hden htnn; rwa [Rat.mul_one] at this
    have h2 : (target.num : Rat) ≤ (target.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega)
    have h3 : (k : Rat) = (target.num.natAbs : Rat) + 1 := by
      dsimp only [k]; rw [Rat.natCast_add]; rfl
    grind
  refine ⟨k, ?_⟩
  have hC_le : C ≤ ε * ((k : Rat) * δ) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hk_ge (Rat.le_of_lt (Rat.mul_pos hε hδp))
    dsimp only [target] at hm
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hε hδp))] at hm; grind
  have hC_le2 : C ≤ ε * (1 + δ) ^ k :=
    Rat.le_trans hC_le (Rat.mul_le_mul_of_nonneg_left (by have := hbern k; grind) (Rat.le_of_lt hε))
  have hfin := Rat.mul_le_mul_of_nonneg_right hC_le2 (@Rat.pow_nonneg q k hq0)
  have hcan : ε * (1 + δ) ^ k * q ^ k = ε := by rw [Rat.mul_assoc, hpowMul k, Rat.mul_one]
  rw [hcan] at hfin; exact hfin

/-- `ℓ_∞` distance predicate `‖u - v‖_∞ ≤ B` on `CComplex`. -/
@[expose] def cInfDistLe (u v : CComplex) (B : CReal) : Prop :=
  -B ≤ u.1 - v.1 ∧ u.1 - v.1 ≤ B ∧ -B ≤ u.2 - v.2 ∧ u.2 - v.2 ≤ B

/-- **Zero-Mathlib Banach Fixed-Point Theorem on a Closed Complex Box.** -/
theorem banach_fixed_point_box {bRe bIm : RatBall} {g : CComplex → CComplex} {q : Rat}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hself : ∀ u : CComplex, AcbVal.contains u (.ball bRe, .ball bIm) →
      AcbVal.contains (g u) (.ball bRe, .ball bIm))
    (hcontr : ∀ (u v : CComplex) (B : CReal),
      AcbVal.contains u (.ball bRe, .ball bIm) →
      AcbVal.contains v (.ball bRe, .ball bIm) →
      cInfDistLe u v B → cInfDistLe (g u) (g v) (CReal.ofRat q * B)) :
    ∃ z : CComplex, AcbVal.contains z (.ball bRe, .ball bIm) ∧ g z = z := by
  let box : AcbVal := (.ball bRe, .ball bIm)
  let u0 : CComplex := (CReal.ofRat bRe.mid, CReal.ofRat bIm.mid)
  have hu0 : box.contains u0 := by
    have := bRe.rad_nonneg; have := bIm.rad_nonneg
    exact ⟨⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩,
           ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩⟩
  let iter : Nat → CComplex := fun k => Nat.rec u0 (fun _ acc => g acc) k
  have hiter_in : ∀ k : Nat, box.contains (iter k) := fun k => by
    induction k with
    | zero => exact hu0
    | succ j ih => exact hself (iter j) ih
  let D : Rat := 2 * max bRe.rad bIm.rad + 1
  have hD0 : 0 ≤ D := by have := bRe.rad_nonneg; have := bIm.rad_nonneg; dsimp only [D]; grind
  have hdist_iter : ∀ k n : Nat,
      cInfDistLe (iter (k + n)) (iter k) (CReal.ofRat (D * q ^ k)) := fun k => by
    induction k with
    | zero =>
      intro n; rw [Rat.pow_zero, Rat.mul_one]
      have hu := hiter_in n; have hv := hiter_in 0
      have hu1l := hu.1.1; have hu1u := hu.1.2; have hv1l := hv.1.1; have hv1u := hv.1.2
      have hu2l := hu.2.1; have hu2u := hu.2.2; have hv2l := hv.2.1; have hv2u := hv.2.2
      rw [CReal.ofRat_sub] at hu1l hv1l hu2l hv2l; rw [CReal.ofRat_add] at hu1u hv1u hu2u hv2u
      have hm1 : bRe.rad ≤ max bRe.rad bIm.rad := by grind
      have hm2 : bIm.rad ≤ max bRe.rad bIm.rad := by grind
      have hD1 : (2 : CReal) * CReal.ofRat bRe.rad ≤ CReal.ofRat D := by
        rw [show (2 : CReal) = CReal.ofRat 2 from rfl, ← CReal.ofRat_mul]
        exact (CReal.ofRat_le_iff _ _).mpr (by dsimp only [D]; grind)
      have hD2 : (2 : CReal) * CReal.ofRat bIm.rad ≤ CReal.ofRat D := by
        rw [show (2 : CReal) = CReal.ofRat 2 from rfl, ← CReal.ofRat_mul]
        exact (CReal.ofRat_le_iff _ _).mpr (by dsimp only [D]; grind)
      dsimp only [cInfDistLe]; exact ⟨by grind, by grind, by grind, by grind⟩
    | succ j ih =>
      intro n
      have h1 : iter (j + 1 + n) = g (iter (j + n)) := by
        have hidx : j + 1 + n = (j + n) + 1 := by omega
        rw [hidx]
      have h2 : iter (j + 1) = g (iter j) := rfl
      rw [h1, h2]
      have hc := hcontr (iter (j + n)) (iter j) (CReal.ofRat (D * q ^ j))
        (hiter_in (j + n)) (hiter_in j) (ih n)
      have heq : CReal.ofRat q * CReal.ofRat (D * q ^ j) = CReal.ofRat (D * q ^ (j + 1)) := by
        rw [← CReal.ofRat_mul, Rat.pow_succ]; congr 1; grind
      rwa [heq] at hc
  have hexIdx : ∀ n : Nat, ∃ k : Nat, D * q ^ k ≤ twoPowInv n := fun n =>
    rat_pow_lt_of_lt_one hq0 hq1 hD0 (twoPowInv_pos_aux n)
  let idx : Nat → Nat := fun n => Classical.choose (hexIdx n)
  have hidx : ∀ n : Nat, D * q ^ (idx n) ≤ twoPowInv n :=
    fun n => Classical.choose_spec (hexIdx n)
  have hsub_cauchy : ∀ m n : Nat,
      cInfDistLe (iter (idx m)) (iter (idx n)) (CReal.ofRat (twoPowInv m + twoPowInv n)) := by
    intro m n
    have hm := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux m))
    have hn := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))
    have haddM := CReal.ofRat_add (twoPowInv m) (twoPowInv n)
    rcases Nat.le_total (idx m) (idx n) with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hdist := hdist_iter (idx m) d; rw [← hd] at hdist
      have hbd := (CReal.ofRat_le_iff _ _).mpr (hidx m)
      dsimp only [cInfDistLe] at hdist ⊢; exact ⟨by grind, by grind, by grind, by grind⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hdist := hdist_iter (idx n) d; rw [← hd] at hdist
      have hbd := (CReal.ofRat_le_iff _ _).mpr (hidx n)
      dsimp only [cInfDistLe] at hdist ⊢; exact ⟨by grind, by grind, by grind, by grind⟩
  obtain ⟨L1, hL1⟩ := creal_cauchy_complete (fun n => (iter (idx n)).1) fun m n =>
    ⟨by have := (hsub_cauchy m n).1; rwa [CReal.ofRat_neg], (hsub_cauchy m n).2.1⟩
  obtain ⟨L2, hL2⟩ := creal_cauchy_complete (fun n => (iter (idx n)).2) fun m n =>
    ⟨by have := (hsub_cauchy m n).2.2.1; rwa [CReal.ofRat_neg], (hsub_cauchy m n).2.2.2⟩
  let z : CComplex := (L1, L2)
  have hz_in : box.contains z := by
    constructor
    · exact ⟨CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n => by
          have := (hiter_in (idx n)).1.1; have := (hL1 n).2; grind,
        CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n => by
          have := (hiter_in (idx n)).1.2; have := (hL1 n).1; rw [CReal.ofRat_neg] at this; grind⟩
    · exact ⟨CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n => by
          have := (hiter_in (idx n)).2.1; have := (hL2 n).2; grind,
        CReal.le_of_forall_add_twoPowInv (C := 4) (by decide) fun n => by
          have := (hiter_in (idx n)).2.2; have := (hL2 n).1; rw [CReal.ofRat_neg] at this; grind⟩
  refine ⟨z, hz_in, ?_⟩
  have hgz : ∀ n : Nat, cInfDistLe (g z) z (CReal.ofRat (10 * twoPowInv n)) := fun n => by
    have hz_n : cInfDistLe (iter (idx n)) z (CReal.ofRat (4 * twoPowInv n)) :=
      ⟨by have := (hL1 n).1; rwa [CReal.ofRat_neg] at this, (hL1 n).2,
       by have := (hL2 n).1; rwa [CReal.ofRat_neg] at this, (hL2 n).2⟩
    have hg_n := hcontr (iter (idx n)) z (CReal.ofRat (4 * twoPowInv n))
      (hiter_in (idx n)) hz_in hz_n
    have hstep := hdist_iter (idx n) 1
    have hidxn := (CReal.ofRat_le_iff _ _).mpr (hidx n)
    have hpos := (CReal.ofRat_le_iff 0 _).mpr (Rat.le_of_lt (twoPowInv_pos_aux n))
    have hq4 : CReal.ofRat q * CReal.ofRat (4 * twoPowInv n) ≤ CReal.ofRat (4 * twoPowInv n) := by
      rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr (by
        have h1 : 0 ≤ 4 * twoPowInv n := by have := Rat.le_of_lt (twoPowInv_pos_aux n); grind
        have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hq1) h1; rwa [Rat.one_mul] at this)
    have h10 : CReal.ofRat (10 * twoPowInv n) =
        CReal.ofRat (4 * twoPowInv n) + CReal.ofRat (4 * twoPowInv n) +
        CReal.ofRat (twoPowInv n) + CReal.ofRat (twoPowInv n) := by
      rw [← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
    change cInfDistLe (g (iter (idx n))) (iter (idx n)) _ at hstep
    dsimp only [cInfDistLe] at hz_n hg_n hstep ⊢
    rw [h10]
    exact ⟨by grind, by grind, by grind, by grind⟩
  apply Prod.ext
  · exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 10) (by decide) fun n => by
        have := (hgz n).2.1; grind)
      (CReal.le_of_forall_add_twoPowInv (C := 10) (by decide) fun n => by
        have := (hgz n).1; grind)
  · exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 10) (by decide) fun n => by
        have := (hgz n).2.2.2; grind)
      (CReal.le_of_forall_add_twoPowInv (C := 10) (by decide) fun n => by
        have := (hgz n).2.2.1; grind)

private theorem polyDivDiff_im_zero_of_real (P : FmpzPoly) {u v : CComplex}
    (hu : u.2 = 0) (hv : v.2 = 0) : (polyDivDiff P u v).2 = 0 := by
  have hpow_im : ∀ (w : CComplex), w.2 = 0 → ∀ t : Nat, (w ^ t).2 = 0 := by
    intro w hw2 t; induction t with
    | zero => rfl
    | succ n ihn => change w.1 * (w ^ n).2 + w.2 * (w ^ n).1 = 0; rw [hw2, ihn]; grind
  have haux : ∀ (Q : FmpzPoly) (k : Nat), (polyDivDiffAux k Q u v).2 = 0 := by
    intro Q; induction Q with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro k
      have hmono : (monoDivDiff k u v).2 = 0 := by
        unfold monoDivDiff; rw [cSum_snd]
        have hrz : ∀ n : Nat, rSum (fun j => (u ^ j * v ^ (k - 1 - j)).2) n = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ t iht =>
            simp only [rSum, iht]
            change 0 + ((u ^ t).1 * (v ^ (k - 1 - t)).2 + (u ^ t).2 * (v ^ (k - 1 - t)).1) = 0
            rw [hpow_im u hu t, hpow_im v hv (k - 1 - t)]; grind
        exact hrz k
      simp only [polyDivDiffAux]
      change (CReal.ofRat (c : Rat) * (monoDivDiff k u v).2 + 0 * (monoDivDiff k u v).1) +
        (polyDivDiffAux (k + 1) cs u v).2 = 0
      rw [hmono, ih (k + 1)]; grind
  cases P with | nil => rfl | cons _ cs => exact haux cs 1

private theorem creal_ne_zero_exists_rat_pos {x : CReal} (hne : x ≠ 0) :
    ∃ δ : Rat, 0 < δ ∧ (CReal.ofRat δ ≤ x ∨ CReal.ofRat δ ≤ -x) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x
  have hex : ∃ n : Nat, twoPowInv n + twoPowInv n < (u.approx n).abs := by
    apply Classical.byContradiction; intro hall; apply hne; rw [← hu]
    apply Quotient.sound; intro n
    change (u.approx n - 0).abs ≤ _
    rw [show u.approx n - 0 = u.approx n by grind]
    exact Rat.not_lt.mp fun h => hall ⟨n, h⟩
  obtain ⟨n, hn⟩ := hex
  let δ : Rat := (u.approx n).abs - (twoPowInv n + twoPowInv n)
  have hb : CReal.inBall x ⟨u.approx n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_aux n)⟩ := by
    rw [← hu]; exact CReal.inBall_of_approx u _ fun k => by rw [Rat.add_comm]; exact u.regular k n
  refine ⟨δ, by dsimp only [δ]; grind, ?_⟩
  by_cases hge : 0 ≤ u.approx n
  · left
    have h1 : δ ≤ u.approx n - twoPowInv n := by
      dsimp only [δ]; rw [Rat.abs_of_nonneg hge]; have := Rat.le_of_lt (twoPowInv_pos_aux n); grind
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) hb.1
  · right
    have habs : (u.approx n).abs = -u.approx n := by unfold Rat.abs; grind
    have h1 : δ ≤ -(u.approx n + twoPowInv n) := by
      dsimp only [δ]; rw [habs]; have := Rat.le_of_lt (twoPowInv_pos_aux n); grind
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr h1) (by have := hb.2; grind)

private theorem creal_lincomb_abs_le {q : Rat} {B a b x y : CReal} (hB : 0 ≤ B)
    (hpp : a + b ≤ CReal.ofRat q) (hpm : a - b ≤ CReal.ofRat q)
    (hmp : -a + b ≤ CReal.ofRat q) (hmm : -a - b ≤ CReal.ofRat q)
    (hxl : -B ≤ x) (hxu : x ≤ B) (hyl : -B ≤ y) (hyu : y ≤ B) :
    -(CReal.ofRat q * B) ≤ a * x + b * y ∧ a * x + b * y ≤ CReal.ofRat q * B := by
  rcases CReal.le_total 0 a with ha | ha <;> rcases CReal.le_total 0 b with hb | hb
  · have := CReal.mul_le_mul_of_nonneg_left hxl ha; have := CReal.mul_le_mul_of_nonneg_left hxu ha
    have := CReal.mul_le_mul_of_nonneg_left hyl hb; have := CReal.mul_le_mul_of_nonneg_left hyu hb
    have := CReal.mul_le_mul_of_nonneg_right hpp hB; exact ⟨by grind, by grind⟩
  · have hnb : 0 ≤ -b := by grind
    have := CReal.mul_le_mul_of_nonneg_left hxl ha; have := CReal.mul_le_mul_of_nonneg_left hxu ha
    have := CReal.mul_le_mul_of_nonneg_left hyl hnb; have := CReal.mul_le_mul_of_nonneg_left hyu hnb
    have := CReal.mul_le_mul_of_nonneg_right hpm hB; exact ⟨by grind, by grind⟩
  · have hna : 0 ≤ -a := by grind
    have := CReal.mul_le_mul_of_nonneg_left hxl hna; have := CReal.mul_le_mul_of_nonneg_left hxu hna
    have := CReal.mul_le_mul_of_nonneg_left hyl hb; have := CReal.mul_le_mul_of_nonneg_left hyu hb
    have := CReal.mul_le_mul_of_nonneg_right hmp hB; exact ⟨by grind, by grind⟩
  · have hna : 0 ≤ -a := by grind
    have hnb : 0 ≤ -b := by grind
    have := CReal.mul_le_mul_of_nonneg_left hxl hna; have := CReal.mul_le_mul_of_nonneg_left hxu hna
    have := CReal.mul_le_mul_of_nonneg_left hyl hnb; have := CReal.mul_le_mul_of_nonneg_left hyu hnb
    have := CReal.mul_le_mul_of_nonneg_right hmm hB; exact ⟨by grind, by grind⟩

private theorem cComplexDiv_im_zero_of_real {a b : CComplex} (ha : a.2 = 0) (hb : b.2 = 0) :
    (cComplexDiv a b).2 = 0 := by
  dsimp only [cComplexDiv, cComplexInv]
  change a.1 * ((-b.2) / (b.1 * b.1 + b.2 * b.2)) + a.2 * (b.1 / (b.1 * b.1 + b.2 * b.2)) = 0
  rw [ha, hb]; grind

/-- **Krawczyk Existence & Uniqueness Theorem (Zero Calculus, `<= std3`):**
certifies that when `qqbar_krawczyk_cert` succeeds (`0 ∉ w2`, `0 ∉ w6`, `w9 ⊆ w4`),
there exists a UNIQUE root `z*` of `P` in `w9` (and any root of `P` in `w4` lies in `w9` and equals
`z*`)! -/
theorem qqbar_krawczyk_exists_unique {P : FmpzPoly} {mRe mIm r : Rat} {isReal : Bool}
    {w1 w2 w3 w6 w7 w8 w9 : AcbVal}
    (hr : 0 < r) (hrealM : isReal = true → mIm = 0)
    (hw1 : w1.contains (evalZPolyComplex P (CReal.ofRat mRe, CReal.ofRat mIm)))
    (hw2 : w2.contains (evalZPolyComplex (zPolyDeriv P) (CReal.ofRat mRe, CReal.ofRat mIm)))
    (hw2_nz : ¬ w2.contains (0, 0))
    (hw3 : ∀ u v : CComplex, w1.contains u → w2.contains v → v ≠ (0, 0) →
      w3.contains (cComplexDiv u v)) :
    let let_w4 : AcbVal := (.ball ⟨mRe, r, Rat.le_of_lt hr⟩,
      if isReal then .ball (RatBall.point 0) else .ball ⟨mIm, r, Rat.le_of_lt hr⟩)
    let let_w5 : AcbVal := (.ball ⟨0, r, Rat.le_of_lt hr⟩,
      if isReal then .ball (RatBall.point 0) else .ball ⟨0, r, Rat.le_of_lt hr⟩)
    (∀ u : CComplex, let_w4.contains u →
      w6.contains (evalZPolyComplex (zPolyDeriv P) u)) →
    (¬ w6.contains (0, 0)) →
    (∀ d v δ : CComplex, w6.contains d → w2.contains v → v ≠ (0, 0) →
      let_w5.contains δ →
      w7.contains (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv d v)) δ)) →
    (∀ s : CComplex, w3.contains s →
      w8.contains (CComplex.cSub (CReal.ofRat mRe, CReal.ofRat mIm) s)) →
    (∀ a b : CComplex, w8.contains a → w7.contains b →
      (isReal = true → (CComplex.cAdd a b).2 = 0) → w9.contains (CComplex.cAdd a b)) →
    (∀ u : CComplex, w9.contains u → let_w4.contains u) →
    (∃ z : CComplex, w9.contains z ∧ evalZPolyComplex P z = (0, 0) ∧
      ∀ w : CComplex, w9.contains w → evalZPolyComplex P w = (0, 0) → w = z) ∧
    (∀ u : CComplex, let_w4.contains u → evalZPolyComplex P u = (0, 0) → w9.contains u) := by
  intro let_w4 let_w5 hw6 hw6_nz hw7 hw8 hw9 hsub
  let m : CComplex := (CReal.ofRat mRe, CReal.ofRat mIm)
  let pm : CComplex := evalZPolyComplex P m
  let dpm : CComplex := evalZPolyComplex (zPolyDeriv P) m
  have hdpm_ne : dpm ≠ (0, 0) := fun h0 => hw2_nz (h0 ▸ hw2)
  have hm_im : isReal = true → m.2 = 0 := fun hR => by dsimp only [m]; rw [hrealM hR]; rfl
  have hpm_im : isReal = true → pm.2 = 0 := fun hR => by
    dsimp only [pm, m]; rw [hrealM hR]
    change (evalZPolyComplex P (CComplex.ofReal (CReal.ofRat mRe))).2 = 0
    rw [evalZPolyComplex_ofReal]; rfl
  have hdpm_im : isReal = true → dpm.2 = 0 := fun hR => by
    dsimp only [dpm, m]; rw [hrealM hR]
    change (evalZPolyComplex (zPolyDeriv P) (CComplex.ofReal (CReal.ofRat mRe))).2 = 0
    rw [evalZPolyComplex_ofReal]; rfl
  have hw4_im : ∀ u : CComplex, isReal = true → let_w4.contains u → u.2 = 0 := fun u hR hu => by
    dsimp only [let_w4] at hu; simp only [hR, ↓reduceIte] at hu
    have hl := hu.2.1; have hr' := hu.2.2
    change CReal.ofRat (0 - 0) ≤ u.2 at hl; change u.2 ≤ CReal.ofRat (0 + 0) at hr'
    rw [CReal.ofRat_sub] at hl; rw [CReal.ofRat_add] at hr'
    exact CReal.le_antisymm (by grind) (by grind)
  have hm_in_w4 : let_w4.contains m := by
    dsimp only [let_w4, m]; refine ⟨⟨(CReal.ofRat_le_iff _ _).mpr (by grind),
      (CReal.ofRat_le_iff _ _).mpr (by grind)⟩, ?_⟩
    cases hR : isReal
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩
    · simp only [↓reduceIte, hrealM hR]; exact ArbVal.contains_point 0
  have huniq_w4 := qqbar_unique_root_of_any_deriv_encl hw6 hw6_nz
  let g : CComplex → CComplex := fun u => CComplex.cSub u (cComplexDiv (evalZPolyComplex P u) dpm)
  have hg_repr : ∀ u : CComplex,
      g u = CComplex.cAdd (CComplex.cSub m (cComplexDiv pm dpm))
        (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u m) dpm))
          (CComplex.cSub u m)) := fun u => by
    have hdd := evalZPolyComplex_sub_eq_mul_divDiff P u m
    dsimp only [g, pm, dpm]; rw [cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv]
    have hinv := CComplex.cInv_cMul_cancel hdpm_ne
    have hmul : evalZPolyComplex P u = pm + (u - m) * polyDivDiff P u m := by grind
    change u - evalZPolyComplex P u * CComplex.cInv dpm =
      (m - pm * CComplex.cInv dpm) + (1 - polyDivDiff P u m * CComplex.cInv dpm) * (u - m)
    rw [hmul]; grind
  have hg_in_w9 : ∀ u : CComplex, let_w4.contains u → w9.contains (g u) := fun u hu => by
    rw [hg_repr u]
    have hdiff_in : let_w5.contains (CComplex.cSub u m) := by
      dsimp only [let_w4, let_w5, m] at hu ⊢
      have h1l := hu.1.1; have h1u := hu.1.2
      rw [CReal.ofRat_sub] at h1l; rw [CReal.ofRat_add] at h1u
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change CReal.ofRat (0 - r) ≤ u.1 - CReal.ofRat mRe; rw [CReal.ofRat_sub]; grind
      · change u.1 - CReal.ofRat mRe ≤ CReal.ofRat (0 + r); rw [CReal.ofRat_add]; grind
      · cases hR : isReal
        · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hu ⊢
          have h2l := hu.2.1; have h2u := hu.2.2
          rw [CReal.ofRat_sub] at h2l; rw [CReal.ofRat_add] at h2u
          constructor
          · change CReal.ofRat (0 - r) ≤ u.2 - CReal.ofRat mIm; rw [CReal.ofRat_sub]; grind
          · change u.2 - CReal.ofRat mIm ≤ CReal.ofRat (0 + r); rw [CReal.ofRat_add]; grind
        · simp only [hR, ↓reduceIte] at hu ⊢
          have hu2 := hw4_im u hR (by dsimp only [let_w4]; simp only [hR, ↓reduceIte]; exact hu)
          change CReal.ofRat (0 - 0) ≤ u.2 - CReal.ofRat mIm ∧
            u.2 - CReal.ofRat mIm ≤ CReal.ofRat (0 + 0)
          rw [hu2, hrealM hR]
          exact ⟨by rw [CReal.ofRat_sub]; grind, by rw [CReal.ofRat_add]; grind⟩
    apply hw9 _ _ (hw8 _ (hw3 pm dpm hw1 hw2 hdpm_ne))
      (hw7 _ dpm _ (any_deriv_encl_contains_divDiff P hu hm_in_w4 hw6) hw2 hdpm_ne hdiff_in)
    intro hR; rw [← hg_repr u]; have hu2 := hw4_im u hR hu
    have hpu_im : (evalZPolyComplex P u).2 = 0 := by
      have huR : u = CComplex.ofReal u.1 := Prod.ext rfl hu2
      rw [huR, evalZPolyComplex_ofReal]; rfl
    have hd_im := cComplexDiv_im_zero_of_real hpu_im (hdpm_im hR)
    change u.2 - (cComplexDiv (evalZPolyComplex P u) dpm).2 = 0; rw [hu2, hd_im]; grind
  have hroot_in_w9 : ∀ u : CComplex, let_w4.contains u → evalZPolyComplex P u = (0, 0) →
      w9.contains u := fun u hu hp => by
    have hgu : g u = u := by
      dsimp only [g]; rw [hp, cComplexDiv_eq_cDiv]; change u - 0 * CComplex.cInv dpm = u; grind
    rw [← hgu]; exact hg_in_w9 u hu
  suffices hex : ∃ z : CComplex, w9.contains z ∧ evalZPolyComplex P z = (0, 0) by
    obtain ⟨z, hzw9, hzp⟩ := hex
    exact ⟨⟨z, hzw9, hzp, fun w hww9 hwp => huniq_w4 w z (hsub w hww9) (hsub z hzw9) hwp hzp⟩,
      hroot_in_w9⟩
  by_cases hpm0 : pm = (0, 0)
  · exact ⟨m, hroot_in_w9 m hm_in_w4 hpm0, hpm0⟩
  · let step : CComplex := cComplexDiv pm dpm
    have hstep_ne : step ≠ (0, 0) := fun h0 => by
      dsimp only [step] at h0; rw [cComplexDiv_eq_cDiv] at h0
      have hm := congrArg (fun t => CComplex.cMul t dpm) h0
      have hcan := CComplex.cInv_cMul_cancel hdpm_ne
      change CComplex.cInv dpm * dpm = (1 : CComplex) at hcan
      change (pm * CComplex.cInv dpm) * dpm = (0 : CComplex) * dpm at hm
      exact hpm0 (show pm = (0 : CComplex) by grind)
    have hstep_im : isReal = true → step.2 = 0 := fun hR =>
      cComplexDiv_im_zero_of_real (hpm_im hR) (hdpm_im hR)
    have hexDelta : ∃ δ : Rat, 0 < δ ∧
        (CReal.ofRat δ ≤ step.1 ∨ CReal.ofRat δ ≤ -step.1 ∨
         (isReal = false ∧ (CReal.ofRat δ ≤ step.2 ∨ CReal.ofRat δ ≤ -step.2))) := by
      by_cases hs1 : step.1 ≠ 0
      · obtain ⟨δ, hδp, h1 | h2⟩ := creal_ne_zero_exists_rat_pos hs1
        · exact ⟨δ, hδp, Or.inl h1⟩
        · exact ⟨δ, hδp, Or.inr (Or.inl h2)⟩
      · have hs1z : step.1 = 0 := Classical.not_not.mp hs1
        have hs2 : step.2 ≠ 0 := fun h2 => hstep_ne (Prod.ext hs1z h2)
        have hnotReal : isReal = false := by
          cases hR : isReal with | false => rfl | true => exact absurd (hstep_im hR) hs2
        obtain ⟨δ, hδp, h1 | h2⟩ := creal_ne_zero_exists_rat_pos hs2
        · exact ⟨δ, hδp, Or.inr (Or.inr ⟨hnotReal, Or.inl h1⟩)⟩
        · exact ⟨δ, hδp, Or.inr (Or.inr ⟨hnotReal, Or.inr h2⟩)⟩
    obtain ⟨δ, hδp, hδ_case⟩ := hexDelta
    have h_corner : ∀ (u v : CComplex) (s1 s2 : Rat), let_w4.contains u → let_w4.contains v →
        -r ≤ s1 → s1 ≤ r → (isReal = true → s2 = 0) → -r ≤ s2 → s2 ≤ r →
        let α := CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u v) dpm)
        let_w4.contains (CComplex.cAdd (CComplex.cSub m step)
          (CComplex.cMul α (CReal.ofRat s1, CReal.ofRat s2))) := by
      intro u v s1 s2 hu hv hs1l hs1u hs2R hs2l hs2u
      have hs_in : let_w5.contains (CReal.ofRat s1, CReal.ofRat s2) := by
        dsimp only [let_w5]; refine ⟨⟨(CReal.ofRat_le_iff _ _).mpr (by grind),
          (CReal.ofRat_le_iff _ _).mpr (by grind)⟩, ?_⟩
        cases hR : isReal
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(CReal.ofRat_le_iff _ _).mpr (by grind), (CReal.ofRat_le_iff _ _).mpr (by grind)⟩
        · simp only [↓reduceIte, hs2R hR]; exact ArbVal.contains_point 0
      apply hsub
      apply hw9 _ _ (hw8 step (hw3 pm dpm hw1 hw2 hdpm_ne))
        (hw7 (polyDivDiff P u v) dpm _ (any_deriv_encl_contains_divDiff P hu hv hw6) hw2
          hdpm_ne hs_in)
      intro hR
      have hα_im : (CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u v) dpm)).2 = 0 := by
        have hdd := polyDivDiff_im_zero_of_real P (hw4_im u hR hu) (hw4_im v hR hv)
        have hd := cComplexDiv_im_zero_of_real hdd (hdpm_im hR)
        change (0 : CReal) - _ = 0; rw [hd]; grind
      change (m.2 - step.2) + (_ * CReal.ofRat s2 + _ * CReal.ofRat s1) = 0
      rw [hm_im hR, hstep_im hR, hs2R hR, hα_im]; grind
    have hδ_le_r : δ ≤ r := by
      have h4 := h_corner m m 0 0 hm_in_w4 hm_in_w4 (by grind) (by grind) (fun _ => rfl)
        (by grind) (by grind)
      dsimp only at h4
      have heq0 : CComplex.cAdd (CComplex.cSub m step)
          (CComplex.cMul (CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P m m) dpm))
            (CReal.ofRat 0, CReal.ofRat 0)) = CComplex.cSub m step := by
        change (m - step) + _ * (0 : CComplex) = m - step; grind
      rw [heq0] at h4
      rcases hδ_case with h1 | h2 | ⟨hR, h3 | h4'⟩
      · have hl := h4.1.1; change CReal.ofRat (mRe - r) ≤ CReal.ofRat mRe - step.1 at hl
        rw [CReal.ofRat_sub] at hl; exact (CReal.ofRat_le_iff δ r).mp (by grind)
      · have hu' := h4.1.2; change CReal.ofRat mRe - step.1 ≤ CReal.ofRat (mRe + r) at hu'
        rw [CReal.ofRat_add] at hu'; exact (CReal.ofRat_le_iff δ r).mp (by grind)
      · dsimp only [let_w4] at h4; simp only [hR, Bool.false_eq_true, ↓reduceIte] at h4
        have hl := h4.2.1; change CReal.ofRat (mIm - r) ≤ CReal.ofRat mIm - step.2 at hl
        rw [CReal.ofRat_sub] at hl; exact (CReal.ofRat_le_iff δ r).mp (by grind)
      · dsimp only [let_w4] at h4; simp only [hR, Bool.false_eq_true, ↓reduceIte] at h4
        have hu' := h4.2.2; change CReal.ofRat mIm - step.2 ≤ CReal.ofRat (mIm + r) at hu'
        rw [CReal.ofRat_add] at hu'; exact (CReal.ofRat_le_iff δ r).mp (by grind)
    let q : Rat := 1 - δ / r
    have hq0 : 0 ≤ q := by
      dsimp only [q]; rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_right hδ_le_r (Rat.le_of_lt (Rat.inv_pos.mpr hr))
      rw [Rat.mul_inv_cancel r (Rat.ne_of_gt hr)] at hm; grind
    have hq1 : q < 1 := by
      dsimp only [q]; rw [Rat.div_def]; have := Rat.mul_pos hδp (Rat.inv_pos.mpr hr); grind
    have hq_mul_r : q * r = r - δ := by
      dsimp only [q]; rw [Rat.div_def]; have := Rat.ne_of_gt hr; grind
    let bRe : RatBall := ⟨mRe, r, Rat.le_of_lt hr⟩
    let bIm : RatBall := if isReal then RatBall.point 0 else ⟨mIm, r, Rat.le_of_lt hr⟩
    have hw4_eq : let_w4 = (ArbVal.ball bRe, ArbVal.ball bIm) := by
      dsimp only [let_w4, bRe, bIm]; cases isReal <;> rfl
    have hcontr : ∀ (u v : CComplex) (B : CReal),
        AcbVal.contains u (.ball bRe, .ball bIm) →
        AcbVal.contains v (.ball bRe, .ball bIm) →
        cInfDistLe u v B → cInfDistLe (g u) (g v) (CReal.ofRat q * B) := by
      intro u v B hu hv hB; rw [← hw4_eq] at hu hv
      let α : CComplex := CComplex.cSub (1, 0) (cComplexDiv (polyDivDiff P u v) dpm)
      have hdiff_g : g u - g v = α * (u - v) := by
        have hdd := evalZPolyComplex_sub_eq_mul_divDiff P u v
        dsimp only [g, α]; rw [cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv, cComplexDiv_eq_cDiv]
        change (u - evalZPolyComplex P u * CComplex.cInv dpm) -
            (v - evalZPolyComplex P v * CComplex.cInv dpm) =
          (1 - polyDivDiff P u v * CComplex.cInv dpm) * (u - v)
        grind
      have hα_bound : ∀ (e1 e2 : Int), (e1 = 1 ∨ e1 = -1) →
          (if isReal then e2 = 0 else e2 = 1 ∨ e2 = -1) →
          CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2 ≤ CReal.ofRat q := by
        intro e1 e2 he1 he2
        have hr_pos : (0 : CReal) < CReal.ofRat r := (CReal.ofRat_lt_iff 0 r).mpr hr
        suffices (CReal.ofRat (e1 : Rat) * α.1 + CReal.ofRat (e2 : Rat) * α.2) * CReal.ofRat r ≤
            CReal.ofRat (r - δ) by
          have hinv := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat r)).mpr hr_pos
          have hm := CReal.mul_le_mul_of_nonneg_right this hinv.1
          have hne : CReal.ofRat r ≠ 0 := hr_pos.2.symm
          have hqr : CReal.ofRat (r - δ) * (CReal.ofRat r)⁻¹ = CReal.ofRat q := by
            rw [← hq_mul_r, CReal.ofRat_mul]; grind
          rw [hqr] at hm; grind
        have he2_bd : ∀ s : Int, s = 1 ∨ s = -1 → -r ≤ (s : Rat) * r ∧ (s : Rat) * r ≤ r := by
          intro s hs; rcases hs with rfl | rfl <;> grind
        have he2_bd' : -r ≤ (e2 : Rat) * r ∧ (e2 : Rat) * r ≤ r := by
          cases hR : isReal <;> simp only [hR, ↓reduceIte] at he2
          · exact he2_bd e2 he2
          · rw [he2]; grind
        have he1_bd := he2_bd e1 he1
        rcases hδ_case with h1 | h2 | ⟨hR, h3 | h4'⟩
        · have hs := h_corner u v (-(e1 : Rat) * r) ((e2 : Rat) * r) hu hv
            (by grind) (by grind) (fun hR => by simp only [hR, ↓reduceIte] at he2; rw [he2]; grind)
            he2_bd'.1 he2_bd'.2
          have hlo := hs.1.1
          change CReal.ofRat (mRe - r) ≤ (CReal.ofRat mRe - step.1) +
            (α.1 * CReal.ofRat (-(e1 : Rat) * r) - α.2 * CReal.ofRat ((e2 : Rat) * r)) at hlo
          rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_neg, CReal.ofRat_mul] at hlo
          rw [CReal.ofRat_sub]; grind
        · have hs := h_corner u v ((e1 : Rat) * r) (-(e2 : Rat) * r) hu hv
            he1_bd.1 he1_bd.2 (fun hR => by simp only [hR, ↓reduceIte] at he2; rw [he2]; grind)
            (by grind) (by grind)
          have hhi := hs.1.2
          change (CReal.ofRat mRe - step.1) +
            (α.1 * CReal.ofRat ((e1 : Rat) * r) - α.2 * CReal.ofRat (-(e2 : Rat) * r)) ≤
            CReal.ofRat (mRe + r) at hhi
          rw [CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_neg] at hhi
          rw [CReal.ofRat_sub]; grind
        · have hs := h_corner u v (-(e2 : Rat) * r) (-(e1 : Rat) * r) hu hv
            (by grind) (by grind) (fun hc => by rw [hR] at hc; cases hc) (by grind) (by grind)
          dsimp only [let_w4] at hs; simp only [hR, Bool.false_eq_true, ↓reduceIte] at hs
          have hlo := hs.2.1
          change CReal.ofRat (mIm - r) ≤ (CReal.ofRat mIm - step.2) +
            (α.1 * CReal.ofRat (-(e1 : Rat) * r) + α.2 * CReal.ofRat (-(e2 : Rat) * r)) at hlo
          rw [CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_neg, CReal.ofRat_mul,
            CReal.ofRat_neg] at hlo
          rw [CReal.ofRat_sub]; grind
        · have hs := h_corner u v ((e2 : Rat) * r) ((e1 : Rat) * r) hu hv
            he2_bd'.1 he2_bd'.2 (fun hc => by rw [hR] at hc; cases hc) he1_bd.1 he1_bd.2
          dsimp only [let_w4] at hs; simp only [hR, Bool.false_eq_true, ↓reduceIte] at hs
          have hhi := hs.2.2
          change (CReal.ofRat mIm - step.2) +
            (α.1 * CReal.ofRat ((e1 : Rat) * r) + α.2 * CReal.ofRat ((e2 : Rat) * r)) ≤
            CReal.ofRat (mIm + r) at hhi
          rw [CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul] at hhi
          rw [CReal.ofRat_sub]; grind
      have hB_nn : 0 ≤ B := by dsimp only [cInfDistLe] at hB; grind
      dsimp only [cInfDistLe] at hB ⊢
      have hg1 : (g u).1 - (g v).1 = α.1 * (u.1 - v.1) + (-α.2) * (u.2 - v.2) := by
        have := congrArg Prod.fst hdiff_g
        change (g u).1 - (g v).1 = α.1 * (u.1 - v.1) - α.2 * (u.2 - v.2) at this; grind
      have hg2 : (g u).2 - (g v).2 = α.1 * (u.2 - v.2) + α.2 * (u.1 - v.1) := by
        have := congrArg Prod.snd hdiff_g
        change (g u).2 - (g v).2 = α.1 * (u.2 - v.2) + α.2 * (u.1 - v.1) at this; exact this
      have h1R : CReal.ofRat ((1 : Int) : Rat) = 1 := rfl
      have hm1R : CReal.ofRat ((-1 : Int) : Rat) = -1 := by
        rw [Rat.intCast_neg, Rat.intCast_one, CReal.ofRat_neg]; rfl
      have h0R : CReal.ofRat ((0 : Int) : Rat) = 0 := rfl
      have h1m : ∀ x : CReal, (1 : CReal) * x = x := CReal.one_mul
      have hm1m : ∀ x : CReal, (-1 : CReal) * x = -x := fun x => by grind only
      have h0m : ∀ x : CReal, (0 : CReal) * x = 0 := CReal.zero_mul
      have hadd0 : ∀ x : CReal, x + 0 = x := CReal.add_zero
      cases hR : isReal
      · have hpp := hα_bound 1 1 (Or.inl rfl) (by simp [hR])
        have hpm := hα_bound 1 (-1) (Or.inl rfl) (by simp [hR])
        have hmp := hα_bound (-1) 1 (Or.inr rfl) (by simp [hR])
        have hmm := hα_bound (-1) (-1) (Or.inr rfl) (by simp [hR])
        simp only [h1R, hm1R, h1m, hm1m] at hpp hpm hmp hmm
        have hpp' : α.1 - (-α.2) ≤ CReal.ofRat q := by grind only
        have hpm' : α.1 + (-α.2) ≤ CReal.ofRat q := hpm
        have hmp' : -α.1 - (-α.2) ≤ CReal.ofRat q := by grind only
        have hmm' : -α.1 + (-α.2) ≤ CReal.ofRat q := hmm
        have hre := creal_lincomb_abs_le hB_nn hpm' hpp' hmm' hmp'
          hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
        have hpm2 : α.1 - α.2 ≤ CReal.ofRat q := by grind only
        have hmm2 : -α.1 - α.2 ≤ CReal.ofRat q := by grind only
        have him := creal_lincomb_abs_le hB_nn hpp hpm2 hmp hmm2
          hB.2.2.1 hB.2.2.2 hB.1 hB.2.1
        rw [hg1, hg2]; exact ⟨hre.1, hre.2, him.1, him.2⟩
      · have hu2 := hw4_im u hR hu; have hv2 := hw4_im v hR hv
        have hp := hα_bound 1 0 (Or.inl rfl) (by simp [hR])
        have hm := hα_bound (-1) 0 (Or.inr rfl) (by simp [hR])
        simp only [h1R, hm1R, h0R, h1m, hm1m, h0m, hadd0] at hp hm
        have hα2 : α.2 = 0 := by
          have hdd := polyDivDiff_im_zero_of_real P hu2 hv2
          have hd := cComplexDiv_im_zero_of_real hdd (hdpm_im hR)
          dsimp only [α]; change (0 : CReal) - _ = 0; rw [hd, CReal.sub_zero]
        have hqB := CReal.mul_nonneg ((CReal.ofRat_le_iff 0 q).mpr hq0) hB_nn
        have hneg0 : ∀ x : CReal, 0 ≤ x → -x ≤ 0 := fun x hx => by
          clear hw1 hw2 hw2_nz hw3 hw6 hw6_nz hw7 hw8 hw9 hsub hg_repr hg_in_w9 hroot_in_w9
            h_corner hα_bound huniq_w4; grind
        have hre := creal_lincomb_abs_le (a := α.1) (b := 0) (x := u.1 - v.1) (y := 0) hB_nn
          (by rw [CReal.add_zero]; exact hp)
          (by rw [CReal.sub_zero]; exact hp)
          (by rw [CReal.add_zero]; exact hm)
          (by rw [CReal.sub_zero]; exact hm)
          hB.1 hB.2.1 (hneg0 B hB_nn) hB_nn
        rw [CReal.mul_zero, CReal.add_zero] at hre
        rw [hg1, hg2, hu2, hv2, hα2, CReal.sub_zero, CReal.mul_zero, CReal.mul_zero,
          CReal.zero_mul, CReal.add_zero, CReal.add_zero]
        exact ⟨hre.1, hre.2, hneg0 _ hqB, hqB⟩
    obtain ⟨z, hzw4, hgz⟩ := banach_fixed_point_box hq0 hq1
      (fun u hu => hw4_eq ▸ hsub (g u) (hg_in_w9 u (hw4_eq ▸ hu))) hcontr
    have hzp : evalZPolyComplex P z = (0, 0) := by
      dsimp only [g] at hgz
      have hdiv0 : cComplexDiv (evalZPolyComplex P z) dpm = (0, 0) := by
        change z - cComplexDiv (evalZPolyComplex P z) dpm = z at hgz
        change cComplexDiv (evalZPolyComplex P z) dpm = (0 : CComplex); grind
      rw [cComplexDiv_eq_cDiv] at hdiv0
      have hm := congrArg (fun t => CComplex.cMul t dpm) hdiv0
      have hcan := CComplex.cInv_cMul_cancel hdpm_ne
      change CComplex.cInv dpm * dpm = (1 : CComplex) at hcan
      change (evalZPolyComplex P z * CComplex.cInv dpm) * dpm = (0 : CComplex) * dpm at hm
      change evalZPolyComplex P z = (0 : CComplex); grind
    exact ⟨z, hroot_in_w9 z (hw4_eq ▸ hzw4) hzp, hzp⟩

/-- **Interval Newton Containment Step (`qqbar_interval_newton_step`).** -/
theorem qqbar_interval_newton_step {P : FmpzPoly} {w w2 w3 w4 w5 : AcbVal} {z0 m : CComplex}
    (hz : w.contains z0) (hm : w.contains m) (hroot : evalZPolyComplex P z0 = (0, 0))
    (hw2 : w2.contains (evalZPolyComplex P m))
    (hw3 : ∀ u : CComplex, w.contains u → w3.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hw3_nz : ¬ w3.contains (0, 0))
    (hw5 : ∀ u v : CComplex, w2.contains u → w3.contains v → v ≠ (0, 0) →
      w5.contains (cComplexDiv u v))
    (hw4 : ∀ s : CComplex, w5.contains s → w4.contains (CComplex.cSub m s)) :
    w4.contains z0 := by
  have hdd := evalZPolyComplex_sub_eq_mul_divDiff P m z0
  rw [hroot] at hdd
  have hd_in : w3.contains (polyDivDiff P m z0) := any_deriv_encl_contains_divDiff P hm hz hw3
  have hd_ne : polyDivDiff P m z0 ≠ (0, 0) := fun h0 => hw3_nz (h0 ▸ hd_in)
  have h4 := hw4 _ (hw5 _ _ hw2 hd_in hd_ne)
  have heq : CComplex.cSub m (cComplexDiv (evalZPolyComplex P m) (polyDivDiff P m z0)) = z0 := by
    rw [cComplexDiv_eq_cDiv]
    have hinv := CComplex.cInv_cMul_cancel hd_ne
    change CComplex.cInv (polyDivDiff P m z0) * polyDivDiff P m z0 = (1 : CComplex) at hinv
    change evalZPolyComplex P m - (0 : CComplex) = (m - z0) * polyDivDiff P m z0 at hdd
    have hpm : evalZPolyComplex P m = (m - z0) * polyDivDiff P m z0 := by grind
    change m - evalZPolyComplex P m * CComplex.cInv (polyDivDiff P m z0) = z0; rw [hpm]; grind
  rwa [heq] at h4

/-! ## 4. Layer 3–4 Linear, Realness, Squarefree Radical, Factor, & Equality Soundness -/

theorem evalZPolyComplex_linear_iff {c0 c1 : Int} (hc1 : c1 ≠ 0) (z : CComplex) :
    evalZPolyComplex [c0, c1] z = (0, 0) ↔
      z = (CReal.ofRat (-(c0 : Rat) / (c1 : Rat)), 0) := by
  have h1 : (c1 : Rat) ≠ 0 := fun h =>
    hc1 (Rat.intCast_inj.mp (show (c1 : Rat) = ((0 : Int) : Rat) from h))
  have h1C : CComplex.ofRat (c1 : Rat) ≠ (0, 0) := fun h0 =>
    h1 (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hmul : CComplex.ofRat (-(c0 : Rat) / (c1 : Rat)) * CComplex.ofRat (c1 : Rat) =
      -CComplex.ofRat (c0 : Rat) := by
    rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel h1, CComplex.ofRat_neg_grind]
  constructor
  · intro hev
    change CComplex.ofRat (c0 : Rat) + z * (CComplex.ofRat (c1 : Rat) + z * 0) =
      (0 : CComplex) at hev
    have hfac : CComplex.ofRat (c1 : Rat) * (z - CComplex.ofRat (-(c0 : Rat) / (c1 : Rat))) =
        (0 : CComplex) := by grind
    rcases CComplex.cMul_eq_zero_iff.mp hfac with hc | hz
    · exact absurd hc h1C
    · change z - CComplex.ofRat (-(c0 : Rat) / (c1 : Rat)) = (0 : CComplex) at hz
      exact show z = CComplex.ofRat (-(c0 : Rat) / (c1 : Rat)) by grind
  · intro hz; rw [hz]
    change CComplex.ofRat (c0 : Rat) +
      CComplex.ofRat (-(c0 : Rat) / (c1 : Rat)) * (CComplex.ofRat (c1 : Rat) + _ * 0) =
      (0 : CComplex)
    grind

theorem evalZPolyComplex_x2_plus_1_iff (z : CComplex) :
    evalZPolyComplex [1, 0, 1] z = (0, 0) ↔ z = (0, 1) ∨ z = (0, -1) := by
  have hev : evalZPolyComplex [1, 0, 1] z = CComplex.cMul (z - (0, 1)) (z - (0, -1)) := by
    have h0 : CComplex.ofRat ((0 : Int) : Rat) = (0 : CComplex) := rfl
    have h1 : CComplex.ofRat ((1 : Int) : Rat) = (1 : CComplex) := rfl
    change CComplex.ofRat ((1 : Int) : Rat) +
        z * (CComplex.ofRat ((0 : Int) : Rat) + z * (CComplex.ofRat ((1 : Int) : Rat) + z * 0)) =
      (z - (0, 1)) * (z - (0, -1))
    rw [h0, h1]
    have hsq : ((0, 1) : CComplex) * (0, -1) = (1 : CComplex) := by
      apply Prod.ext
      · change (0 : CReal) * 0 - 1 * (-1) = 1; grind
      · change (0 : CReal) * (-1) + 1 * 0 = 0; grind
    have hsum : ((0, 1) : CComplex) + (0, -1) = (0 : CComplex) := by
      apply Prod.ext
      · change (0 : CReal) + 0 = 0; grind
      · change (1 : CReal) + (-1) = 0; grind
    grind
  rw [hev, CComplex.cMul_eq_zero_iff]
  constructor
  · rintro (h | h)
    · left; change z - (0, 1) = (0 : CComplex) at h; grind
    · right; change z - (0, -1) = (0 : CComplex) at h; grind
  · rintro (rfl | rfl)
    · left; change ((0, 1) : CComplex) - (0, 1) = (0 : CComplex); grind
    · right; change ((0, -1) : CComplex) - (0, -1) = (0 : CComplex); grind

theorem evalZPolyComplex_x2_minus_n_pos_unique {n : Nat} {z : CComplex}
    (hre : (0 : CReal) < z.1) (him : z.2 = 0)
    (hroot : evalZPolyComplex [-(n : Int), 0, 1] z = (0, 0)) :
    z = (cSqrt (CReal.ofRat (n : Rat)), 0) := by
  have h0 : CComplex.ofRat ((0 : Int) : Rat) = (0 : CComplex) := rfl
  have h1 : CComplex.ofRat ((1 : Int) : Rat) = (1 : CComplex) := rfl
  change CComplex.ofRat ((-(n : Int) : Int) : Rat) +
      z * (CComplex.ofRat ((0 : Int) : Rat) + z * (CComplex.ofRat ((1 : Int) : Rat) + z * 0)) =
    (0 : CComplex) at hroot
  rw [h0, h1, Rat.intCast_neg, Rat.intCast_natCast, CComplex.ofRat_neg_grind] at hroot
  have hsqC : z * z = CComplex.ofRat (n : Rat) := by grind
  have hre_eq := congrArg Prod.fst hsqC
  change z.1 * z.1 - z.2 * z.2 = CReal.ofRat (n : Rat) at hre_eq
  rw [him] at hre_eq
  have hsq : z.1 * z.1 = CReal.ofRat (n : Rat) := by grind
  have hnn : (0 : CReal) ≤ CReal.ofRat (n : Rat) :=
    (CReal.ofRat_le_iff 0 (n : Rat)).mpr Rat.natCast_nonneg
  have hcsq := cSqrt_mul_self hnn
  have heq := CReal.eq_of_sq_eq hre.1 (cSqrt_nonneg _) (hsq.trans hcsq.symm)
  exact Prod.ext heq him

theorem qqbar_poly_cert_real_sound {P : FmpzPoly} {bRe bIm : RatBall} {imHi : Rat} {D : AcbVal}
    {z0 : CComplex}
    (hz : AcbVal.contains z0 (.ball bRe, .ball bIm))
    (hroot : evalZPolyComplex P z0 = (0, 0))
    (him : bIm.mid.abs + bIm.rad ≤ imHi) (him_nn : 0 ≤ imHi)
    (hD : ∀ u : CComplex, AcbVal.contains u (.ball bRe, .ball ⟨0, imHi, him_nn⟩) →
      D.contains (evalZPolyComplex (zPolyDeriv P) u))
    (hD0 : ¬ D.contains (0, 0)) : z0.2 = 0 := by
  let symBox : AcbVal := (ArbVal.ball bRe, ArbVal.ball ⟨0, imHi, him_nn⟩)
  have h1 : -imHi ≤ bIm.mid - bIm.rad := by unfold Rat.abs at him; split at him <;> grind
  have h2 : bIm.mid + bIm.rad ≤ imHi := by unfold Rat.abs at him; split at him <;> grind
  have hz_sym : symBox.contains z0 := ⟨hz.1,
    ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (by grind)) hz.2.1,
     CReal.le_trans hz.2.2 ((CReal.ofRat_le_iff _ _).mpr (by grind))⟩⟩
  have hconj_sym : symBox.contains (CComplex.cConj z0) :=
    ⟨hz.1, ⟨by have := hz_sym.2.2; change _ ≤ -z0.2; grind,
            by have := hz_sym.2.1; change -z0.2 ≤ _; grind⟩⟩
  have heq := qqbar_unique_root_of_any_deriv_encl hD hD0 z0 (CComplex.cConj z0)
    hz_sym hconj_sym hroot (qqbar_conj_poly hroot)
  have h2eq : z0.2 = -z0.2 := congrArg Prod.snd heq; grind

/-! ### Complex Formal Polynomial Derivative & Squarefree Radical Equivalence -/

private def cPolyAddRaw : List CComplex → List CComplex → List CComplex
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: cPolyAddRaw as bs

private def cPolyMulRaw : List CComplex → List CComplex → List CComplex
  | [], _ => []
  | a :: as, b => cPolyAddRaw (b.map (a * ·)) ((0, 0) :: cPolyMulRaw as b)

private def cPolyDerivAux (k : Nat) : List CComplex → List CComplex
  | [] => []
  | c :: cs => ((k : CComplex) * c) :: cPolyDerivAux (k + 1) cs

private def cPolyDeriv : List CComplex → List CComplex
  | [] => []
  | _ :: cs => cPolyDerivAux 1 cs

private def cPolyLinPow (r : CComplex) : Nat → List CComplex
  | 0 => [(1, 0)]
  | n + 1 => cPolyMulRaw [-r, (1, 0)] (cPolyLinPow r n)

private theorem evalComplexPoly_addRaw (a b : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyAddRaw a b) z = evalComplexPoly a z + evalComplexPoly b z := by
  induction a generalizing b with
  | nil => simp only [cPolyAddRaw]; change _ = (0 : CComplex) + _; grind
  | cons u us ih =>
    cases b with
    | nil => simp only [cPolyAddRaw]; change _ = _ + (0 : CComplex); grind
    | cons v vs =>
      simp only [cPolyAddRaw, evalComplexPoly]
      change (u + v) + z * evalComplexPoly (cPolyAddRaw us vs) z =
        (u + z * evalComplexPoly us z) + (v + z * evalComplexPoly vs z)
      rw [ih vs]; grind

private theorem evalComplexPoly_map_mul (c : CComplex) (p : List CComplex) (z : CComplex) :
    evalComplexPoly (p.map (c * ·)) z = c * evalComplexPoly p z := by
  induction p with
  | nil => change (0 : CComplex) = c * 0; grind
  | cons a as ih =>
    simp only [List.map_cons, evalComplexPoly]
    change c * a + z * evalComplexPoly (as.map (c * ·)) z = c * (a + z * evalComplexPoly as z)
    rw [ih]; grind

private theorem evalComplexPoly_mulRaw (a b : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyMulRaw a b) z = evalComplexPoly a z * evalComplexPoly b z := by
  induction a with
  | nil => change (0 : CComplex) = 0 * _; grind
  | cons u us ih =>
    simp only [cPolyMulRaw]; rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul]
    change u * evalComplexPoly b z + ((0 : CComplex) + z * evalComplexPoly (cPolyMulRaw us b) z) =
      (u + z * evalComplexPoly us z) * evalComplexPoly b z
    rw [ih]; grind

private theorem cPoly_lin_mul (r : CComplex) (q : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyMulRaw [-r, (1, 0)] q) z = (z - r) * evalComplexPoly q z := by
  rw [evalComplexPoly_mulRaw]; change (-r + z * ((1 : CComplex) + z * 0)) * _ = _; grind

private theorem evalComplexPoly_linPow (r : CComplex) (e : Nat) (z : CComplex) :
    evalComplexPoly (cPolyLinPow r e) z = (z - r) ^ e := by
  induction e with
  | zero => change (1 : CComplex) + z * 0 = 1; grind
  | succ j ih => simp only [cPolyLinPow]; rw [cPoly_lin_mul, ih]; rfl

private theorem cPolyDeriv_lin_mul (r : CComplex) (q : List CComplex) (z : CComplex) :
    evalComplexPoly (cPolyDeriv (cPolyMulRaw [-r, (1, 0)] q)) z =
      evalComplexPoly q z + (z - r) * evalComplexPoly (cPolyDeriv q) z := by
  have hadd : ∀ (k : Nat) (a b : List CComplex),
      evalComplexPoly (cPolyDerivAux k (cPolyAddRaw a b)) z =
        evalComplexPoly (cPolyDerivAux k a) z + evalComplexPoly (cPolyDerivAux k b) z := by
    intro k a; induction a generalizing k with
    | nil => intro b; simp only [cPolyAddRaw, cPolyDerivAux]; change _ = (0 : CComplex) + _; grind
    | cons u us ih =>
      intro b; cases b with
      | nil => simp only [cPolyAddRaw, cPolyDerivAux]; change _ = _ + (0 : CComplex); grind
      | cons v vs =>
        simp only [cPolyAddRaw, cPolyDerivAux, evalComplexPoly]
        change (k : CComplex) * (u + v) + z * evalComplexPoly (cPolyDerivAux (k + 1) _) z =
          ((k : CComplex) * u + z * evalComplexPoly (cPolyDerivAux (k + 1) us) z) +
          ((k : CComplex) * v + z * evalComplexPoly (cPolyDerivAux (k + 1) vs) z)
        rw [ih (k + 1) vs]; grind
  have hscale : ∀ (k : Nat) (c : CComplex) (p : List CComplex),
      evalComplexPoly (cPolyDerivAux k (p.map (c * ·))) z =
        c * evalComplexPoly (cPolyDerivAux k p) z := by
    intro k c p; induction p generalizing k with
    | nil => simp only [List.map_nil, cPolyDerivAux]; change (0 : CComplex) = c * 0; grind
    | cons a as ih =>
      simp only [List.map_cons, cPolyDerivAux, evalComplexPoly]
      change (k : CComplex) * (c * a) + z * evalComplexPoly (cPolyDerivAux (k + 1) _) z =
        c * ((k : CComplex) * a + z * evalComplexPoly (cPolyDerivAux (k + 1) as) z)
      rw [ih (k + 1)]; grind
  have hshift : ∀ (k : Nat) (p : List CComplex),
      evalComplexPoly (cPolyDerivAux (k + 1) p) z =
        evalComplexPoly p z + evalComplexPoly (cPolyDerivAux k p) z := by
    intro k p; induction p generalizing k with
    | nil => simp only [cPolyDerivAux]; change (0 : CComplex) = 0 + 0; grind
    | cons a as ih =>
      simp only [cPolyDerivAux, evalComplexPoly]
      have hc : ((k + 1 : Nat) : CComplex) = (1 : CComplex) + (k : CComplex) := by
        change CComplex.ofRat ((k + 1 : Nat) : Rat) = _
        rw [Rat.natCast_add, CComplex.ofRat_add_grind]; grind
      change ((k + 1 : Nat) : CComplex) * a + z * evalComplexPoly (cPolyDerivAux (k + 2) as) z =
        (a + z * evalComplexPoly as z) + ((k : CComplex) * a + z * evalComplexPoly _ z)
      rw [hc, ih (k + 1)]; grind
  cases q with
  | nil =>
    simp only [cPolyMulRaw, cPolyAddRaw, cPolyDeriv, cPolyDerivAux, List.map_nil, evalComplexPoly]
    change ((1 : Nat) : CComplex) * (0 : CComplex) + z * 0 = (0 : CComplex) + (z - r) * 0; grind
  | cons c cs =>
    have h1 : cPolyMulRaw [-r, (1, 0)] (c :: cs) =
        (-r * c + (0, 0)) :: cPolyAddRaw (cs.map (-r * ·))
          (cPolyAddRaw ((c :: cs).map ((1, 0) * ·)) [(0, 0)]) := by
      simp [cPolyMulRaw, cPolyAddRaw]
    have htrail : ∀ p : List CComplex,
        evalComplexPoly (cPolyDerivAux 1 (cPolyAddRaw p [(0, 0)])) z =
          evalComplexPoly (cPolyDerivAux 1 p) z := fun p => by
      rw [hadd 1 p [(0, 0)]]; simp only [cPolyDerivAux, evalComplexPoly]
      change _ + ((1 : CComplex) * (0 : CComplex) + z * 0) = _; grind
    rw [h1, cPolyDeriv, hadd 1, hscale 1, htrail, hscale 1]
    have hderiv0 : evalComplexPoly (cPolyDerivAux 0 (c :: cs)) z =
        z * evalComplexPoly (cPolyDeriv (c :: cs)) z := by
      simp only [cPolyDerivAux, cPolyDeriv, evalComplexPoly]
      change (0 : CComplex) * c + z * evalComplexPoly (cPolyDerivAux 1 cs) z = _; grind
    have hderivCs : evalComplexPoly (cPolyDerivAux 1 cs) z =
        evalComplexPoly (cPolyDeriv (c :: cs)) z := rfl
    rw [hderivCs, hshift 0 (c :: cs), hderiv0]
    change -r * evalComplexPoly (cPolyDeriv (c :: cs)) z +
      (1 : CComplex) *
        (evalComplexPoly (c :: cs) z + z * evalComplexPoly (cPolyDeriv (c :: cs)) z) =
      evalComplexPoly (c :: cs) z + (z - r) * evalComplexPoly (cPolyDeriv (c :: cs)) z
    grind

private theorem zPoly_eval_deriv_eq_cPolyDeriv (P : FmpzPoly) (z : CComplex) :
    evalZPolyComplex (zPolyDeriv P) z =
      evalComplexPoly (cPolyDeriv (P.map fun c : Int => CComplex.ofRat (c : Rat))) z := by
  cases P with
  | nil => rfl
  | cons _ cs =>
    simp only [zPolyDeriv, evalZPolyComplex_normalise, List.map_cons, cPolyDeriv]
    suffices ∀ k : Nat, evalZPolyComplex (zPolyDerivAux k cs) z =
        evalComplexPoly (cPolyDerivAux k (cs.map fun c : Int => CComplex.ofRat (c : Rat))) z from
      this 1
    induction cs with
    | nil => intro _; rfl
    | cons a as ih =>
      intro k; simp only [zPolyDerivAux, List.map_cons, cPolyDerivAux, evalZPolyComplex,
        evalComplexPoly]
      change CComplex.ofRat (((k : Int) * a : Int) : Rat) + z * evalZPolyComplex _ z =
        (k : CComplex) * CComplex.ofRat (a : Rat) + z * evalComplexPoly _ z
      rw [ih (k + 1), Rat.intCast_mul, Rat.intCast_natCast, CComplex.ofRat_mul_grind]; rfl

private theorem cPoly_eval_eq_of_poly_eq {a b : List CComplex}
    (h : ∀ z : CComplex, evalComplexPoly a z = evalComplexPoly b z) :
    ∀ z : CComplex, evalComplexPoly (cPolyDeriv a) z = evalComplexPoly (cPolyDeriv b) z := by
  have hsub : ∀ p : List CComplex, (∀ z : CComplex, evalComplexPoly p z = (0, 0)) →
      ∀ i, p.getD i (0, 0) = (0, 0) := by
    intro p; induction p with
    | nil => intro _ i; simp
    | cons c cs ih =>
      intro hall i
      have hc0 : c = (0, 0) := by
        have h0 := hall (0, 0)
        change c + (0 : CComplex) * _ = (0 : CComplex) at h0
        change c = (0 : CComplex); grind
      subst hc0
      cases i with
      | zero => rfl
      | succ j =>
        apply ih; intro z
        by_cases hz : z = (0, 0)
        · subst hz
          apply evalComplexPoly_zero_at_limit; intro n
          let t : CComplex := (0, 0) + (CReal.ofRat (twoPowInv n), 0)
          have hn := hall t
          have hne : t ≠ (0, 0) := fun h0 => Rat.ne_of_gt (twoPowInv_pos_aux n)
            (CReal.ofRat_inj.mp (by
              have := congrArg Prod.fst h0; change (0 : CReal) + _ = 0 at this; grind))
          change (0 : CComplex) + t * evalComplexPoly cs t = (0 : CComplex) at hn
          rcases CComplex.cMul_eq_zero_iff.mp (show t * evalComplexPoly cs t = (0 : CComplex) by
              grind) with h1 | h2
          · exact absurd h1 hne
          · exact h2
        · have hn := hall z; change (0 : CComplex) + z * evalComplexPoly cs z = 0 at hn
          rcases CComplex.cMul_eq_zero_iff.mp (show z * evalComplexPoly cs z = 0 by grind) with
            h1 | h2
          · exact absurd h1 hz
          · exact h2
  have hget : ∀ i, a.getD i (0, 0) = b.getD i (0, 0) := by
    let diff := cPolyAddRaw a (b.map ((-1 : CComplex) * ·))
    have hdiff0 : ∀ z, evalComplexPoly diff z = (0, 0) := fun z => by
      dsimp only [diff]; rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul, h z]
      change evalComplexPoly b z + (-1 : CComplex) * evalComplexPoly b z = (0 : CComplex); grind
    have hadd_getD : ∀ (u v : List CComplex) (i : Nat),
        (cPolyAddRaw u v).getD i (0, 0) = u.getD i (0, 0) + v.getD i (0, 0) := by
      intro u; induction u with
      | nil => intro v i; simp [cPolyAddRaw]; change _ = (0 : CComplex) + _; grind
      | cons x xs ih =>
        intro v i; cases v with
        | nil => simp [cPolyAddRaw]; change _ = _ + (0 : CComplex); grind
        | cons y ys => cases i with | zero => rfl | succ j => exact ih ys j
    have hmul_getD : ∀ (v : List CComplex) (i : Nat),
        (v.map ((-1 : CComplex) * ·)).getD i (0, 0) = -(v.getD i (0, 0)) := by
      intro v; induction v with
      | nil => intro _; simp; change (0 : CComplex) = -0; grind
      | cons y ys ih =>
        intro i; cases i with
        | zero => simp; change (-1 : CComplex) * y = -y; grind
        | succ j => exact ih j
    intro i; have hi := hsub diff hdiff0 i
    dsimp only [diff] at hi; rw [hadd_getD, hmul_getD] at hi
    change a.getD i (0, 0) + -(b.getD i (0, 0)) = (0 : CComplex) at hi; grind
  intro z
  have hderiv_eq : ∀ (k : Nat) (u v : List CComplex),
      (∀ i, u.getD i (0, 0) = v.getD i (0, 0)) →
      evalComplexPoly (cPolyDerivAux k u) z = evalComplexPoly (cPolyDerivAux k v) z := by
    intro k u; induction u generalizing k with
    | nil =>
      intro v hv; induction v generalizing k with
      | nil => rfl
      | cons y ys ihv =>
        have hy0 : y = (0, 0) := (hv 0).symm; subst hy0
        simp only [cPolyDerivAux, evalComplexPoly]
        have hrest := ihv (k + 1) (fun j => hv (j + 1))
        change (0 : CComplex) = (k : CComplex) * 0 + z * evalComplexPoly _ z
        rw [← hrest]; change (0 : CComplex) = (k : CComplex) * 0 + z * 0; grind
    | cons x xs ih =>
      intro v hv; cases v with
      | nil =>
        have hx0 : x = (0, 0) := hv 0; subst hx0
        simp only [cPolyDerivAux, evalComplexPoly]
        have hrest := ih (k + 1) [] (fun j => hv (j + 1))
        change (k : CComplex) * 0 + z * evalComplexPoly _ z = (0 : CComplex)
        rw [hrest]; change (k : CComplex) * 0 + z * 0 = (0 : CComplex); grind
      | cons y ys =>
        have hxy : x = y := hv 0; subst hxy
        simp only [cPolyDerivAux, evalComplexPoly]
        rw [ih (k + 1) ys (fun j => hv (j + 1))]
  cases a with
  | nil => cases b with | nil => rfl | cons _ bs => exact hderiv_eq 1 [] bs (fun j => hget (j + 1))
  | cons _ as =>
    cases b with
    | nil => exact hderiv_eq 1 as [] (fun j => hget (j + 1))
    | cons _ bs => exact hderiv_eq 1 as bs (fun j => hget (j + 1))

private theorem cPoly_factor_multiplicity :
    ∀ (n : Nat) (p : List CComplex) (r : CComplex),
      p.length ≤ n → (∃ z, evalComplexPoly p z ≠ (0, 0)) →
      ∃ (m : Nat) (q : List CComplex),
        evalComplexPoly q r ≠ (0, 0) ∧
        ∀ z : CComplex, evalComplexPoly p z = (z - r) ^ m * evalComplexPoly q z := by
  intro n; induction n with
  | zero =>
    intro p _ hlen ⟨z, hz⟩; cases p with | nil => exact absurd rfl hz | cons _ _ => simp at hlen
  | succ k ih =>
    intro p r hlen ⟨z0, hz0⟩
    by_cases hpr : evalComplexPoly p r = (0, 0)
    · have hplen : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hz0 | cons _ _ => simp
      let q1 := cRuffini p r
      have hq1_eval : ∀ z : CComplex, evalComplexPoly p z = (z - r) * evalComplexPoly q1 z :=
        fun z => by
          have h := cRuffini_eval p r z; rw [hpr] at h
          change _ = _ + (0 : CComplex) at h; grind
      have hq1_nz : evalComplexPoly q1 z0 ≠ (0, 0) := fun h0 => by
        apply hz0; rw [hq1_eval z0, h0]; grind
      obtain ⟨m, q, hqr, hqeq⟩ := ih q1 r (by dsimp only [q1]; rw [cRuffini_length]; omega)
        ⟨z0, hq1_nz⟩
      refine ⟨m + 1, q, hqr, fun z => ?_⟩
      rw [hq1_eval z, hqeq z]
      change (z - r) * ((z - r) ^ m * evalComplexPoly q z) =
        ((z - r) * (z - r) ^ m) * evalComplexPoly q z
      grind
    · exact ⟨0, p, hpr, fun z => by change _ = (1 : CComplex) * _; grind⟩

private theorem cPoly_pow_lin_deriv (m : Nat) (r : CComplex) (q : List CComplex) :
    ∃ p : List CComplex,
      (∀ z : CComplex, evalComplexPoly p z = (z - r) ^ m * evalComplexPoly q z) ∧
      (∀ z : CComplex, evalComplexPoly (cPolyDeriv p) z =
        if m = 0 then evalComplexPoly (cPolyDeriv q) z
        else (m : CComplex) * (z - r) ^ (m - 1) * evalComplexPoly q z +
          (z - r) ^ m * evalComplexPoly (cPolyDeriv q) z) := by
  induction m with
  | zero => exact ⟨q, fun _ => by change _ = (1 : CComplex) * _; grind, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨pk, hpk, hdk⟩ := ih
    refine ⟨cPolyMulRaw [-r, (1, 0)] pk, fun z => ?_, fun z => ?_⟩
    · rw [cPoly_lin_mul, hpk z]
      change (z - r) * ((z - r) ^ k * evalComplexPoly q z) =
        ((z - r) * (z - r) ^ k) * evalComplexPoly q z
      grind
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [cPolyDeriv_lin_mul, hpk z, hdk z]
      cases k with
      | zero =>
        simp only [↓reduceIte]
        change (1 : CComplex) * evalComplexPoly q z + (z - r) * evalComplexPoly (cPolyDeriv q) z =
          ((1 : Nat) : CComplex) * 1 * evalComplexPoly q z +
            ((z - r) * 1) * evalComplexPoly (cPolyDeriv q) z
        grind
      | succ j =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hcast : ((j + 2 : Nat) : CComplex) = ((j + 1 : Nat) : CComplex) + 1 := by
          change CComplex.ofRat ((j + 2 : Nat) : Rat) = CComplex.ofRat ((j + 1 : Nat) : Rat) + 1
          rw [show j + 2 = (j + 1) + 1 by omega, Rat.natCast_add, CComplex.ofRat_add_grind]; rfl
        have h1 : (z - r) ^ (j + 1) = (z - r) * (z - r) ^ j := rfl
        have h2 : (z - r) ^ (j + 2) = (z - r) * (z - r) ^ (j + 1) := rfl
        rw [hcast, h2, h1]; grind

private theorem cPoly_eval_nonzero_of_zPoly_ne_nil {P : FmpzPoly}
    (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    ∃ z : CComplex, evalZPolyComplex P z ≠ (0, 0) := by
  apply Classical.byContradiction; intro hall
  have hzero : ∀ z : CComplex, evalZPolyComplex P z = evalZPolyComplex [] z := fun z =>
    Classical.not_not.mp fun hne0 => hall ⟨z, hne0⟩
  have heq := zPolyNormalise_eq_of_eval_complex hzero
  rw [← hnorm] at heq; exact hne heq

private theorem cComplex_pow_ne_zero {w : CComplex} (hw : w ≠ (0, 0)) (e : Nat) :
    w ^ e ≠ (0, 0) := by
  induction e with
  | zero => exact CComplex.zero_ne_one.symm
  | succ j ih =>
    intro h0; change w * w ^ j = 0 at h0
    rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
    · exact hw h1
    · exact ih h2

/-- **Squarefree Radical Root Equivalence (`zPoly_sqfree_rad_root_iff`):**
if `P ≠ []` is normalized, `G = gcd(P, P')`, and `Rad * G = P`, then `Rad` and `P` have the
EXACT same complex roots! -/
theorem zPoly_sqfree_rad_root_iff {P G Rad : FmpzPoly}
    (hPnorm : zPolyIsNormal P) (hPne : P ≠ [])
    (hG : zPolyIsGcd G P (zPolyDeriv P))
    (hdiv : zPolyMul Rad G = P) (z : CComplex) :
    evalZPolyComplex Rad z = (0, 0) ↔ evalZPolyComplex P z = (0, 0) := by
  constructor
  · intro hRad; have := evalZPolyComplex_mul Rad G z; rw [hdiv, hRad] at this
    change evalZPolyComplex P z = (0 : CComplex) * _ at this
    change evalZPolyComplex P z = (0 : CComplex); grind
  · intro hPz
    have hGne : G ≠ [] := fun h0 => by rw [h0, zPolyMul_zero] at hdiv; exact hPne hdiv.symm
    let pC := P.map fun c : Int => CComplex.ofRat (c : Rat)
    let gC := G.map fun c : Int => CComplex.ofRat (c : Rat)
    obtain ⟨m, q, hqz, hpeq⟩ := cPoly_factor_multiplicity pC.length pC z (Nat.le_refl _)
      (cPoly_eval_nonzero_of_zPoly_ne_nil hPnorm hPne)
    have hm_pos : 1 ≤ m := by
      cases m with
      | zero =>
        have h0 := hpeq z; change evalZPolyComplex P z = (1 : CComplex) * evalComplexPoly q z at h0
        rw [hPz] at h0; change (0 : CComplex) = (1 : CComplex) * evalComplexPoly q z at h0
        exact absurd (show evalComplexPoly q z = (0 : CComplex) by grind) hqz
      | succ _ => omega
    obtain ⟨k, h, hhz, hgeq⟩ := cPoly_factor_multiplicity gC.length gC z (Nat.le_refl _)
      (cPoly_eval_nonzero_of_zPoly_ne_nil hG.1 hGne)
    have hkm : k < m := by
      apply Classical.byContradiction; intro hge
      obtain ⟨p', hp'eq, hp'deriv⟩ := cPoly_pow_lin_deriv m z q
      obtain ⟨Q, hQ⟩ := hG.2.2.2.1
      have hdiv_eval : ∀ w : CComplex,
          (m : CComplex) * (w - z) ^ (m - 1) * evalComplexPoly q w +
            (w - z) ^ m * evalComplexPoly (cPolyDeriv q) w =
          (w - z) ^ k * (evalZPolyComplex Q w * evalComplexPoly h w) := fun w => by
        have h1 : evalZPolyComplex (zPolyDeriv P) w = evalComplexPoly (cPolyDeriv p') w := by
          rw [zPoly_eval_deriv_eq_cPolyDeriv]
          exact cPoly_eval_eq_of_poly_eq (fun u => (hpeq u).trans (hp'eq u).symm) w
        rw [hp'deriv w] at h1
        have hm0 : m ≠ 0 := by omega
        simp only [hm0, ↓reduceIte] at h1
        have h2 := congrArg (fun poly => evalZPolyComplex poly w) hQ
        rw [evalZPolyComplex_normalise, evalZPolyComplex_mul] at h2
        have h3 : evalZPolyComplex G w = (w - z) ^ k * evalComplexPoly h w := hgeq w
        rw [h3] at h2; rw [← h1, h2]; grind
      let lhsP := cPolyAddRaw (q.map ((m : CComplex) * ·))
        (cPolyMulRaw [-z, (1, 0)] (cPolyDeriv q))
      let rhsP := cPolyMulRaw [-z, (1, 0)]
        (cPolyMulRaw (cPolyLinPow z (k - m))
          (cPolyMulRaw (Q.map fun c : Int => CComplex.ofRat (c : Rat)) h))
      let diffP := cPolyAddRaw lhsP (rhsP.map ((-1 : CComplex) * ·))
      have hdiff_z : evalComplexPoly diffP z = (0, 0) := by
        apply evalComplexPoly_zero_at_limit; intro n
        let t : CComplex := (CReal.ofRat (twoPowInv n), 0)
        have htnz : t ≠ (0, 0) := fun h0 =>
          Rat.ne_of_gt (twoPowInv_pos_aux n) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
        have hstep := hdiv_eval (z + t)
        have hsub : z + t - z = t := by grind
        rw [hsub] at hstep
        have hm_pow : t ^ m = t ^ (m - 1) * t := by
          conv => lhs; rw [show m = (m - 1) + 1 by omega]
          change t * t ^ (m - 1) = _; grind
        have hk_pow : t ^ k = t ^ (m - 1) * (t * t ^ (k - m)) := by
          have h1 := CComplex.cPow_add t (m - 1) ((k - m) + 1)
          rw [show (m - 1) + ((k - m) + 1) = k by omega] at h1; exact h1
        rw [hm_pow, hk_pow] at hstep
        have hfac : t ^ (m - 1) * (((m : CComplex) * evalComplexPoly q (z + t) +
            t * evalComplexPoly (cPolyDeriv q) (z + t)) -
            t * (t ^ (k - m) * (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t)))) =
            (0 : CComplex) := by grind
        have hcancel : (m : CComplex) * evalComplexPoly q (z + t) +
            t * evalComplexPoly (cPolyDeriv q) (z + t) =
            t * (t ^ (k - m) * (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t))) := by
          rcases CComplex.cMul_eq_zero_iff.mp hfac with h1 | h2
          · exact absurd h1 (cComplex_pow_ne_zero htnz (m - 1))
          · change _ - _ = (0 : CComplex) at h2; grind
        dsimp only [diffP, lhsP, rhsP]
        rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul, evalComplexPoly_addRaw,
          evalComplexPoly_map_mul, cPoly_lin_mul, cPoly_lin_mul, evalComplexPoly_mulRaw,
          evalComplexPoly_linPow, evalComplexPoly_mulRaw]
        change ((m : CComplex) * evalComplexPoly q (z + t) +
            (z + t - z) * evalComplexPoly (cPolyDeriv q) (z + t)) +
          (-1 : CComplex) * ((z + t - z) * ((z + t - z) ^ (k - m) *
            (evalZPolyComplex Q (z + t) * evalComplexPoly h (z + t)))) = (0 : CComplex)
        rw [hsub, hcancel]; grind
      dsimp only [diffP, lhsP, rhsP] at hdiff_z
      rw [evalComplexPoly_addRaw, evalComplexPoly_map_mul, evalComplexPoly_addRaw,
        evalComplexPoly_map_mul, cPoly_lin_mul, cPoly_lin_mul] at hdiff_z
      have hm_qz : (m : CComplex) * evalComplexPoly q z = (0, 0) := by
        change ((m : CComplex) * evalComplexPoly q z + (z - z) * _) +
          (-1 : CComplex) * ((z - z) * _) = (0 : CComplex) at hdiff_z
        change (m : CComplex) * evalComplexPoly q z = (0 : CComplex); grind
      have hmC_ne : (m : CComplex) ≠ (0, 0) := fun h0 =>
        Rat.ne_of_gt (Rat.natCast_pos.mpr hm_pos) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
      rcases CComplex.cMul_eq_zero_iff.mp hm_qz with h1 | h2
      · exact absurd h1 hmC_ne
      · exact absurd h2 hqz
    let rC := Rad.map fun c : Int => CComplex.ofRat (c : Rat)
    let diffP := cPolyAddRaw (cPolyMulRaw rC h)
      ((cPolyMulRaw (cPolyLinPow z (m - k)) q).map ((-1 : CComplex) * ·))
    have hdiff_z : evalComplexPoly diffP z = (0, 0) := by
      apply evalComplexPoly_zero_at_limit; intro n
      let t : CComplex := (CReal.ofRat (twoPowInv n), 0)
      have htnz : t ≠ (0, 0) := fun h0 =>
        Rat.ne_of_gt (twoPowInv_pos_aux n) (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
      have hstep : t ^ m * evalComplexPoly q (z + t) =
          evalZPolyComplex Rad (z + t) * (t ^ k * evalComplexPoly h (z + t)) := by
        have h1 := evalZPolyComplex_mul Rad G (z + t); rw [hdiv] at h1
        have h2 := hpeq (z + t); have h3 := hgeq (z + t)
        have hsub : z + t - z = t := by grind
        rw [hsub] at h2 h3
        change evalZPolyComplex P (z + t) = _ at h2; change evalZPolyComplex G (z + t) = _ at h3
        rw [← h2, ← h3, h1]
      have hmk_pow : t ^ m = t ^ k * t ^ (m - k) := by
        have h1 := CComplex.cPow_add t k (m - k); rw [show k + (m - k) = m by omega] at h1; exact h1
      rw [hmk_pow] at hstep
      have hfac : t ^ k * (t ^ (m - k) * evalComplexPoly q (z + t) -
          evalZPolyComplex Rad (z + t) * evalComplexPoly h (z + t)) = (0 : CComplex) := by grind
      have heq0 : evalZPolyComplex Rad (z + t) * evalComplexPoly h (z + t) =
          t ^ (m - k) * evalComplexPoly q (z + t) := by
        rcases CComplex.cMul_eq_zero_iff.mp hfac with h1 | h2
        · exact absurd h1 (cComplex_pow_ne_zero htnz k)
        · change _ - _ = (0 : CComplex) at h2; grind
      dsimp only [diffP]
      rw [evalComplexPoly_addRaw, evalComplexPoly_mulRaw, evalComplexPoly_map_mul,
        evalComplexPoly_mulRaw, evalComplexPoly_linPow]
      have hsub : z + t - z = t := by grind
      change evalZPolyComplex Rad (z + t) * evalComplexPoly h (z + t) +
        (-1 : CComplex) * ((z + t - z) ^ (m - k) * evalComplexPoly q (z + t)) = (0 : CComplex)
      rw [hsub, heq0]; grind
    dsimp only [diffP] at hdiff_z
    rw [evalComplexPoly_addRaw, evalComplexPoly_mulRaw, evalComplexPoly_map_mul,
      evalComplexPoly_mulRaw, evalComplexPoly_linPow] at hdiff_z
    have h0pow : (z - z) ^ (m - k) = (0, 0) := by
      rw [show m - k = (m - k - 1) + 1 by omega]
      change (z - z) * (z - z) ^ (m - k - 1) = (0 : CComplex); grind
    rw [h0pow] at hdiff_z
    have hrh : evalZPolyComplex Rad z * evalComplexPoly h z = (0, 0) := by
      change evalZPolyComplex Rad z * evalComplexPoly h z +
        (-1 : CComplex) * ((0 : CComplex) * _) = (0 : CComplex) at hdiff_z
      change evalZPolyComplex Rad z * evalComplexPoly h z = (0 : CComplex); grind
    rcases CComplex.cMul_eq_zero_iff.mp hrh with h1 | h2
    · exact h1
    · exact absurd h2 hhz

theorem qqbar_verify_factor_div_sound {P Cof Fac : FmpzPoly} {enc ev : AcbVal} {z0 : CComplex}
    (hdiv : zPolyMul Cof Fac = P) (hFacNe : Fac ≠ [])
    (hroot : evalZPolyComplex P z0 = (0, 0)) (hz : enc.contains z0)
    (hev : ∀ w : CComplex, enc.contains w → ev.contains (evalZPolyComplex Cof w))
    (hev0 : ¬ ev.contains (0, 0))
    (huniq : ∀ w : CComplex, enc.contains w → evalZPolyComplex P w = (0, 0) → w = z0) :
    Fac ≠ [] ∧ evalZPolyComplex Fac z0 = (0, 0) ∧
    (∀ w : CComplex, enc.contains w → evalZPolyComplex Fac w = (0, 0) → w = z0) := by
  have hmul : ∀ w : CComplex, evalZPolyComplex Cof w * evalZPolyComplex Fac w =
      evalZPolyComplex P w := fun w => by rw [← evalZPolyComplex_mul, hdiv]
  have hcof_nz : evalZPolyComplex Cof z0 ≠ (0, 0) := fun h0 => hev0 (h0 ▸ hev z0 hz)
  have hfac_z0 : evalZPolyComplex Fac z0 = (0, 0) := by
    have h0 := hmul z0; rw [hroot] at h0
    rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
    · exact absurd h1 hcof_nz
    · exact h2
  refine ⟨hFacNe, hfac_z0, fun w hw hfw => ?_⟩
  apply huniq w hw; rw [← hmul w, hfw]; change _ * (0 : CComplex) = 0; grind

/-- Generalized `qqbar_equal` soundness supporting any sound Horner derivative enclosure `D`
and the constant-quotient (`qx.length ≤ 1` / `qy.length ≤ 1`) fast branches! -/
theorem qqbar_equal_general_sound {Px Py G Qx Qy : FmpzPoly} {bx by_ hull D : AcbVal}
    {zx zy : CComplex}
    (hPxNe : Px ≠ []) (hPyNe : Py ≠ [])
    (hQx : zPolyMul Qx G = Px) (hQy : zPolyMul Qy G = Py)
    (hrootx : evalZPolyComplex Px zx = (0, 0)) (hrooty : evalZPolyComplex Py zy = (0, 0))
    (hx : bx.contains zx) (hy : by_.contains zy)
    (hxOk : Qx.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, bx.contains w → ev.contains (evalZPolyComplex Qx w)) ∧
      ¬ ev.contains (0, 0))
    (hyOk : Qy.length ≤ 1 ∨ ∃ ev : AcbVal,
      (∀ w : CComplex, by_.contains w → ev.contains (evalZPolyComplex Qy w)) ∧
      ¬ ev.contains (0, 0))
    (hQxNorm : zPolyIsNormal Qx) (hQyNorm : zPolyIsNormal Qy)
    (hsubx : ∀ w : CComplex, bx.contains w → hull.contains w)
    (hsuby : ∀ w : CComplex, by_.contains w → hull.contains w)
    (hD : ∀ u : CComplex, hull.contains u → D.contains (evalZPolyComplex (zPolyDeriv G) u))
    (hD0 : ¬ D.contains (0, 0)) :
    zx = zy := by
  have hconst_nz : ∀ (Q P : FmpzPoly) (z : CComplex), zPolyIsNormal Q → Q.length ≤ 1 →
      zPolyMul Q G = P → P ≠ [] → evalZPolyComplex Q z ≠ (0, 0) := by
    intro Q P z hQn hQl hQG hPne
    cases Q with
    | nil => rw [zPolyZero_mul] at hQG; exact absurd hQG.symm hPne
    | cons c cs =>
      cases cs with
      | cons _ _ => simp at hQl
      | nil =>
        have hc_ne : c ≠ 0 := by
          have := zPolyIsNormal_last_ne_zero hQn (by simp); simpa using this
        intro h0; change CComplex.ofRat (c : Rat) + z * 0 = (0, 0) at h0
        have h1 := congrArg Prod.fst h0
        change CReal.ofRat (c : Rat) + (z.1 * 0 - z.2 * 0) = CReal.ofRat 0 at h1
        exact hc_ne (Rat.intCast_inj.mp (show (c : Rat) = ((0 : Int) : Rat) from
          CReal.ofRat_inj.mp (by grind)))
  have hgx : evalZPolyComplex G zx = (0, 0) := by
    have hmul := evalZPolyComplex_mul Qx G zx; rw [hQx, hrootx] at hmul
    rcases CComplex.cMul_eq_zero_iff.mp hmul.symm with hq0 | hg0
    · rcases hxOk with hlen | ⟨ev, hev, hev0⟩
      · exact absurd hq0 (hconst_nz Qx Px zx hQxNorm hlen hQx hPxNe)
      · exact absurd (hq0 ▸ hev zx hx) hev0
    · exact hg0
  have hgy : evalZPolyComplex G zy = (0, 0) := by
    have hmul := evalZPolyComplex_mul Qy G zy; rw [hQy, hrooty] at hmul
    rcases CComplex.cMul_eq_zero_iff.mp hmul.symm with hq0 | hg0
    · rcases hyOk with hlen | ⟨ev, hev, hev0⟩
      · exact absurd hq0 (hconst_nz Qy Py zy hQyNorm hlen hQy hPyNe)
      · exact absurd (hq0 ▸ hev zy hy) hev0
    · exact hg0
  exact qqbar_unique_root_of_any_deriv_encl hD hD0 zx zy (hsubx zx hx) (hsuby zy hy) hgx hgy

/-! ## 5. Layer 5–7 Roots of Unity, Scaling, Composed Ops, & Derived Arithmetic -/

/-- Minimal trigonometric identities over `Ref/Real.lean` required for `qqbar_root_of_unity`
(`qr ∉ {1, 2, 4}`), matching `AcbMath.RealTransLaws` cleanly (`0` `sorry`). -/
structure QqbarTrigLaws : Prop where
  cPi_pos : (0 : CReal) < cPi
  cExp_zero : cExp 0 = 1
  cSin_zero : cSin 0 = 0
  cCos_zero : cCos 0 = 1
  cSin_cCos_add : ∀ x y : CReal,
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y
  cSin_cCos_half_pi : cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0
  cCos_ne_one_of_pos_lt_two_pi : ∀ θ : CReal, (0 : CReal) < θ → θ < CReal.ofRat 2 * cPi →
    cCos θ ≠ 1

theorem cComplexExp_imag_pow (hT : QqbarTrigLaws) (θ : CReal) (n : Nat) :
    (cComplexExp (0, θ)) ^ n = cComplexExp (0, (n : CReal) * θ) := by
  induction n with
  | zero =>
    unfold cComplexExp; dsimp only
    have h0 : ((0 : Nat) : CReal) * θ = 0 := by change CReal.ofRat 0 * θ = 0; grind
    rw [h0, hT.cExp_zero, hT.cCos_zero, hT.cSin_zero]
    apply Prod.ext
    · change (1 : CReal) = 1 * 1; grind
    · change (0 : CReal) = 1 * 0; grind
  | succ k ih =>
    change CComplex.cMul (cComplexExp (0, θ)) ((cComplexExp (0, θ)) ^ k) = _
    rw [ih]; unfold cComplexExp; dsimp only; rw [hT.cExp_zero]
    have hadd := hT.cSin_cCos_add θ ((k : CReal) * θ)
    have harg : ((k + 1 : Nat) : CReal) * θ = θ + (k : CReal) * θ := by
      change CReal.ofRat ((k + 1 : Nat) : Rat) * θ = _; rw [Rat.natCast_add]; grind
    rw [harg, hadd.1, hadd.2]; apply Prod.ext <;> dsimp only [CComplex.cMul] <;> grind

theorem cSin_cCos_two_pi_nat (hT : QqbarTrigLaws) (k : Nat) :
    cSin ((k : CReal) * (CReal.ofRat 2 * cPi)) = 0 ∧
    cCos ((k : CReal) * (CReal.ofRat 2 * cPi)) = 1 := by
  have hpi : cSin cPi = 0 ∧ cCos cPi = -1 := by
    have h := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
    rw [show CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi by grind,
      hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2] at h
    exact ⟨by grind, by grind⟩
  have h2pi : cSin (CReal.ofRat 2 * cPi) = 0 ∧ cCos (CReal.ofRat 2 * cPi) = 1 := by
    have h := hT.cSin_cCos_add cPi cPi
    rw [show cPi + cPi = CReal.ofRat 2 * cPi by grind, hpi.1, hpi.2] at h
    exact ⟨by grind, by grind⟩
  induction k with
  | zero =>
    have h0 : ((0 : Nat) : CReal) * (CReal.ofRat 2 * cPi) = 0 := by
      change CReal.ofRat 0 * _ = 0; grind
    rw [h0]; exact ⟨hT.cSin_zero, hT.cCos_zero⟩
  | succ j ih =>
    have harg : ((j + 1 : Nat) : CReal) * (CReal.ofRat 2 * cPi) =
        (j : CReal) * (CReal.ofRat 2 * cPi) + CReal.ofRat 2 * cPi := by
      change CReal.ofRat ((j + 1 : Nat) : Rat) * _ = _; rw [Rat.natCast_add]; grind
    have h := hT.cSin_cCos_add ((j : CReal) * (CReal.ofRat 2 * cPi)) (CReal.ofRat 2 * cPi)
    rw [harg, h.1, h.2, ih.1, ih.2, h2pi.1, h2pi.2]; exact ⟨by grind, by grind⟩

theorem qqbar_root_of_unity_primitive (hT : QqbarTrigLaws) {pr qr g : Nat}
    (hqr : 2 ≤ qr) (_hpr1 : 1 ≤ pr) (_hprLt : pr < qr) (hcop : Nat.gcd pr qr = 1) :
    let θ : CReal := CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))
    let z : CComplex := cComplexExp (0, θ)
    IsPrimitiveRootOfUnity qr z ∧ cComplexPow z (qr * g) = (1, 0) := by
  dsimp only
  let θ : CReal := CReal.ofRat 2 * cPi * CReal.ofRat ((pr : Rat) / (qr : Rat))
  let z : CComplex := cComplexExp (0, θ)
  have hqrNe : (qr : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  have hz_qr : z ^ qr = (1, 0) := by
    rw [cComplexExp_imag_pow hT]
    have harg : (qr : CReal) * θ = (pr : CReal) * (CReal.ofRat 2 * cPi) := by
      dsimp only [θ]
      have h1 : CReal.ofRat (qr : Rat) * CReal.ofRat ((pr : Rat) / (qr : Rat)) =
          CReal.ofRat (pr : Rat) := by
        rw [← CReal.ofRat_mul, Rat.mul_comm, Rat.div_mul_cancel hqrNe]
      change CReal.ofRat (qr : Rat) * (CReal.ofRat 2 * cPi * _) = CReal.ofRat (pr : Rat) * _
      grind
    rw [harg]; unfold cComplexExp; dsimp only
    rw [hT.cExp_zero, (cSin_cCos_two_pi_nat hT pr).1, (cSin_cCos_two_pi_nat hT pr).2]
    apply Prod.ext <;> dsimp only <;> grind
  have hprim : IsPrimitiveRootOfUnity qr z := by
    refine ⟨by omega, hz_qr, fun d hd1 hdlt hzd => ?_⟩
    have hndvd : ¬ qr ∣ d * pr := fun hdvd => by
      have hcop' : Nat.gcd qr pr = 1 := Nat.gcd_comm pr qr ▸ hcop
      have h1 : qr ∣ d := Nat.Coprime.dvd_of_dvd_mul_right hcop' hdvd
      have := Nat.le_of_dvd (by omega) h1; omega
    have hmod_pos : 0 < (d * pr) % qr := by
      have : (d * pr) % qr ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h); omega
    have hmod_lt : (d * pr) % qr < qr := Nat.mod_lt _ (by omega)
    let qDiv := (d * pr) / qr; let rMod := (d * pr) % qr
    have hdm : d * pr = qDiv * qr + rMod := by
      have := Nat.div_add_mod (d * pr) qr; rw [Nat.mul_comm] at this; exact this.symm
    rw [cComplexExp_imag_pow hT] at hzd
    have hre := congrArg Prod.fst hzd
    unfold cComplexExp at hre; dsimp only at hre; rw [hT.cExp_zero, CReal.one_mul] at hre
    let rem : CReal := CReal.ofRat ((rMod : Rat) / (qr : Rat)) * (CReal.ofRat 2 * cPi)
    have harg : (d : CReal) * θ = (qDiv : CReal) * (CReal.ofRat 2 * cPi) + rem := by
      dsimp only [θ, rem]
      have hqRat : ((d : Rat) * ((pr : Rat) / (qr : Rat))) =
          (qDiv : Rat) + (rMod : Rat) / (qr : Rat) := by
        have hdmR : (d : Rat) * (pr : Rat) = (qDiv : Rat) * (qr : Rat) + (rMod : Rat) := by
          simpa [Rat.natCast_mul, Rat.natCast_add] using congrArg (fun t : Nat => (t : Rat)) hdm
        rw [Rat.div_def, Rat.div_def] at *; grind
      have hqR : CReal.ofRat (d : Rat) * CReal.ofRat ((pr : Rat) / (qr : Rat)) =
          CReal.ofRat (qDiv : Rat) + CReal.ofRat ((rMod : Rat) / (qr : Rat)) := by
        rw [← CReal.ofRat_mul, hqRat, CReal.ofRat_add]
      change CReal.ofRat (d : Rat) * (CReal.ofRat 2 * cPi * _) = CReal.ofRat (qDiv : Rat) * _ + _
      grind
    rw [harg, (hT.cSin_cCos_add _ rem).2, (cSin_cCos_two_pi_nat hT qDiv).1,
      (cSin_cCos_two_pi_nat hT qDiv).2] at hre
    have hcos1 : cCos rem = 1 := by change 1 * cCos rem - 0 * cSin rem = 1 at hre; grind
    have h2pi_pos : (0 : CReal) < CReal.ofRat 2 * cPi := by
      have := CReal.mul_lt_mul_of_pos_left hT.cPi_pos
        ((CReal.ofRat_lt_iff 0 2).mpr (by decide)); rwa [CReal.mul_zero] at this
    have hfrac_pos : (0 : CReal) < CReal.ofRat ((rMod : Rat) / (qr : Rat)) := by
      apply (CReal.ofRat_lt_iff 0 _).mpr; rw [Rat.div_def]
      exact Rat.mul_pos (Rat.natCast_pos.mpr hmod_pos)
        (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
    have hfrac_lt1 : CReal.ofRat ((rMod : Rat) / (qr : Rat)) < 1 := by
      apply (CReal.ofRat_lt_iff _ 1).mpr
      have hm := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hmod_lt)
        (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega : 0 < qr)))
      rw [Rat.mul_inv_cancel _ hqrNe] at hm; rwa [Rat.div_def]
    have hrem_pos : (0 : CReal) < rem := by
      have := CReal.mul_lt_mul_of_pos_left h2pi_pos hfrac_pos; rwa [CReal.mul_zero] at this
    have hrem_lt : rem < CReal.ofRat 2 * cPi := by
      have := CReal.mul_lt_mul_of_pos_right hfrac_lt1 h2pi_pos; rwa [CReal.one_mul] at this
    exact hT.cCos_ne_one_of_pos_lt_two_pi rem hrem_pos hrem_lt hcos1
  refine ⟨hprim, ?_⟩; rw [cComplexPow_eq_cPow]
  induction g with
  | zero => simp; rfl
  | succ k ih =>
    rw [Nat.mul_succ]; change CComplex.cPow z (qr * k + qr) = (1, 0)
    rw [CComplex.cPow_add]; change z ^ (qr * k) * z ^ qr = (1 : CComplex)
    rw [ih, hz_qr]; change (1 : CComplex) * (1 : CComplex) = 1; grind

private theorem evalZPolyComplex_eq_cSum (Q : FmpzPoly) (w : CComplex) :
    evalZPolyComplex Q w =
      cSum (fun j => CComplex.ofRat ((Q.getD j 0 : Int) : Rat) * w ^ j) Q.length := by
  induction Q with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons]
    change CComplex.ofRat (c : Rat) + w * evalZPolyComplex cs w = _
    rw [ih, cSum_mul_left]
    have hshift : ∀ (f : Nat → CComplex) (n : Nat),
        f 0 + cSum (fun j => f (j + 1)) n = cSum f (n + 1) := by
      intro f n; induction n with
      | zero => simp only [cSum]; grind
      | succ t iht =>
        change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
        rw [← iht]; grind
    rw [← hshift (fun j => CComplex.ofRat (((c :: cs).getD j 0 : Int) : Rat) * w ^ j) cs.length]
    congr 1
    · change CComplex.ofRat (c : Rat) = CComplex.ofRat (c : Rat) * 1; grind
    · apply cSum_congr; intro j _
      simp only [List.getD_cons_succ]
      change w * (CComplex.ofRat ((cs.getD j 0 : Int) : Rat) * w ^ j) =
        CComplex.ofRat ((cs.getD j 0 : Int) : Rat) * (w * w ^ j)
      grind

private theorem cComplex_mul_pow (a b : CComplex) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => change (1 : CComplex) = 1 * 1; grind
  | succ t iht => change (a * b) * (a * b) ^ t = (a * a ^ t) * (b * b ^ t); rw [iht]; grind

private theorem cComplex_ofRat_polyIntPow (s : Int) (n : Nat) :
    CComplex.ofRat ((polyIntPow s n : Int) : Rat) = CComplex.ofRat (s : Rat) ^ n := by
  induction n with
  | zero => rfl
  | succ t iht => simp only [polyIntPow, Rat.intCast_mul, CComplex.ofRat_mul_grind, iht]; rfl

theorem qqbar_make_monic_scaled_eval {P Out : FmpzPoly} {scale : Int}
    (hPlen : 2 ≤ P.length) (hOlen : Out.length = P.length)
    (hlead : Out.getD (P.length - 1) 0 = 1)
    (hcoeff : ∀ k : Nat, 1 ≤ k → k ≤ P.length - 1 →
      Out.getD (P.length - 1 - k) 0 * P.getD (P.length - 1) 0 =
        P.getD (P.length - 1 - k) 0 * polyIntPow scale k)
    (z : CComplex) :
    CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) *
      evalZPolyComplex Out (CComplex.ofRat (scale : Rat) * z) =
    CComplex.ofRat (scale : Rat) ^ (P.length - 1) * evalZPolyComplex P z := by
  rw [evalZPolyComplex_eq_cSum Out, evalZPolyComplex_eq_cSum P, hOlen, cSum_mul_left, cSum_mul_left]
  apply cSum_congr; intro j hj
  rw [cComplex_mul_pow]
  by_cases hjd : j = P.length - 1
  · subst hjd; rw [hlead]
    change CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) *
        (CComplex.ofRat (1 : Rat) * (CComplex.ofRat (scale : Rat) ^ (P.length - 1) *
          z ^ (P.length - 1))) = _
    grind
  · let k := P.length - 1 - j
    have hc := hcoeff k (by omega) (by omega)
    rw [show P.length - 1 - k = j by omega] at hc
    have hcC : CComplex.ofRat ((Out.getD j 0 : Int) : Rat) *
        CComplex.ofRat ((P.getD (P.length - 1) 0 : Int) : Rat) =
        CComplex.ofRat ((P.getD j 0 : Int) : Rat) * CComplex.ofRat (scale : Rat) ^ k := by
      rw [← cComplex_ofRat_polyIntPow scale k, ← CComplex.ofRat_mul_grind,
        ← CComplex.ofRat_mul_grind, ← Rat.intCast_mul, ← Rat.intCast_mul, hc]
    have hspow : CComplex.ofRat (scale : Rat) ^ k * CComplex.ofRat (scale : Rat) ^ j =
        CComplex.ofRat (scale : Rat) ^ (P.length - 1) := by
      have := CComplex.cPow_add (CComplex.ofRat (scale : Rat)) k j
      rw [show k + j = P.length - 1 by omega] at this; exact this.symm
    grind

theorem qqbar_poly_unscale_eval {F Out : FmpzPoly} {scale : Int}
    (hOlen : Out.length = F.length)
    (hcoeff : ∀ i : Nat, i < F.length → Out.getD i 0 = F.getD i 0 * polyIntPow scale i)
    (z : CComplex) :
    evalZPolyComplex Out z = evalZPolyComplex F (CComplex.ofRat (scale : Rat) * z) := by
  rw [evalZPolyComplex_eq_cSum Out, evalZPolyComplex_eq_cSum F, hOlen]
  apply cSum_congr; intro j hj
  rw [hcoeff j hj, Rat.intCast_mul, CComplex.ofRat_mul_grind, cComplex_ofRat_polyIntPow,
    cComplex_mul_pow]; grind

theorem qqbar_add_rat_horner_step {p q : Int} (hq : q ≠ 0) (α : CComplex) :
    let r : CComplex := (CReal.ofRat ((p : Rat) / (q : Rat)), 0)
    evalZPolyComplex [-p, q] (α + r) = CComplex.ofRat (q : Rat) * α := by
  dsimp only
  have hqR : (q : Rat) ≠ 0 := fun h =>
    hq (Rat.intCast_inj.mp (show (q : Rat) = ((0 : Int) : Rat) from h))
  have hmul : CComplex.ofRat ((p : Rat) / (q : Rat)) * CComplex.ofRat (q : Rat) =
      CComplex.ofRat (p : Rat) := by
    rw [← CComplex.ofRat_mul_grind, Rat.div_mul_cancel hqR]
  change CComplex.ofRat ((-p : Int) : Rat) +
      (α + CComplex.ofRat ((p : Rat) / (q : Rat))) * (CComplex.ofRat (q : Rat) + _ * 0) =
    CComplex.ofRat (q : Rat) * α
  rw [Rat.intCast_neg, CComplex.ofRat_neg_grind]; grind

theorem qqbar_mul_rat_eval {P Out : FmpzPoly} {p q : Int} (hq : q ≠ 0)
    (hOlen : Out.length = P.length)
    (hcoeff : ∀ i : Nat, i < P.length →
      Out.getD i 0 = P.getD i 0 * (polyIntPow q i * polyIntPow p (P.length - 1 - i)))
    (α : CComplex) :
    evalZPolyComplex Out (CComplex.ofRat ((p : Rat) / (q : Rat)) * α) =
      CComplex.ofRat (p : Rat) ^ (P.length - 1) * evalZPolyComplex P α := by
  have hqR : (q : Rat) ≠ 0 := fun h =>
    hq (Rat.intCast_inj.mp (show (q : Rat) = ((0 : Int) : Rat) from h))
  have hcancel : ∀ j : Nat,
      CComplex.ofRat (q : Rat) ^ j * CComplex.ofRat ((p : Rat) / (q : Rat)) ^ j =
        CComplex.ofRat (p : Rat) ^ j := fun j => by
    rw [← cComplex_mul_pow, ← CComplex.ofRat_mul_grind, Rat.mul_comm, Rat.div_mul_cancel hqR]
  rw [evalZPolyComplex_eq_cSum Out, evalZPolyComplex_eq_cSum P, hOlen, cSum_mul_left]
  apply cSum_congr; intro j hj
  rw [hcoeff j hj, Rat.intCast_mul, Rat.intCast_mul, CComplex.ofRat_mul_grind,
    CComplex.ofRat_mul_grind, cComplex_ofRat_polyIntPow q j,
    cComplex_ofRat_polyIntPow p (P.length - 1 - j), cComplex_mul_pow]
  have hpowP : CComplex.ofRat (p : Rat) ^ (P.length - 1 - j) * CComplex.ofRat (p : Rat) ^ j =
      CComplex.ofRat (p : Rat) ^ (P.length - 1) := by
    have := CComplex.cPow_add (CComplex.ofRat (p : Rat)) (P.length - 1 - j) j
    rw [show (P.length - 1 - j) + j = P.length - 1 by omega] at this; exact this.symm
  have hc := hcancel j; grind

private theorem zPoly_toQ_monic {P : FmpzPoly} (hPn : zPolyIsNormal P) (hPl : 2 ≤ P.length)
    (hPd : zPolyLead P = 1) : qPolyIsMonic (P.map fun c : Int => (c : Rat)) := by
  have hQn : qPolyIsNormal (P.map fun c : Int => (c : Rat)) := by
    have h1 := zPolyToQ_normalise P; rw [← hPn] at h1; exact h1.symm
  refine ⟨hQn, by cases P <;> simp at hPl ⊢, ?_⟩
  unfold qPolyLead; rw [← hQn]
  have hlast : ∀ (l : FmpzPoly), polyLastD (l.map fun c : Int => (c : Rat)) 0 =
      ((polyLastD l (0 : Int) : Int) : Rat) := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih => cases as with | nil => rfl | cons b bs => simpa [polyLastD] using ih
  rw [hlast P]
  have hL : zPolyLead P = polyLastD P (0 : Int) := by unfold zPolyLead; rw [← hPn]
  rw [← hL, hPd]; rfl

theorem composed_pow_spec_root {M Rz : FmpzPoly} {α : CComplex} {e : Nat}
    (hMnorm : zPolyIsNormal M) (hMlen : 2 ≤ M.length) (hMlead : zPolyLead M = 1)
    (hroot : evalZPolyComplex M α = (0, 0))
    (hRz : (Rz.map fun c : Int => (c : Rat)) =
      charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) e)) :
    evalZPolyComplex Rz (α ^ e) = (0, 0) := by
  let MQ : FmpqPoly := M.map fun c : Int => (c : Rat)
  have hrootQ : evalQPolyComplex MQ α = (0, 0) := by
    change evalQPolyComplex (zPolyToQ M) α = (0, 0)
    rw [← evalZPolyComplex_eq_evalQPolyComplex]; exact hroot
  have h := companionPow_root (zPoly_toQ_monic hMnorm hMlen hMlead) (by simp; omega) hrootQ e
  have hspec_eq : qMatPowSpec (companionMatSpec MQ) e = qMatPow (companionMat MQ) e := by
    have hcm : companionMatSpec MQ = companionMat MQ := rfl; rw [hcm]
    clear hRz h
    induction e with | zero => rfl | succ k ihk => unfold qMatPowSpec qMatPow; rw [ihk]
  rw [evalZPolyComplex_eq_evalQPolyComplex]
  change evalQPolyComplex (Rz.map fun c : Int => (c : Rat)) (α ^ e) = (0, 0)
  rw [hRz, hspec_eq]; exact h

theorem composed_op_spec_root {PA PB Rz : FmpzPoly} {α β : CComplex} {isMul : Bool}
    (hAnorm : zPolyIsNormal PA) (hAlen : 2 ≤ PA.length) (hAlead : zPolyLead PA = 1)
    (hBnorm : zPolyIsNormal PB) (hBlen : 2 ≤ PB.length) (hBlead : zPolyLead PB = 1)
    (hrootA : evalZPolyComplex PA α = (0, 0)) (hrootB : evalZPolyComplex PB β = (0, 0))
    (hRz : (Rz.map fun c : Int => (c : Rat)) =
      charpoly (if isMul = false
        then kroneckerSumSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
          (companionMatSpec (PB.map fun c : Int => (c : Rat)))
        else kroneckerProdSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
          (companionMatSpec (PB.map fun c : Int => (c : Rat))))) :
    evalZPolyComplex Rz (if isMul = false then α + β else α * β) = (0, 0) := by
  have hAm := zPoly_toQ_monic hAnorm hAlen hAlead
  have hBm := zPoly_toQ_monic hBnorm hBlen hBlead
  have hAr : evalQPolyComplex (PA.map fun c : Int => (c : Rat)) α = (0, 0) := by
    change evalQPolyComplex (zPolyToQ PA) α = (0, 0)
    rw [← evalZPolyComplex_eq_evalQPolyComplex]; exact hrootA
  have hBr : evalQPolyComplex (PB.map fun c : Int => (c : Rat)) β = (0, 0) := by
    change evalQPolyComplex (zPolyToQ PB) β = (0, 0)
    rw [← evalZPolyComplex_eq_evalQPolyComplex]; exact hrootB
  rw [evalZPolyComplex_eq_evalQPolyComplex]
  change evalQPolyComplex (Rz.map fun c : Int => (c : Rat)) _ = (0, 0)
  rw [hRz]
  cases isMul
  · exact composedSum_root hAm (by simp; omega) hBm (by simp; omega) hAr hBr
  · exact composedProd_root hAm (by simp; omega) hBm (by simp; omega) hAr hBr

theorem qqbar_abs_real_pos {x : CReal} (hx : 0 ≤ x) :
    (x, (0 : CReal)) = (cSqrt (x * x + 0 * 0), 0) := by
  have h0 : x * x + (0 : CReal) * 0 = x * x := by grind
  rw [h0]
  have hsq : cSqrt (x * x) * cSqrt (x * x) = x * x := cSqrt_mul_self (CReal.sq_nonneg x)
  rw [CReal.eq_of_sq_eq (cSqrt_nonneg _) hx hsq]

theorem qqbar_abs_real_neg {x : CReal} (hx : x ≤ 0) :
    (-x, (0 : CReal)) = (cSqrt (x * x + 0 * 0), 0) := by
  have hnx : 0 ≤ -x := by grind
  have h0 : x * x + (0 : CReal) * 0 = (-x) * (-x) := by grind
  rw [h0]
  have hsq : cSqrt ((-x) * (-x)) * cSqrt ((-x) * (-x)) = (-x) * (-x) :=
    cSqrt_mul_self (CReal.sq_nonneg (-x))
  rw [CReal.eq_of_sq_eq (cSqrt_nonneg _) hnx hsq]

theorem qqbar_abs_from_abs2 (z : CComplex) :
    caComplexSqrt (z.1 * z.1 + z.2 * z.2, 0) = (cSqrt (z.1 * z.1 + z.2 * z.2), 0) := by
  unfold caComplexSqrt caComplexAbs
  have hnn : 0 ≤ z.1 * z.1 + z.2 * z.2 :=
    CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2)
  have h0 : (z.1 * z.1 + z.2 * z.2) * (z.1 * z.1 + z.2 * z.2) + (0 : CReal) * 0 =
      (z.1 * z.1 + z.2 * z.2) * (z.1 * z.1 + z.2 * z.2) := by grind
  have hr : cSqrt ((z.1 * z.1 + z.2 * z.2) * (z.1 * z.1 + z.2 * z.2) + 0 * 0) =
      z.1 * z.1 + z.2 * z.2 := by
    rw [h0]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) hnn
      (cSqrt_mul_self (CReal.sq_nonneg (z.1 * z.1 + z.2 * z.2)))
  dsimp only; simp only [CReal.le_refl, ↓reduceIte, hr]
  refine Prod.ext (congrArg cSqrt ?_) ?_
  · have h2 : CReal.ofRat (1 / 2) * (2 : CReal) = 1 := by
      change CReal.ofRat (1 / 2) * CReal.ofRat 2 = CReal.ofRat 1
      rw [← CReal.ofRat_mul]; congr 1; grind
    have hA : (z.1 * z.1 + z.2 * z.2) + (z.1 * z.1 + z.2 * z.2) =
        (2 : CReal) * (z.1 * z.1 + z.2 * z.2) := by grind only
    rw [hA, ← CReal.mul_assoc, h2, CReal.one_mul]
  · dsimp only
    have hsub : CReal.ofRat (1 / 2) * ((z.1 * z.1 + z.2 * z.2) - (z.1 * z.1 + z.2 * z.2)) = 0 := by
      grind only
    rw [hsub]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
      (by rw [cSqrt_mul_self (CReal.le_refl 0)]; grind only)

end

/-! ## 6. `#assert_std3` Verification Guards -/

#assert_std3 qqbar_arb_contains_sound
#assert_std3 qqbar_arb_hull_sound
#assert_std3 qqbar_arb_intersect_sound
#assert_std3 banach_fixed_point_box
#assert_std3 qqbar_krawczyk_exists_unique
#assert_std3 qqbar_interval_newton_step
#assert_std3 qqbar_poly_cert_real_sound
#assert_std3 zPoly_sqfree_rad_root_iff
#assert_std3 qqbar_verify_factor_div_sound
#assert_std3 qqbar_equal_general_sound
#assert_std3 qqbar_root_of_unity_primitive
#assert_std3 qqbar_make_monic_scaled_eval
#assert_std3 qqbar_poly_unscale_eval
#assert_std3 qqbar_mul_rat_eval
#assert_std3 composed_pow_spec_root
#assert_std3 composed_op_spec_root
#assert_std3 qqbar_abs_from_abs2

end LeanQbe.T.Examples.Flint.Proofs
