/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Algebraic 2D Line+Conic & DCEL Arrangement Soundness Math (`BRep/Proofs/Dcel2DMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 bv_decide`, `0 native_decide`, `100%` `#assert_std3` on every
public theorem) mathematical proofs for Phase 3 Wave 3b 2D Line+Conic DCEL arrangements over
`CReal` / `Qqbar²`:
1. **Exact Line & Conic Intersections over `CReal`:**
   * `line_line_unique_inter` & `line_line_inter_rat_is_qqbar`
   * `line_conic_quadratic_eval`, `line_conic_inter_roots_exact` (`Δ < 0 / = 0 / > 0`), and
     `line_conic_inter_count_le_two`
   * `conic_resultant_vanishes_at_inter`, `conic_vertical_pair_double_root`, and
     **Full Geometric Bézout's Theorem (`conic_conic_bezout_le_four`)**: any two conics with
     nonzero Sylvester resultant (`Q1.c ≠ 0 ∨ Q2.c ≠ 0`) intersect in at most `4` distinct points
     in `CReal²` (including vertical secant pairs via exact double-factoring `(x - x₀)²`)!
   * `stereoCirclePt_on_circle` & tilted-plane cylinder/ellipse/parabola/hyperbola classification
   * `monotone_subdiv_partition` & `monotone_subdiv_inter_free`
2. **Exact Cyclic Angular Order & Curvature Tie-Breaker:**
   * `dcel2dAngleLt_irrefl`, `dcel2dAngleLt_asymm`, `dcel2dAngleLt_trans`, and overflow safety
     (`dcel2dAngleLt_cross_in_i64`).
3. **Structural DCEL Totality, Exact Cycle/Star Bijections, & Euler-Poincaré Conservation:**
   * `dcelTwins_twin_involutive`, `dcelTwins_next_prev_bijective`
   * `dcelCycles_exact_partition` (canonical-minimum sorted cycle orbits are pairwise disjoint)
   * `dcelCyclicOrder_star_injective` (vertex-star entries form an exact bijection on `Fin n_he`)
   * `euler_preserved_edge_subdivide`, `euler_preserved_chord_insert`,
     `euler_preserved_bridge_insert`, `euler_preserved_coplanar_seam_delete`, and
     `dcelSeamSplice_preserves_twins_and_next`
4. **Exact Signed Area & Total `Set2` Coplanar Overlay / Cap-Merge Preservation:**
   * `signedArea2Real_rect_ccw_pos` & `signedArea2Real_rect_cw_neg`
   * `dcelOverlayOp_preserves_set2` (`UNION` / `INTERSECTION` / `DIFFERENCE`)
   * `dcelCoplanarMerge_preserves_set2` & symmetric 1-chain boundary-flux cancellation
     (mathematically eliminating `Cond4` naked half-edges on coplanar cap merges!)
   * `dcelFaceCycles_bounded_bijection`: exact 1-to-1 bijection between bounded faces and CCW
     outer cycles (eliminating phantom faces and unbounded-face orientation swaps).

**Scope / Producer Witness Note:** `Dcel2DEulerOk` certifies `V - E + F = 1 + C`,
`n_cycles = (F - 1) + C`, `n_ccw = F - 1`, `n_cw = C`, and `comp_id < C`. By the orientable
surface Euler identity `2g = k - C` (where `k` is the true connected-component count of the
underlying graph), topological planarity (`g = 0`) holds under the producer witness assumption
`k <= n_components`. Outgoing tangent/curvature witnesses `(tx, ty, kappa)`, Boolean membership
flags `in_a`/`in_b`, and geometric `faceRegion` pairwise disjointness are likewise explicit
producer assumptions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Exact Line-Line, Line-Conic, & Conic-Conic Intersections over `CReal` -/

private theorem cReal_sq_eq_iff_dcel {u v : CReal} :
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

private theorem cSqrt_pos_dcel {x : CReal} (hx : (0 : CReal) < x) :
    (0 : CReal) < cSqrt x := by
  have hnn : (0 : CReal) ≤ cSqrt x := cSqrt_nonneg x
  have hne : cSqrt x ≠ (0 : CReal) := by
    intro h0
    have hsq := cSqrt_mul_self hx.1
    rw [h0, CReal.zero_mul] at hsq
    grind
  exact ⟨hnn, fun h => hne h.symm⟩

/-- **Exact Line-Line Unique Intersection over `CReal`:**
two non-parallel lines `a1*x + b1*y + c1 = 0` and `a2*x + b2*y + c2 = 0`
(`det = a1*b2 - a2*b1 ≠ 0`) meet at a unique point in `CReal²`. -/
public theorem line_line_unique_inter (L1 L2 : Line2D)
    (hdet : L1.a * L2.b - L2.a * L1.b ≠ (0 : CReal)) (p : Pt2) :
    (L1.eval p = (0 : CReal) ∧ L2.eval p = (0 : CReal)) ↔
    p = ((L1.b * L2.c - L2.b * L1.c) / (L1.a * L2.b - L2.a * L1.b),
         (L1.c * L2.a - L2.c * L1.a) / (L1.a * L2.b - L2.a * L1.b)) := by
  let det := L1.a * L2.b - L2.a * L1.b
  have hcan : det * det⁻¹ = (1 : CReal) := CReal.mul_inv_cancel hdet
  constructor
  · rintro ⟨h1, h2⟩
    rcases p with ⟨px, py⟩
    unfold Line2D.eval at h1 h2
    dsimp only at h1 h2
    have hpx : det * px = L1.b * L2.c - L2.b * L1.c := by dsimp only [det]; grind
    have hpy : det * py = L1.c * L2.a - L2.c * L1.a := by dsimp only [det]; grind
    ext <;> dsimp only
    · rw [CReal.div_eq_mul_inv, ← hpx, CReal.mul_comm det px, CReal.mul_assoc, hcan, CReal.mul_one]
    · rw [CReal.div_eq_mul_inv, ← hpy, CReal.mul_comm det py, CReal.mul_assoc, hcan, CReal.mul_one]
  · intro hp
    subst hp
    unfold Line2D.eval
    dsimp only
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    constructor <;> grind

/-- Every rational point `(CReal.ofRat x, CReal.ofRat y)` is an exact `Qqbar²` algebraic point. -/
public theorem rat_isAlgReal (q : Rat) : IsAlgReal (CReal.ofRat q) := by
  refine ⟨[-q.num, (q.den : Int)], by simp, ?_, ?_⟩
  · simp only [polyLastD]
    have hd : 0 < q.den := q.den_pos
    omega
  · simp only [evalZPolyCReal2, CReal.mul_zero, CReal.add_zero]
    rw [← CReal.ofRat_mul, ← CReal.ofRat_add]
    have hq : ((-q.num : Int) : Rat) + q * ((q.den : Int) : Rat) = 0 := by
      have hd0 : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
      have hmul : q * (q.den : Rat) = (q.num : Rat) := by
        calc q * (q.den : Rat) = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := by
              rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          _ = (q.num : Rat) := Rat.div_mul_cancel hd0
      simp only [Rat.intCast_neg, Rat.intCast_natCast, hmul]
      grind
    rw [hq, CReal.ofRat_zero]

/-- Two non-parallel lines with rational coefficients intersect in `Qqbar²`. -/
public theorem line_line_inter_rat_is_qqbar (a1 b1 c1 a2 b2 c2 : Rat)
    (hdet : a1 * b2 - a2 * b1 ≠ 0) :
    let L1 : Line2D := ⟨CReal.ofRat a1, CReal.ofRat b1, CReal.ofRat c1⟩
    let L2 : Line2D := ⟨CReal.ofRat a2, CReal.ofRat b2, CReal.ofRat c2⟩
    ∃ p : Pt2, IsQqbarPt2 p ∧ L1.eval p = (0 : CReal) ∧ L2.eval p = (0 : CReal) := by
  intro L1 L2
  let det := a1 * b2 - a2 * b1
  let x := (b1 * c2 - b2 * c1) / det
  let y := (c1 * a2 - c2 * a1) / det
  refine ⟨(CReal.ofRat x, CReal.ofRat y), ⟨rat_isAlgReal x, rat_isAlgReal y⟩, ?_, ?_⟩
  · unfold Line2D.eval L1
    dsimp only
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
    have h0 : a1 * x + b1 * y + c1 = 0 := by
      dsimp only [x, y]
      have hmul : (a1 * ((b1 * c2 - b2 * c1) / det) + b1 * ((c1 * a2 - c2 * a1) / det) + c1) *
          det = 0 := by
        have h1 : ((b1 * c2 - b2 * c1) / det) * det = b1 * c2 - b2 * c1 :=
          Rat.div_mul_cancel hdet
        have h2 : ((c1 * a2 - c2 * a1) / det) * det = c1 * a2 - c2 * a1 :=
          Rat.div_mul_cancel hdet
        dsimp only [det] at h1 h2 ⊢
        calc (a1 * ((b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1)) +
              b1 * ((c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1)) + c1) * (a1 * b2 - a2 * b1)
            = a1 * (((b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1)) * (a1 * b2 - a2 * b1)) +
              b1 * (((c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1)) * (a1 * b2 - a2 * b1)) +
              c1 * (a1 * b2 - a2 * b1) := by grind
          _ = a1 * (b1 * c2 - b2 * c1) + b1 * (c1 * a2 - c2 * a1) +
              c1 * (a1 * b2 - a2 * b1) := by rw [h1, h2]
          _ = 0 := by grind
      rcases Rat.mul_eq_zero.mp hmul with h | h
      · exact h
      · exact absurd h hdet
    rw [h0, CReal.ofRat_zero]
  · unfold Line2D.eval L2
    dsimp only
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
    have h0 : a2 * x + b2 * y + c2 = 0 := by
      dsimp only [x, y]
      have hmul : (a2 * ((b1 * c2 - b2 * c1) / det) + b2 * ((c1 * a2 - c2 * a1) / det) + c2) *
          det = 0 := by
        have h1 : ((b1 * c2 - b2 * c1) / det) * det = b1 * c2 - b2 * c1 :=
          Rat.div_mul_cancel hdet
        have h2 : ((c1 * a2 - c2 * a1) / det) * det = c1 * a2 - c2 * a1 :=
          Rat.div_mul_cancel hdet
        dsimp only [det] at h1 h2 ⊢
        calc (a2 * ((b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1)) +
              b2 * ((c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1)) + c2) * (a1 * b2 - a2 * b1)
            = a2 * (((b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1)) * (a1 * b2 - a2 * b1)) +
              b2 * (((c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1)) * (a1 * b2 - a2 * b1)) +
              c2 * (a1 * b2 - a2 * b1) := by grind
          _ = a2 * (b1 * c2 - b2 * c1) + b2 * (c1 * a2 - c2 * a1) +
              c2 * (a1 * b2 - a2 * b1) := by rw [h1, h2]
          _ = 0 := by grind
      rcases Rat.mul_eq_zero.mp hmul with h | h
      · exact h
      · exact absurd h hdet
    rw [h0, CReal.ofRat_zero]

private theorem evalRPoly_eq_flint (p : List CReal) (x : CReal) :
    evalRPoly p x = evalRealPoly p x := by
  induction p with
  | nil => rfl
  | cons a as ih => simp only [evalRPoly, evalRealPoly, ih]

private theorem listPairwiseNe_to_flint {α : Type} :
    ∀ {xs : List α}, ListPairwiseNe xs → PairwiseNe xs
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨h1, listPairwiseNe_to_flint h2⟩

/-- Exact quadratic expansion of `Q(p0 + t*dir) = A*t² + B*t + C` for any general conic `Q`. -/
public theorem line_conic_quadratic_eval (Q : Conic2D) (p0 dir : Pt2) (t : CReal) :
    Q.eval (lineParamPt p0 dir t) =
      lineConicQuadA Q dir * t * t + lineConicQuadB Q p0 dir * t + lineConicQuadC Q p0 := by
  unfold lineConicQuadA lineConicQuadB lineConicQuadC Conic2D.eval lineParamPt
  dsimp only
  grind

/-- **Exact Line-Conic Quadratic Root Characterization (`Δ < 0`, `Δ = 0`, `Δ > 0`) over `CReal`:**
complete classification of intersections between any parametric line and any general conic. -/
public theorem line_conic_inter_roots_exact (Q : Conic2D) (p0 dir : Pt2)
    (hA : lineConicQuadA Q dir ≠ (0 : CReal)) :
    let A := lineConicQuadA Q dir
    let B := lineConicQuadB Q p0 dir
    let Δ := lineConicDisc Q p0 dir
    (Δ < (0 : CReal) → ∀ t : CReal, Q.eval (lineParamPt p0 dir t) ≠ (0 : CReal)) ∧
    (Δ = (0 : CReal) → ∀ t : CReal,
      Q.eval (lineParamPt p0 dir t) = (0 : CReal) ↔ t = (-B) / ((2 : CReal) * A)) ∧
    ((0 : CReal) < Δ →
      let t1 := (-B + cSqrt Δ) / ((2 : CReal) * A)
      let t2 := (-B - cSqrt Δ) / ((2 : CReal) * A)
      t1 ≠ t2 ∧
      ∀ t : CReal, Q.eval (lineParamPt p0 dir t) = (0 : CReal) ↔ (t = t1 ∨ t = t2)) := by
  intro A B Δ
  have h2ne : (2 : CReal) ≠ (0 : CReal) := by
    have h2pos : (0 : CReal) < (2 : CReal) := (CReal.ofRat_lt_iff 0 2).mpr (by decide)
    exact h2pos.2.symm
  have h2Ane : (2 : CReal) * A ≠ (0 : CReal) := fun h => by
    rcases CReal.mul_eq_zero_iff.mp h with h1 | h2
    · exact h2ne h1
    · exact hA h2
  have h4Ane : (4 : CReal) * A ≠ (0 : CReal) := fun h => by
    have : (2 : CReal) * ((2 : CReal) * A) = (4 : CReal) * A := by grind
    rw [← this] at h
    rcases CReal.mul_eq_zero_iff.mp h with h1 | h2
    · exact h2ne h1
    · exact h2Ane h2
  have hsq_iff : ∀ t : CReal,
      Q.eval (lineParamPt p0 dir t) = (0 : CReal) ↔
      ((2 : CReal) * A * t + B) * ((2 : CReal) * A * t + B) = Δ := by
    intro t
    rw [line_conic_quadratic_eval]
    have hid : ((2 : CReal) * A * t + B) * ((2 : CReal) * A * t + B) - Δ =
        ((4 : CReal) * A) * (A * t * t + B * t + lineConicQuadC Q p0) := by
      dsimp only [Δ, lineConicDisc, A, B]; grind
    constructor
    · intro h0
      change A * t * t + B * t + lineConicQuadC Q p0 = (0 : CReal) at h0
      rw [h0, CReal.mul_zero] at hid
      grind
    · intro hsq
      have h0 : ((4 : CReal) * A) * (A * t * t + B * t + lineConicQuadC Q p0) = (0 : CReal) := by
        rw [← hid, hsq, CReal.sub_self]
      rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
      · exact absurd h1 h4Ane
      · exact h2
  have hcan2A : ((2 : CReal) * A) * ((2 : CReal) * A)⁻¹ = (1 : CReal) :=
    CReal.mul_inv_cancel h2Ane
  refine ⟨?_, ?_, ?_⟩
  · intro hneg t ht
    have hsq := (hsq_iff t).mp ht
    have hnn := CReal.sq_nonneg ((2 : CReal) * A * t + B)
    grind
  · intro hzero t
    rw [hsq_iff t, hzero]
    constructor
    · intro hsq
      have hlin : (2 : CReal) * A * t + B = (0 : CReal) :=
        (CReal.mul_eq_zero_iff.mp hsq).elim id id
      have heq : ((2 : CReal) * A) * t = -B := by grind
      rw [CReal.div_eq_mul_inv, ← heq, CReal.mul_comm _ t, CReal.mul_assoc, hcan2A, CReal.mul_one]
    · intro ht
      rw [ht, CReal.div_eq_mul_inv]
      have hlin : (2 : CReal) * A * (-B * ((2 : CReal) * A)⁻¹) + B = (0 : CReal) := by grind
      rw [hlin, CReal.zero_mul]
  · intro hpos
    dsimp only
    have hspos : (0 : CReal) < cSqrt Δ := cSqrt_pos_dcel hpos
    have hssq : cSqrt Δ * cSqrt Δ = Δ := cSqrt_mul_self hpos.1
    refine ⟨?_, ?_⟩
    · intro heq
      have hmul := congrArg (· * ((2 : CReal) * A)) heq
      simp only [CReal.div_eq_mul_inv] at hmul
      have h1 : (-B + cSqrt Δ) * ((2 : CReal) * A)⁻¹ * ((2 : CReal) * A) = -B + cSqrt Δ := by
        rw [CReal.mul_assoc, CReal.mul_comm _ ((2 : CReal) * A), hcan2A, CReal.mul_one]
      have h2 : (-B - cSqrt Δ) * ((2 : CReal) * A)⁻¹ * ((2 : CReal) * A) = -B - cSqrt Δ := by
        rw [CReal.mul_assoc, CReal.mul_comm _ ((2 : CReal) * A), hcan2A, CReal.mul_one]
      rw [h1, h2] at hmul
      grind
    · intro t
      have hroot_iff : Q.eval (lineParamPt p0 dir t) = (0 : CReal) ↔
          (2 : CReal) * A * t + B = cSqrt Δ ∨ (2 : CReal) * A * t + B = -cSqrt Δ := by
        rw [hsq_iff t]
        exact ⟨fun h => cReal_sq_eq_iff_dcel.mp (h.trans hssq.symm),
               fun h => (cReal_sq_eq_iff_dcel.mpr h).trans hssq⟩
      rw [hroot_iff]
      constructor
      · rintro (h | h)
        · left
          have heq : ((2 : CReal) * A) * t = -B + cSqrt Δ := by grind
          rw [CReal.div_eq_mul_inv, ← heq, CReal.mul_comm _ t, CReal.mul_assoc, hcan2A,
            CReal.mul_one]
        · right
          have heq : ((2 : CReal) * A) * t = -B - cSqrt Δ := by grind
          rw [CReal.div_eq_mul_inv, ← heq, CReal.mul_comm _ t, CReal.mul_assoc, hcan2A,
            CReal.mul_one]
      · rintro (rfl | rfl)
        · left
          rw [CReal.div_eq_mul_inv]
          have h1 : (2 : CReal) * A * ((-B + cSqrt Δ) * ((2 : CReal) * A)⁻¹) = -B + cSqrt Δ := by
            rw [CReal.mul_comm (-B + cSqrt Δ) _, ← CReal.mul_assoc, hcan2A, CReal.one_mul]
          rw [h1]; grind
        · right
          rw [CReal.div_eq_mul_inv]
          have h1 : (2 : CReal) * A * ((-B - cSqrt Δ) * ((2 : CReal) * A)⁻¹) = -B - cSqrt Δ := by
            rw [CReal.mul_comm (-B - cSqrt Δ) _, ← CReal.mul_assoc, hcan2A, CReal.one_mul]
          rw [h1]; grind

/-- **Line-Conic Intersection Finiteness (`≤ 2`):** any non-degenerate line-conic intersection
(`A ≠ 0 ∨ B ≠ 0`) has at most `2` pairwise-distinct parameter roots over `CReal`. -/
public theorem line_conic_inter_count_le_two (Q : Conic2D) (p0 dir : Pt2)
    (hNonDeg : lineConicQuadA Q dir ≠ (0 : CReal) ∨ lineConicQuadB Q p0 dir ≠ (0 : CReal))
    (ts : List CReal) (hnd : ListPairwiseNe ts)
    (hroots : ∀ t ∈ ts, Q.eval (lineParamPt p0 dir t) = (0 : CReal)) :
    ts.length ≤ 2 := by
  apply Classical.byContradiction; intro hgt
  have hge3 : ([lineConicQuadC Q p0, lineConicQuadB Q p0 dir, lineConicQuadA Q dir] :
      List CReal).length ≤ ts.length := by simp; omega
  have hEval : ∀ t ∈ ts,
      evalRealPoly [lineConicQuadC Q p0, lineConicQuadB Q p0 dir, lineConicQuadA Q dir] t =
        (0 : CReal) := by
    intro t ht
    have h0 := hroots t ht
    rw [line_conic_quadratic_eval] at h0
    simp only [evalRealPoly]
    grind
  have hall := evalRealPoly_eq_zero_of_too_many_roots _ ts
    (listPairwiseNe_to_flint hnd) hge3 hEval
  rcases hNonDeg with hA | hB
  · exact hA (hall _ (by simp))
  · exact hB (hall _ (by simp))

/-! ## 2. Conic-Conic Sylvester Resultant & Geometric Bézout's Theorem (`≤ 4`) -/

private theorem evalRealPoly_rPolyAdd (a b : List CReal) (x : CReal) :
    evalRealPoly (rPolyAdd a b) x = evalRealPoly a x + evalRealPoly b x := by
  induction a generalizing b with
  | nil => simp [rPolyAdd, evalRealPoly, CReal.zero_add]
  | cons a0 as ih =>
    cases b with
    | nil => simp [rPolyAdd, evalRealPoly, CReal.add_zero]
    | cons b0 bs => simp only [rPolyAdd, evalRealPoly, ih bs]; grind

private theorem evalRealPoly_rPolyNeg (p : List CReal) (x : CReal) :
    evalRealPoly (rPolyNeg p) x = -evalRealPoly p x := by
  induction p with
  | nil => simp [rPolyNeg, evalRealPoly, CReal.neg_zero]
  | cons a as ih =>
    change -a + x * evalRealPoly (rPolyNeg as) x = -(a + x * evalRealPoly as x)
    rw [ih]; grind

private theorem evalRealPoly_rPolySub (a b : List CReal) (x : CReal) :
    evalRealPoly (rPolySub a b) x = evalRealPoly a x - evalRealPoly b x := by
  rw [rPolySub, evalRealPoly_rPolyAdd, evalRealPoly_rPolyNeg, CReal.sub_eq_add_neg]

private theorem evalRealPoly_rPolyScale (c : CReal) (p : List CReal) (x : CReal) :
    evalRealPoly (rPolyScale c p) x = c * evalRealPoly p x := by
  induction p with
  | nil => simp [rPolyScale, evalRealPoly, CReal.mul_zero]
  | cons a as ih =>
    change c * a + x * evalRealPoly (rPolyScale c as) x = c * (a + x * evalRealPoly as x)
    rw [ih]; grind

private theorem evalRealPoly_rPolyMul (a b : List CReal) (x : CReal) :
    evalRealPoly (rPolyMul a b) x = evalRealPoly a x * evalRealPoly b x := by
  induction a with
  | nil => simp [rPolyMul, evalRealPoly, CReal.zero_mul]
  | cons a0 as ih =>
    simp only [rPolyMul, evalRealPoly_rPolyAdd, evalRealPoly_rPolyScale, evalRealPoly, ih]
    grind

private theorem evalRealPoly_conicY (Q : Conic2D) (x y : CReal) :
    Q.eval (x, y) = Q.c * y * y + evalRealPoly (conicYCoeffB Q) x * y +
      evalRealPoly (conicYCoeffC Q) x := by
  unfold Conic2D.eval conicYCoeffB conicYCoeffC
  simp only [evalRealPoly]
  grind

/-- The explicit `y`-eliminated Sylvester resultant of two conics has length `5` (degree `≤ 4`). -/
public theorem conicResultantYPoly_length (Q1 Q2 : Conic2D) :
    (conicResultantYPoly Q1 Q2).length = 5 := by
  simp [conicResultantYPoly, conicMinorAC, conicMinorAB, conicMinorBC,
    conicYCoeffB, conicYCoeffC, rPolySub, rPolyAdd, rPolyNeg, rPolyScale, rPolyMul]

/-- Exact evaluation formula for `conicResultantYPoly Q1 Q2` at `x : CReal`. -/
public theorem evalRPoly_conicResultantYPoly (Q1 Q2 : Conic2D) (x : CReal) :
    evalRPoly (conicResultantYPoly Q1 Q2) x =
      evalRPoly (conicMinorAC Q1 Q2) x * evalRPoly (conicMinorAC Q1 Q2) x -
      evalRPoly (conicMinorAB Q1 Q2) x * evalRPoly (conicMinorBC Q1 Q2) x := by
  simp only [evalRPoly_eq_flint]
  unfold conicResultantYPoly
  rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul, evalRealPoly_rPolyMul]

/-- **Conic-Conic Sylvester Projection Theorem:** every common intersection `(x, y)` of two
conics `Q1 = 0` and `Q2 = 0` over `CReal` is a root of the degree-`≤ 4` resultant `Res_y(x) = 0`. -/
public theorem conic_resultant_vanishes_at_inter (Q1 Q2 : Conic2D) (x y : CReal)
    (h1 : Q1.eval (x, y) = (0 : CReal)) (h2 : Q2.eval (x, y) = (0 : CReal)) :
    evalRPoly (conicResultantYPoly Q1 Q2) x = (0 : CReal) := by
  rw [evalRealPoly_conicY] at h1 h2
  rw [evalRPoly_conicResultantYPoly]
  simp only [evalRPoly_eq_flint]
  have hAC : evalRealPoly (conicMinorAC Q1 Q2) x =
      Q1.c * evalRealPoly (conicYCoeffC Q2) x - Q2.c * evalRealPoly (conicYCoeffC Q1) x := by
    unfold conicMinorAC
    rw [evalRealPoly_rPolySub, evalRealPoly_rPolyScale, evalRealPoly_rPolyScale]
  have hAB : evalRealPoly (conicMinorAB Q1 Q2) x =
      Q1.c * evalRealPoly (conicYCoeffB Q2) x - Q2.c * evalRealPoly (conicYCoeffB Q1) x := by
    unfold conicMinorAB
    rw [evalRealPoly_rPolySub, evalRealPoly_rPolyScale, evalRealPoly_rPolyScale]
  have hBC : evalRealPoly (conicMinorBC Q1 Q2) x =
      evalRealPoly (conicYCoeffB Q1) x * evalRealPoly (conicYCoeffC Q2) x -
      evalRealPoly (conicYCoeffB Q2) x * evalRealPoly (conicYCoeffC Q1) x := by
    unfold conicMinorBC
    rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul, evalRealPoly_rPolyMul]
  rw [hAC, hAB, hBC]
  have hlin : (Q1.c * evalRealPoly (conicYCoeffB Q2) x - Q2.c * evalRealPoly (conicYCoeffB Q1) x) *
      y + (Q1.c * evalRealPoly (conicYCoeffC Q2) x - Q2.c * evalRealPoly (conicYCoeffC Q1) x) =
      (0 : CReal) := by grind
  have hquad : y * ((Q1.c * evalRealPoly (conicYCoeffC Q2) x -
      Q2.c * evalRealPoly (conicYCoeffC Q1) x) * y +
      (evalRealPoly (conicYCoeffB Q1) x * evalRealPoly (conicYCoeffC Q2) x -
       evalRealPoly (conicYCoeffB Q2) x * evalRealPoly (conicYCoeffC Q1) x)) = (0 : CReal) := by
    grind
  by_cases hy : y = (0 : CReal)
  · subst hy
    have hc1 : evalRealPoly (conicYCoeffC Q1) x = (0 : CReal) := by grind
    have hc2 : evalRealPoly (conicYCoeffC Q2) x = (0 : CReal) := by grind
    rw [hc1, hc2]; grind
  · have hq0 := (CReal.mul_eq_zero_iff.mp hquad).resolve_left hy
    grind

private theorem conic_vertical_minors_zero (Q1 Q2 : Conic2D) (x y1 y2 : CReal)
    (hc : Q1.c ≠ (0 : CReal) ∨ Q2.c ≠ (0 : CReal)) (hyne : y1 ≠ y2)
    (h11 : Q1.eval (x, y1) = (0 : CReal)) (h21 : Q2.eval (x, y1) = (0 : CReal))
    (h12 : Q1.eval (x, y2) = (0 : CReal)) (h22 : Q2.eval (x, y2) = (0 : CReal)) :
    evalRealPoly (conicMinorAC Q1 Q2) x = (0 : CReal) ∧
    evalRealPoly (conicMinorAB Q1 Q2) x = (0 : CReal) ∧
    evalRealPoly (conicMinorBC Q1 Q2) x = (0 : CReal) := by
  rw [evalRealPoly_conicY] at h11 h21 h12 h22
  have hAC : evalRealPoly (conicMinorAC Q1 Q2) x =
      Q1.c * evalRealPoly (conicYCoeffC Q2) x - Q2.c * evalRealPoly (conicYCoeffC Q1) x := by
    unfold conicMinorAC
    rw [evalRealPoly_rPolySub, evalRealPoly_rPolyScale, evalRealPoly_rPolyScale]
  have hAB : evalRealPoly (conicMinorAB Q1 Q2) x =
      Q1.c * evalRealPoly (conicYCoeffB Q2) x - Q2.c * evalRealPoly (conicYCoeffB Q1) x := by
    unfold conicMinorAB
    rw [evalRealPoly_rPolySub, evalRealPoly_rPolyScale, evalRealPoly_rPolyScale]
  have hBC : evalRealPoly (conicMinorBC Q1 Q2) x =
      evalRealPoly (conicYCoeffB Q1) x * evalRealPoly (conicYCoeffC Q2) x -
      evalRealPoly (conicYCoeffB Q2) x * evalRealPoly (conicYCoeffC Q1) x := by
    unfold conicMinorBC
    rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul, evalRealPoly_rPolyMul]
  have hl1 : evalRealPoly (conicMinorAB Q1 Q2) x * y1 + evalRealPoly (conicMinorAC Q1 Q2) x =
      (0 : CReal) := by rw [hAC, hAB]; grind
  have hl2 : evalRealPoly (conicMinorAB Q1 Q2) x * y2 + evalRealPoly (conicMinorAC Q1 Q2) x =
      (0 : CReal) := by rw [hAC, hAB]; grind
  have hsub : evalRealPoly (conicMinorAB Q1 Q2) x * (y1 - y2) = (0 : CReal) := by grind
  have hab0 : evalRealPoly (conicMinorAB Q1 Q2) x = (0 : CReal) :=
    (CReal.mul_eq_zero_iff.mp hsub).resolve_right (fun h => hyne (by grind))
  have hac0 : evalRealPoly (conicMinorAC Q1 Q2) x = (0 : CReal) := by grind
  refine ⟨hac0, hab0, ?_⟩
  rcases hc with hc1 | hc2
  · have hmul : Q1.c * evalRealPoly (conicMinorBC Q1 Q2) x = (0 : CReal) := by
      rw [hBC]
      rw [hAC] at hac0
      rw [hAB] at hab0
      grind
    exact (CReal.mul_eq_zero_iff.mp hmul).resolve_left hc1
  · have hmul : Q2.c * evalRealPoly (conicMinorBC Q1 Q2) x = (0 : CReal) := by
      rw [hBC]
      rw [hAC] at hac0
      rw [hAB] at hab0
      grind
    exact (CReal.mul_eq_zero_iff.mp hmul).resolve_left hc2

/-- **Vertical-Pair Double-Root Factoring Theorem:** whenever two conics (`Q1.c ≠ 0 ∨ Q2.c ≠ 0`)
share two distinct intersections `(x0, y1)` and `(x0, y2)` on the same vertical line `x = x0`,
`(x - x0)²` divides `conicResultantYPoly Q1 Q2` identically! -/
public theorem conic_vertical_pair_double_root (Q1 Q2 : Conic2D) (x0 y1 y2 : CReal)
    (hc : Q1.c ≠ (0 : CReal) ∨ Q2.c ≠ (0 : CReal)) (hyne : y1 ≠ y2)
    (h11 : Q1.eval (x0, y1) = (0 : CReal)) (h21 : Q2.eval (x0, y1) = (0 : CReal))
    (h12 : Q1.eval (x0, y2) = (0 : CReal)) (h22 : Q2.eval (x0, y2) = (0 : CReal)) :
    ∃ s : List CReal, ∀ x : CReal,
      evalRPoly (conicResultantYPoly Q1 Q2) x =
        (x - x0) * (x - x0) * evalRPoly s x := by
  obtain ⟨hac0, hab0, hbc0⟩ := conic_vertical_minors_zero Q1 Q2 x0 y1 y2 hc hyne h11 h21 h12 h22
  have hneAC : conicMinorAC Q1 Q2 ≠ [] := by
    simp [conicMinorAC, conicYCoeffC, rPolySub, rPolyAdd, rPolyNeg, rPolyScale]
  have hneAB : conicMinorAB Q1 Q2 ≠ [] := by
    simp [conicMinorAB, conicYCoeffB, rPolySub, rPolyAdd, rPolyNeg, rPolyScale]
  have hneBC : conicMinorBC Q1 Q2 ≠ [] := by
    simp [conicMinorBC, conicYCoeffB, conicYCoeffC, rPolySub, rPolyAdd, rPolyNeg, rPolyScale,
      rPolyMul]
  obtain ⟨qac, _, _, hqac⟩ := evalRealPoly_factor_of_root hneAC hac0
  obtain ⟨qab, _, _, hqab⟩ := evalRealPoly_factor_of_root hneAB hab0
  obtain ⟨qbc, _, _, hqbc⟩ := evalRealPoly_factor_of_root hneBC hbc0
  refine ⟨rPolySub (rPolyMul qac qac) (rPolyMul qab qbc), fun x => ?_⟩
  rw [evalRPoly_conicResultantYPoly]
  simp only [evalRPoly_eq_flint]
  rw [hqac x, hqab x, hqbc x, evalRealPoly_rPolySub, evalRealPoly_rPolyMul, evalRealPoly_rPolyMul]
  grind

private theorem conic_at_most_two_on_vertical (Q : Conic2D) (hc : Q.c ≠ (0 : CReal))
    (x y1 y2 y3 : CReal) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (e1 : Q.eval (x, y1) = (0 : CReal)) (e2 : Q.eval (x, y2) = (0 : CReal))
    (e3 : Q.eval (x, y3) = (0 : CReal)) : False := by
  have hnd : PairwiseNe [y1, y2, y3] :=
    ⟨fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> assumption,
     ⟨fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact h23,
      ⟨fun _ h => by simp at h, trivial⟩⟩⟩
  have hEval : ∀ y ∈ [y1, y2, y3],
      evalRealPoly [evalRealPoly (conicYCoeffC Q) x, evalRealPoly (conicYCoeffB Q) x, Q.c] y =
        (0 : CReal) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    have h0 : Q.eval (x, y) = (0 : CReal) := by
      rcases hy with rfl | rfl | rfl <;> assumption
    rw [evalRealPoly_conicY] at h0
    simp only [evalRealPoly]
    grind
  have hall := evalRealPoly_eq_zero_of_too_many_roots _ [y1, y2, y3] hnd (by simp) hEval
  exact hc (hall Q.c (by simp))

private theorem list_natShifts_pairwiseNe (x0 : CReal) :
    ∀ (s n : Nat),
      PairwiseNe ((List.range n).map fun k => x0 + CReal.ofRat (((s + k + 1 : Nat) : Rat))) := by
  intro s n
  induction n generalizing s with
  | zero => trivial
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨k, _, rfl⟩
      intro heq
      dsimp only [Function.comp_apply] at heq
      have hrat : CReal.ofRat (((s + 0 + 1 : Nat) : Rat)) =
          CReal.ofRat (((s + (k + 1) + 1 : Nat) : Rat)) := by grind
      have hn := Rat.natCast_inj.mp (CReal.ofRat_inj.mp hrat)
      omega
    · have hih := ih (s + 1)
      have hmap : ((List.range m).map ((fun k => x0 + CReal.ofRat (((s + k + 1 : Nat) : Rat))) ∘
          Nat.succ)) = (List.range m).map fun k =>
            x0 + CReal.ofRat (((s + 1 + k + 1 : Nat) : Rat)) := by
        apply List.map_congr_left
        intro k _
        dsimp only [Function.comp_apply]
        congr 3
        omega
      rw [hmap]
      exact hih

private theorem evalRealPoly_cancel_linear_double_root {p q s : List CReal} {x0 x1 : CReal}
    (hne : x1 ≠ x0) (hpq : ∀ x, evalRealPoly p x = (x - x0) * evalRealPoly q x)
    (hps : ∀ x, evalRealPoly p x = (x - x1) * (x - x1) * evalRealPoly s x) :
    ∃ s' : List CReal, ∀ x : CReal, evalRealPoly q x = (x - x1) * (x - x1) * evalRealPoly s' x := by
  by_cases hqnil : q = []
  · subst hqnil; exact ⟨[], fun x => by simp [evalRealPoly, CReal.mul_zero]⟩
  · have hqx1 : evalRealPoly q x1 = (0 : CReal) := by
      have h1 := hpq x1
      rw [hps x1] at h1
      have h0 : (x1 - x0) * evalRealPoly q x1 = (0 : CReal) := by grind
      exact (CReal.mul_eq_zero_iff.mp h0).resolve_left (fun h => hne (by grind))
    obtain ⟨q1, _, _, hq1⟩ := evalRealPoly_factor_of_root hqnil hqx1
    by_cases hq1nil : q1 = []
    · subst hq1nil
      refine ⟨[], fun x => ?_⟩
      rw [hq1 x]; simp [evalRealPoly, CReal.mul_zero]
    · have hq1x1 : evalRealPoly q1 x1 = (0 : CReal) := by
        let diff := rPolySub (rPolyMul [-x0, (1 : CReal)] q1) (rPolyMul [-x1, (1 : CReal)] s)
        let pts := (List.range diff.length).map fun k => x1 + CReal.ofRat (((k + 1 : Nat) : Rat))
        have hnd : PairwiseNe pts := by
          simpa [pts] using list_natShifts_pairwiseNe x1 0 diff.length
        have hlen : diff.length ≤ pts.length := by simp [pts]
        have hroots : ∀ y ∈ pts, evalRealPoly diff y = (0 : CReal) := by
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨k, _, rfl⟩
          have hyne : x1 + CReal.ofRat (((k + 1 : Nat) : Rat)) ≠ x1 := by
            intro h
            have h0 : CReal.ofRat (((k + 1 : Nat) : Rat)) = CReal.ofRat ((0 : Nat) : Rat) := by
              have hz : CReal.ofRat ((0 : Nat) : Rat) = (0 : CReal) := rfl
              rw [hz]; grind
            have hn := Rat.natCast_inj.mp (CReal.ofRat_inj.mp h0)
            omega
          have hpEq := (hpq (x1 + CReal.ofRat (((k + 1 : Nat) : Rat)))).symm.trans
            (hps (x1 + CReal.ofRat (((k + 1 : Nat) : Rat))))
          rw [hq1] at hpEq
          have hfac : (x1 + CReal.ofRat (((k + 1 : Nat) : Rat)) - x1) *
              ((x1 + CReal.ofRat (((k + 1 : Nat) : Rat)) - x0) *
                evalRealPoly q1 (x1 + CReal.ofRat (((k + 1 : Nat) : Rat))) -
               (x1 + CReal.ofRat (((k + 1 : Nat) : Rat)) - x1) *
                evalRealPoly s (x1 + CReal.ofRat (((k + 1 : Nat) : Rat)))) = (0 : CReal) := by
            grind
          have hd0 := (CReal.mul_eq_zero_iff.mp hfac).resolve_left (fun h => hyne (by grind))
          dsimp only [diff]
          rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul, evalRealPoly_rPolyMul]
          simp only [evalRealPoly]
          grind
        have hall := evalRealPoly_eq_zero_of_too_many_roots diff pts hnd hlen hroots
        have hatx1 : evalRealPoly diff x1 = (0 : CReal) := by
          have hallZ : ∀ (l : List CReal),
              (∀ c ∈ l, c = (0 : CReal)) → evalRealPoly l x1 = (0 : CReal) := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a as ih =>
              intro h
              simp only [evalRealPoly, h a (by simp), ih (fun c hc => h c (by simp [hc])),
                CReal.mul_zero, CReal.add_zero]
          exact hallZ diff hall
        dsimp only [diff] at hatx1
        rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul, evalRealPoly_rPolyMul] at hatx1
        simp only [evalRealPoly] at hatx1
        have hmul0 : (x1 - x0) * evalRealPoly q1 x1 = (0 : CReal) := by grind
        exact (CReal.mul_eq_zero_iff.mp hmul0).resolve_left (fun h => hne (by grind))
      obtain ⟨q2, _, _, hq2⟩ := evalRealPoly_factor_of_root hq1nil hq1x1
      exact ⟨q2, fun x => by rw [hq1 x, hq2 x]; grind⟩

private theorem poly_zero_of_mult_roots :
    ∀ (n : Nat) (p : List CReal) (pts : List Pt2),
      p.length ≤ n →
      PairwiseNe pts →
      p.length ≤ pts.length →
      (∀ pt ∈ pts, evalRealPoly p pt.1 = (0 : CReal)) →
      (∀ p1 ∈ pts, ∀ p2 ∈ pts, p1.1 = p2.1 → p1.2 ≠ p2.2 →
        ∃ s : List CReal, ∀ x : CReal,
          evalRealPoly p x = (x - p1.1) * (x - p1.1) * evalRealPoly s x) →
      (∀ x : CReal, ∀ p1 ∈ pts, ∀ p2 ∈ pts, ∀ p3 ∈ pts,
        p1.1 = x → p2.1 = x → p3.1 = x → p1 = p2 ∨ p1 = p3 ∨ p2 = p3) →
      ∀ c ∈ p, c = (0 : CReal) := by
  intro n
  induction n with
  | zero =>
    intro p _ hpn _ _ _ _ _ c hc
    cases p with
    | nil => simp at hc
    | cons _ _ => simp at hpn
  | succ k ih =>
    intro p pts hpn hnd hlen hroots hdbl hmax2
    cases p with
    | nil => intro _ hc; simp at hc
    | cons a as =>
      cases pts with
      | nil => simp at hlen
      | cons p0 rest =>
        obtain ⟨q, hqlen, _, hqeval⟩ :=
          evalRealPoly_factor_of_root (p := a :: as) (by simp) (hroots p0 (by simp))
        have hnotMem_all0 : ∀ (l : List CReal), (∀ c ∈ l, c = (0 : CReal)) →
            ∀ x : CReal, evalRealPoly l x = (0 : CReal) := by
          intro l h x
          induction l with
          | nil => rfl
          | cons b bs ihb =>
            simp only [evalRealPoly, h b (by simp), ihb (fun c hc => h c (by simp [hc])),
              CReal.mul_zero, CReal.add_zero]
        have hfinish_of_q0 : (∀ c ∈ q, c = (0 : CReal)) → ∀ c ∈ (a :: as), c = (0 : CReal) := by
          intro hq0
          have hpeval0 : ∀ x : CReal, evalRealPoly (a :: as) x = (0 : CReal) := fun x => by
            rw [hqeval x, hnotMem_all0 q hq0 x, CReal.mul_zero]
          let zpts := (List.range (a :: as).length).map fun j =>
            CReal.ofRat (((j + 1 : Nat) : Rat))
          have hznd : PairwiseNe zpts := by
            have := list_natShifts_pairwiseNe (0 : CReal) 0 (a :: as).length
            simpa [zpts, CReal.zero_add] using this
          exact evalRealPoly_eq_zero_of_too_many_roots (a :: as) zpts hznd
            (by simp [zpts]) (fun y _ => hpeval0 y)
        by_cases hpair : ∃ p1 ∈ rest, p1.1 = p0.1
        · rcases hpair with ⟨p1, hp1mem, hp1x⟩
          have hp01ne : p0 ≠ p1 := hnd.1 p1 hp1mem
          have hyne : p0.2 ≠ p1.2 := fun hy => hp01ne (Prod.ext hp1x.symm hy)
          obtain ⟨s0, hs0⟩ := hdbl p0 (by simp) p1 (by simp [hp1mem]) hp1x.symm hyne
          by_cases hqnil : q = []
          · exact hfinish_of_q0 (by simp [hqnil])
          · have hqx0 : evalRealPoly q p0.1 = (0 : CReal) := by
              -- Direct: `q(p0.1) = 0` from `(x - p0.1) * q(x) = (x - p0.1)^2 * s0(x)`
              let diff := rPolySub q (rPolyMul [-p0.1, (1 : CReal)] s0)
              let dpts := (List.range diff.length).map fun j =>
                p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat))
              have hdnd : PairwiseNe dpts := by
                simpa [dpts] using list_natShifts_pairwiseNe p0.1 0 diff.length
              have hdroots : ∀ y ∈ dpts, evalRealPoly diff y = (0 : CReal) := by
                intro y hy
                rw [List.mem_map] at hy
                rcases hy with ⟨j, _, rfl⟩
                have hyne' : p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat)) ≠ p0.1 := by
                  intro h
                  have h0 : CReal.ofRat (((j + 1 : Nat) : Rat)) =
                      CReal.ofRat ((0 : Nat) : Rat) := by
                    have hz : CReal.ofRat ((0 : Nat) : Rat) = (0 : CReal) := rfl
                    rw [hz]; grind
                  have hn := Rat.natCast_inj.mp (CReal.ofRat_inj.mp h0)
                  omega
                have hEq := (hqeval (p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat)))).symm.trans
                  (hs0 (p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat))))
                have hfac : (p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat)) - p0.1) *
                    (evalRealPoly q (p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat))) -
                     (p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat)) - p0.1) *
                      evalRealPoly s0 (p0.1 + CReal.ofRat (((j + 1 : Nat) : Rat)))) =
                    (0 : CReal) := by grind
                have hd0 := (CReal.mul_eq_zero_iff.mp hfac).resolve_left (fun h => hyne' (by grind))
                dsimp only [diff]
                rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul]
                simp only [evalRealPoly]; grind
              have hall := evalRealPoly_eq_zero_of_too_many_roots diff dpts hdnd
                (by simp [dpts]) hdroots
              have hat := hnotMem_all0 diff hall p0.1
              dsimp only [diff] at hat
              rw [evalRealPoly_rPolySub, evalRealPoly_rPolyMul] at hat
              simp only [evalRealPoly] at hat
              grind
            obtain ⟨q2, hq2len, _, hq2eval⟩ := evalRealPoly_factor_of_root hqnil hqx0
            -- Remove `p1` from `rest` via explicit list split
            obtain ⟨l1, l2, hrestEq⟩ := List.append_of_mem hp1mem
            let rest' := l1 ++ l2
            have hrest'_len : rest'.length + 1 = rest.length := by
              rw [hrestEq]; simp [rest']; omega
            have hrest'_sub : ∀ z ∈ rest', z ∈ rest ∧ z ≠ p1 := by
              intro z hz
              have hndR : PairwiseNe (l1 ++ p1 :: l2) := hrestEq ▸ hnd.2
              have hsub_mem : z ∈ rest := by
                dsimp only [rest'] at hz
                rw [hrestEq]; simp only [List.mem_append, List.mem_cons] at hz ⊢
                rcases hz with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
              have hne1 : z ≠ p1 := by
                have haux : ∀ (u v : List Pt2), PairwiseNe (u ++ p1 :: v) →
                    ∀ w ∈ u ++ v, w ≠ p1 := by
                  intro u v
                  induction u with
                  | nil =>
                    intro hpn' w hw heq
                    exact hpn'.1 w (by simp at hw; exact hw) heq.symm
                  | cons u0 us ihu =>
                    intro hpn' w hw
                    simp only [List.cons_append, List.mem_cons] at hw
                    rcases hw with rfl | hrest''
                    · exact hpn'.1 p1 (by simp)
                    · exact ihu hpn'.2 w hrest''
                exact haux l1 l2 hndR z hz
              exact ⟨hsub_mem, hne1⟩
            have hrest'_nd : PairwiseNe rest' := by
              have hndR : PairwiseNe (l1 ++ p1 :: l2) := hrestEq ▸ hnd.2
              have haux : ∀ (u v : List Pt2), PairwiseNe (u ++ p1 :: v) → PairwiseNe (u ++ v) := by
                intro u v
                induction u with
                | nil => intro hpn'; exact hpn'.2
                | cons u0 us ihu =>
                  intro hpn'
                  simp only [List.cons_append] at hpn' ⊢
                  refine ⟨fun w hw => ?_, ihu hpn'.2⟩
                  apply hpn'.1 w
                  simp only [List.mem_append] at hw
                  simp only [List.mem_append, List.mem_cons]
                  rcases hw with h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inr h)
              exact haux l1 l2 hndR
            have hrest'_xne : ∀ z ∈ rest', z.1 ≠ p0.1 := by
              intro z hz hx
              have ⟨hzR, hzne1⟩ := hrest'_sub z hz
              have h3 := hmax2 p0.1 p0 (by simp) p1 (by simp [hp1mem]) z (by simp [hzR])
                rfl hp1x hx
              rcases h3 with h | h | h
              · exact hp01ne h
              · exact hnd.1 z hzR h
              · exact hzne1 h.symm
            have hq2_roots : ∀ z ∈ rest', evalRealPoly q2 z.1 = (0 : CReal) := by
              intro z hz
              have ⟨hzR, _⟩ := hrest'_sub z hz
              have h0 := hroots z (by simp [hzR])
              rw [hqeval z.1, hq2eval z.1] at h0
              have hxne := hrest'_xne z hz
              have hneSub : z.1 - p0.1 ≠ (0 : CReal) := fun h => hxne (by grind)
              have h1 := (CReal.mul_eq_zero_iff.mp h0).resolve_left hneSub
              exact (CReal.mul_eq_zero_iff.mp h1).resolve_left hneSub
            have hq2_dbl : ∀ z1 ∈ rest', ∀ z2 ∈ rest', z1.1 = z2.1 → z1.2 ≠ z2.2 →
                ∃ s : List CReal, ∀ x : CReal,
                  evalRealPoly q2 x = (x - z1.1) * (x - z1.1) * evalRealPoly s x := by
              intro z1 hz1 z2 hz2 hxeq hyne'
              have ⟨hz1R, _⟩ := hrest'_sub z1 hz1
              have ⟨hz2R, _⟩ := hrest'_sub z2 hz2
              obtain ⟨sp, hsp⟩ := hdbl z1 (by simp [hz1R]) z2 (by simp [hz2R]) hxeq hyne'
              have hxne := hrest'_xne z1 hz1
              obtain ⟨sq, hsq⟩ := evalRealPoly_cancel_linear_double_root hxne hqeval hsp
              exact evalRealPoly_cancel_linear_double_root hxne hq2eval hsq
            have hq2_max2 : ∀ x : CReal, ∀ z1 ∈ rest', ∀ z2 ∈ rest', ∀ z3 ∈ rest',
                z1.1 = x → z2.1 = x → z3.1 = x → z1 = z2 ∨ z1 = z3 ∨ z2 = z3 := by
              intro x z1 hz1 z2 hz2 z3 hz3
              exact hmax2 x z1 (by simp [(hrest'_sub z1 hz1).1])
                z2 (by simp [(hrest'_sub z2 hz2).1])
                z3 (by simp [(hrest'_sub z3 hz3).1])
            have hq2_0 : ∀ c ∈ q2, c = (0 : CReal) :=
              ih q2 rest' (by simp at hpn hqlen hq2len; omega) hrest'_nd
                (by simp at hlen hqlen hq2len; omega) hq2_roots hq2_dbl hq2_max2
            have hq0 : ∀ c ∈ q, c = (0 : CReal) := by
              let zpts := (List.range q.length).map fun j => CReal.ofRat (((j + 1 : Nat) : Rat))
              have hznd : PairwiseNe zpts := by
                have := list_natShifts_pairwiseNe (0 : CReal) 0 q.length
                simpa [zpts, CReal.zero_add] using this
              exact evalRealPoly_eq_zero_of_too_many_roots q zpts hznd (by simp [zpts])
                (fun y _ => by rw [hq2eval y, hnotMem_all0 q2 hq2_0 y, CReal.mul_zero])
            exact hfinish_of_q0 hq0
        · have hrest_xne : ∀ z ∈ rest, z.1 ≠ p0.1 := fun z hz hx => hpair ⟨z, hz, hx⟩
          have hq_roots : ∀ z ∈ rest, evalRealPoly q z.1 = (0 : CReal) := by
            intro z hz
            have h0 := hroots z (by simp [hz])
            rw [hqeval z.1] at h0
            exact (CReal.mul_eq_zero_iff.mp h0).resolve_left (fun h => hrest_xne z hz (by grind))
          have hq_dbl : ∀ z1 ∈ rest, ∀ z2 ∈ rest, z1.1 = z2.1 → z1.2 ≠ z2.2 →
              ∃ s : List CReal, ∀ x : CReal,
                evalRealPoly q x = (x - z1.1) * (x - z1.1) * evalRealPoly s x := by
            intro z1 hz1 z2 hz2 hxeq hyne'
            obtain ⟨sp, hsp⟩ := hdbl z1 (by simp [hz1]) z2 (by simp [hz2]) hxeq hyne'
            exact evalRealPoly_cancel_linear_double_root (hrest_xne z1 hz1) hqeval hsp
          have hq_max2 : ∀ x : CReal, ∀ z1 ∈ rest, ∀ z2 ∈ rest, ∀ z3 ∈ rest,
              z1.1 = x → z2.1 = x → z3.1 = x → z1 = z2 ∨ z1 = z3 ∨ z2 = z3 := by
            intro x z1 hz1 z2 hz2 z3 hz3
            exact hmax2 x z1 (by simp [hz1]) z2 (by simp [hz2]) z3 (by simp [hz3])
          have hq0 : ∀ c ∈ q, c = (0 : CReal) :=
            ih q rest (by simp at hpn hqlen; omega) hnd.2 (by simp at hlen hqlen; omega)
              hq_roots hq_dbl hq_max2
          exact hfinish_of_q0 hq0

/-- **Full Geometric Bézout's Theorem for Conics over `CReal` (`≤ 4` Intersections):**
for any two algebraic conics `Q1, Q2` (`Q1.c ≠ 0 ∨ Q2.c ≠ 0`) whose degree-`≤ 4` Sylvester
resultant `conicResultantYPoly Q1 Q2` is not identically zero, ANY list of pairwise-distinct
common intersection points in `CReal²` (including vertical secant pairs!) has length `≤ 4`! -/
public theorem conic_conic_bezout_le_four (Q1 Q2 : Conic2D)
    (hc : Q1.c ≠ (0 : CReal) ∨ Q2.c ≠ (0 : CReal))
    (hResNz : ∃ coeff ∈ conicResultantYPoly Q1 Q2, coeff ≠ (0 : CReal))
    (pts : List Pt2) (hnd : ListPairwiseNe pts)
    (hInter : ∀ pt ∈ pts, Q1.eval pt = (0 : CReal) ∧ Q2.eval pt = (0 : CReal)) :
    pts.length ≤ 4 := by
  apply Classical.byContradiction; intro hgt
  have hlen5 : (conicResultantYPoly Q1 Q2).length ≤ pts.length := by
    rw [conicResultantYPoly_length]; omega
  have hroots : ∀ pt ∈ pts, evalRealPoly (conicResultantYPoly Q1 Q2) pt.1 = (0 : CReal) := by
    intro pt hpt
    obtain ⟨h1, h2⟩ := hInter pt hpt
    simpa [evalRPoly_eq_flint] using conic_resultant_vanishes_at_inter Q1 Q2 pt.1 pt.2 h1 h2
  have hdbl : ∀ p1 ∈ pts, ∀ p2 ∈ pts, p1.1 = p2.1 → p1.2 ≠ p2.2 →
      ∃ s : List CReal, ∀ x : CReal,
        evalRealPoly (conicResultantYPoly Q1 Q2) x =
          (x - p1.1) * (x - p1.1) * evalRealPoly s x := by
    intro p1 hp1 p2 hp2 hx hy
    obtain ⟨h11, h21⟩ := hInter p1 hp1
    obtain ⟨h12, h22⟩ := hInter p2 hp2
    rcases p1 with ⟨x1, y1⟩
    rcases p2 with ⟨x2, y2⟩
    dsimp only at hx hy
    subst hx
    obtain ⟨s, hs⟩ := conic_vertical_pair_double_root Q1 Q2 x1 y1 y2 hc hy h11 h21 h12 h22
    exact ⟨s, fun x => by simpa [evalRPoly_eq_flint] using hs x⟩
  have hmax2 : ∀ x : CReal, ∀ p1 ∈ pts, ∀ p2 ∈ pts, ∀ p3 ∈ pts,
      p1.1 = x → p2.1 = x → p3.1 = x → p1 = p2 ∨ p1 = p3 ∨ p2 = p3 := by
    intro x p1 hp1 p2 hp2 p3 hp3 hx1 hx2 hx3
    apply Classical.byContradiction; intro hnone
    have h12 : p1.2 ≠ p2.2 := fun hy => hnone (Or.inl (Prod.ext (hx1.trans hx2.symm) hy))
    have h13 : p1.2 ≠ p3.2 := fun hy => hnone (Or.inr (Or.inl (Prod.ext (hx1.trans hx3.symm) hy)))
    have h23 : p2.2 ≠ p3.2 := fun hy => hnone (Or.inr (Or.inr (Prod.ext (hx2.trans hx3.symm) hy)))
    rcases hc with hc1 | hc2
    · exact conic_at_most_two_on_vertical Q1 hc1 x p1.2 p2.2 p3.2 h12 h13 h23
        (by rw [← hx1]; exact (hInter p1 hp1).1)
        (by rw [← hx2]; exact (hInter p2 hp2).1)
        (by rw [← hx3]; exact (hInter p3 hp3).1)
    · exact conic_at_most_two_on_vertical Q2 hc2 x p1.2 p2.2 p3.2 h12 h13 h23
        (by rw [← hx1]; exact (hInter p1 hp1).2)
        (by rw [← hx2]; exact (hInter p2 hp2).2)
        (by rw [← hx3]; exact (hInter p3 hp3).2)
  have hall0 := poly_zero_of_mult_roots (conicResultantYPoly Q1 Q2).length
    (conicResultantYPoly Q1 Q2) pts (Nat.le_refl _) (listPairwiseNe_to_flint hnd)
    hlen5 hroots hdbl hmax2
  rcases hResNz with ⟨c, hcmem, hcne⟩
  exact hcne (hall0 c hcmem)

/-! ## 3. Stereographic Circle Arcs, Tilted-Plane Conics, & Monotone Parameter Subdivision -/

/-- Exact stereographic arc incidence: every point `stereoCirclePt cx cy r t` lies identically
on `Conic2D.circle cx cy r` over `CReal`! -/
public theorem stereoCirclePt_on_circle (cx cy r t : CReal) :
    (Conic2D.circle cx cy r).eval (stereoCirclePt cx cy r t) = (0 : CReal) := by
  unfold Conic2D.circle Conic2D.eval stereoCirclePt
  dsimp only
  have hden_pos : (0 : CReal) < (1 : CReal) + t * t := by
    have h01 : (0 : CReal) < (1 : CReal) := CReal.zero_lt_one
    have hsq := CReal.sq_nonneg t
    grind
  have hden_ne : (1 : CReal) + t * t ≠ (0 : CReal) := hden_pos.2.symm
  have hcan : ((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹ = (1 : CReal) :=
    CReal.mul_inv_cancel hden_ne
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  have hmul : (((cx + r * ((1 : CReal) - t * t) * ((1 : CReal) + t * t)⁻¹) - cx) *
      ((cx + r * ((1 : CReal) - t * t) * ((1 : CReal) + t * t)⁻¹) - cx) +
      ((cy + r * ((2 : CReal) * t) * ((1 : CReal) + t * t)⁻¹) - cy) *
      ((cy + r * ((2 : CReal) * t) * ((1 : CReal) + t * t)⁻¹) - cy) - r * r) *
      (((1 : CReal) + t * t) * ((1 : CReal) + t * t)) = (0 : CReal) := by
    calc (((cx + r * ((1 : CReal) - t * t) * ((1 : CReal) + t * t)⁻¹) - cx) *
          ((cx + r * ((1 : CReal) - t * t) * ((1 : CReal) + t * t)⁻¹) - cx) +
          ((cy + r * ((2 : CReal) * t) * ((1 : CReal) + t * t)⁻¹) - cy) *
          ((cy + r * ((2 : CReal) * t) * ((1 : CReal) + t * t)⁻¹) - cy) - r * r) *
          (((1 : CReal) + t * t) * ((1 : CReal) + t * t))
        = r * r * (((1 : CReal) - t * t) * ((1 : CReal) - t * t)) *
            ((((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹) *
             (((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹)) +
          r * r * (((2 : CReal) * t) * ((2 : CReal) * t)) *
            ((((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹) *
             (((1 : CReal) + t * t) * ((1 : CReal) + t * t)⁻¹)) -
          r * r * (((1 : CReal) + t * t) * ((1 : CReal) + t * t)) := by grind
      _ = r * r * (((1 : CReal) - t * t) * ((1 : CReal) - t * t)) +
          r * r * (((2 : CReal) * t) * ((2 : CReal) * t)) -
          r * r * (((1 : CReal) + t * t) * ((1 : CReal) + t * t)) := by rw [hcan]; grind
      _ = (0 : CReal) := by grind
  have hden2 : ((1 : CReal) + t * t) * ((1 : CReal) + t * t) ≠ (0 : CReal) := fun h =>
    (CReal.mul_eq_zero_iff.mp h).elim hden_ne hden_ne
  have hcirc := (CReal.mul_eq_zero_iff.mp hmul).resolve_right hden2
  grind

/-- Exact conic discriminant classifications: ellipse / tilted-cylinder cap (`Δ < 0`),
parabola (`Δ = 0`), hyperbola (`Δ > 0`). -/
public theorem conic_disc_classes {cx cy rx ry k r cosTilt : CReal}
    (hrx : (0 : CReal) < rx) (hry : (0 : CReal) < ry) (hct : cosTilt ≠ (0 : CReal)) :
    (Conic2D.ellipse cx cy rx ry).disc < (0 : CReal) ∧
    (Conic2D.ofPlaneCylinder r cosTilt).disc < (0 : CReal) ∧
    (Conic2D.parabola k).disc = (0 : CReal) ∧
    (0 : CReal) < (Conic2D.hyperbola cx cy rx ry).disc := by
  have hrx2 : (0 : CReal) < rx * rx := cReal_mul_pos hrx hrx
  have hry2 : (0 : CReal) < ry * ry := cReal_mul_pos hry hry
  have hct2 : (0 : CReal) < cosTilt * cosTilt := by
    have hnn := CReal.sq_nonneg cosTilt
    have hne : cosTilt * cosTilt ≠ (0 : CReal) := fun h =>
      (CReal.mul_eq_zero_iff.mp h).elim hct hct
    exact ⟨hnn, fun h => hne h.symm⟩
  have hprod : (0 : CReal) < (rx * rx) * (ry * ry) := cReal_mul_pos hrx2 hry2
  unfold Conic2D.disc Conic2D.ellipse Conic2D.ofPlaneCylinder Conic2D.parabola Conic2D.hyperbola
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Strict monotonicity of sorted real breakpoints: `i < j → pts[i] < pts[j]`. -/
public theorem strictlySortedReal_lt :
    ∀ (pts : List CReal), StrictlySortedReal pts →
      ∀ (i j : Nat) (hi : i < pts.length) (hj : j < pts.length), i < j → pts[i]'hi < pts[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | [_], _, i, j, hi, hj, hij => by simp at hi hj; omega
  | a :: b :: rest, ⟨hab, hrest⟩, i, j, hi, hj, hij => by
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        cases j' with
        | zero => exact hab
        | succ j'' =>
          have hbj := strictlySortedReal_lt (b :: rest) hrest 0 (j'' + 1)
            (by simp) (by simp only [List.length_cons] at hj ⊢; omega) (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbj
          grind
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact strictlySortedReal_lt (b :: rest) hrest i' j'
          (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- **Monotone Parameter Subdivision Partition Soundness:** for any strictly sorted breakpoints
`t_0 < t_1 < ... < t_k`, every `t ∈ [t_0, t_k]` either equals some breakpoint or falls in a unique
open sub-interval `(t_i, t_{i+1})`, and if all intersection roots of `f` lie in `pts`, then every
open sub-interval is strictly root-free! -/
public theorem monotone_subdiv_partition (pts : List CReal) (hsort : StrictlySortedReal pts)
    (hge : 2 ≤ pts.length) (t : CReal)
    (hlo : pts[0]'(by omega) ≤ t) (hhi : t ≤ pts[pts.length - 1]'(by omega)) :
    (∃ (i : Nat) (hi : i < pts.length), t = pts[i]'hi) ∨
    (∃ i : Nat, InSubdivOpenInterval pts i t ∧
      ∀ j : Nat, InSubdivOpenInterval pts j t → j = i) := by
  have hex : ∀ (l : List CReal), StrictlySortedReal l → (h2 : 2 ≤ l.length) →
      l[0]'(by omega) ≤ t → t ≤ l[l.length - 1]'(by omega) →
      (∃ (i : Nat) (hi : i < l.length), t = l[i]'hi) ∨
      (∃ i : Nat, InSubdivOpenInterval l i t) := by
    intro l
    induction l with
    | nil => intro _ h2; simp at h2
    | cons a rest ih =>
      intro hs h2 ha hb
      cases rest with
      | nil => simp at h2
      | cons b rest' =>
        by_cases hta : t = a
        · exact Or.inl ⟨0, by simp, hta⟩
        · have halt : a < t := ⟨ha, fun h => hta h.symm⟩
          by_cases htb : t < b
          · exact Or.inr ⟨0, by simp, halt, htb⟩
          · have hble : b ≤ t := by grind
            cases rest' with
            | nil =>
              have hteq : t = b := by
                simp only [List.length_cons, List.length_nil] at hb
                change t ≤ b at hb
                grind
              exact Or.inl ⟨1, by simp, hteq⟩
            | cons c rest'' =>
              have hrec := ih hs.2 (by simp) hble (by
                simpa [List.length_cons] using hb)
              rcases hrec with ⟨i, hi, rfl⟩ | ⟨i, hi, h1, h2'⟩
              · exact Or.inl ⟨i + 1, by simp; omega, rfl⟩
              · exact Or.inr ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, h1, h2'⟩
  rcases hex pts hsort hge hlo hhi with hmem | ⟨i, hi⟩
  · exact Or.inl hmem
  · refine Or.inr ⟨i, hi, fun j hj => ?_⟩
    rcases hi with ⟨hi1, ha1, hb1⟩
    rcases hj with ⟨hj1, ha2, hb2⟩
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : pts[j + 1]'hj1 ≤ pts[i]'(Nat.lt_of_succ_lt hi1) := by
        by_cases heq : j + 1 = i
        · subst heq; exact CReal.le_refl _
        · exact (strictlySortedReal_lt pts hsort (j + 1) i hj1
            (Nat.lt_of_succ_lt hi1) (by omega)).1
      grind
    · have hle : pts[i + 1]'hi1 ≤ pts[j]'(Nat.lt_of_succ_lt hj1) := by
        by_cases heq : i + 1 = j
        · subst heq; exact CReal.le_refl _
        · exact (strictlySortedReal_lt pts hsort (i + 1) j hi1
            (Nat.lt_of_succ_lt hj1) (by omega)).1
      grind

public theorem monotone_subdiv_inter_free (pts : List CReal) (hsort : StrictlySortedReal pts)
    (f : CReal → CReal)
    (hRootsIn : ∀ t : CReal, f t = (0 : CReal) → ∃ (i : Nat) (hi : i < pts.length), t = pts[i]'hi)
    (i : Nat) (t : CReal) (ht : InSubdivOpenInterval pts i t) :
    f t ≠ (0 : CReal) := by
  intro hf0
  rcases hRootsIn t hf0 with ⟨j, hj, rfl⟩
  rcases ht with ⟨hi1, hlo, hhi⟩
  by_cases hji : j ≤ i
  · by_cases heq : j = i
    · subst heq; grind
    · have := strictlySortedReal_lt pts hsort j i hj (Nat.lt_of_succ_lt hi1) (by omega)
      grind
  · have hge : i + 1 ≤ j := by omega
    by_cases heq : i + 1 = j
    · subst heq; grind
    · have := strictlySortedReal_lt pts hsort (i + 1) j hi1 hj (by omega)
      grind

/-! ## 4. Exact Cyclic Angular Order & Curvature Tie-Breaker Soundness -/

private theorem int_mul_bound_of_abs {a b B : Int} (_hB : 0 ≤ B)
    (ha1 : -B ≤ a) (ha2 : a ≤ B) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(B * B) ≤ a * b ∧ a * b ≤ B * B := by
  have h1 : 0 ≤ (B - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (B - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (B + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  grind

private theorem int_nonneg_of_mul_pos {k x : Int} (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have := Int.mul_pos hk (show 0 < -x by omega)
    grind

private theorem int_eq_zero_of_mul_pos {k x : Int} (hk : 0 < k) (h : k * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · omega
  · exact h2

private theorem int_nonneg_of_mul_neg {k x : Int} (hk : k < 0) (h : k * x ≤ 0) : 0 ≤ x := by
  have h' : 0 ≤ (-k) * x := by grind
  exact int_nonneg_of_mul_pos (by omega) h'

private theorem int_eq_zero_of_mul_neg {k x : Int} (hk : k < 0) (h : k * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · omega
  · exact h2

/-- Exact signed-64 overflow safety of 2D tangent cross product `ax*by - ay*bx` for bounded
tangents (`|ax|, |ay|, |bx|, |by| <= 2^20`). -/
public theorem dcel2dAngleLt_cross_in_i64 {ax ay bx by_ ka kb : Int}
    (ha : dcel2dTangentBounded ax ay ka) (hb : dcel2dTangentBounded bx by_ kb) :
    -2 ^ 42 ≤ ax * by_ - ay * bx ∧ ax * by_ - ay * bx ≤ 2 ^ 42 := by
  unfold dcel2dTangentBounded dcel2dTangentBound at ha hb
  have h1 := int_mul_bound_of_abs (B := 1048576) (by omega) ha.1 ha.2.1 hb.2.2.1 hb.2.2.2.1
  have h2 := int_mul_bound_of_abs (B := 1048576) (by omega) ha.2.2.1 ha.2.2.2.1 hb.1 hb.2.1
  omega

public theorem dcel2dAngleLt_irrefl (a : Dcel2DStarEntryModel) :
    ¬ dcel2dAngleLt a a := by
  unfold dcel2dAngleLt
  intro h
  rcases h with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
  · omega
  · have : a.tx * a.ty - a.ty * a.tx = 0 := by grind
    omega
  · omega

public theorem dcel2dAngleLt_asymm {a b : Dcel2DStarEntryModel}
    (hab : dcel2dAngleLt a b) : ¬ dcel2dAngleLt b a := by
  unfold dcel2dAngleLt at hab ⊢
  intro hba
  have hcr : b.tx * a.ty - b.ty * a.tx = -(a.tx * b.ty - a.ty * b.tx) := by grind
  rcases hab with h1 | ⟨he1, h2 | ⟨hcr1, hk1⟩⟩ <;>
    rcases hba with h3 | ⟨he2, h4 | ⟨hcr2, hk2⟩⟩ <;> omega

/-- Exact transitivity of the CCW cyclic angle + signed-curvature tie-breaker order across all
bounded nonzero outgoing half-edge tangents! -/
public theorem dcel2dAngleLt_trans {a b c : Dcel2DStarEntryModel}
    (ha : dcel2dTangentBounded a.tx a.ty a.kappa)
    (hb : dcel2dTangentBounded b.tx b.ty b.kappa)
    (hc : dcel2dTangentBounded c.tx c.ty c.kappa)
    (hab : dcel2dAngleLt a b) (hbc : dcel2dAngleLt b c) :
    dcel2dAngleLt a c := by
  unfold dcel2dAngleLt at hab hbc ⊢
  have hsame : ∀ (u v w : Dcel2DStarEntryModel),
      dcel2dTangentBounded u.tx u.ty u.kappa →
      dcel2dTangentBounded v.tx v.ty v.kappa →
      dcel2dTangentBounded w.tx w.ty w.kappa →
      dcel2dHalfPlane u.tx u.ty = dcel2dHalfPlane v.tx v.ty →
      dcel2dHalfPlane v.tx v.ty = dcel2dHalfPlane w.tx w.ty →
      0 ≤ u.tx * v.ty - u.ty * v.tx →
      0 ≤ v.tx * w.ty - v.ty * w.tx →
      0 ≤ u.tx * w.ty - u.ty * w.tx ∧
        (u.tx * w.ty - u.ty * w.tx = 0 →
          u.tx * v.ty - u.ty * v.tx = 0 ∧ v.tx * w.ty - v.ty * w.tx = 0) := by
    intro u v w hu hv hw h12 h23 c1 c2
    -- Determinant identity:
    -- `v.ty * (u × w) = u.ty * (v × w) + w.ty * (u × v)`
    -- `v.tx * (u × w) = u.tx * (v × w) + w.tx * (u × v)`
    have hidY : v.ty * (u.tx * w.ty - u.ty * w.tx) =
        u.ty * (v.tx * w.ty - v.ty * w.tx) + w.ty * (u.tx * v.ty - u.ty * v.tx) := by grind
    have hidX : v.tx * (u.tx * w.ty - u.ty * w.tx) =
        u.tx * (v.tx * w.ty - v.ty * w.tx) + w.tx * (u.tx * v.ty - u.ty * v.tx) := by grind
    unfold dcel2dHalfPlane at h12 h23
    unfold dcel2dTangentBounded at hu hv hw
    split at h12 <;> split at h12 <;> try omega
    · -- Upper half-plane `[0, π)`: `ty > 0 ∨ (ty = 0 ∧ tx > 0)`
      rename_i hupU hupV
      have hupW : 0 < w.ty ∨ w.ty = 0 ∧ 0 < w.tx := by
        split at h23 <;> split at h23 <;> first | assumption | omega
      by_cases hvy : 0 < v.ty
      · have huy : 0 ≤ u.ty := by rcases hupU with h | ⟨h, _⟩ <;> omega
        have hwy : 0 ≤ w.ty := by rcases hupW with h | ⟨h, _⟩ <;> omega
        have hrhs :
            0 ≤ u.ty * (v.tx * w.ty - v.ty * w.tx) + w.ty * (u.tx * v.ty - u.ty * v.tx) := by
          have p1 := Int.mul_nonneg huy c2
          have p2 := Int.mul_nonneg hwy c1
          omega
        have huw : 0 ≤ u.tx * w.ty - u.ty * w.tx :=
          int_nonneg_of_mul_pos hvy (by rw [hidY]; exact hrhs)
        refine ⟨huw, fun h0 => ?_⟩
        rw [h0, Int.mul_zero] at hidY
        have p1 := Int.mul_nonneg huy c2
        have p2 := Int.mul_nonneg hwy c1
        have hp1 : u.ty * (v.tx * w.ty - v.ty * w.tx) = 0 := by omega
        have hp2 : w.ty * (u.tx * v.ty - u.ty * v.tx) = 0 := by omega
        rcases hupU with huyPos | ⟨huy0, huxPos⟩
        · have hc20 : v.tx * w.ty - v.ty * w.tx = 0 := int_eq_zero_of_mul_pos huyPos hp1
          rcases hupW with hwyPos | ⟨hwy0, hwxPos⟩
          · exact ⟨int_eq_zero_of_mul_pos hwyPos hp2, hc20⟩
          · rw [hwy0] at h0; simp only [Int.mul_zero, Int.zero_sub, Int.neg_eq_zero] at h0
            have h1 := int_eq_zero_of_mul_pos huyPos (by grind : u.ty * w.tx = 0)
            omega
        · rw [huy0] at c1 h0; simp only [Int.zero_mul, Int.sub_zero] at c1 h0
          rcases hupW with hwyPos | ⟨hwy0, hwxPos⟩
          · have h1 := int_eq_zero_of_mul_pos huxPos h0
            omega
          · rw [hwy0] at c2
            have hvx0 : v.tx * 0 - v.ty * w.tx = -(v.ty * w.tx) := by grind
            rw [hvx0] at c2
            have hp := Int.mul_pos hvy hwxPos
            omega
      · have hvy0 : v.ty = 0 := by rcases hupV with h | ⟨h, _⟩ <;> omega
        have hvxPos : 0 < v.tx := by rcases hupV with h | ⟨_, h⟩ <;> omega
        rw [hvy0] at c1 c2
        have c1' : -(u.ty * v.tx) ≥ 0 := by grind
        have huy0 : u.ty = 0 := by
          rcases hupU with huyPos | ⟨h, _⟩
          · have hp := Int.mul_pos huyPos hvxPos; omega
          · exact h
        have huxPos : 0 < u.tx := by rcases hupU with h | ⟨_, h⟩ <;> omega
        have hwyNn : 0 ≤ w.ty := by rcases hupW with h | ⟨h, _⟩ <;> omega
        rw [huy0, hvy0]
        have huw : 0 ≤ u.tx * w.ty - 0 * w.tx := by
          have := Int.mul_nonneg (show 0 ≤ u.tx by omega) hwyNn; grind
        refine ⟨huw, fun h0 => ?_⟩
        have hwy0 : w.ty = 0 := int_eq_zero_of_mul_pos huxPos (by grind)
        rw [hwy0]; simp
    · -- Lower half-plane `[π, 2π)`: `ty < 0 ∨ (ty = 0 ∧ tx < 0)`
      rename_i hloU hloV
      have hloW : ¬ (0 < w.ty ∨ w.ty = 0 ∧ 0 < w.tx) := by
        split at h23 <;> split at h23 <;> first | assumption | omega
      have hlu : u.ty < 0 ∨ (u.ty = 0 ∧ u.tx < 0) := by omega
      have hlv : v.ty < 0 ∨ (v.ty = 0 ∧ v.tx < 0) := by omega
      have hlw : w.ty < 0 ∨ (w.ty = 0 ∧ w.tx < 0) := by omega
      by_cases hvy : v.ty < 0
      · have huy : u.ty ≤ 0 := by rcases hlu with h | ⟨h, _⟩ <;> omega
        have hwy : w.ty ≤ 0 := by rcases hlw with h | ⟨h, _⟩ <;> omega
        have hrhs :
            u.ty * (v.tx * w.ty - v.ty * w.tx) + w.ty * (u.tx * v.ty - u.ty * v.tx) ≤ 0 := by
          have p1 : (-u.ty) * (v.tx * w.ty - v.ty * w.tx) ≥ 0 := Int.mul_nonneg (by omega) c2
          have p2 : (-w.ty) * (u.tx * v.ty - u.ty * v.tx) ≥ 0 := Int.mul_nonneg (by omega) c1
          grind
        have huw : 0 ≤ u.tx * w.ty - u.ty * w.tx :=
          int_nonneg_of_mul_neg hvy (by rw [hidY]; exact hrhs)
        refine ⟨huw, fun h0 => ?_⟩
        rw [h0, Int.mul_zero] at hidY
        have p1 : (-u.ty) * (v.tx * w.ty - v.ty * w.tx) ≥ 0 := Int.mul_nonneg (by omega) c2
        have p2 : (-w.ty) * (u.tx * v.ty - u.ty * v.tx) ≥ 0 := Int.mul_nonneg (by omega) c1
        have hsum0 : (-u.ty) * (v.tx * w.ty - v.ty * w.tx) +
            (-w.ty) * (u.tx * v.ty - u.ty * v.tx) = 0 := by grind
        have hp1' : (-u.ty) * (v.tx * w.ty - v.ty * w.tx) = 0 := by omega
        have hp2' : (-w.ty) * (u.tx * v.ty - u.ty * v.tx) = 0 := by omega
        have hp1 : u.ty * (v.tx * w.ty - v.ty * w.tx) = 0 := by grind
        have hp2 : w.ty * (u.tx * v.ty - u.ty * v.tx) = 0 := by grind
        rcases hlu with huyNeg | ⟨huy0, huxNeg⟩
        · have hc20 : v.tx * w.ty - v.ty * w.tx = 0 := int_eq_zero_of_mul_neg huyNeg hp1
          rcases hlw with hwyNeg | ⟨hwy0, hwxNeg⟩
          · exact ⟨int_eq_zero_of_mul_neg hwyNeg hp2, hc20⟩
          · rw [hwy0] at h0; simp only [Int.mul_zero, Int.zero_sub, Int.neg_eq_zero] at h0
            have h1 := int_eq_zero_of_mul_neg huyNeg (by grind : u.ty * w.tx = 0)
            omega
        · rw [huy0] at c1 h0; simp only [Int.zero_mul, Int.sub_zero] at c1 h0
          rcases hlw with hwyNeg | ⟨hwy0, hwxNeg⟩
          · have h1 := int_eq_zero_of_mul_neg huxNeg h0
            omega
          · rw [hwy0] at c2
            have hvx0 : v.tx * 0 - v.ty * w.tx = -((-v.ty) * (-w.tx)) := by grind
            rw [hvx0] at c2
            have hp := Int.mul_pos (show 0 < -v.ty by omega) (show 0 < -w.tx by omega)
            omega
      · have hvy0 : v.ty = 0 := by rcases hlv with h | ⟨h, _⟩ <;> omega
        have hvxNeg : v.tx < 0 := by rcases hlv with h | ⟨_, h⟩ <;> omega
        rw [hvy0] at c1 c2
        have c1' : -(u.ty * v.tx) ≥ 0 := by grind
        have huy0 : u.ty = 0 := by
          rcases hlu with huyNeg | ⟨h, _⟩
          · have hp := Int.mul_pos (show 0 < -u.ty by omega) (show 0 < -v.tx by omega)
            have hneg : -(u.ty * v.tx) = -((-u.ty) * (-v.tx)) := by grind
            omega
          · exact h
        have huxNeg : u.tx < 0 := by rcases hlu with h | ⟨_, h⟩ <;> omega
        have hwyNp : w.ty ≤ 0 := by rcases hlw with h | ⟨h, _⟩ <;> omega
        rw [huy0, hvy0]
        have huw : 0 ≤ u.tx * w.ty - 0 * w.tx := by
          have := Int.mul_nonneg (show 0 ≤ -u.tx by omega) (show 0 ≤ -w.ty by omega)
          grind
        refine ⟨huw, fun h0 => ?_⟩
        have hwy0 : w.ty = 0 := int_eq_zero_of_mul_neg huxNeg (by grind)
        rw [hwy0]; simp
  rcases hab with h1 | ⟨he1, h2 | ⟨hcr1, hk1⟩⟩ <;> rcases hbc with h3 | ⟨he2, h4 | ⟨hcr2, hk2⟩⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · right; refine ⟨he1.trans he2, ?_⟩
    obtain ⟨hge, hz⟩ := hsame a b c ha hb hc he1 he2 (by omega) (by omega)
    by_cases h0 : a.tx * c.ty - a.ty * c.tx = 0
    · have := hz h0; omega
    · exact Or.inl (by omega)
  · right; refine ⟨he1.trans he2, ?_⟩
    obtain ⟨hge, hz⟩ := hsame a b c ha hb hc he1 he2 (by omega) (by omega)
    by_cases h0 : a.tx * c.ty - a.ty * c.tx = 0
    · have := hz h0; omega
    · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · right; refine ⟨he1.trans he2, ?_⟩
    obtain ⟨hge, hz⟩ := hsame a b c ha hb hc he1 he2 (by omega) (by omega)
    by_cases h0 : a.tx * c.ty - a.ty * c.tx = 0
    · have := hz h0; omega
    · exact Or.inl (by omega)
  · right; refine ⟨he1.trans he2, ?_⟩
    obtain ⟨hge, _⟩ := hsame a b c ha hb hc he1 he2 (by omega) (by omega)
    by_cases h0 : a.tx * c.ty - a.ty * c.tx = 0
    · exact Or.inr ⟨h0, by omega⟩
    · exact Or.inl (by omega)

/-! ## 5. Structural DCEL Totality, Cycle Partition, Star Bijection, & Euler Conservation -/

private theorem getD_eq_getElem_he (hes : List Dcel2DHeModel) {i : Nat} (hi : i < hes.length) :
    hes.getD i default = hes[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- From `Dcel2DTwinsOk`, `twin` is a fixed-point-free involution on `Fin hes.length`. -/
public theorem dcelTwins_twin_involutive {hes : List Dcel2DHeModel} {nv nf : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) :
    ∀ (e : Nat) (he : e < hes.length),
      ∃ htw : (hes[e]'he).twin < hes.length,
        (hes[e]'he).twin ≠ e ∧ (hes[(hes[e]'he).twin]'htw).twin = e := by
  intro e he
  rcases hTw.2.2.2.2.2.2.2 e he with ⟨_, _, _, _, _, htw, _, _, hne, hinv, _⟩
  exact ⟨htw, hne, hinv⟩

/-- From `Dcel2DTwinsOk`, `next` and `prev` are mutual bijections on `Fin hes.length`. -/
public theorem dcelTwins_next_prev_bijective {hes : List Dcel2DHeModel} {nv nf : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) :
    ∀ (e : Nat) (he : e < hes.length),
      ∃ (hnx : (hes[e]'he).next < hes.length) (hpr : (hes[e]'he).prev < hes.length),
        (hes[(hes[e]'he).next]'hnx).prev = e ∧ (hes[(hes[e]'he).prev]'hpr).next = e := by
  intro e he
  rcases hTw.2.2.2.2.2.2.2 e he with
    ⟨_, _, _, _, _, _, hnx, hpr, _, _, _, _, _, _, _, _, hnp, hpn, _⟩
  exact ⟨hnx, hpr, hnp, hpn⟩

private theorem dcel2dNextIter_add (hes : List Dcel2DHeModel) (a b cur : Nat) :
    dcel2dNextIter hes (a + b) cur = dcel2dNextIter hes b (dcel2dNextIter hes a cur) := by
  induction a generalizing cur with
  | zero => simp [dcel2dNextIter]
  | succ k ih =>
    rw [Nat.succ_add, dcel2dNextIter, dcel2dNextIter, ih]

private theorem dcel2dNextIter_lt {hes : List Dcel2DHeModel} {nv nf : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) :
    ∀ (k e : Nat), e < hes.length → dcel2dNextIter hes k e < hes.length := by
  intro k
  induction k with
  | zero => intro e he; exact he
  | succ m ih =>
    intro e he
    rw [dcel2dNextIter, getD_eq_getElem_he hes he]
    obtain ⟨hnx, _, _, _⟩ := dcelTwins_next_prev_bijective hTw e he
    exact ih _ hnx

private theorem dcel2dNextIter_inj {hes : List Dcel2DHeModel} {nv nf : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) :
    ∀ (k e1 e2 : Nat), e1 < hes.length → e2 < hes.length →
      dcel2dNextIter hes k e1 = dcel2dNextIter hes k e2 → e1 = e2 := by
  intro k
  induction k with
  | zero => intro e1 e2 _ _ h; exact h
  | succ m ih =>
    intro e1 e2 h1 h2 hEq
    rw [dcel2dNextIter, dcel2dNextIter, getD_eq_getElem_he hes h1, getD_eq_getElem_he hes h2] at hEq
    obtain ⟨hnx1, _, hnp1, _⟩ := dcelTwins_next_prev_bijective hTw e1 h1
    obtain ⟨hnx2, _, hnp2, _⟩ := dcelTwins_next_prev_bijective hTw e2 h2
    have hnxtEq := ih _ _ hnx1 hnx2 hEq
    calc e1 = (hes[(hes[e1]'h1).next]'hnx1).prev := hnp1.symm
      _ = (hes[(hes[e2]'h2).next]'hnx2).prev := by simp [hnxtEq]
      _ = e2 := hnp2

private theorem dcel2dNextIter_mod {hes : List Dcel2DHeModel} {L rep : Nat}
    (_hL : 0 < L) (hClose : dcel2dNextIter hes L rep = rep) :
    ∀ (k : Nat), dcel2dNextIter hes k rep = dcel2dNextIter hes (k % L) rep := by
  intro k
  have hmul : ∀ q : Nat, dcel2dNextIter hes (q * L) rep = rep := by
    intro q
    induction q with
    | zero => simp [dcel2dNextIter]
    | succ m ih =>
      rw [Nat.succ_mul, dcel2dNextIter_add, ih, hClose]
  conv => lhs; rw [← Nat.div_add_mod k L, Nat.mul_comm]
  rw [dcel2dNextIter_add, hmul]

/-- **Exact Cycle-Partition Soundness (`dcelCycles_exact_partition`):**
from `Dcel2DTwinsOk` + `Dcel2DCyclesOk`:
1. Every cycle `c` visits `c.cycleLen` pairwise-distinct half-edges (`next`-orbit simple cycle).
2. Distinct cycles `c1 ≠ c2` have **strictly disjoint** half-edge orbits (because each cycle's
   canonical minimum `repHe` is unique and strictly sorted across cycles!).
3. Every 2-edge digon cycle contains at least one curved conic arc (`dcel2dCycleHasConic`). -/
public theorem dcelCycles_exact_partition {hes : List Dcel2DHeModel}
    {cycles : List Dcel2DCycleModel} {nv nf nc : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) (hCy : Dcel2DCyclesOk hes cycles nf nc) :
    (∀ (c : Nat) (hc : c < cycles.length) (s1 s2 : Nat),
      s1 < (cycles[c]'hc).cycleLen → s2 < (cycles[c]'hc).cycleLen →
      dcel2dNextIter hes s1 (cycles[c]'hc).repHe = dcel2dNextIter hes s2 (cycles[c]'hc).repHe →
      s1 = s2) ∧
    (∀ (c1 c2 : Nat) (hc1 : c1 < cycles.length) (hc2 : c2 < cycles.length),
      c1 ≠ c2 →
      ∀ (s1 s2 : Nat), s1 < (cycles[c1]'hc1).cycleLen → s2 < (cycles[c2]'hc2).cycleLen →
        dcel2dNextIter hes s1 (cycles[c1]'hc1).repHe ≠
        dcel2dNextIter hes s2 (cycles[c2]'hc2).repHe) ∧
    (∀ (c : Nat) (hc : c < cycles.length),
      (cycles[c]'hc).cycleLen = 2 →
      dcel2dCycleHasConic hes 2 (cycles[c]'hc).repHe) := by
  have hMonoRep : ∀ (c1 c2 : Nat) (hc1 : c1 < cycles.length) (hc2 : c2 < cycles.length),
      c1 < c2 → (cycles[c1]'hc1).repHe < (cycles[c2]'hc2).repHe := by
    have hAdj := hCy.2.2.2.2.2.2.2.2.2.2
    intro c1 c2 hc1 hc2 hlt
    have haux : ∀ (d : Nat) (hd : c1 + 1 + d < cycles.length),
        (cycles[c1]'hc1).repHe < (cycles[c1 + 1 + d]'hd).repHe := by
      intro d
      induction d with
      | zero => intro hd; exact hAdj c1 hd
      | succ k ih =>
        intro hd
        have hk : c1 + 1 + k < cycles.length := by omega
        have h1 := ih hk
        have h2 := hAdj (c1 + 1 + k) hd
        have heqIdx : c1 + 1 + (k + 1) = c1 + 1 + k + 1 := by omega
        exact Nat.lt_trans h1 (by simpa [heqIdx] using h2)
    have heq : c1 + 1 + (c2 - c1 - 1) = c2 := by omega
    have hres := haux (c2 - c1 - 1) (by omega)
    simpa [heq] using hres
  have hOneOk : ∀ (c : Nat) (hc : c < cycles.length), Dcel2DOneCycleOk hes (cycles[c]'hc) :=
    fun c hc => (hCy.2.2.2.2.2.2.2.2.2.1 c hc).2.2.2.2
  have hOrbitDistinct : ∀ (c : Nat) (hc : c < cycles.length) (s1 s2 : Nat),
      s1 < (cycles[c]'hc).cycleLen → s2 < (cycles[c]'hc).cycleLen →
      dcel2dNextIter hes s1 (cycles[c]'hc).repHe = dcel2dNextIter hes s2 (cycles[c]'hc).repHe →
      s1 = s2 := by
    intro c hc s1 s2 hs1 hs2 hEq
    have hO := hOneOk c hc
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : dcel2dNextIter hes s1 (cycles[c]'hc).repHe =
          dcel2dNextIter hes s1 (dcel2dNextIter hes (s2 - s1) (cycles[c]'hc).repHe) := by
        rw [← dcel2dNextIter_add, Nat.sub_add_cancel (by omega)]; exact hEq
      have heq0 := dcel2dNextIter_inj hTw s1 _ _ hO.1
        (dcel2dNextIter_lt hTw _ _ hO.1) hsub
      have hgtMin := (hO.2.2.2.2.1 (s2 - s1) (by omega)).2.2.1 (by omega)
      omega
    · have hsub : dcel2dNextIter hes s2 (cycles[c]'hc).repHe =
          dcel2dNextIter hes s2 (dcel2dNextIter hes (s1 - s2) (cycles[c]'hc).repHe) := by
        rw [← dcel2dNextIter_add, Nat.sub_add_cancel (by omega)]; exact hEq.symm
      have heq0 := dcel2dNextIter_inj hTw s2 _ _ hO.1
        (dcel2dNextIter_lt hTw _ _ hO.1) hsub
      have hgtMin := (hO.2.2.2.2.1 (s1 - s2) (by omega)).2.2.1 (by omega)
      omega
  refine ⟨hOrbitDistinct, ?_, ?_⟩
  · intro c1 c2 hc1 hc2 hne s1 s2 hs1 hs2 hEq
    have hO1 := hOneOk c1 hc1
    have hO2 := hOneOk c2 hc2
    -- Every element of orbit 1 equals `dcel2dNextIter hes _ rep2`, hence `≥ rep2`, and vice versa!
    have hRep1In2 : ∃ t2 : Nat, t2 < (cycles[c2]'hc2).cycleLen ∧
        (cycles[c1]'hc1).repHe = dcel2dNextIter hes t2 (cycles[c2]'hc2).repHe := by
      let L1 := (cycles[c1]'hc1).cycleLen
      let L2 := (cycles[c2]'hc2).cycleLen
      have hstep : dcel2dNextIter hes (L1 - s1) (dcel2dNextIter hes s1 (cycles[c1]'hc1).repHe) =
          dcel2dNextIter hes (L1 - s1) (dcel2dNextIter hes s2 (cycles[c2]'hc2).repHe) :=
        congrArg (dcel2dNextIter hes (L1 - s1)) hEq
      rw [← dcel2dNextIter_add, Nat.add_sub_of_le (by omega), hO1.2.2.2.2.2.1,
        ← dcel2dNextIter_add, dcel2dNextIter_mod (by omega) hO2.2.2.2.2.2.1] at hstep
      exact ⟨(s2 + (L1 - s1)) % L2, Nat.mod_lt _ (by omega), hstep⟩
    have hRep2In1 : ∃ t1 : Nat, t1 < (cycles[c1]'hc1).cycleLen ∧
        (cycles[c2]'hc2).repHe = dcel2dNextIter hes t1 (cycles[c1]'hc1).repHe := by
      let L1 := (cycles[c1]'hc1).cycleLen
      let L2 := (cycles[c2]'hc2).cycleLen
      have hstep : dcel2dNextIter hes (L2 - s2) (dcel2dNextIter hes s2 (cycles[c2]'hc2).repHe) =
          dcel2dNextIter hes (L2 - s2) (dcel2dNextIter hes s1 (cycles[c1]'hc1).repHe) :=
        congrArg (dcel2dNextIter hes (L2 - s2)) hEq.symm
      rw [← dcel2dNextIter_add, Nat.add_sub_of_le (by omega), hO2.2.2.2.2.2.1,
        ← dcel2dNextIter_add, dcel2dNextIter_mod (by omega) hO1.2.2.2.2.2.1] at hstep
      exact ⟨(s1 + (L2 - s2)) % L1, Nat.mod_lt _ (by omega), hstep⟩
    rcases hRep1In2 with ⟨t2, ht2, h12⟩
    rcases hRep2In1 with ⟨t1, ht1, h21⟩
    have hge12 : (cycles[c2]'hc2).repHe ≤ (cycles[c1]'hc1).repHe := by
      rw [h12]
      by_cases ht : t2 = 0
      · subst ht; simp [dcel2dNextIter]
      · exact Nat.le_of_lt ((hO2.2.2.2.2.1 t2 ht2).2.2.1 (by omega))
    have hge21 : (cycles[c1]'hc1).repHe ≤ (cycles[c2]'hc2).repHe := by
      rw [h21]
      by_cases ht : t1 = 0
      · subst ht; simp [dcel2dNextIter]
      · exact Nat.le_of_lt ((hO1.2.2.2.2.1 t1 ht1).2.2.1 (by omega))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hMonoRep c1 c2 hc1 hc2 hlt; omega
    · have := hMonoRep c2 c1 hc2 hc1 hgt; omega
  · intro c hc hlen2
    have hO := hOneOk c hc
    have hc2 := hO.2.2.2.2.2.2.1 hlen2
    rwa [hlen2] at hc2

private theorem dcel2d_rot_inj {hes : List Dcel2DHeModel} {nv nf : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) {e1 e2 e1' e2' : Nat}
    (h1 : e1 < hes.length) (h2 : e2 < hes.length)
    (h1' : e1' < hes.length) (h2' : e2' < hes.length)
    (hr1 : (hes[e1]'h1).prev = (hes[e1']'h1').twin)
    (hr2 : (hes[e2]'h2).prev = (hes[e2']'h2').twin)
    (hEq : e1' = e2') : e1 = e2 := by
  subst hEq
  have hpEq : (hes[e1]'h1).prev = (hes[e2]'h2).prev := hr1.trans hr2.symm
  obtain ⟨_, hpr1, _, hpn1⟩ := dcelTwins_next_prev_bijective hTw e1 h1
  obtain ⟨_, hpr2, _, hpn2⟩ := dcelTwins_next_prev_bijective hTw e2 h2
  calc e1 = (hes[(hes[e1]'h1).prev]'hpr1).next := hpn1.symm
    _ = (hes[(hes[e2]'h2).prev]'hpr2).next := by simp [hpEq]
    _ = e2 := hpn2

private theorem dcelVertexStar_heId_inj {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {nv nf pos deg v : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) (hSt : Dcel2DVertexStarOk hes stars pos deg v) :
    ∀ k1 k2 : Nat, k1 < deg → k2 < deg →
      (stars.getD (pos + k1) default).heId = (stars.getD (pos + k2) default).heId →
      k1 = k2 := by
  have hshift : ∀ (d k1 k2 : Nat), k1 < deg → k2 < deg → k1 + d = k2 →
      (stars.getD (pos + k1) default).heId = (stars.getD (pos + k2) default).heId → d = 0 := by
    intro d k1
    induction k1 generalizing d with
    | zero =>
      intro k2 _ hk2 hsum hEq
      by_cases hd0 : d = 0
      · exact hd0
      · have hk2pos : 0 < k2 := by omega
        have hne := (hSt.2.2 k2 hk2).2.2.2.2.2.2.1 hk2pos
        simp only [Nat.add_zero] at hEq
        exact absurd hEq.symm hne.1
    | succ m ih =>
      intro k2 hm1 hk2 hsum hEq
      cases k2 with
      | zero => omega
      | succ m2 =>
        have hA := hSt.2.2 m (by omega)
        have hB := hSt.2.2 m2 (by omega)
        have hAhe : (stars.getD (pos + m) default).heId < hes.length := hA.2.2.2.2.1
        have hBhe : (stars.getD (pos + m2) default).heId < hes.length := hB.2.2.2.2.1
        have hArot := hA.2.2.2.2.2.2.2.2
        have hBrot := hB.2.2.2.2.2.2.2.2
        simp only [show m + 1 < deg by omega, show m2 + 1 < deg by omega, ↓reduceIte] at hArot hBrot
        have hAnhe : (stars.getD (pos + m + 1) default).heId < hes.length := by
          have := hA.2.2.2.2.2.2.2.1
          simpa [show m + 1 < deg by omega] using this
        have hBnhe : (stars.getD (pos + m2 + 1) default).heId < hes.length := by
          have := hB.2.2.2.2.2.2.2.1
          simpa [show m2 + 1 < deg by omega] using this
        rw [getD_eq_getElem_he hes hAhe, getD_eq_getElem_he hes hAnhe] at hArot
        rw [getD_eq_getElem_he hes hBhe, getD_eq_getElem_he hes hBnhe] at hBrot
        have hPrevEq := dcel2d_rot_inj hTw hAhe hBhe hAnhe hBnhe hArot hBrot
          (by simpa [Nat.add_assoc] using hEq)
        exact ih d m2 (by omega) (by omega) (by omega) hPrevEq
  intro k1 k2 hk1 hk2 hEq
  by_cases hle : k1 ≤ k2
  · have := hshift (k2 - k1) k1 k2 hk1 hk2 (by omega) hEq; omega
  · have := hshift (k1 - k2) k2 k1 hk2 hk1 (by omega) hEq.symm; omega

private theorem dcelStarPartition_entry_ok {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {nv : Nat} :
    ∀ (fuel pos v : Nat),
      Dcel2DStarPartitionFrom hes stars nv fuel pos v →
      ∀ (i : Nat), pos ≤ i → i < stars.length →
        ∃ (p d vv : Nat),
          p ≤ i ∧ i < p + d ∧ Dcel2DVertexStarOk hes stars p d vv ∧
          (stars.getD i default).vertId = vv ∧
          (stars.getD i default).heId < hes.length ∧
          (hes.getD (stars.getD i default).heId default).vFrom = vv := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos v hPart i hge hlt
    rcases hPart with ⟨rfl, _⟩; omega
  | succ f ih =>
    intro pos v hPart i hge hlt
    unfold Dcel2DStarPartitionFrom at hPart
    have hpos : pos < stars.length := by omega
    simp only [hpos, ↓reduceDIte] at hPart
    rcases hPart with ⟨_, hStar, hRest⟩
    let deg := (stars[pos]'hpos).starDeg
    by_cases hin : i < pos + deg
    · have hk : i - pos < deg := by omega
      have hInfo := hStar.2.2 (i - pos) hk
      have hidx : pos + (i - pos) = i := by omega
      rw [hidx] at hInfo
      exact ⟨pos, deg, v, hge, hin, hStar, hInfo.1, hInfo.2.2.2.2.1, hInfo.2.2.2.2.2.1⟩
    · exact ih (pos + deg) (v + 1) hRest i (by omega) hlt

private theorem dcelStarPartition_same_vert_same_slice {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {nv : Nat} :
    ∀ (fuel pos v : Nat),
      Dcel2DStarPartitionFrom hes stars nv fuel pos v →
      ∀ (i j : Nat), pos ≤ i → i < stars.length → pos ≤ j → j < stars.length →
        (stars.getD i default).vertId = (stars.getD j default).vertId →
        ∃ (p d vv : Nat), p ≤ i ∧ i < p + d ∧ p ≤ j ∧ j < p + d ∧
          Dcel2DVertexStarOk hes stars p d vv := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos v hPart i _ hge hlt
    rcases hPart with ⟨rfl, _⟩; omega
  | succ f ih =>
    intro pos v hPart i j hi1 hi2 hj1 hj2 hvEq
    unfold Dcel2DStarPartitionFrom at hPart
    have hpos : pos < stars.length := by omega
    simp only [hpos, ↓reduceDIte] at hPart
    rcases hPart with ⟨_, hStar, hRest⟩
    let deg := (stars[pos]'hpos).starDeg
    have hTailV : ∀ (fuel' p' v' : Nat),
        Dcel2DStarPartitionFrom hes stars nv fuel' p' v' →
        ∀ idx : Nat, p' ≤ idx → idx < stars.length → v' ≤ (stars.getD idx default).vertId := by
      intro fuel'
      induction fuel' with
      | zero => intro p' _ hP idx h1 h2; rcases hP with ⟨rfl, _⟩; omega
      | succ f' ih' =>
        intro p' v' hP idx h1 h2
        unfold Dcel2DStarPartitionFrom at hP
        have hp' : p' < stars.length := by omega
        simp only [hp', ↓reduceDIte] at hP
        rcases hP with ⟨_, hS', hR'⟩
        by_cases hIn' : idx < p' + (stars[p']'hp').starDeg
        · have hk' := hS'.2.2 (idx - p') (by omega)
          have hidx' : p' + (idx - p') = idx := by omega
          rw [hidx'] at hk'; omega
        · have := ih' (p' + (stars[p']'hp').starDeg) (v' + 1) hR' idx (by omega) h2
          omega
    by_cases hii : i < pos + deg
    · have hvi : (stars.getD i default).vertId = v := by
        have hk := hStar.2.2 (i - pos) (by omega)
        have hidx : pos + (i - pos) = i := by omega
        rw [hidx] at hk; exact hk.1
      by_cases hjj : j < pos + deg
      · exact ⟨pos, deg, v, hi1, hii, hj1, hjj, hStar⟩
      · have hvj := hTailV f (pos + deg) (v + 1) hRest j (by omega) hj2
        omega
    · by_cases hjj : j < pos + deg
      · have hvj : (stars.getD j default).vertId = v := by
          have hk := hStar.2.2 (j - pos) (by omega)
          have hidx : pos + (j - pos) = j := by omega
          rw [hidx] at hk; exact hk.1
        have hvi := hTailV f (pos + deg) (v + 1) hRest i (by omega) hi2
        omega
      · exact ih (pos + deg) (v + 1) hRest i j (by omega) hi2 (by omega) hj2 hvEq

/-- **Exact Vertex-Star Bijection Soundness (`dcelCyclicOrder_star_injective`):**
from `Dcel2DTwinsOk` + `Dcel2DCyclicOrderOk`, the star-table map `i ↦ stars[i].heId` is
**injective** across all `n_he` entries (with `stars.length = hes.length` and every `heId < n_he`,
hence an exact bijection covering every half-edge in the DCEL once in strict CCW cyclic order!). -/
public theorem dcelCyclicOrder_star_injective {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {nv nf : Nat}
    (hTw : Dcel2DTwinsOk hes nv nf) (hOrd : Dcel2DCyclicOrderOk hes stars nv) :
    (∀ i : Nat, i < stars.length → (stars.getD i default).heId < hes.length) ∧
    (∀ i j : Nat, i < stars.length → j < stars.length →
      (stars.getD i default).heId = (stars.getD j default).heId → i = j) := by
  have hPart := hOrd.2.2.2.2.2
  refine ⟨fun i hi => ?_, fun i j hi hj hHeEq => ?_⟩
  · rcases dcelStarPartition_entry_ok hes.length 0 0 hPart i (Nat.zero_le _) hi with
      ⟨_, _, _, _, _, _, _, hlt, _⟩
    exact hlt
  · rcases dcelStarPartition_entry_ok hes.length 0 0 hPart i (Nat.zero_le _) hi with
      ⟨_, _, vi, _, _, _, hvi, _, hfi⟩
    rcases dcelStarPartition_entry_ok hes.length 0 0 hPart j (Nat.zero_le _) hj with
      ⟨_, _, vj, _, _, _, hvj, _, hfj⟩
    have hvEq : (stars.getD i default).vertId = (stars.getD j default).vertId := by
      rw [hvi, hvj, ← hfi, ← hfj, hHeEq]
    rcases dcelStarPartition_same_vert_same_slice hes.length 0 0 hPart i j
        (Nat.zero_le _) hi (Nat.zero_le _) hj hvEq with
      ⟨p, d, vv, hpi1, hpi2, hpj1, hpj2, hSt⟩
    have hki : p + (i - p) = i := by omega
    have hkj : p + (j - p) = j := by omega
    have hkEq := dcelVertexStar_heId_inj hTw hSt (i - p) (j - p) (by omega) (by omega)
      (by rw [hki, hkj]; exact hHeEq)
    omega

/-! ## 6. Planar Euler-Poincaré Conservation & Coplanar Seam-Splice Invariance -/

/-- `Dcel2DEulerOk` directly implies both `planarEulerHolds` (`V - E + F = 1 + C`) and
`planarCycleCountHolds` (`nCycles = (F - 1) + C`). -/
public theorem euler_of_dcel2dEulerOk {eu : Dcel2DEulerModel} {cycles : List Dcel2DCycleModel}
    (hEu : Dcel2DEulerOk eu cycles) :
    planarEulerHolds eu.nVerts (eu.nHe / 2) eu.nFaces eu.nComponents ∧
    planarCycleCountHolds cycles.length eu.nFaces eu.nComponents := by
  rcases hEu with ⟨_, _, _, _, _, hFpos, _, _, _, hCLen, hEuler, hCycEq, _⟩
  refine ⟨?_, ⟨by omega, by omega⟩⟩
  unfold planarEulerHolds
  omega

/-- Edge subdivision (`V ↦ V+1, E ↦ E+1, F ↦ F, C ↦ C`) preserves `V - E + F = 1 + C`. -/
public theorem euler_preserved_edge_subdivide {V E F C : Nat}
    (h : planarEulerHolds V E F C) :
    planarEulerHolds (V + 1) (E + 1) F C := by
  unfold planarEulerHolds at h ⊢; omega

/-- Interior chord insertion (`V ↦ V, E ↦ E+1, F ↦ F+1, C ↦ C`) preserves `V - E + F = 1 + C`
and `nCycles = (F - 1) + C`. -/
public theorem euler_preserved_chord_insert {V E F C nCyc : Nat}
    (hE : planarEulerHolds V E F C) (hC : planarCycleCountHolds nCyc F C) :
    planarEulerHolds V (E + 1) (F + 1) C ∧ planarCycleCountHolds (nCyc + 1) (F + 1) C := by
  unfold planarEulerHolds at hE ⊢
  unfold planarCycleCountHolds at hC ⊢
  exact ⟨by omega, ⟨by omega, by omega⟩⟩

/-- Bridge insertion connecting two distinct components (`V ↦ V, E ↦ E+1, F ↦ F, C ↦ C-1`)
preserves `V - E + F = 1 + C` and `nCycles = (F - 1) + C`. -/
public theorem euler_preserved_bridge_insert {V E F C nCyc : Nat}
    (hC2 : 2 ≤ C) (hE : planarEulerHolds V E F C) (hC : planarCycleCountHolds nCyc F C) :
    planarEulerHolds V (E + 1) F (C - 1) ∧ planarCycleCountHolds (nCyc - 1) F (C - 1) := by
  unfold planarEulerHolds at hE ⊢
  unfold planarCycleCountHolds at hC ⊢
  exact ⟨by omega, ⟨by omega, by omega⟩⟩

/-- **Coplanar Interior Seam Deletion Conservation:** deleting a shared interior edge separating
two distinct surviving coplanar faces (`V ↦ V, E ↦ E-1, F ↦ F-1, C ↦ C`) preserves BOTH
`V - E + F = 1 + C` AND `nCycles = (F - 1) + C` identically! -/
public theorem euler_preserved_coplanar_seam_delete {V E F C nCyc : Nat}
    (hE1 : 1 ≤ E) (hF2 : 2 ≤ F)
    (hE : planarEulerHolds V E F C) (hC : planarCycleCountHolds nCyc F C) :
    planarEulerHolds V (E - 1) (F - 1) C ∧ planarCycleCountHolds (nCyc - 1) (F - 1) C := by
  unfold planarEulerHolds at hE ⊢
  unfold planarCycleCountHolds at hC ⊢
  exact ⟨by omega, ⟨by omega, by omega⟩⟩

/-- **Seam-Splice Combinatorial Preservation (`dcelSeamSplice_preserves_twins_and_next`):**
splicing out an interior shared seam `(e, tw)` separating two distinct faces (`he.face ≠ htw.face`)
preserves twin involution, `next`/`prev` mutual inversion, and vertex connectivity across ALL
remaining active half-edges — zero naked half-edges created! -/
public theorem dcelSeamSplice_preserves_twins_and_next (hes : List Dcel2DHalfEdge)
    (e tw fKeep fDrop : Nat)
    (heLt : e < hes.length) (htwLt : tw < hes.length)
    (hActive : ∀ i, i < hes.length → (hes.getD i default).active = true)
    (hTw : ∀ i, i < hes.length →
      let h := hes.getD i default
      h.twin < hes.length ∧ h.twin ≠ i ∧ (hes.getD h.twin default).twin = i ∧
      (hes.getD h.twin default).vFrom = h.vTo ∧ (hes.getD h.twin default).vTo = h.vFrom)
    (hNx : ∀ i, i < hes.length →
      let h := hes.getD i default
      h.next < hes.length ∧ h.prev < hes.length ∧ h.next ≠ i ∧ h.prev ≠ i ∧
      (hes.getD h.next default).prev = i ∧ (hes.getD h.prev default).next = i ∧
      (hes.getD h.next default).vFrom = h.vTo ∧
      (hes.getD h.next default).face = h.face ∧ (hes.getD h.prev default).face = h.face)
    (hPair : (hes.getD e default).twin = tw)
    (hFaces : (hes.getD e default).face = fKeep ∧ (hes.getD tw default).face = fDrop ∧
      fKeep ≠ fDrop) :
    let sp := dcelSeamSplice hes e tw fKeep fDrop
    sp.length = hes.length ∧
    (sp.getD e default).active = false ∧
    (sp.getD tw default).active = false ∧
    ∀ i : Nat, i < sp.length → i ≠ e → i ≠ tw →
      let h := sp.getD i default
      h.active = true ∧
      h.twin < sp.length ∧ h.twin ≠ e ∧ h.twin ≠ tw ∧
      (sp.getD h.twin default).twin = i ∧
      h.next < sp.length ∧ h.next ≠ e ∧ h.next ≠ tw ∧
      h.prev < sp.length ∧ h.prev ≠ e ∧ h.prev ≠ tw ∧
      (sp.getD h.next default).prev = i ∧
      (sp.getD h.prev default).next = i ∧
      (sp.getD h.next default).vFrom = h.vTo := by
  intro sp
  have hLen : sp.length = hes.length := by simp [sp, dcelSeamSplice]
  have hGetSp : ∀ idx : Nat, idx < hes.length →
      sp.getD idx default = dcelSeamSpliceHe hes e tw fKeep fDrop idx (hes.getD idx default) := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLen]; exact hidx)]
    simp [sp, dcelSeamSplice]
  have hTwE := hTw e heLt
  have hTwTw := hTw tw htwLt
  have hNxE := hNx e heLt
  have hNxTw := hNx tw htwLt
  have hTwBack : (hes.getD tw default).twin = e := by rw [← hPair]; exact hTwE.2.2.1
  have hHePrevNeTw : (hes.getD e default).prev ≠ tw := fun h => by
    have := hNxE.2.2.2.2.2.2.2.2; rw [h, hFaces.1, hFaces.2.1] at this; exact hFaces.2.2 this.symm
  have hHeNextNeTw : (hes.getD e default).next ≠ tw := fun h => by
    have := hNxE.2.2.2.2.2.2.2.1; rw [h, hFaces.1, hFaces.2.1] at this; exact hFaces.2.2 this.symm
  have hTwPrevNeE : (hes.getD tw default).prev ≠ e := fun h => by
    have := hNxTw.2.2.2.2.2.2.2.2; rw [h, hFaces.1, hFaces.2.1] at this; exact hFaces.2.2 this
  have hTwNextNeE : (hes.getD tw default).next ≠ e := fun h => by
    have := hNxTw.2.2.2.2.2.2.2.1; rw [h, hFaces.1, hFaces.2.1] at this; exact hFaces.2.2 this
  have hPrevNe : (hes.getD e default).prev ≠ (hes.getD tw default).prev := fun h => by
    have h1 := hNxE.2.2.2.2.2.2.2.2
    have h2 := hNxTw.2.2.2.2.2.2.2.2
    rw [h, h2, hFaces.1, hFaces.2.1] at h1; exact hFaces.2.2 h1.symm
  have hNextNe : (hes.getD e default).next ≠ (hes.getD tw default).next := fun h => by
    have h1 := hNxE.2.2.2.2.2.2.2.1
    have h2 := hNxTw.2.2.2.2.2.2.2.1
    rw [h, h2, hFaces.1, hFaces.2.1] at h1; exact hFaces.2.2 h1.symm
  refine ⟨hLen, ?_, ?_, ?_⟩
  · rw [hGetSp e heLt]; simp [dcelSeamSpliceHe]
  · rw [hGetSp tw htwLt]; simp [dcelSeamSpliceHe]
  · intro i hi hneE hneTw
    have hiH : i < hes.length := by omega
    rw [hGetSp i hiH]
    simp only [dcelSeamSpliceHe, hneE, hneTw, or_self, ↓reduceIte]
    have hTwi := hTw i hiH
    have hNxi := hNx i hiH
    have hTwNeE : (hes.getD i default).twin ≠ e := fun h => hneTw (by rw [← hPair, ← h, hTwi.2.2.1])
    have hTwNeTw : (hes.getD i default).twin ≠ tw := fun h =>
      hneE (by rw [← hTwBack, ← h, hTwi.2.2.1])
    have hNxIsE_iff : (hes.getD i default).next = e ↔ i = (hes.getD e default).prev := by
      constructor
      · intro h; rw [← hNxi.2.2.2.2.1, h]
      · intro h; subst h; exact hNxE.2.2.2.2.2.1
    have hNxIsTw_iff : (hes.getD i default).next = tw ↔ i = (hes.getD tw default).prev := by
      constructor
      · intro h; rw [← hNxi.2.2.2.2.1, h]
      · intro h; subst h; exact hNxTw.2.2.2.2.2.1
    have hPrIsE_iff : (hes.getD i default).prev = e ↔ i = (hes.getD e default).next := by
      constructor
      · intro h; rw [← hNxi.2.2.2.2.2.1, h]
      · intro h; subst h; exact hNxE.2.2.2.2.1
    have hPrIsTw_iff : (hes.getD i default).prev = tw ↔ i = (hes.getD tw default).next := by
      constructor
      · intro h; rw [← hNxi.2.2.2.2.2.1, h]
      · intro h; subst h; exact hNxTw.2.2.2.2.1
    refine ⟨hActive i hiH, by omega, hTwNeE, hTwNeTw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hGetSp _ hTwi.1]
      dsimp only [dcelSeamSpliceHe]
      simp only [hTwNeE, hTwNeTw, or_self, ↓reduceIte, hTwi.2.2.1]
    · split
      · omega
      · split <;> omega
    · split
      · exact hTwNextNeE
      · split
        · exact hNxE.2.2.1
        · intro hc; exact ‹i ≠ (hes.getD e default).prev› (hNxIsE_iff.mp hc)
    · split
      · exact hNxTw.2.2.1
      · split
        · exact hHeNextNeTw
        · intro hc; exact ‹i ≠ (hes.getD tw default).prev› (hNxIsTw_iff.mp hc)
    · split
      · omega
      · split <;> omega
    · split
      · exact hNxE.2.2.2.1
      · split
        · exact hTwPrevNeE
        · intro hc; exact ‹i ≠ (hes.getD e default).next› (hPrIsE_iff.mp hc)
    · split
      · exact hHePrevNeTw
      · split
        · exact hNxTw.2.2.2.1
        · intro hc; exact ‹i ≠ (hes.getD tw default).next› (hPrIsTw_iff.mp hc)
    · split
      · rename_i h1
        rw [hGetSp _ hNxTw.1]
        dsimp only [dcelSeamSpliceHe]
        simp only [hTwNextNeE, hNxTw.2.2.1, or_self, ↓reduceIte, h1]
      · split
        · rename_i _ h2
          rw [hGetSp _ hNxE.1]
          dsimp only [dcelSeamSpliceHe]
          simp only [hNxE.2.2.1, hHeNextNeTw, or_self, ↓reduceIte, hNextNe, h2]
        · rename_i h1 h2
          have hne1 : (hes.getD i default).next ≠ e := fun hc => h1 (hNxIsE_iff.mp hc)
          have hne2 : (hes.getD i default).next ≠ tw := fun hc => h2 (hNxIsTw_iff.mp hc)
          have hneNTw : (hes.getD i default).next ≠ (hes.getD tw default).next := fun hc => by
            have := congrArg (fun k => (hes.getD k default).prev) hc
            rw [hNxi.2.2.2.2.1, hNxTw.2.2.2.2.1] at this; exact hneTw this
          have hneNE : (hes.getD i default).next ≠ (hes.getD e default).next := fun hc => by
            have := congrArg (fun k => (hes.getD k default).prev) hc
            rw [hNxi.2.2.2.2.1, hNxE.2.2.2.2.1] at this; exact hneE this
          rw [hGetSp _ hNxi.1]
          dsimp only [dcelSeamSpliceHe]
          simp only [hne1, hne2, or_self, ↓reduceIte, hneNTw, hneNE, hNxi.2.2.2.2.1]
    · split
      · rename_i h1
        rw [hGetSp _ hNxE.2.1]
        dsimp only [dcelSeamSpliceHe]
        simp only [hNxE.2.2.2.1, hHePrevNeTw, or_self, ↓reduceIte, h1]
      · split
        · rename_i _ h2
          rw [hGetSp _ hNxTw.2.1]
          dsimp only [dcelSeamSpliceHe]
          simp only [hTwPrevNeE, hNxTw.2.2.2.1, or_self, ↓reduceIte, hPrevNe.symm, h2]
        · rename_i h1 h2
          have hne1 : (hes.getD i default).prev ≠ e := fun hc => h2 (hPrIsE_iff.mp hc)
          have hne2 : (hes.getD i default).prev ≠ tw := fun hc => h1 (hPrIsTw_iff.mp hc)
          have hnePE : (hes.getD i default).prev ≠ (hes.getD e default).prev := fun hc => by
            have := congrArg (fun k => (hes.getD k default).next) hc
            rw [hNxi.2.2.2.2.2.1, hNxE.2.2.2.2.2.1] at this; exact hneE this
          have hnePTw : (hes.getD i default).prev ≠ (hes.getD tw default).prev := fun hc => by
            have := congrArg (fun k => (hes.getD k default).next) hc
            rw [hNxi.2.2.2.2.2.1, hNxTw.2.2.2.2.2.1] at this; exact hneTw this
          rw [hGetSp _ hNxi.2.1]
          dsimp only [dcelSeamSpliceHe]
          simp only [hne1, hne2, or_self, ↓reduceIte, hnePE, hnePTw, hNxi.2.2.2.2.2.1]
    · split
      · rename_i h1
        rw [hGetSp _ hNxTw.1]
        simp only [dcelSeamSpliceHe, hTwNextNeE, hNxTw.2.2.1, or_self, ↓reduceIte]
        have hV1 : (hes.getD (hes.getD tw default).next default).vFrom =
            (hes.getD tw default).vTo := hNxTw.2.2.2.2.2.2.1
        have hV2 : (hes.getD tw default).vTo = (hes.getD e default).vFrom := by
          rw [← hPair]; exact hTwE.2.2.2.2
        have hV3 : (hes.getD e default).vFrom = (hes.getD i default).vTo := by
          rw [h1]; exact (hNx (hes.getD e default).prev hNxE.2.1).2.2.2.2.2.2.1.symm.trans
            (by rw [hNxE.2.2.2.2.2.1]) |> Eq.symm
        rw [hV1, hV2, hV3]
      · split
        · rename_i _ h2
          rw [hGetSp _ hNxE.1]
          simp only [dcelSeamSpliceHe, hNxE.2.2.1, hHeNextNeTw, or_self, ↓reduceIte]
          have hV1 : (hes.getD (hes.getD e default).next default).vFrom =
              (hes.getD e default).vTo := hNxE.2.2.2.2.2.2.1
          have hV2 : (hes.getD e default).vTo = (hes.getD tw default).vFrom := by
            rw [← hPair]; exact hTwE.2.2.2.1.symm
          have hV3 : (hes.getD tw default).vFrom = (hes.getD i default).vTo := by
            rw [h2]; exact (hNx (hes.getD tw default).prev hNxTw.2.1).2.2.2.2.2.2.1.symm.trans
              (by rw [hNxTw.2.2.2.2.2.1]) |> Eq.symm
          rw [hV1, hV2, hV3]
        · rename_i h1 h2
          have hne1 : (hes.getD i default).next ≠ e := fun hc => h1 (hNxIsE_iff.mp hc)
          have hne2 : (hes.getD i default).next ≠ tw := fun hc => h2 (hNxIsTw_iff.mp hc)
          rw [hGetSp _ hNxi.1]
          simp only [dcelSeamSpliceHe, hne1, hne2, or_self, ↓reduceIte]
          exact hNxi.2.2.2.2.2.2.1

/-! ## 7. Exact Real Signed Area & Total `Set2` Coplanar Overlay / Cap-Merge Preservation -/

/-- Exact positive twice-signed area of any CCW rectangle `[x0, x1] × [y0, y1]` over `CReal`. -/
public theorem signedArea2Real_rect_ccw_pos {x0 x1 y0 y1 : CReal}
    (hx : x0 < x1) (hy : y0 < y1) :
    let pts : List Pt2 := [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    signedArea2Real pts = (2 : CReal) * (x1 - x0) * (y1 - y0) ∧
    (0 : CReal) < signedArea2Real pts := by
  intro pts
  have heq : signedArea2Real pts = (2 : CReal) * (x1 - x0) * (y1 - y0) := by
    unfold signedArea2Real signedArea2RealAux pts
    simp only [List.length_cons, List.length_nil]
    change (((0 + (x0 * y0 - x1 * y0)) + (x1 * y1 - x1 * y0)) +
      (x1 * y1 - x0 * y1)) + (x0 * y0 - x0 * y1) = _
    grind
  have ha : (0 : CReal) < (x1 - x0) * (y1 - y0) :=
    cReal_mul_pos (by grind) (by grind)
  exact ⟨heq, by rw [heq]; grind⟩

/-- Exact negative twice-signed area of any CW hole rectangle over `CReal`. -/
public theorem signedArea2Real_rect_cw_neg {x0 x1 y0 y1 : CReal}
    (hx : x0 < x1) (hy : y0 < y1) :
    let pts : List Pt2 := [(x0, y0), (x0, y1), (x1, y1), (x1, y0)]
    signedArea2Real pts = -((2 : CReal) * (x1 - x0) * (y1 - y0)) ∧
    signedArea2Real pts < (0 : CReal) := by
  intro pts
  have heq : signedArea2Real pts = -((2 : CReal) * (x1 - x0) * (y1 - y0)) := by
    unfold signedArea2Real signedArea2RealAux pts
    simp only [List.length_cons, List.length_nil]
    change (((0 + (x0 * y1 - x0 * y0)) + (x0 * y1 - x1 * y1)) +
      (x1 * y0 - x1 * y1)) + (x1 * y0 - x0 * y0) = _
    grind
  have ha : (0 : CReal) < (x1 - x0) * (y1 - y0) :=
    cReal_mul_pos (by grind) (by grind)
  exact ⟨heq, by rw [heq]; grind⟩

/-- **Exact Coplanar Boolean Overlay `Set2` Preservation:**
for any face-partitioned 2D arrangement with pairwise-disjoint face regions `faceRegion`,
`dcelOverlaySet2 op faces faceRegion` equals `set2Op op A B` identically for `UNION`,
`INTERSECTION`, and `DIFFERENCE`! -/
public theorem dcelOverlayOp_preserves_set2 (op : BoolOp) (faces : List Dcel2DFace)
    (faceRegion : Nat → Set2)
    (hDisj : ∀ f1 f2 : Nat, f1 < faces.length → f2 < faces.length → f1 ≠ f2 →
      ∀ p : Pt2, faceRegion f1 p → ¬ faceRegion f2 p) :
    let A : Set2 := fun p => ∃ (f : Nat) (hf : f < faces.length),
      (faces[f]'hf).inA = true ∧ faceRegion f p
    let B : Set2 := fun p => ∃ (f : Nat) (hf : f < faces.length),
      (faces[f]'hf).inB = true ∧ faceRegion f p
    SetEq2 (dcelOverlaySet2 op faces faceRegion) (set2Op op A B) := by
  intro A B p
  cases op with
  | union =>
    simp only [dcelOverlaySet2, set2Op, dcelBoolKeep, Bool.or_eq_true, A, B]
    constructor
    · rintro ⟨f, hf, hA | hB, hp⟩
      · exact Or.inl ⟨f, hf, hA, hp⟩
      · exact Or.inr ⟨f, hf, hB, hp⟩
    · rintro (⟨f, hf, hA, hp⟩ | ⟨f, hf, hB, hp⟩)
      · exact ⟨f, hf, Or.inl hA, hp⟩
      · exact ⟨f, hf, Or.inr hB, hp⟩
  | inter =>
    simp only [dcelOverlaySet2, set2Op, dcelBoolKeep, Bool.and_eq_true, A, B]
    constructor
    · rintro ⟨f, hf, ⟨hA, hB⟩, hp⟩
      exact ⟨⟨f, hf, hA, hp⟩, ⟨f, hf, hB, hp⟩⟩
    · rintro ⟨⟨f1, hf1, hA, hp1⟩, ⟨f2, hf2, hB, hp2⟩⟩
      have hEq : f1 = f2 := Classical.byContradiction fun hne => hDisj f1 f2 hf1 hf2 hne p hp1 hp2
      subst hEq
      exact ⟨f1, hf1, ⟨hA, hB⟩, hp1⟩
  | diff =>
    simp only [dcelOverlaySet2, set2Op, dcelBoolKeep, Bool.and_eq_true, Bool.not_eq_true', A, B]
    constructor
    · rintro ⟨f, hf, ⟨hA, hnotB⟩, hp⟩
      refine ⟨⟨f, hf, hA, hp⟩, ?_⟩
      rintro ⟨f2, hf2, hB2, hp2⟩
      have hEq : f = f2 := Classical.byContradiction fun hne => hDisj f f2 hf hf2 hne p hp hp2
      subst hEq
      rw [hnotB] at hB2; cases hB2
    · rintro ⟨⟨f, hf, hA, hp⟩, hnotB⟩
      refine ⟨f, hf, ⟨hA, ?_⟩, hp⟩
      cases hb : (faces[f]'hf).inB
      · rfl
      · exact absurd ⟨f, hf, hb, hp⟩ hnotB

/-- Exact twin 1-chain boundary flux cancellation on opposite-oriented twin half-edges. -/
public theorem dcelBoundaryFlux_twin_cancel (u v a b : Nat) :
    dcelBoundaryFlux u v a b + dcelBoundaryFlux v u a b = 0 := by
  unfold dcelBoundaryFlux
  have h1 : (v == b && u == a) = (u == a && v == b) := Bool.and_comm _ _
  have h2 : (v == a && u == b) = (u == b && v == a) := Bool.and_comm _ _
  rw [h1, h2]
  cases (u == a && v == b) <;> cases (u == b && v == a) <;> decide

/-- Project a C0 `Dcel2DMergeEntryModel` to a mathematical `Dcel2DFace` overlay record. -/
@[expose] public def dcelFaceOfMergeEntry (m : Dcel2DMergeEntryModel) : Dcel2DFace :=
  { outerCycle := 0
    holes := []
    isUnbounded := m.isUnbounded == 1
    inA := m.inA == 1
    inB := m.inB == 1 }

/-- **Total Coplanar Cap-Merge `Set2` Preservation & Zero-Naked-HE Cancellation Theorem
(`dcelCoplanarMerge_preserves_set2`):**
for ANY arrangement certified by `Dcel2DTwinsOk` + `Dcel2DCoplanarMergeOk`:
1. The union of all surviving merged coplanar face groups (`dcelMergedSet2`) is **extensionally
   equal (`SetEq2`)** to the exact 2D Boolean result `set2Op (boolOpOfNat op) A B`!
2. Every merged interior seam half-edge `e` (`MERGED_SEAM` flag set) is paired symmetrically with
   its twin `tw` (also marked `MERGED_SEAM`) and cancels boundary 1-chain flux identically
   (`dcelBoundaryFlux e + dcelBoundaryFlux tw = 0`), eliminating `Cond4` naked half-edges on
   coplanar planar/circular/elliptic cap merges! -/
public theorem dcelCoplanarMerge_preserves_set2 {faces : List Dcel2DMergeEntryModel}
    {hes : List Dcel2DHeModel} {nv op : Nat}
    (hTw : Dcel2DTwinsOk hes nv faces.length)
    (hMerge : Dcel2DCoplanarMergeOk faces hes op)
    (faceRegion : Nat → Set2)
    (hDisj : ∀ f1 f2 : Nat, f1 < faces.length → f2 < faces.length → f1 ≠ f2 →
      ∀ p : Pt2, faceRegion f1 p → ¬ faceRegion f2 p) :
    let dFaces := faces.map dcelFaceOfMergeEntry
    let opB := boolOpOfNat op
    let mergedId : Nat → Nat := fun f => (faces.getD f default).mergedFaceId
    let A : Set2 := fun p => ∃ (f : Nat) (hf : f < dFaces.length),
      (dFaces[f]'hf).inA = true ∧ faceRegion f p
    let B : Set2 := fun p => ∃ (f : Nat) (hf : f < dFaces.length),
      (dFaces[f]'hf).inB = true ∧ faceRegion f p
    SetEq2 (dcelMergedSet2 opB dFaces mergedId faceRegion) (set2Op opB A B) ∧
    (∀ (e : Nat) (he : e < hes.length),
      ((hes[e]'he).flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 →
      ∃ htw : (hes[e]'he).twin < hes.length,
        ((hes[(hes[e]'he).twin]'htw).flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32 ∧
        ∀ a b : Nat,
          dcelBoundaryFlux (hes[e]'he).vFrom (hes[e]'he).vTo a b +
          dcelBoundaryFlux (hes[(hes[e]'he).twin]'htw).vFrom
            (hes[(hes[e]'he).twin]'htw).vTo a b = 0) := by
  intro dFaces opB mergedId A B
  rcases hMerge with ⟨_, _, _, _, _, ⟨h0, _, hFaces⟩, _, hHes⟩
  have hLenD : dFaces.length = faces.length := List.length_map _
  have hKeptEq : ∀ (f : Nat) (hf : f < faces.length),
      (faces[f]'hf).kept = 1 ↔
      dcelBoolKeep opB (dFaces[f]'(by rw [hLenD]; exact hf)).inA
        (dFaces[f]'(by rw [hLenD]; exact hf)).inB = true := by
    intro f hf
    have hF := hFaces f hf
    have hK := hF.2.2.2.2.2.2.2.2.2.1
    unfold dcel2dExpectedKeep at hK
    have hGet : dFaces[f]'(by rw [hLenD]; exact hf) = dcelFaceOfMergeEntry (faces[f]'hf) := by
      simp [dFaces]
    rw [hGet]
    simp only [dcelFaceOfMergeEntry, opB]
    rw [hK]
    cases dcelBoolKeep (boolOpOfNat op) ((faces[f]'hf).inA == 1) ((faces[f]'hf).inB == 1) <;> simp
  have hOv := dcelOverlayOp_preserves_set2 opB dFaces faceRegion
    (fun f1 f2 hf1 hf2 hne => hDisj f1 f2 (by omega) (by omega) hne)
  refine ⟨fun p => ?_, ?_⟩
  · rw [← hOv p]
    constructor
    · rintro ⟨t, ht, htKeep, f, hf, hmf, hreg⟩
      have hf' : f < faces.length := by omega
      have ht' : t < faces.length := by omega
      have hmf' : (faces[f]'hf').mergedFaceId = t := by
        simpa [mergedId, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf'] using hmf
      have hfF := hFaces f hf'
      have hfKept : (faces[f]'hf').kept = 1 := by
        have hle := hfF.2.2.2.2.2.1
        by_cases h0f : (faces[f]'hf').kept = 0
        · have heqf : (faces[f]'hf').mergedFaceId = f := hfF.2.2.2.2.2.2.2.2.2.2.1 h0f
          have htf : t = f := by omega
          subst htf
          have ht1 := (hKeptEq t ht').mpr htKeep
          omega
        · omega
      exact ⟨f, hf, (hKeptEq f hf').mp hfKept, hreg⟩
    · rintro ⟨f, hf, hfKeep, hreg⟩
      have hf' : f < faces.length := by omega
      have hfKept : (faces[f]'hf').kept = 1 := (hKeptEq f hf').mpr hfKeep
      have hfF := hFaces f hf'
      obtain ⟨hmLt, hmKept, _⟩ := hfF.2.2.2.2.2.2.2.2.2.2.2 hfKept
      have hmfEq : mergedId f = (faces[f]'hf').mergedFaceId := by
        simp [mergedId, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf']
      exact ⟨(faces[f]'hf').mergedFaceId, by omega, (hKeptEq _ hmLt).mp hmKept,
        f, hf, hmfEq, hreg⟩
  · intro e he hSeam
    rcases hHes e he with ⟨htw, _, _, hSym, _⟩
    rcases hTw.2.2.2.2.2.2.2 e he with ⟨_, _, _, _, _, htw', _, _, _, _, hVf, hVt, _⟩
    refine ⟨htw, hSym.mp hSeam, fun a b => ?_⟩
    rw [hVf, hVt]
    exact dcelBoundaryFlux_twin_cancel (hes[e]'he).vFrom (hes[e]'he).vTo a b

/-! ## 7b. Exact Face-Cycle Bijection Soundness (`Dcel2DFaceCyclesOk`) -/

private theorem listPairwiseNe_filter {α : Type} (p : α → Bool) :
    ∀ xs : List α, ListPairwiseNe xs → ListPairwiseNe (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hrest⟩ => by
    simp only [List.filter_cons]
    cases hp : p x
    · exact listPairwiseNe_filter p xs hrest
    · refine ⟨fun y hy => hx y (List.mem_filter.mp hy).1, listPairwiseNe_filter p xs hrest⟩

private theorem listPairwiseNe_range_aux (start : Nat) :
    ∀ n : Nat, ListPairwiseNe ((List.range n).map (start + ·))
  | 0 => trivial
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [List.mem_map] at hy
      rcases hy with ⟨k, _, rfl⟩
      simp only [Function.comp_apply]; omega
    · have h := listPairwiseNe_range_aux (start + 1) n
      have heq : (List.range n).map ((fun x => start + x) ∘ Nat.succ) =
          (List.range n).map (start + 1 + ·) := by
        apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
      rwa [heq]

private theorem listPairwiseNe_range (n : Nat) : ListPairwiseNe (List.range n) := by
  have h := listPairwiseNe_range_aux 0 n
  have heq : (List.range n).map (0 + ·) = List.range n := by
    conv => rhs; rw [← List.map_id (List.range n)]
    apply List.map_congr_left; intro x _; simp only [id]; omega
  rwa [heq] at h

private theorem filter_ne_length_of_mem_pairwiseNe (a : Nat) :
    ∀ ys : List Nat, ListPairwiseNe ys → a ∈ ys →
      (ys.filter (· != a)).length + 1 = ys.length
  | [], _, hmem => nomatch hmem
  | y :: ys, ⟨hy, hrest⟩, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · have hnone : ys.filter (· != a) = ys := by
        apply List.filter_eq_self.mpr
        intro z hz; exact bne_iff_ne.mpr (Ne.symm (hy z hz))
      simp [hnone]
    · have hne : y ≠ a := hy a hmem
      have hih := filter_ne_length_of_mem_pairwiseNe a ys hrest hmem
      simp [bne_iff_ne.mpr hne]; omega

private theorem listPairwiseNe_subset_surj :
    ∀ xs ys : List Nat, ListPairwiseNe xs → ListPairwiseNe ys →
      (∀ x ∈ xs, x ∈ ys) → ys.length ≤ xs.length → ∀ y ∈ ys, y ∈ xs
  | [], ys, _, _, _, hlen, y, hy => by
    cases ys with
    | nil => nomatch hy
    | cons _ _ => simp at hlen
  | a :: as, ys, ⟨ha, has⟩, hys, hsub, hlen, y, hy => by
    by_cases hya : y = a
    · simp [hya]
    · right
      have haIn : a ∈ ys := hsub a (by simp)
      let ys' := ys.filter (· != a)
      have hys'Len : ys'.length + 1 = ys.length :=
        filter_ne_length_of_mem_pairwiseNe a ys hys haIn
      have hys'P : ListPairwiseNe ys' := listPairwiseNe_filter _ ys hys
      have hsub' : ∀ x ∈ as, x ∈ ys' := fun x hx =>
        List.mem_filter.mpr ⟨hsub x (by simp [hx]), bne_iff_ne.mpr (Ne.symm (ha x hx))⟩
      have hy' : y ∈ ys' := List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr hya⟩
      exact listPairwiseNe_subset_surj as ys' has hys'P hsub' (by simp at hlen; omega) y hy'

private theorem filter_len_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x <;> simp [← filter_len_add_not p xs] <;> omega

private theorem filter_range_len_eq {α : Type} [Inhabited α] (xs : List α) (p : α → Bool) :
    ((List.range xs.length).filter (fun i => p (xs.getD i default))).length =
      (xs.filter p).length := by
  have hmap : xs = (List.range xs.length).map (fun i => xs.getD i default) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
  conv => rhs; rw [hmap]
  rw [List.filter_map, List.length_map]; rfl

private theorem listPairwiseNe_map_strict {α : Type} [Inhabited α] (xs : List α)
    (f : α → Nat) (p : α → Bool)
    (hMono : ∀ i j : Nat, (hi : i < xs.length) → (hj : j < xs.length) → i < j →
      p (xs[i]'hi) = true → p (xs[j]'hj) = true → f (xs[i]'hi) < f (xs[j]'hj)) :
    ∀ is : List Nat, (∀ i ∈ is, i < xs.length ∧ p (xs.getD i default) = true) →
      (∀ a b : Nat, ∀ l1 l2 l3 : List Nat, is = l1 ++ a :: l2 ++ b :: l3 → a < b) →
      ListPairwiseNe (is.map fun i => f (xs.getD i default))
  | [], _, _ => trivial
  | i :: rest, hMem, hAsc => by
    simp only [List.map_cons]
    refine ⟨?_, listPairwiseNe_map_strict xs f p hMono rest
      (fun k hk => hMem k (by simp [hk]))
      (fun a b l1 l2 l3 heq => hAsc a b (i :: l1) l2 l3 (by simp [heq]))⟩
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨j, hj, rfl⟩
    obtain ⟨l2, l3, hrest⟩ := List.append_of_mem hj
    have hij : i < j := hAsc i j [] l2 l3 (by simp [hrest])
    rcases hMem i (by simp) with ⟨hiLt, hiP⟩
    rcases hMem j (by simp [hj]) with ⟨hjLt, hjP⟩
    have hgi : xs.getD i default = xs[i]'hiLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
    have hgj : xs.getD j default = xs[j]'hjLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
    have hlt := hMono i j hiLt hjLt hij (by rwa [← hgi]) (by rwa [← hgj])
    rw [hgi, hgj]; omega

private theorem range_filter_strict_asc (p : Nat → Bool) :
    ∀ (start n : Nat) (a b : Nat) (l1 l2 l3 : List Nat),
      ((List.range n).map (start + ·)).filter p = l1 ++ a :: l2 ++ b :: l3 → a < b := by
  intro start n
  induction n generalizing start with
  | zero =>
    intro a b l1 l2 l3 heq
    have hlen := congrArg List.length heq
    simp at hlen
  | succ m ih =>
    intro a b l1 l2 l3 heq
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons] at heq
    have htail : (List.range m).map ((fun x => start + x) ∘ Nat.succ) =
        (List.range m).map (start + 1 + ·) := by
      apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
    simp only [Nat.add_zero] at heq
    rw [htail] at heq
    cases hp : p start
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at heq
      exact ih (start + 1) a b l1 l2 l3 heq
    · simp only [hp, ↓reduceIte] at heq
      cases l1 with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, hrest⟩
        have hbMem : b ∈ ((List.range m).map (start + 1 + ·)).filter p := by
          rw [hrest]; simp
        have hbMap := (List.mem_filter.mp hbMem).1
        rw [List.mem_map] at hbMap
        rcases hbMap with ⟨k, _, rfl⟩; omega
      | cons x l1' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ih (start + 1) a b l1' l2 l3 heq.2

private theorem range_filter_lt_of_eq (n : Nat) (p : Nat → Bool) (a b : Nat)
    (l1 l2 l3 : List Nat) (heq : (List.range n).filter p = l1 ++ a :: l2 ++ b :: l3) : a < b := by
  have h0 : (List.range n).map (0 + ·) = List.range n := by
    conv => rhs; rw [← List.map_id (List.range n)]
    apply List.map_congr_left; intro x _; simp only [id]; omega
  exact range_filter_strict_asc p 0 n a b l1 l2 l3 (by simpa [h0] using heq)

/-- **Exact Bounded-Face <-> CCW Outer Cycle Bijection (`dcelFaceCycles_bounded_bijection`):**
given `Dcel2DFaceCyclesOk cycles faces` and `Dcel2DCoplanarMergeOk faces hes op` (so exactly one
face has `isUnbounded = 1` and all other `n_faces - 1` faces have `isUnbounded = 0`):
1. Every bounded face `f` owns a **unique** CCW outer cycle (`orient = 1`) — zero phantom faces!
2. Every unbounded face owns **zero** CCW outer cycles and at least one `CYC_UNBOUNDED` CW cycle. -/
public theorem dcelFaceCycles_bounded_bijection
    {cycles : List Dcel2DCycleModel} {faces : List Dcel2DMergeEntryModel}
    {hes : List Dcel2DHeModel} {op : Nat}
    (hFC : Dcel2DFaceCyclesOk cycles faces)
    (hM : Dcel2DCoplanarMergeOk faces hes op) :
    (∀ (f : Nat) (hf : f < faces.length), (faces[f]'hf).isUnbounded = 0 →
      ∃ (c : Nat) (hc : c < cycles.length),
        (cycles[c]'hc).orient = 1 ∧ (cycles[c]'hc).faceId = f ∧
        ∀ (c' : Nat) (hc' : c' < cycles.length),
          (cycles[c']'hc').orient = 1 → (cycles[c']'hc').faceId = f → c' = c) ∧
    (∀ (f : Nat) (hf : f < faces.length), (faces[f]'hf).isUnbounded = 1 →
      (∀ (c : Nat) (hc : c < cycles.length),
        (cycles[c]'hc).faceId = f → (cycles[c]'hc).orient = 0) ∧
      (∃ (c : Nat) (hc : c < cycles.length),
        (cycles[c]'hc).faceId = f ∧ (cycles[c]'hc).orient = 0 ∧
        ((cycles[c]'hc).flags &&& dcel2dCycUnboundedFlag) ≠ 0#32)) := by
  rcases hFC with ⟨_, _, _, _, hCycAll, hMono, hCcwCnt, hUnbCycPos⟩
  rcases hM with ⟨_, _, _, _, _, ⟨_, _, hFaces⟩, hUnb1, _⟩
  have hUnbUnique : ∀ (f1 f2 : Nat) (h1 : f1 < faces.length) (h2 : f2 < faces.length),
      (faces[f1]'h1).isUnbounded = 1 → (faces[f2]'h2).isUnbounded = 1 → f1 = f2 := by
    intro f1 f2 h1 h2 hu1 hu2
    apply Classical.byContradiction; intro hne
    let p : Nat → Bool := fun i => (faces.getD i default).isUnbounded == 1
    let us := (List.range faces.length).filter p
    have husLen : us.length = 1 := by
      have hEq := filter_range_len_eq faces (fun fe => fe.isUnbounded == 1)
      simpa [us, p, dcel2dCountUnbounded] using hEq.trans hUnb1
    have hf1In : f1 ∈ us := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr h1, ?_⟩
      simp only [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; simp [hu1]
    have hf2In : f2 ∈ us := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr h2, ?_⟩
      simp only [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; simp [hu2]
    cases hus : us with
    | nil => simp [hus] at husLen
    | cons x tl =>
      cases tl with
      | cons _ _ => simp [hus] at husLen
      | nil =>
        rw [hus] at hf1In hf2In
        simp only [List.mem_singleton] at hf1In hf2In
        exact hne (hf1In.trans hf2In.symm)
  constructor
  · intro f hf hBnd
    let ccwIdx := (List.range cycles.length).filter fun c => (cycles.getD c default).orient == 1
    let ccwFids := ccwIdx.map fun c => (cycles.getD c default).faceId
    let bndFids := (List.range faces.length).filter fun i =>
      (faces.getD i default).isUnbounded == 0
    have hCcwLen : ccwFids.length = faces.length - 1 := by
      have hEq := filter_range_len_eq cycles (fun cyc => cyc.orient == 1)
      simp only [ccwFids, ccwIdx, List.length_map]
      rw [hEq]; change dcel2dCountOrient cycles 1 = faces.length - 1; omega
    have hBndLen : bndFids.length = faces.length - 1 := by
      have hTot := filter_len_add_not (fun fe : Dcel2DMergeEntryModel => fe.isUnbounded == 1) faces
      have hNotEq : faces.filter (fun fe => !(fe.isUnbounded == 1)) =
          faces.filter (fun fe => fe.isUnbounded == 0) := by
        have hAll : ∀ fe ∈ faces, (!(fe.isUnbounded == 1)) = (fe.isUnbounded == 0) := by
          intro fe hfe
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfe
          have hle := (hFaces i hi).2.2.2.2.2.2.1
          cases hu : (faces[i]'hi).isUnbounded with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ _ => omega
        have hgo : ∀ ls : List Dcel2DMergeEntryModel,
            (∀ fe ∈ ls, (!(fe.isUnbounded == 1)) = (fe.isUnbounded == 0)) →
            ls.filter (fun fe => !(fe.isUnbounded == 1)) =
              ls.filter (fun fe => fe.isUnbounded == 0) := by
          intro ls hall
          induction ls with
          | nil => rfl
          | cons a as ih =>
            simp only [List.filter_cons, hall a (by simp)]
            rw [ih (fun z hz => hall z (by simp [hz]))]
        exact hgo faces hAll
      have hEq := filter_range_len_eq faces (fun fe => fe.isUnbounded == 0)
      change ((List.range faces.length).filter fun i =>
        (faces.getD i default).isUnbounded == 0).length = faces.length - 1
      rw [hEq, ← hNotEq]
      change (faces.filter fun fe => !(fe.isUnbounded == 1)).length = faces.length - 1
      change (faces.filter fun fe => fe.isUnbounded == 1).length = 1 at hUnb1
      omega
    have hCcwP : ListPairwiseNe ccwFids :=
      listPairwiseNe_map_strict cycles (·.faceId) (·.orient == 1)
        (fun i j hi hj hij hoi hoj => hMono i j hi hj hij (beq_iff_eq.mp hoi) (beq_iff_eq.mp hoj))
        ccwIdx
        (fun i hi => by
          rcases List.mem_filter.mp hi with ⟨hr, hp⟩
          exact ⟨List.mem_range.mp hr, hp⟩)
        (range_filter_lt_of_eq cycles.length _)
    have hBndP : ListPairwiseNe bndFids :=
      listPairwiseNe_filter _ _ (listPairwiseNe_range faces.length)
    have hSub : ∀ x ∈ ccwFids, x ∈ bndFids := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨c, hcMem, rfl⟩
      rcases List.mem_filter.mp hcMem with ⟨hcr, hco⟩
      have hcLt : c < cycles.length := List.mem_range.mp hcr
      have hgc : cycles.getD c default = cycles[c]'hcLt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcLt]; rfl
      rw [hgc] at hco ⊢
      rcases hCycAll c hcLt with ⟨hfLt, _, _, hOri1, _⟩
      have hu0 := (hOri1 (beq_iff_eq.mp hco)).1
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hfLt, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfLt]; simp [hu0]
    have hfInBnd : f ∈ bndFids := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hf, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]; simp [hBnd]
    have hfInCcw := listPairwiseNe_subset_surj ccwFids bndFids hCcwP hBndP hSub
      (by omega) f hfInBnd
    rw [List.mem_map] at hfInCcw
    rcases hfInCcw with ⟨c, hcMem, hfidEq⟩
    rcases List.mem_filter.mp hcMem with ⟨hcr, hco⟩
    have hcLt : c < cycles.length := List.mem_range.mp hcr
    have hgc : cycles.getD c default = cycles[c]'hcLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcLt]; rfl
    rw [hgc] at hco hfidEq
    refine ⟨c, hcLt, beq_iff_eq.mp hco, hfidEq, fun c' hc' ho' hf' => ?_⟩
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hMono c' c hc' hcLt hlt ho' (beq_iff_eq.mp hco); omega
    · have := hMono c c' hcLt hc' hgt (beq_iff_eq.mp hco) ho'; omega
  · intro f hf hUnbF
    constructor
    · intro c hc hfid
      rcases hCycAll c hc with ⟨hfLt, hOriLe, _, hOri1, _⟩
      by_cases h1 : (cycles[c]'hc).orient = 1
      · have hu0 := (hOri1 h1).1
        have hfeq : faces[(cycles[c]'hc).faceId]'hfLt = faces[f]'hf := by simp [hfid]
        rw [hfeq] at hu0; omega
      · omega
    · have hNonEmpty : (cycles.filter fun c =>
          (c.flags &&& dcel2dCycUnboundedFlag) != 0#32) ≠ [] := by
        intro hnil
        change (cycles.filter fun c =>
          (c.flags &&& dcel2dCycUnboundedFlag) != 0#32).length > 0 at hUnbCycPos
        simp [hnil] at hUnbCycPos
      cases hfl : cycles.filter (fun c => (c.flags &&& dcel2dCycUnboundedFlag) != 0#32) with
      | nil => exact absurd hfl hNonEmpty
      | cons cyc _ =>
        have hmem : cyc ∈ cycles.filter
            (fun c => (c.flags &&& dcel2dCycUnboundedFlag) != 0#32) := by
          rw [hfl]; simp
        rcases List.mem_filter.mp hmem with ⟨hcIn, hflNzB⟩
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcIn
        have hflNz : ((cycles[c]'hc).flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 := by
          simpa [bne_iff_ne] using hflNzB
        rcases hCycAll c hc with ⟨hfLt, hOriLe, _, hOri1, hOri0⟩
        have hOriZ : (cycles[c]'hc).orient = 0 := by
          by_cases h1 : (cycles[c]'hc).orient = 1
          · exact absurd (hOri1 h1).2 hflNz
          · omega
        have hUnbC := (hOri0 hOriZ).1 hflNz
        have hfidEq := hUnbUnique (cycles[c]'hc).faceId f hfLt hf hUnbC hUnbF
        exact ⟨c, hc, hfidEq, hOriZ, hflNz⟩

/-! ## 8. Strict `<= std3` Axiom Audit (`100%` of Public Theorems) -/

#assert_std3 line_line_unique_inter
#assert_std3 rat_isAlgReal
#assert_std3 line_line_inter_rat_is_qqbar
#assert_std3 line_conic_quadratic_eval
#assert_std3 line_conic_inter_roots_exact
#assert_std3 line_conic_inter_count_le_two
#assert_std3 conicResultantYPoly_length
#assert_std3 evalRPoly_conicResultantYPoly
#assert_std3 conic_resultant_vanishes_at_inter
#assert_std3 conic_vertical_pair_double_root
#assert_std3 conic_conic_bezout_le_four
#assert_std3 stereoCirclePt_on_circle
#assert_std3 conic_disc_classes
#assert_std3 strictlySortedReal_lt
#assert_std3 monotone_subdiv_partition
#assert_std3 monotone_subdiv_inter_free
#assert_std3 dcel2dAngleLt_cross_in_i64
#assert_std3 dcel2dAngleLt_irrefl
#assert_std3 dcel2dAngleLt_asymm
#assert_std3 dcel2dAngleLt_trans
#assert_std3 dcelTwins_twin_involutive
#assert_std3 dcelTwins_next_prev_bijective
#assert_std3 dcelCycles_exact_partition
#assert_std3 dcelCyclicOrder_star_injective
#assert_std3 euler_of_dcel2dEulerOk
#assert_std3 euler_preserved_edge_subdivide
#assert_std3 euler_preserved_chord_insert
#assert_std3 euler_preserved_bridge_insert
#assert_std3 euler_preserved_coplanar_seam_delete
#assert_std3 dcelSeamSplice_preserves_twins_and_next
#assert_std3 signedArea2Real_rect_ccw_pos
#assert_std3 signedArea2Real_rect_cw_neg
#assert_std3 dcelOverlayOp_preserves_set2
#assert_std3 dcelBoundaryFlux_twin_cancel
#assert_std3 dcelCoplanarMerge_preserves_set2
#assert_std3 dcelFaceCycles_bounded_bijection

end LeanQbe.T.Examples.BRep.Proofs
