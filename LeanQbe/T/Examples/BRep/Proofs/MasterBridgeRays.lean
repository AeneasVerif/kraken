/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Witness-Bridge Discharges (Part 1): Regular-Closed Boxes, `BRepRef`, & Ray-Sample Coverage
  (`BRep/Proofs/MasterBridgeRays.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports) reusable witness-bridge discharge library
for `MasterSoundness.lean`:
1. Regular-closed `Box3Rat` topology (`boxSet3_isClosed3`, `interior_boxSet3_eq_open`,
   `boxSet3_isRegularClosed`, `boundary_boxSet3_eq_faces`, and finite box-union closure
   `isRegularClosed_boxUnionSet3`).
2. Concrete watertight 6-face, 24-half-edge bilinear rational Bézier box solid `boxBRepRef` with
   proven `WatertightSheets (boxBRepRef b)`, exact `SetEq3 (GeomBoundary (boxBRepRef b))
   (Boundary (BoxSet3 b))`, and `CtrlInBox` control-net bounds.
3. Exact 1D/3D sign-invariant finite hyperplane cell stratification (`Stratum1D`, `Stratum3D`,
   `grid3D`) covering all of `ℝ³`.
4. General `RaySamplesCoverSolids` and `RaySamplesCertOk` discharge theorems via truth-table
   realization, geometric cell-partition witnesses (`CellWitness`), and the computable finite-grid
   ray-sample synthesizer `boxGridRaySamples` for arbitrary finite box CSG!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. `Box3Rat` Topology: Closed, Open Interior, Regular-Closed, 6-Face Boundary -/

/-- Strict non-degeneracy of a rational axis-aligned box (`xmin < xmax`, etc.). -/
@[expose] public def boxStrictWf (b : Box3Rat) : Prop :=
  b.xmin < b.xmax ∧ b.ymin < b.ymax ∧ b.zmin < b.zmax

/-- Open interior predicate of `Box3Rat` in `ℝ³`. -/
@[expose] public def InBox3Open (p : Pt3) (b : Box3Rat) : Prop :=
  CReal.ofRat b.xmin < p.1 ∧ p.1 < CReal.ofRat b.xmax ∧
  CReal.ofRat b.ymin < p.2.1 ∧ p.2.1 < CReal.ofRat b.ymax ∧
  CReal.ofRat b.zmin < p.2.2 ∧ p.2.2 < CReal.ofRat b.zmax

/-- Exact union of the 6 closed rectangular faces of `Box3Rat`. -/
@[expose] public def boxFaceSet (b : Box3Rat) : Set3 :=
  fun p => InBox3 p b ∧
    (p.1 = CReal.ofRat b.xmin ∨ p.1 = CReal.ofRat b.xmax ∨
     p.2.1 = CReal.ofRat b.ymin ∨ p.2.1 = CReal.ofRat b.ymax ∨
     p.2.2 = CReal.ofRat b.zmin ∨ p.2.2 = CReal.ofRat b.zmax)

/-- Coordinatewise intersection of two rational boxes. -/
@[expose] public def boxInter (a b : Box3Rat) : Box3Rat :=
  { xmin := max a.xmin b.xmin
    xmax := min a.xmax b.xmax
    ymin := max a.ymin b.ymin
    ymax := min a.ymax b.ymax
    zmin := max a.zmin b.zmin
    zmax := min a.zmax b.zmax }

/-- Decidable containment of a rational 3D point in `Box3Rat`. -/
@[expose] public def boxContainsRat (b : Box3Rat) (p : Rat × Rat × Rat) : Bool :=
  decide (b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧
          b.ymin ≤ p.2.1 ∧ p.2.1 ≤ b.ymax ∧
          b.zmin ≤ p.2.2 ∧ p.2.2 ≤ b.zmax)

/-- Decidable 6-face boundary predicate for a rational 3D point on `Box3Rat`. -/
@[expose] public def boxOnFaceRat (b : Box3Rat) (p : Rat × Rat × Rat) : Bool :=
  boxContainsRat b p &&
    decide (p.1 = b.xmin ∨ p.1 = b.xmax ∨
            p.2.1 = b.ymin ∨ p.2.1 = b.ymax ∨
            p.2.2 = b.zmin ∨ p.2.2 = b.zmax)

/-- Point set of a finite union of axis-aligned boxes in `ℝ³`. -/
@[expose] public def boxUnionSet3 (bs : List Box3Rat) : Set3 :=
  fun p => ∃ b ∈ bs, BoxSet3 b p

/-- Decidable membership of a rational 3D point in a finite union of boxes. -/
@[expose] public def boxUnionContainsRat (bs : List Box3Rat) (p : Rat × Rat × Rat) : Bool :=
  bs.any fun b => boxContainsRat b p

public theorem boxStrictWf_to_wf {b : Box3Rat} (hb : boxStrictWf b) : b.Wf :=
  ⟨Rat.le_of_lt hb.1, Rat.le_of_lt hb.2.1, Rat.le_of_lt hb.2.2⟩

private theorem cReal_sq_lt_imp_bounds {dx r : CReal} (hr : (0 : CReal) < r)
    (hsq : dx * dx < r * r) : -r < dx ∧ dx < r := by
  constructor
  · apply Classical.byContradiction
    intro h
    have hle : r ≤ -dx := by grind
    have hmul : r * r ≤ (-dx) * (-dx) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr.1 hle))
    have heq : (-dx) * (-dx) = dx * dx := by grind
    rw [heq] at hmul; grind
  · apply Classical.byContradiction
    intro h
    have hle : r ≤ dx := by grind
    have hmul : r * r ≤ dx * dx :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr.1 hle))
    grind

private theorem ball_coord_bounds {p q : Pt3} {r : CReal} (hr : (0 : CReal) < r)
    (hb : Ball p r q) :
    p.1 - r < q.1 ∧ q.1 < p.1 + r ∧
    p.2.1 - r < q.2.1 ∧ q.2.1 < p.2.1 + r ∧
    p.2.2 - r < q.2.2 ∧ q.2.2 < p.2.2 + r := by
  unfold Ball distSq at hb
  have hx0 := CReal.sq_nonneg (p.1 - q.1)
  have hy0 := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz0 := CReal.sq_nonneg (p.2.2 - q.2.2)
  have hx := cReal_sq_lt_imp_bounds hr (by grind : (p.1 - q.1) * (p.1 - q.1) < r * r)
  have hy := cReal_sq_lt_imp_bounds hr (by grind : (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < r * r)
  have hz := cReal_sq_lt_imp_bounds hr (by grind : (p.2.2 - q.2.2) * (p.2.2 - q.2.2) < r * r)
  grind

private theorem exists_min2_pos_br {x y : CReal} (hx : (0 : CReal) < x) (hy : (0 : CReal) < y) :
    ∃ m : CReal, (0 : CReal) < m ∧ m ≤ x ∧ m ≤ y := by
  rcases CReal.le_total x y with h | h
  · exact ⟨x, hx, CReal.le_refl x, h⟩
  · exact ⟨y, hy, h, CReal.le_refl y⟩

private theorem exists_min6_pos {a1 a2 a3 a4 a5 a6 : CReal}
    (h1 : (0 : CReal) < a1) (h2 : (0 : CReal) < a2) (h3 : (0 : CReal) < a3)
    (h4 : (0 : CReal) < a4) (h5 : (0 : CReal) < a5) (h6 : (0 : CReal) < a6) :
    ∃ r : CReal, (0 : CReal) < r ∧
      r ≤ a1 ∧ r ≤ a2 ∧ r ≤ a3 ∧ r ≤ a4 ∧ r ≤ a5 ∧ r ≤ a6 := by
  obtain ⟨m12, hm12, h12a, h12b⟩ := exists_min2_pos_br h1 h2
  obtain ⟨m34, hm34, h34a, h34b⟩ := exists_min2_pos_br h3 h4
  obtain ⟨m56, hm56, h56a, h56b⟩ := exists_min2_pos_br h5 h6
  obtain ⟨m14, hm14, h14a, h14b⟩ := exists_min2_pos_br hm12 hm34
  obtain ⟨r, hr, hra, hrb⟩ := exists_min2_pos_br hm14 hm56
  exact ⟨r, hr,
    CReal.le_trans hra (CReal.le_trans h14a h12a),
    CReal.le_trans hra (CReal.le_trans h14a h12b),
    CReal.le_trans hra (CReal.le_trans h14b h34a),
    CReal.le_trans hra (CReal.le_trans h14b h34b),
    CReal.le_trans hrb h56a,
    CReal.le_trans hrb h56b⟩

private theorem half_sq_lt_sq {r : CReal} (hr : (0 : CReal) < r) :
    (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := by
  have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
  have hlt : r / (2 : CReal) < r := by grind
  have h1 := CReal.mul_lt_mul_of_pos_right hlt hr2
  have h2 := CReal.mul_lt_mul_of_pos_left hlt hr
  grind

public theorem boxSet3_isClosed3 (b : Box3Rat) : IsClosed3 (BoxSet3 b) := by
  intro p hcl
  unfold BoxSet3 InBox3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < CReal.ofRat b.xmin - p.1 := by grind
    obtain ⟨q, hq, hqb⟩ := hcl _ hr
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3 at hqb; grind
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < p.1 - CReal.ofRat b.xmax := by grind
    obtain ⟨q, hq, hqb⟩ := hcl _ hr
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3 at hqb; grind
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < CReal.ofRat b.ymin - p.2.1 := by grind
    obtain ⟨q, hq, hqb⟩ := hcl _ hr
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3 at hqb; grind
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < p.2.1 - CReal.ofRat b.ymax := by grind
    obtain ⟨q, hq, hqb⟩ := hcl _ hr
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3 at hqb; grind
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < CReal.ofRat b.zmin - p.2.2 := by grind
    obtain ⟨q, hq, hqb⟩ := hcl _ hr
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3 at hqb; grind
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < p.2.2 - CReal.ofRat b.zmax := by grind
    obtain ⟨q, hq, hqb⟩ := hcl _ hr
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3 at hqb; grind

public theorem interior_boxSet3_eq_open (b : Box3Rat) :
    SetEq3 (Interior (BoxSet3 b)) (fun p => InBox3Open p b) := by
  intro p
  constructor
  · rintro ⟨r, hr, hball⟩
    have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := half_sq_lt_sq hr
    have hxm : BoxSet3 b (p.1 - r / (2 : CReal), p.2.1, p.2.2) := by
      apply hball; unfold Ball distSq; simp only; grind
    have hxp : BoxSet3 b (p.1 + r / (2 : CReal), p.2.1, p.2.2) := by
      apply hball; unfold Ball distSq; simp only; grind
    have hym : BoxSet3 b (p.1, p.2.1 - r / (2 : CReal), p.2.2) := by
      apply hball; unfold Ball distSq; simp only; grind
    have hyp : BoxSet3 b (p.1, p.2.1 + r / (2 : CReal), p.2.2) := by
      apply hball; unfold Ball distSq; simp only; grind
    have hzm : BoxSet3 b (p.1, p.2.1, p.2.2 - r / (2 : CReal)) := by
      apply hball; unfold Ball distSq; simp only; grind
    have hzp : BoxSet3 b (p.1, p.2.1, p.2.2 + r / (2 : CReal)) := by
      apply hball; unfold Ball distSq; simp only; grind
    unfold BoxSet3 InBox3 at hxm hxp hym hyp hzm hzp
    unfold InBox3Open
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  · intro ho
    unfold InBox3Open at ho
    obtain ⟨r, hr, h1, h2, h3, h4, h5, h6⟩ := exists_min6_pos
      (by grind : (0 : CReal) < p.1 - CReal.ofRat b.xmin)
      (by grind : (0 : CReal) < CReal.ofRat b.xmax - p.1)
      (by grind : (0 : CReal) < p.2.1 - CReal.ofRat b.ymin)
      (by grind : (0 : CReal) < CReal.ofRat b.ymax - p.2.1)
      (by grind : (0 : CReal) < p.2.2 - CReal.ofRat b.zmin)
      (by grind : (0 : CReal) < CReal.ofRat b.zmax - p.2.2)
    refine ⟨r, hr, fun q hq => ?_⟩
    have hb := ball_coord_bounds hr hq
    unfold BoxSet3 InBox3
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem convex_open_1d {lo hi x c t : CReal}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hcl : lo < c) (hch : c < hi)
    (ht0 : (0 : CReal) < t) (ht1 : t < 1) :
    lo < (1 - t) * x + t * c ∧ (1 - t) * x + t * c < hi := by
  have h1t : (0 : CReal) < 1 - t := by grind
  have h1 : (1 - t) * lo ≤ (1 - t) * x := CReal.mul_le_mul_of_nonneg_left hlo h1t.1
  have h2 : t * lo < t * c := CReal.mul_lt_mul_of_pos_left hcl ht0
  have h3 : (1 - t) * x ≤ (1 - t) * hi := CReal.mul_le_mul_of_nonneg_left hhi h1t.1
  have h4 : t * c < t * hi := CReal.mul_lt_mul_of_pos_left hch ht0
  have hloEq : (1 - t) * lo + t * lo = lo := by grind
  have hhiEq : (1 - t) * hi + t * hi = hi := by grind
  exact ⟨by grind, by grind⟩

public theorem boxSet3_isRegularClosed {b : Box3Rat} (hb : boxStrictWf b) :
    IsRegularClosed (BoxSet3 b) := by
  intro p
  constructor
  · intro hp r hr
    let cx : CReal := (CReal.ofRat b.xmin + CReal.ofRat b.xmax) / (2 : CReal)
    let cy : CReal := (CReal.ofRat b.ymin + CReal.ofRat b.ymax) / (2 : CReal)
    let cz : CReal := (CReal.ofRat b.zmin + CReal.ofRat b.zmax) / (2 : CReal)
    let c : Pt3 := (cx, cy, cz)
    have hxb : CReal.ofRat b.xmin < CReal.ofRat b.xmax := (CReal.ofRat_lt_iff _ _).mpr hb.1
    have hyb : CReal.ofRat b.ymin < CReal.ofRat b.ymax := (CReal.ofRat_lt_iff _ _).mpr hb.2.1
    have hzb : CReal.ofRat b.zmin < CReal.ofRat b.zmax := (CReal.ofRat_lt_iff _ _).mpr hb.2.2
    have hcOpen : InBox3Open c b := by
      unfold InBox3Open; dsimp only [c, cx, cy, cz]
      exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    by_cases hpc : distSq p c = 0
    · have heq : p = c := cReal_distSq_eq_zero_iff.mp hpc
      refine ⟨c, by rw [heq]; exact cReal_ball_self hr, (interior_boxSet3_eq_open b c).mpr hcOpen⟩
    · have hDpos : (0 : CReal) < distSq p c := ⟨cReal_distSq_nonneg p c, fun h => hpc h.symm⟩
      let D := distSq p c
      let t1 : CReal := (1 : CReal) / (2 : CReal)
      let t2 : CReal := (r * r) / ((2 : CReal) * D)
      have ht1 : (0 : CReal) < t1 := cReal_half_pos CReal.zero_lt_one
      have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos (by grind) hDpos
      have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hr hr) h2D
      obtain ⟨t, htpos, htle1, htle2⟩ := exists_min2_pos_br ht1 ht2
      have htlt1 : t < 1 := by dsimp only [t1] at htle1; grind
      let q : Pt3 := ((1 - t) * p.1 + t * cx, (1 - t) * p.2.1 + t * cy, (1 - t) * p.2.2 + t * cz)
      have hqOpen : InBox3Open q b := by
        unfold BoxSet3 InBox3 at hp
        unfold InBox3Open at hcOpen ⊢
        dsimp only [q, c] at hcOpen ⊢
        have hx := convex_open_1d hp.1 hp.2.1 hcOpen.1 hcOpen.2.1 htpos htlt1
        have hy := convex_open_1d hp.2.2.1 hp.2.2.2.1 hcOpen.2.2.1 hcOpen.2.2.2.1 htpos htlt1
        have hz := convex_open_1d hp.2.2.2.2.1 hp.2.2.2.2.2 hcOpen.2.2.2.2.1 hcOpen.2.2.2.2.2
          htpos htlt1
        exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
      have hdist : distSq p q = (t * t) * D := by
        dsimp only [D, q, c]; unfold distSq; simp only
        have hdx : p.1 - ((1 - t) * p.1 + t * cx) = t * (p.1 - cx) := by grind
        have hdy : p.2.1 - ((1 - t) * p.2.1 + t * cy) = t * (p.2.1 - cy) := by grind
        have hdz : p.2.2 - ((1 - t) * p.2.2 + t * cz) = t * (p.2.2 - cz) := by grind
        rw [hdx, hdy, hdz]; grind
      have htSqLe : t * t ≤ t := by
        have := CReal.mul_le_mul_of_nonneg_left htlt1.1 htpos.1
        rwa [CReal.mul_one] at this
      have hqBall : Ball p r q := by
        unfold Ball
        rw [hdist]
        have h1 : (t * t) * D ≤ t * D := CReal.mul_le_mul_of_nonneg_right htSqLe hDpos.1
        have h2 : t * D ≤ t2 * D := CReal.mul_le_mul_of_nonneg_right htle2 hDpos.1
        have ht2D : t2 * D = (r * r) / (2 : CReal) := by
          dsimp only [t2]
          have h2Dne : (2 : CReal) * D ≠ 0 := h2D.2.symm
          have h2ne : (2 : CReal) ≠ 0 := by grind
          have hmul : ((2 : CReal) * D) * ((r * r) / ((2 : CReal) * D) * D -
              (r * r) / (2 : CReal)) = 0 := by
            have hcan1 : (r * r) / ((2 : CReal) * D) * ((2 : CReal) * D) = r * r := by
              rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ ((2 : CReal) * D),
                CReal.mul_inv_cancel h2Dne, CReal.mul_one]
            have hcan2 : (r * r) / (2 : CReal) * (2 : CReal) = r * r := by
              rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ (2 : CReal),
                CReal.mul_inv_cancel h2ne, CReal.mul_one]
            calc
              ((2 : CReal) * D) * ((r * r) / ((2 : CReal) * D) * D - (r * r) / (2 : CReal))
                  = ((r * r) / ((2 : CReal) * D) * ((2 : CReal) * D)) * D -
                      ((r * r) / (2 : CReal) * (2 : CReal)) * D := by grind
              _ = (r * r) * D - (r * r) * D := by rw [hcan1, hcan2]
              _ = 0 := by grind
          rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
          · exact absurd h0 h2Dne
          · exact CReal.sub_eq_zero_iff.mp h0
        have hr2lt : (r * r) / (2 : CReal) < r * r := by
          have hrr : (0 : CReal) < r * r := cReal_mul_pos hr hr; grind
        rw [ht2D] at h2
        grind
      exact ⟨q, hqBall, (interior_boxSet3_eq_open b q).mpr hqOpen⟩
  · intro hp
    apply boxSet3_isClosed3 b p
    intro r hr
    obtain ⟨q, hq, ⟨δ, hδ, hsub⟩⟩ := hp r hr
    exact ⟨q, hq, hsub q (cReal_ball_self hδ)⟩

public theorem boundary_boxSet3_eq_faces (b : Box3Rat) :
    SetEq3 (Boundary (BoxSet3 b)) (boxFaceSet b) := by
  intro p
  constructor
  · rintro ⟨hclIn, hclOut⟩
    have hin : InBox3 p b := boxSet3_isClosed3 b p hclIn
    refine ⟨hin, ?_⟩
    apply Classical.byContradiction
    intro hno
    have ho : InBox3Open p b := by
      unfold InBox3 at hin; unfold InBox3Open
      have h1 : p.1 ≠ CReal.ofRat b.xmin := fun h => hno (Or.inl h)
      have h2 : p.1 ≠ CReal.ofRat b.xmax := fun h => hno (Or.inr (Or.inl h))
      have h3 : p.2.1 ≠ CReal.ofRat b.ymin := fun h => hno (Or.inr (Or.inr (Or.inl h)))
      have h4 : p.2.1 ≠ CReal.ofRat b.ymax := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have h5 : p.2.2 ≠ CReal.ofRat b.zmin :=
        fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have h6 : p.2.2 ≠ CReal.ofRat b.zmax :=
        fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      exact ⟨⟨hin.1, h1.symm⟩, ⟨hin.2.1, h2⟩, ⟨hin.2.2.1, h3.symm⟩,
             ⟨hin.2.2.2.1, h4⟩, ⟨hin.2.2.2.2.1, h5.symm⟩, ⟨hin.2.2.2.2.2, h6⟩⟩
    obtain ⟨r, hr, hball⟩ := (interior_boxSet3_eq_open b p).mpr ho
    obtain ⟨q, hq, hnq⟩ := hclOut r hr
    exact hnq (hball q hq)
  · rintro ⟨hin, hface⟩
    refine ⟨fun r hr => ⟨p, cReal_ball_self hr, hin⟩, fun r hr => ?_⟩
    have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := half_sq_lt_sq hr
    rcases hface with hx0 | hx1 | hy0 | hy1 | hz0 | hz1
    · refine ⟨(p.1 - r / (2 : CReal), p.2.1, p.2.2), ?_, ?_⟩
      · unfold Ball distSq; simp only; grind
      · intro hq; unfold BoxSet3 InBox3 at hq; grind
    · refine ⟨(p.1 + r / (2 : CReal), p.2.1, p.2.2), ?_, ?_⟩
      · unfold Ball distSq; simp only; grind
      · intro hq; unfold BoxSet3 InBox3 at hq; grind
    · refine ⟨(p.1, p.2.1 - r / (2 : CReal), p.2.2), ?_, ?_⟩
      · unfold Ball distSq; simp only; grind
      · intro hq; unfold BoxSet3 InBox3 at hq; grind
    · refine ⟨(p.1, p.2.1 + r / (2 : CReal), p.2.2), ?_, ?_⟩
      · unfold Ball distSq; simp only; grind
      · intro hq; unfold BoxSet3 InBox3 at hq; grind
    · refine ⟨(p.1, p.2.1, p.2.2 - r / (2 : CReal)), ?_, ?_⟩
      · unfold Ball distSq; simp only; grind
      · intro hq; unfold BoxSet3 InBox3 at hq; grind
    · refine ⟨(p.1, p.2.1, p.2.2 + r / (2 : CReal)), ?_, ?_⟩
      · unfold Ball distSq; simp only; grind
      · intro hq; unfold BoxSet3 InBox3 at hq; grind

public theorem isRegularClosed_empty : IsRegularClosed (fun _ => False) := by
  intro p
  constructor
  · intro h; exact False.elim h
  · intro hcl
    obtain ⟨q, _, ⟨δ, hδ, hsub⟩⟩ := hcl 1 CReal.zero_lt_one
    exact hsub q (cReal_ball_self hδ)

public theorem isRegularClosed_union {S T : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T) :
    IsRegularClosed (fun p => S p ∨ T p) := by
  intro p
  constructor
  · rintro (hSp | hTp)
    · intro r hr
      obtain ⟨q, hq, ⟨δ, hδ, hball⟩⟩ := ((hS p).mp hSp) r hr
      exact ⟨q, hq, ⟨δ, hδ, fun z hz => Or.inl (hball z hz)⟩⟩
    · intro r hr
      obtain ⟨q, hq, ⟨δ, hδ, hball⟩⟩ := ((hT p).mp hTp) r hr
      exact ⟨q, hq, ⟨δ, hδ, fun z hz => Or.inr (hball z hz)⟩⟩
  · intro hcl
    apply isClosed3_union (isClosed3_of_isRegularClosed hS) (isClosed3_of_isRegularClosed hT) p
    intro r hr
    obtain ⟨q, hq, ⟨δ, hδ, hball⟩⟩ := hcl r hr
    exact ⟨q, hq, hball q (cReal_ball_self hδ)⟩

public theorem isRegularClosed_boxUnionSet3 {bs : List Box3Rat}
    (hWf : ∀ b ∈ bs, boxStrictWf b) :
    IsRegularClosed (boxUnionSet3 bs) := by
  induction bs with
  | nil =>
    apply isRegularClosed_of_eq (S := fun _ => False) _ isRegularClosed_empty
    intro p; simp [boxUnionSet3]
  | cons b rest ih =>
    have hB : IsRegularClosed (BoxSet3 b) :=
      boxSet3_isRegularClosed (hWf b (by simp))
    have hR : IsRegularClosed (boxUnionSet3 rest) :=
      ih (fun x hx => hWf x (by simp [hx]))
    apply isRegularClosed_of_eq (S := fun p => BoxSet3 b p ∨ boxUnionSet3 rest p) _
      (isRegularClosed_union hB hR)
    intro p; simp [boxUnionSet3]

/-! ## 2. Concrete Watertight Bilinear Rational Bézier `BRepRef` Box Solid -/

@[expose] public def rectPatch (p00 p10 p01 p11 : Pt3) : RatBezierPatch :=
  { degU := 1
    degV := 1
    ctrl := fun i j =>
      let pt := match i, j with
        | 0, 0 => p00
        | 1, 0 => p10
        | 0, _ => p01
        | _, _ => p11
      { x := pt.1, y := pt.2.1, z := pt.2.2, w := 1 } }

private theorem bernstein_1_0 (t : CReal) : bernstein 1 0 t = (1 : CReal) - t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * 1 * ((1 - t) * 1) = _
  rw [Rat.intCast_one]; grind

private theorem bernstein_1_1 (t : CReal) : bernstein 1 1 t = t := by
  unfold bernstein binomNat cPow
  change CReal.ofRat ((1 : Int) : Rat) * (t * 1) * 1 = _
  rw [Rat.intCast_one]; grind

private theorem rectPatch_eval (p00 p10 p01 p11 : Pt3) (u v : CReal) :
    (rectPatch p00 p10 p01 p11).eval u v =
      ( ((1 - u) * (1 - v)) * p00.1 + ((1 - u) * v) * p01.1 +
          (u * (1 - v)) * p10.1 + (u * v) * p11.1,
        ((1 - u) * (1 - v)) * p00.2.1 + ((1 - u) * v) * p01.2.1 +
          (u * (1 - v)) * p10.2.1 + (u * v) * p11.2.1,
        ((1 - u) * (1 - v)) * p00.2.2 + ((1 - u) * v) * p01.2.2 +
          (u * (1 - v)) * p10.2.2 + (u * v) * p11.2.2 ) := by
  simp only [RatBezierPatch.eval, RatBezierPatch.evalDen, RatBezierPatch.evalNumX,
    RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, rectPatch,
    Nat.zero_add, bernstein_1_0, bernstein_1_1]
  have hden :
      ((1 - u) * (1 - v) * 1 + (1 - u) * v * 1) + (u * (1 - v) * 1 + u * v * 1) = 1 := by grind
  rw [hden]
  have hdiv1 : ∀ z : CReal, z / (1 : CReal) = z := fun z => by
    rw [CReal.div_eq_mul_inv]
    have h1 : (1 : CReal) * (1 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel (by grind)
    grind
  rw [hdiv1, hdiv1, hdiv1]
  exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))

private theorem unit_interp_iff {lo hi x : CReal} (hlt : lo < hi) :
    (∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ 1 ∧ lo + t * (hi - lo) = x) ↔ (lo ≤ x ∧ x ≤ hi) := by
  have hd : (0 : CReal) < hi - lo := by grind
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    have h1 : (0 : CReal) ≤ t * (hi - lo) := CReal.mul_nonneg ht0 hd.1
    have h2 : t * (hi - lo) ≤ 1 * (hi - lo) := CReal.mul_le_mul_of_nonneg_right ht1 hd.1
    grind
  · rintro ⟨hlo, hhi⟩
    let t := (x - lo) / (hi - lo)
    have h0 : (0 : CReal) ≤ t := by
      dsimp only [t]; rw [cReal_le_div_iff hd]; grind
    have h1 : t ≤ 1 := by
      dsimp only [t]; rw [cReal_div_le_iff hd]; grind
    have heq : t * (hi - lo) = x - lo := by
      dsimp only [t]
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm _ (hi - lo),
        CReal.mul_inv_cancel hd.2.symm, CReal.mul_one]
    exact ⟨t, h0, h1, by grind⟩

@[expose] public def mkPlaneFace (p00 p10 p01 p11 : Pt3) (impl : Pt3 → CReal) (nrm : Pt3) :
    TrimmedFaceRef :=
  { patch := rectPatch p00 p10 p01 p11
    implEval := impl
    inUvDom := fun _ _ => True
    outNormal := fun _ => nrm }

@[expose] public def boxFaces (b : Box3Rat) : List TrimmedFaceRef :=
  let x0 := CReal.ofRat b.xmin; let x1 := CReal.ofRat b.xmax
  let y0 := CReal.ofRat b.ymin; let y1 := CReal.ofRat b.ymax
  let z0 := CReal.ofRat b.zmin; let z1 := CReal.ofRat b.zmax
  [ mkPlaneFace (x0, y0, z0) (x1, y0, z0) (x0, y1, z0) (x1, y1, z0)
      (fun p => p.2.2 - z0) (0, 0, -1)
  , mkPlaneFace (x0, y0, z1) (x1, y0, z1) (x0, y1, z1) (x1, y1, z1)
      (fun p => p.2.2 - z1) (0, 0, 1)
  , mkPlaneFace (x0, y0, z0) (x1, y0, z0) (x0, y0, z1) (x1, y0, z1)
      (fun p => p.2.1 - y0) (0, -1, 0)
  , mkPlaneFace (x0, y1, z0) (x1, y1, z0) (x0, y1, z1) (x1, y1, z1)
      (fun p => p.2.1 - y1) (0, 1, 0)
  , mkPlaneFace (x0, y0, z0) (x0, y1, z0) (x0, y0, z1) (x0, y1, z1)
      (fun p => p.1 - x0) (-1, 0, 0)
  , mkPlaneFace (x1, y0, z0) (x1, y1, z0) (x1, y0, z1) (x1, y1, z1)
      (fun p => p.1 - x1) (1, 0, 0)
  ]

@[expose] public def cubeHalfEdges : List HalfEdgeRef :=
  [ ⟨0, 3, 0, 3, 3, 3, 0, 19, 1, 3, false⟩
  , ⟨3, 2, 3, 2, 2, 2, 0, 15, 2, 0, false⟩
  , ⟨2, 1, 2, 1, 1, 1, 0, 20, 3, 1, false⟩
  , ⟨1, 0, 1, 0, 0, 0, 0, 8,  0, 2, false⟩
  , ⟨4, 5, 4, 5, 4, 4, 1, 10, 5, 7, false⟩
  , ⟨5, 6, 5, 6, 5, 5, 1, 22, 6, 4, false⟩
  , ⟨6, 7, 6, 7, 6, 6, 1, 13, 7, 5, false⟩
  , ⟨7, 4, 7, 4, 7, 7, 1, 17, 4, 6, false⟩
  , ⟨0, 1, 0, 1, 0, 0, 2, 3,  9, 11, false⟩
  , ⟨1, 5, 1, 5, 9, 9, 2, 23, 10, 8, false⟩
  , ⟨5, 4, 5, 4, 4, 4, 2, 4,  11, 9, false⟩
  , ⟨4, 0, 4, 0, 8, 8, 2, 16, 8, 10, false⟩
  , ⟨3, 7, 3, 7, 11, 11, 3, 18, 13, 15, false⟩
  , ⟨7, 6, 7, 6, 6, 6, 3, 6,  14, 12, false⟩
  , ⟨6, 2, 6, 2, 10, 10, 3, 21, 15, 13, false⟩
  , ⟨2, 3, 2, 3, 2, 2, 3, 1,  12, 14, false⟩
  , ⟨0, 4, 0, 4, 8, 8, 4, 11, 17, 19, false⟩
  , ⟨4, 7, 4, 7, 7, 7, 4, 7,  18, 16, false⟩
  , ⟨7, 3, 7, 3, 11, 11, 4, 12, 19, 17, false⟩
  , ⟨3, 0, 3, 0, 3, 3, 4, 0,  16, 18, false⟩
  , ⟨1, 2, 1, 2, 1, 1, 5, 2,  21, 23, false⟩
  , ⟨2, 6, 2, 6, 10, 10, 5, 14, 22, 20, false⟩
  , ⟨6, 5, 6, 5, 5, 5, 5, 5,  23, 21, false⟩
  , ⟨5, 1, 5, 1, 9, 9, 5, 9,  20, 22, false⟩
  ]

@[expose] public def boxSheet (b : Box3Rat) : SheetRef :=
  { numTopoVerts := 8
    numTopoEdges := 12
    numInnerRings := 0
    halfEdges := cubeHalfEdges
    faces := boxFaces b }

@[expose] public def boxVerts (b : Box3Rat) : List Pt3 :=
  let x0 := CReal.ofRat b.xmin; let x1 := CReal.ofRat b.xmax
  let y0 := CReal.ofRat b.ymin; let y1 := CReal.ofRat b.ymax
  let z0 := CReal.ofRat b.zmin; let z1 := CReal.ofRat b.zmax
  [ (x0, y0, z0), (x1, y0, z0), (x1, y1, z0), (x0, y1, z0)
  , (x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1) ]

@[expose] public def boxBRepRef (b : Box3Rat) : BRepRef :=
  { geomVerts := boxVerts b
    sheets := [boxSheet b] }

@[expose] public def boxListBRepRef (bs : List Box3Rat) : BRepRef :=
  { geomVerts := bs.flatMap boxVerts
    sheets := bs.map boxSheet }

private def cubeTopoCheck : Bool :=
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  (List.range 24).all fun i =>
    let h := cubeHalfEdges.getD i d
    let hn := cubeHalfEdges.getD h.next d
    let hp := cubeHalfEdges.getD h.prev d
    let tw := cubeHalfEdges.getD h.twin d
    decide (h.srcVert < 8) && decide (h.dstVert < 8) &&
    decide (h.topoEdge < 12) && decide (h.faceIdx < 6) &&
    decide (h.next < 24) && decide (h.prev < 24) &&
    decide (h.next ≠ i) && decide (h.prev ≠ i) &&
    decide (hn.prev = i) && decide (hp.next = i) &&
    decide (hn.srcVert = h.dstVert) && decide (hn.geomVertS = h.geomVertD) &&
    decide (hn.faceIdx = h.faceIdx) && decide (h.isPoleEdge = false) &&
    decide (h.twin < 24) && decide (h.twin ≠ i) &&
    decide (tw.isPoleEdge = false) && decide (tw.twin = i) &&
    decide (tw.srcVert = h.dstVert) && decide (tw.dstVert = h.srcVert) &&
    decide (tw.geomVertS = h.geomVertD) && decide (tw.geomVertD = h.geomVertS) &&
    decide (tw.topoEdge = h.topoEdge) && decide (tw.geomCurve = h.geomCurve) &&
    (List.range 24).all fun j =>
      if j = i ∨ j = h.twin then true
      else decide ((cubeHalfEdges.getD j d).topoEdge ≠ h.topoEdge)

private theorem cubeTopoCheck_eq_true : cubeTopoCheck = true := by decide

public theorem boxSheet_isWatertight (b : Box3Rat) : (boxSheet b).IsWatertight := by
  unfold SheetRef.IsWatertight SheetRef.eulerChar boxSheet
  dsimp only
  have hlen : cubeHalfEdges.length = 24 := rfl
  have hflen : (boxFaces b).length = 6 := rfl
  have hfilt : (cubeHalfEdges.filter fun h => !h.isPoleEdge).length = 24 := by decide
  rw [hlen, hflen, hfilt]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide⟩
  intro i hi
  have hall := (List.all_eq_true.mp cubeTopoCheck_eq_true) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    fun hp => absurd hp (by rw [h14]; decide), fun _ =>
    ⟨h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, fun j hj hji hjtw _ => ?_⟩⟩
  have hjj := h25 j hj
  simp only [hji, hjtw, or_self, ↓reduceIte, decide_eq_true_eq] at hjj
  exact hjj

public theorem boxBRepRef_watertight (b : Box3Rat) : WatertightSheets (boxBRepRef b) := by
  intro s hs
  simp only [boxBRepRef, List.mem_singleton] at hs
  rw [hs]
  exact boxSheet_isWatertight b

public theorem boxListBRepRef_watertight (bs : List Box3Rat) :
    WatertightSheets (boxListBRepRef bs) := by
  intro s hs
  simp only [boxListBRepRef, List.mem_map] at hs
  obtain ⟨b, _, rfl⟩ := hs
  exact boxSheet_isWatertight b

private theorem faceZ_pointSet_iff {x0 x1 y0 y1 z0 : CReal}
    (hx : x0 < x1) (hy : y0 < y1) (impl : Pt3 → CReal) (nrm p : Pt3) :
    (mkPlaneFace (x0, y0, z0) (x1, y0, z0) (x0, y1, z0) (x1, y1, z0) impl nrm).PointSet p ↔
      x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ p.2.2 = z0 := by
  unfold TrimmedFaceRef.PointSet mkPlaneFace
  simp only [true_and, rectPatch_eval]
  constructor
  · rintro ⟨u, v, hu0, hu1, hv0, hv1, hev⟩
    have hxEq : x0 + u * (x1 - x0) = p.1 := by
      have := congrArg Prod.fst hev; grind
    have hyEq : y0 + v * (y1 - y0) = p.2.1 := by
      have := congrArg (fun q : Pt3 => q.2.1) hev; grind
    have hzEq : p.2.2 = z0 := by
      have := congrArg (fun q : Pt3 => q.2.2) hev; grind
    have hxb := (unit_interp_iff hx).mp ⟨u, hu0, hu1, hxEq⟩
    have hyb := (unit_interp_iff hy).mp ⟨v, hv0, hv1, hyEq⟩
    exact ⟨hxb.1, hxb.2, hyb.1, hyb.2, hzEq⟩
  · rintro ⟨hx0, hx1, hy0, hy1, hz0⟩
    obtain ⟨u, hu0, hu1, huEq⟩ := (unit_interp_iff hx).mpr ⟨hx0, hx1⟩
    obtain ⟨v, hv0, hv1, hvEq⟩ := (unit_interp_iff hy).mpr ⟨hy0, hy1⟩
    refine ⟨u, v, hu0, hu1, hv0, hv1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> grind

private theorem faceY_pointSet_iff {x0 x1 y0 z0 z1 : CReal}
    (hx : x0 < x1) (hz : z0 < z1) (impl : Pt3 → CReal) (nrm p : Pt3) :
    (mkPlaneFace (x0, y0, z0) (x1, y0, z0) (x0, y0, z1) (x1, y0, z1) impl nrm).PointSet p ↔
      x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ p.2.1 = y0 ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1 := by
  unfold TrimmedFaceRef.PointSet mkPlaneFace
  simp only [true_and, rectPatch_eval]
  constructor
  · rintro ⟨u, v, hu0, hu1, hv0, hv1, hev⟩
    have hxEq : x0 + u * (x1 - x0) = p.1 := by
      have := congrArg Prod.fst hev; grind
    have hyEq : p.2.1 = y0 := by
      have := congrArg (fun q : Pt3 => q.2.1) hev; grind
    have hzEq : z0 + v * (z1 - z0) = p.2.2 := by
      have := congrArg (fun q : Pt3 => q.2.2) hev; grind
    have hxb := (unit_interp_iff hx).mp ⟨u, hu0, hu1, hxEq⟩
    have hzb := (unit_interp_iff hz).mp ⟨v, hv0, hv1, hzEq⟩
    exact ⟨hxb.1, hxb.2, hyEq, hzb.1, hzb.2⟩
  · rintro ⟨hx0, hx1, hy0, hz0, hz1⟩
    obtain ⟨u, hu0, hu1, huEq⟩ := (unit_interp_iff hx).mpr ⟨hx0, hx1⟩
    obtain ⟨v, hv0, hv1, hvEq⟩ := (unit_interp_iff hz).mpr ⟨hz0, hz1⟩
    refine ⟨u, v, hu0, hu1, hv0, hv1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> grind

private theorem faceX_pointSet_iff {x0 y0 y1 z0 z1 : CReal}
    (hy : y0 < y1) (hz : z0 < z1) (impl : Pt3 → CReal) (nrm p : Pt3) :
    (mkPlaneFace (x0, y0, z0) (x0, y1, z0) (x0, y0, z1) (x0, y1, z1) impl nrm).PointSet p ↔
      p.1 = x0 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1 ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1 := by
  unfold TrimmedFaceRef.PointSet mkPlaneFace
  simp only [true_and, rectPatch_eval]
  constructor
  · rintro ⟨u, v, hu0, hu1, hv0, hv1, hev⟩
    have hxEq : p.1 = x0 := by
      have := congrArg Prod.fst hev; grind
    have hyEq : y0 + u * (y1 - y0) = p.2.1 := by
      have := congrArg (fun q : Pt3 => q.2.1) hev; grind
    have hzEq : z0 + v * (z1 - z0) = p.2.2 := by
      have := congrArg (fun q : Pt3 => q.2.2) hev; grind
    have hyb := (unit_interp_iff hy).mp ⟨u, hu0, hu1, hyEq⟩
    have hzb := (unit_interp_iff hz).mp ⟨v, hv0, hv1, hzEq⟩
    exact ⟨hxEq, hyb.1, hyb.2, hzb.1, hzb.2⟩
  · rintro ⟨hx0, hy0, hy1, hz0, hz1⟩
    obtain ⟨u, hu0, hu1, huEq⟩ := (unit_interp_iff hy).mpr ⟨hy0, hy1⟩
    obtain ⟨v, hv0, hv1, hvEq⟩ := (unit_interp_iff hz).mpr ⟨hz0, hz1⟩
    refine ⟨u, v, hu0, hu1, hv0, hv1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> grind

public theorem boxBRepRef_geomBoundary_eq {b : Box3Rat} (hb : boxStrictWf b) :
    SetEq3 (GeomBoundary (boxBRepRef b)) (Boundary (BoxSet3 b)) := by
  have hx : CReal.ofRat b.xmin < CReal.ofRat b.xmax := (CReal.ofRat_lt_iff _ _).mpr hb.1
  have hy : CReal.ofRat b.ymin < CReal.ofRat b.ymax := (CReal.ofRat_lt_iff _ _).mpr hb.2.1
  have hz : CReal.ofRat b.zmin < CReal.ofRat b.zmax := (CReal.ofRat_lt_iff _ _).mpr hb.2.2
  apply setEq3_trans _ (setEq3_symm (boundary_boxSet3_eq_faces b))
  intro p
  simp only [GeomBoundary, boxBRepRef, boxSheet, boxFaces, exists_eq_left,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    faceZ_pointSet_iff hx hy, faceY_pointSet_iff hx hz, faceX_pointSet_iff hy hz]
  unfold boxFaceSet InBox3
  constructor
  · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
            ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact ⟨⟨h1, h2, h3, h4, by grind, by grind⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))⟩
    · exact ⟨⟨h1, h2, h3, h4, by grind, by grind⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))⟩
    · exact ⟨⟨h1, h2, by grind, by grind, h4, h5⟩, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨⟨h1, h2, by grind, by grind, h4, h5⟩, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
    · exact ⟨⟨by grind, by grind, h2, h3, h4, h5⟩, Or.inl h1⟩
    · exact ⟨⟨by grind, by grind, h2, h3, h4, h5⟩, Or.inr (Or.inl h1)⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx0 | hx1 | hy0 | hy1 | hz0 | hz1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0, h3, h4, h5, h6⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx1, h3, h4, h5, h6⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hy0, h5, h6⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hy1, h5, h6⟩)))
    · exact Or.inl ⟨h1, h2, h3, h4, hz0⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, hz1⟩)

public theorem boxBRepRef_ctrlInBox {b : Box3Rat} (hb : b.Wf) :
    ∀ s ∈ (boxBRepRef b).sheets, ∀ f ∈ s.faces,
      f.patch.PosWeights ∧ f.patch.CtrlInBox b := by
  have hx : CReal.ofRat b.xmin ≤ CReal.ofRat b.xmax := (CReal.ofRat_le_iff _ _).mpr hb.1
  have hy : CReal.ofRat b.ymin ≤ CReal.ofRat b.ymax := (CReal.ofRat_le_iff _ _).mpr hb.2.1
  have hz : CReal.ofRat b.zmin ≤ CReal.ofRat b.zmax := (CReal.ofRat_le_iff _ _).mpr hb.2.2
  intro s hs f hf
  simp only [boxBRepRef, List.mem_singleton] at hs
  rw [hs] at hf
  simp only [boxSheet, boxFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun _ _ _ _ => CReal.zero_lt_one, fun i j hi hj => ?_⟩ <;>
    (cases i with
     | zero =>
       cases j with
       | zero =>
         simp only [mkPlaneFace, rectPatch, InBox3]
         exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
       | succ j' =>
         simp only [mkPlaneFace, rectPatch, InBox3]
         exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
     | succ i' =>
       cases i' with
       | zero =>
         cases j with
         | zero =>
           simp only [mkPlaneFace, rectPatch, InBox3]
           exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
         | succ j' =>
           simp only [mkPlaneFace, rectPatch, InBox3]
           exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
       | succ _ => simp only [mkPlaneFace, rectPatch] at hi; omega)

public theorem boxBRepRef_geomBoundary_sub_box {b : Box3Rat} (hb : b.Wf) :
    ∀ p : Pt3, GeomBoundary (boxBRepRef b) p → InBox3 p b := by
  rintro p ⟨s, hs, f, hf, u, v, hu0, hu1, hv0, hv1, _, hev⟩
  have ⟨hw, hctrl⟩ := boxBRepRef_ctrlInBox hb s hs f hf
  rw [← hev]
  exact bezier_convex_hull_sound f.patch hw hctrl u v hu0 hu1 hv0 hv1

/-! ## 3. Exact 1D/3D Sign-Invariant Finite Cell Stratification of `ℝ³` -/

@[expose] public def SortedCuts : List Rat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ SortedCuts (b :: rest)

@[expose] public def insertCut (c : Rat) : List Rat → List Rat
  | [] => [c]
  | x :: xs =>
      if c < x then c :: x :: xs
      else if c = x then x :: xs
      else x :: insertCut c xs

@[expose] public def sortDedupCuts : List Rat → List Rat
  | [] => []
  | c :: cs => insertCut c (sortDedupCuts cs)

public theorem mem_insertCut (c y : Rat) (xs : List Rat) :
    y ∈ insertCut c xs ↔ y = c ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertCut]
  | cons x rest ih =>
    unfold insertCut
    split
    · simp only [List.mem_cons]
    · split
      · rename_i hlt heq
        subst heq; simp only [List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩
      · simp only [List.mem_cons, ih]
        exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
          (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
          fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
            (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

public theorem sortedCuts_insertCut (c : Rat) {xs : List Rat} (hs : SortedCuts xs) :
    SortedCuts (insertCut c xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    unfold insertCut
    split
    · rename_i hlt; exact ⟨hlt, hs⟩
    · split
      · exact hs
      · rename_i hnotlt hne
        have hgt : x < c := by grind
        cases rest with
        | nil => exact ⟨hgt, trivial⟩
        | cons z zs =>
          have ih' := ih hs.2
          unfold insertCut at ih' ⊢
          by_cases hcz : c < z
          · simp only [hcz, ↓reduceIte] at ih' ⊢
            exact ⟨hgt, ih'⟩
          · by_cases hcez : c = z
            · subst hcez
              have hnlt : ¬ c < c := by grind
              simp only [hnlt, ↓reduceIte] at ih' ⊢
              exact ⟨hs.1, ih'⟩
            · simp only [hcz, hcez, ↓reduceIte] at ih' ⊢
              exact ⟨hs.1, ih'⟩

public theorem sortedCuts_sortDedupCuts (cs : List Rat) : SortedCuts (sortDedupCuts cs) := by
  induction cs with
  | nil => trivial
  | cons c rest ih => exact sortedCuts_insertCut c ih

public theorem mem_sortDedupCuts (y : Rat) (cs : List Rat) :
    y ∈ sortDedupCuts cs ↔ y ∈ cs := by
  induction cs with
  | nil => simp [sortDedupCuts]
  | cons c rest ih =>
    simp only [sortDedupCuts, mem_insertCut, List.mem_cons, ih]

private theorem sortedCuts_head_lt {a : Rat} {xs : List Rat}
    (hs : SortedCuts (a :: xs)) {c : Rat} (hc : c ∈ xs) : a < c := by
  induction xs generalizing a with
  | nil => cases hc
  | cons b rest ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact hs.1
    · have h1 := hs.1
      have h2 := ih hs.2 hmem
      grind

/-- Exact 1D sign-invariant stratum induced by sorted rational hyperplanes. -/
public inductive Stratum1D where
  | all
  | lt (hi : Rat)
  | eq (v : Rat)
  | btw (lo hi : Rat)
  | gt (lo : Rat)
  deriving DecidableEq, Repr

@[expose] public def Stratum1D.Mem : Stratum1D → CReal → Prop
  | .all, _ => True
  | .lt hi, x => x < CReal.ofRat hi
  | .eq v, x => x = CReal.ofRat v
  | .btw lo hi, x => CReal.ofRat lo < x ∧ x < CReal.ofRat hi
  | .gt lo, x => CReal.ofRat lo < x

@[expose] public def Stratum1D.probe : Stratum1D → Rat
  | .all => 0
  | .lt hi => hi - 1
  | .eq v => v
  | .btw lo hi => (lo + hi) / 2
  | .gt lo => lo + 1

@[expose] public def strataFromHead : Rat → List Rat → List Stratum1D
  | a, [] => [.eq a, .gt a]
  | a, b :: rest => .eq a :: .btw a b :: strataFromHead b rest

@[expose] public def strataOfSorted : List Rat → List Stratum1D
  | [] => [.all]
  | a :: rest => .lt a :: strataFromHead a rest

private theorem strataFromHead_cover (a : Rat) (rest : List Rat) (hs : SortedCuts (a :: rest))
    (x : CReal) (hge : CReal.ofRat a ≤ x) :
    ∃ s ∈ strataFromHead a rest, s.Mem x := by
  induction rest generalizing a with
  | nil =>
    by_cases heq : x = CReal.ofRat a
    · exact ⟨.eq a, by simp [strataFromHead], heq⟩
    · exact ⟨.gt a, by simp [strataFromHead], ⟨hge, fun h => heq h.symm⟩⟩
  | cons b zs ih =>
    by_cases heq : x = CReal.ofRat a
    · exact ⟨.eq a, by simp [strataFromHead], heq⟩
    · have hgtA : CReal.ofRat a < x := ⟨hge, fun h => heq h.symm⟩
      rcases CReal.le_total (CReal.ofRat b) x with hgeB | hleB
      · obtain ⟨s, hsm, hx⟩ := ih b hs.2 hgeB
        exact ⟨s, by simp [strataFromHead, hsm], hx⟩
      · by_cases heqB : x = CReal.ofRat b
        · obtain ⟨s, hsm, hx⟩ := ih b hs.2 (by rw [heqB]; exact CReal.le_refl _)
          exact ⟨s, by simp [strataFromHead, hsm], hx⟩
        · exact ⟨.btw a b, by simp [strataFromHead], ⟨hgtA, ⟨hleB, heqB⟩⟩⟩

public theorem strataOfSorted_cover {xs : List Rat} (hs : SortedCuts xs) (x : CReal) :
    ∃ s ∈ strataOfSorted xs, s.Mem x := by
  cases xs with
  | nil => exact ⟨.all, by simp [strataOfSorted], trivial⟩
  | cons a rest =>
    rcases CReal.le_total (CReal.ofRat a) x with hge | hle
    · obtain ⟨s, hsm, hx⟩ := strataFromHead_cover a rest hs x hge
      exact ⟨s, by simp [strataOfSorted, hsm], hx⟩
    · by_cases heq : x = CReal.ofRat a
      · obtain ⟨s, hsm, hx⟩ := strataFromHead_cover a rest hs x (by rw [heq]; exact CReal.le_refl _)
        exact ⟨s, by simp [strataOfSorted, hsm], hx⟩
      · exact ⟨.lt a, by simp [strataOfSorted], ⟨hle, heq⟩⟩

private theorem strataFromHead_ge {a : Rat} {rest : List Rat} (hs : SortedCuts (a :: rest))
    {s : Stratum1D} (hsm : s ∈ strataFromHead a rest) {x : CReal} (hx : s.Mem x) :
    CReal.ofRat a ≤ x ∧ a ≤ s.probe := by
  induction rest generalizing a with
  | nil =>
    simp only [strataFromHead, List.mem_cons, List.not_mem_nil, or_false] at hsm
    rcases hsm with rfl | rfl
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      rw [hx]; exact ⟨CReal.le_refl _, Rat.le_refl⟩
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      exact ⟨hx.1, by grind⟩
  | cons b zs ih =>
    simp only [strataFromHead, List.mem_cons] at hsm
    rcases hsm with rfl | rfl | hmem
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      rw [hx]; exact ⟨CReal.le_refl _, Rat.le_refl⟩
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      have hab : a < b := hs.1
      exact ⟨hx.1.1, by grind⟩
    · have hrec := ih hs.2 hmem
      have hab : a < b := hs.1
      have habR : CReal.ofRat a ≤ CReal.ofRat b := (CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hab)
      exact ⟨CReal.le_trans habR hrec.1, by grind⟩

private theorem strataFromHead_const {a : Rat} {rest : List Rat} (hs : SortedCuts (a :: rest))
    {s : Stratum1D} (hsm : s ∈ strataFromHead a rest) {c : Rat} (hc : c = a ∨ c ∈ rest)
    {x : CReal} (hx : s.Mem x) :
    (CReal.ofRat c ≤ x ↔ c ≤ s.probe) ∧
    (x ≤ CReal.ofRat c ↔ s.probe ≤ c) ∧
    (x = CReal.ofRat c ↔ s.probe = c) := by
  induction rest generalizing a with
  | nil =>
    have hca : c = a := by rcases hc with h | h; exact h; cases h
    subst hca
    simp only [strataFromHead, List.mem_cons, List.not_mem_nil, or_false] at hsm
    rcases hsm with rfl | rfl
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      rw [hx]; exact ⟨by simp, by simp, by simp⟩
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      refine ⟨⟨fun _ => by grind, fun _ => hx.1⟩,
        ⟨fun h => absurd (CReal.le_trans hx.1 h) (fun _ => hx.2 (CReal.le_antisymm hx.1 h)),
         fun h => by grind⟩,
        ⟨fun h => absurd h.symm hx.2, fun h => by grind⟩⟩
  | cons b zs ih =>
    simp only [strataFromHead, List.mem_cons] at hsm
    rcases hsm with rfl | rfl | hmem
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      rw [hx]
      exact ⟨CReal.ofRat_le_iff c a, CReal.ofRat_le_iff a c,
        ⟨fun h => by
           have h1 : CReal.ofRat a ≤ CReal.ofRat c := by rw [h]; exact CReal.le_refl _
           have h2 : CReal.ofRat c ≤ CReal.ofRat a := by rw [h]; exact CReal.le_refl _
           have hr1 := (CReal.ofRat_le_iff _ _).mp h1
           have hr2 := (CReal.ofRat_le_iff _ _).mp h2
           grind,
         fun h => by rw [h]⟩⟩
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      have hab : a < b := hs.1
      have hmid : a < (a + b) / 2 ∧ (a + b) / 2 < b := by grind
      have hcases : c ≤ a ∨ b ≤ c := by
        rcases hc with rfl | hcb
        · exact Or.inl Rat.le_refl
        · simp only [List.mem_cons] at hcb
          rcases hcb with rfl | hcz
          · exact Or.inr Rat.le_refl
          · exact Or.inr (Rat.le_of_lt (sortedCuts_head_lt hs.2 hcz))
      rcases hcases with hleA | hgeB
      · have hca : CReal.ofRat c ≤ CReal.ofRat a := (CReal.ofRat_le_iff _ _).mpr hleA
        have hltX : CReal.ofRat c < x := by grind
        exact ⟨⟨fun _ => by grind, fun _ => hltX.1⟩,
          ⟨fun h => by grind, fun h => by grind⟩,
          ⟨fun h => by grind, fun h => by grind⟩⟩
      · have hbc : CReal.ofRat b ≤ CReal.ofRat c := (CReal.ofRat_le_iff _ _).mpr hgeB
        have hltC : x < CReal.ofRat c := by grind
        exact ⟨⟨fun h => by grind, fun h => by grind⟩,
          ⟨fun _ => by grind, fun _ => hltC.1⟩,
          ⟨fun h => by grind, fun h => by grind⟩⟩
    · rcases hc with hca | hcb
      · subst hca
        have hab : c < b := hs.1
        obtain ⟨hbx, hbp⟩ := strataFromHead_ge hs.2 hmem hx
        have habR : CReal.ofRat c < CReal.ofRat b := (CReal.ofRat_lt_iff _ _).mpr hab
        have hltX : CReal.ofRat c < x := by grind
        exact ⟨⟨fun _ => by grind, fun _ => hltX.1⟩,
          ⟨fun h => by grind, fun h => by grind⟩,
          ⟨fun h => by grind, fun h => by grind⟩⟩
      · simp only [List.mem_cons] at hcb
        exact ih hs.2 hmem hcb

public theorem strataOfSorted_const {xs : List Rat} (hs : SortedCuts xs)
    {s : Stratum1D} (hsm : s ∈ strataOfSorted xs) {c : Rat} (hc : c ∈ xs)
    {x : CReal} (hx : s.Mem x) :
    (CReal.ofRat c ≤ x ↔ c ≤ s.probe) ∧
    (x ≤ CReal.ofRat c ↔ s.probe ≤ c) ∧
    (x = CReal.ofRat c ↔ s.probe = c) := by
  cases xs with
  | nil => cases hc
  | cons a rest =>
    simp only [strataOfSorted, List.mem_cons] at hsm hc
    rcases hsm with rfl | hmem
    · simp only [Stratum1D.Mem, Stratum1D.probe] at hx ⊢
      have hac : a ≤ c := by
        rcases hc with rfl | hr
        · exact Rat.le_refl
        · exact Rat.le_of_lt (sortedCuts_head_lt hs hr)
      have hacR : CReal.ofRat a ≤ CReal.ofRat c := (CReal.ofRat_le_iff _ _).mpr hac
      have hltC : x < CReal.ofRat c := by grind
      exact ⟨⟨fun h => by grind, fun h => by grind⟩,
        ⟨fun _ => by grind, fun _ => hltC.1⟩,
        ⟨fun h => by grind, fun h => by grind⟩⟩
    · exact strataFromHead_const hs hmem hc hx

public structure Stratum3D where
  sx : Stratum1D
  sy : Stratum1D
  sz : Stratum1D
  deriving DecidableEq, Repr

@[expose] public def Stratum3D.Mem (cell : Stratum3D) (p : Pt3) : Prop :=
  cell.sx.Mem p.1 ∧ cell.sy.Mem p.2.1 ∧ cell.sz.Mem p.2.2

@[expose] public def Stratum3D.probe (cell : Stratum3D) : Rat × Rat × Rat :=
  (cell.sx.probe, cell.sy.probe, cell.sz.probe)

@[expose] public def grid3D (xs ys zs : List Rat) : List Stratum3D :=
  (strataOfSorted xs).flatMap fun sx =>
    (strataOfSorted ys).flatMap fun sy =>
      (strataOfSorted zs).map fun sz => ⟨sx, sy, sz⟩

public theorem grid3D_cover {xs ys zs : List Rat}
    (hx : SortedCuts xs) (hy : SortedCuts ys) (hz : SortedCuts zs) (p : Pt3) :
    ∃ cell ∈ grid3D xs ys zs, cell.Mem p := by
  obtain ⟨sx, hsx, hpx⟩ := strataOfSorted_cover hx p.1
  obtain ⟨sy, hsy, hpy⟩ := strataOfSorted_cover hy p.2.1
  obtain ⟨sz, hsz, hpz⟩ := strataOfSorted_cover hz p.2.2
  refine ⟨⟨sx, sy, sz⟩, ?_, ⟨hpx, hpy, hpz⟩⟩
  simp only [grid3D, List.mem_flatMap, List.mem_map]
  exact ⟨sx, hsx, sy, hsy, sz, hsz, rfl⟩

public theorem grid3D_box_const {xs ys zs : List Rat}
    (hx : SortedCuts xs) (hy : SortedCuts ys) (hz : SortedCuts zs)
    {cell : Stratum3D} (hcell : cell ∈ grid3D xs ys zs)
    {b : Box3Rat}
    (hx0 : b.xmin ∈ xs) (hx1 : b.xmax ∈ xs)
    (hy0 : b.ymin ∈ ys) (hy1 : b.ymax ∈ ys)
    (hz0 : b.zmin ∈ zs) (hz1 : b.zmax ∈ zs)
    {p : Pt3} (hp : cell.Mem p) :
    (BoxSet3 b p ↔ boxContainsRat b cell.probe = true) ∧
    (boxFaceSet b p ↔ boxOnFaceRat b cell.probe = true) := by
  simp only [grid3D, List.mem_flatMap, List.mem_map] at hcell
  rcases hcell with ⟨sx, hsx, sy, hsy, sz, hsz, rfl⟩
  have cx0 := strataOfSorted_const hx hsx hx0 hp.1
  have cx1 := strataOfSorted_const hx hsx hx1 hp.1
  have cy0 := strataOfSorted_const hy hsy hy0 hp.2.1
  have cy1 := strataOfSorted_const hy hsy hy1 hp.2.1
  have cz0 := strataOfSorted_const hz hsz hz0 hp.2.2
  have cz1 := strataOfSorted_const hz hsz hz1 hp.2.2
  have hbox : BoxSet3 b p ↔ boxContainsRat b (Stratum3D.probe ⟨sx, sy, sz⟩) = true := by
    unfold BoxSet3 InBox3 boxContainsRat Stratum3D.probe
    simp only [decide_eq_true_eq]
    rw [cx0.1, cx1.2.1, cy0.1, cy1.2.1, cz0.1, cz1.2.1]
  refine ⟨hbox, ?_⟩
  unfold boxFaceSet boxOnFaceRat
  rw [Bool.and_eq_true, decide_eq_true_eq]
  change (BoxSet3 b p ∧ _) ↔ _
  rw [hbox, cx0.2.2, cx1.2.2, cy0.2.2, cy1.2.2, cz0.2.2, cz1.2.2]
  rfl

/-! ## 4. General `RaySamplesCoverSolids` & `RaySamplesCertOk` Discharges -/

/-- Canonical transverse zero-infinity-winding `RaySampleModel` from `(inA, inB, inC)`. -/
@[expose] public def mkRaySample (inA inB inC : Bool) (cellId : Nat) : RaySampleModel :=
  { inA := inA.toNat
    inB := inB.toNat
    inC := inC.toNat
    transverse := 1
    infWindA := 0
    infWindB := 0
    infWindC := 0
    cellId := cellId }

public theorem mkRaySample_bits (a b c : Bool) (cid : Nat) :
    ((mkRaySample a b c cid).inA = 1 ↔ a = true) ∧
    ((mkRaySample a b c cid).inB = 1 ↔ b = true) ∧
    ((mkRaySample a b c cid).inC = 1 ↔ c = true) := by
  cases a <;> cases b <;> cases c <;> simp [mkRaySample]

public theorem mkRaySample_valid_entry (op : BoolOp) (a b c : Bool) (cid : Nat)
    (hPar : c = regOpBitBool (boolOpCode op) a b) :
    let s := mkRaySample a b c cid
    s.transverse = 1 ∧ s.infWindA = 0 ∧ s.infWindB = 0 ∧ s.infWindC = 0 ∧
    s.inA ≤ 1 ∧ s.inB ≤ 1 ∧ s.inC ≤ 1 ∧
    decide (s.inC = 1) =
      regOpBitBool (boolOpCode op) (decide (s.inA = 1)) (decide (s.inB = 1)) := by
  cases op <;> cases a <;> cases b <;> cases c <;>
    simp [mkRaySample, boolOpCode, regOpBitBool] at hPar ⊢

/-- Canonical 4-cell Boolean truth-table ray samples for `op`. -/
@[expose] public def canonicalRaySamples (op : BoolOp) : List RaySampleModel :=
  let code := boolOpCode op
  [ mkRaySample false false (regOpBitBool code false false) 0
  , mkRaySample true  false (regOpBitBool code true  false) 1
  , mkRaySample false true  (regOpBitBool code false true)  2
  , mkRaySample true  true  (regOpBitBool code true  true)  3 ]

public theorem raySamplesCertOk_canonical (op : BoolOp) :
    RaySamplesCertOk op (canonicalRaySamples op) := by
  refine ⟨by simp [canonicalRaySamples], fun s hs => ?_⟩
  simp only [canonicalRaySamples, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact mkRaySample_valid_entry op _ _ _ _ rfl

/-- **Truth-Table Realization Cover Theorem:** if `samples` contains at least one sample matching
every realized `(S_A p, S_B p, S_C p)` membership triple off `K`, then
`RaySamplesCoverSolids S_A S_B S_C K samples` holds unconditionally. -/
public theorem raySamplesCoverSolids_of_realized_table
    {S_A S_B S_C K : Set3} {samples : List RaySampleModel}
    (hTable : ∀ (a b c : Bool),
      (∃ p : Pt3, ¬ K p ∧ (a = true ↔ S_A p) ∧ (b = true ↔ S_B p) ∧ (c = true ↔ S_C p)) →
      ∃ s ∈ samples, (s.inA = 1 ↔ a = true) ∧ (s.inB = 1 ↔ b = true) ∧ (s.inC = 1 ↔ c = true)) :
    RaySamplesCoverSolids S_A S_B S_C K samples := by
  intro p hnp
  by_cases hA : S_A p <;> by_cases hB : S_B p <;> by_cases hC : S_C p
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable true true true ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable true true false ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable true false true ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable true false false ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable false true true ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable false true false ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable false false true ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩
  · obtain ⟨s, hsm, hsa, hsb, hsc⟩ :=
      hTable false false false ⟨p, hnp, by simp [hA], by simp [hB], by simp [hC]⟩
    exact ⟨s, hsm, by simp [hsa, hA], by simp [hsb, hB], by simp [hsc, hC]⟩

/-- Point-witnessed cell partition entry for `ℝ³ \ K`: membership in `S_A`, `S_B`, `S_C` is
constant across `region` and witnessed at `probe ∈ region`. -/
public structure CellWitness (S_A S_B S_C : Set3) where
  region : Set3
  probe  : Pt3
  inA    : Bool
  inB    : Bool
  inC    : Bool
  cellId : Nat
  hProbe : region probe
  hConst : ∀ p, region p →
    (inA = true ↔ S_A p) ∧ (inB = true ↔ S_B p) ∧ (inC = true ↔ S_C p)

@[expose] public def CellWitness.toRaySample {S_A S_B S_C : Set3}
    (w : CellWitness S_A S_B S_C) : RaySampleModel :=
  mkRaySample w.inA w.inB w.inC w.cellId

/-- **Finite Cell-Partition Cover Discharge:** any finite family of membership-constant regions
covering `ℝ³ \ K` unconditionally discharges `RaySamplesCoverSolids`. -/
public theorem raySamplesCoverSolids_of_cellWitnesses
    {S_A S_B S_C K : Set3} (cells : List (CellWitness S_A S_B S_C))
    (hCover : ∀ p : Pt3, ¬ K p → ∃ w ∈ cells, w.region p) :
    RaySamplesCoverSolids S_A S_B S_C K (cells.map CellWitness.toRaySample) := by
  intro p hnp
  obtain ⟨w, hwm, hreg⟩ := hCover p hnp
  have ⟨hA, hB, hC⟩ := w.hConst p hreg
  have ⟨hbA, hbB, hbC⟩ := mkRaySample_bits w.inA w.inB w.inC w.cellId
  exact ⟨w.toRaySample, List.mem_map.mpr ⟨w, hwm, rfl⟩,
    hbA.trans hA, hbB.trans hB, hbC.trans hC⟩

/-- **Finite Cell-Partition Certificate Discharge:** a non-empty list of cell witnesses satisfying
`RegOp` parity at each cell probe unconditionally discharges `RaySamplesCertOk`. -/
public theorem raySamplesCertOk_of_cellWitnesses
    {S_A S_B S_C : Set3} (op : BoolOp) (cells : List (CellWitness S_A S_B S_C))
    (hne : 0 < cells.length)
    (hPar : ∀ w ∈ cells, w.inC = regOpBitBool (boolOpCode op) w.inA w.inB) :
    RaySamplesCertOk op (cells.map CellWitness.toRaySample) := by
  refine ⟨by simpa, fun s hs => ?_⟩
  obtain ⟨w, hwm, rfl⟩ := List.mem_map.mp hs
  exact mkRaySample_valid_entry op w.inA w.inB w.inC w.cellId (hPar w hwm)

/-- Canonical `X`/`Y`/`Z` sorted hyperplane cuts induced by a list of boxes. -/
@[expose] public def boxesCutsX (bs : List Box3Rat) : List Rat :=
  sortDedupCuts (bs.flatMap fun b => [b.xmin, b.xmax])

@[expose] public def boxesCutsY (bs : List Box3Rat) : List Rat :=
  sortDedupCuts (bs.flatMap fun b => [b.ymin, b.ymax])

@[expose] public def boxesCutsZ (bs : List Box3Rat) : List Rat :=
  sortDedupCuts (bs.flatMap fun b => [b.zmin, b.zmax])

/-- All 3D sign-invariant grid cells off `Boundary (BoxSet3 bA) ∪ Boundary (BoxSet3 bB)`. -/
@[expose] public def boxGridOffCells (bA bB : Box3Rat) (boxesC : List Box3Rat) : List Stratum3D :=
  let all := bA :: bB :: boxesC
  (grid3D (boxesCutsX all) (boxesCutsY all) (boxesCutsZ all)).filter fun cell =>
    !(boxOnFaceRat bA cell.probe || boxOnFaceRat bB cell.probe)

/-- Synthesized `List RaySampleModel` from all off-boundary cells of the box hyperplane grid. -/
@[expose] public def boxGridRaySamples (bA bB : Box3Rat) (boxesC : List Box3Rat) :
    List RaySampleModel :=
  (boxGridOffCells bA bB boxesC).map fun cell =>
    mkRaySample (boxContainsRat bA cell.probe)
      (boxContainsRat bB cell.probe)
      (boxUnionContainsRat boxesC cell.probe) 0

private theorem mem_boxesCutsX {b : Box3Rat} {bs : List Box3Rat} (hb : b ∈ bs) :
    b.xmin ∈ boxesCutsX bs ∧ b.xmax ∈ boxesCutsX bs := by
  unfold boxesCutsX
  rw [mem_sortDedupCuts, mem_sortDedupCuts, List.mem_flatMap, List.mem_flatMap]
  exact ⟨⟨b, hb, by simp⟩, ⟨b, hb, by simp⟩⟩

private theorem mem_boxesCutsY {b : Box3Rat} {bs : List Box3Rat} (hb : b ∈ bs) :
    b.ymin ∈ boxesCutsY bs ∧ b.ymax ∈ boxesCutsY bs := by
  unfold boxesCutsY
  rw [mem_sortDedupCuts, mem_sortDedupCuts, List.mem_flatMap, List.mem_flatMap]
  exact ⟨⟨b, hb, by simp⟩, ⟨b, hb, by simp⟩⟩

private theorem mem_boxesCutsZ {b : Box3Rat} {bs : List Box3Rat} (hb : b ∈ bs) :
    b.zmin ∈ boxesCutsZ bs ∧ b.zmax ∈ boxesCutsZ bs := by
  unfold boxesCutsZ
  rw [mem_sortDedupCuts, mem_sortDedupCuts, List.mem_flatMap, List.mem_flatMap]
  exact ⟨⟨b, hb, by simp⟩, ⟨b, hb, by simp⟩⟩

private theorem boxGrid_box_const (bA bB : Box3Rat) (boxesC : List Box3Rat)
    {cell : Stratum3D}
    (hcell : cell ∈ grid3D (boxesCutsX (bA :: bB :: boxesC))
      (boxesCutsY (bA :: bB :: boxesC)) (boxesCutsZ (bA :: bB :: boxesC)))
    {b : Box3Rat} (hb : b ∈ bA :: bB :: boxesC)
    {p : Pt3} (hp : cell.Mem p) :
    (BoxSet3 b p ↔ boxContainsRat b cell.probe = true) ∧
    (boxFaceSet b p ↔ boxOnFaceRat b cell.probe = true) := by
  have hx := mem_boxesCutsX hb
  have hy := mem_boxesCutsY hb
  have hz := mem_boxesCutsZ hb
  exact grid3D_box_const (sortedCuts_sortDedupCuts _) (sortedCuts_sortDedupCuts _)
    (sortedCuts_sortDedupCuts _) hcell hx.1 hx.2 hy.1 hy.2 hz.1 hz.2 hp

/-- **Automatic Box-CSG `RaySamplesCoverSolids` Discharge:** for ANY two strictly well-formed
boxes `bA, bB` and ANY finite box-union decomposition `boxesC`, the hyperplane-grid sample list
`boxGridRaySamples bA bB boxesC` unconditionally discharges `RaySamplesCoverSolids`! -/
public theorem boxGridRaySamples_cover {bA bB : Box3Rat}
    (hbA : boxStrictWf bA) (hbB : boxStrictWf bB) (boxesC : List Box3Rat) :
    RaySamplesCoverSolids (BoxSet3 bA) (BoxSet3 bB) (boxUnionSet3 boxesC)
      (fun p => GeomBoundary (boxBRepRef bA) p ∨ GeomBoundary (boxBRepRef bB) p)
      (boxGridRaySamples bA bB boxesC) := by
  intro p hnp
  let all := bA :: bB :: boxesC
  obtain ⟨cell, hcell, hmem⟩ := grid3D_cover
    (sortedCuts_sortDedupCuts (all.flatMap fun b => [b.xmin, b.xmax]))
    (sortedCuts_sortDedupCuts (all.flatMap fun b => [b.ymin, b.ymax]))
    (sortedCuts_sortDedupCuts (all.flatMap fun b => [b.zmin, b.zmax])) p
  have hA := boxGrid_box_const bA bB boxesC hcell (b := bA) (by simp) hmem
  have hB := boxGrid_box_const bA bB boxesC hcell (b := bB) (by simp) hmem
  have hnfA : boxOnFaceRat bA cell.probe = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hface : boxFaceSet bA p := hA.2.mpr ht
    have hbnd : Boundary (BoxSet3 bA) p := (boundary_boxSet3_eq_faces bA p).mpr hface
    exact hnp (Or.inl ((boxBRepRef_geomBoundary_eq hbA p).mpr hbnd))
  have hnfB : boxOnFaceRat bB cell.probe = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hface : boxFaceSet bB p := hB.2.mpr ht
    have hbnd : Boundary (BoxSet3 bB) p := (boundary_boxSet3_eq_faces bB p).mpr hface
    exact hnp (Or.inr ((boxBRepRef_geomBoundary_eq hbB p).mpr hbnd))
  have hoff : cell ∈ boxGridOffCells bA bB boxesC := by
    unfold boxGridOffCells
    rw [List.mem_filter]
    exact ⟨hcell, by simp [hnfA, hnfB]⟩
  have hC : boxUnionSet3 boxesC p ↔ boxUnionContainsRat boxesC cell.probe = true := by
    unfold boxUnionSet3 boxUnionContainsRat
    rw [List.any_eq_true]
    constructor
    · rintro ⟨b, hb, hbp⟩
      have hbc := boxGrid_box_const bA bB boxesC hcell (b := b) (by simp [hb]) hmem
      exact ⟨b, hb, hbc.1.mp hbp⟩
    · rintro ⟨b, hb, hbc'⟩
      have hbc := boxGrid_box_const bA bB boxesC hcell (b := b) (by simp [hb]) hmem
      exact ⟨b, hb, hbc.1.mpr hbc'⟩
  refine ⟨mkRaySample (boxContainsRat bA cell.probe) (boxContainsRat bB cell.probe)
    (boxUnionContainsRat boxesC cell.probe) 0, ?_, ?_, ?_, ?_⟩
  · unfold boxGridRaySamples
    exact List.mem_map.mpr ⟨cell, hoff, rfl⟩
  · exact (mkRaySample_bits _ _ _ 0).1.trans hA.1.symm
  · exact (mkRaySample_bits _ _ _ 0).2.1.trans hB.1.symm
  · exact (mkRaySample_bits _ _ _ 0).2.2.trans hC.symm

/-- Every `boxGridOffCells` list is unconditionally non-empty (witnessed by the exterior corner
strictly below all `xmin`, `ymin`, `zmin` cuts). -/
public theorem boxGridOffCells_nonempty (bA bB : Box3Rat) (boxesC : List Box3Rat) :
    0 < (boxGridOffCells bA bB boxesC).length := by
  let all := bA :: bB :: boxesC
  let px : CReal := CReal.ofRat (min bA.xmin bB.xmin - 1)
  let py : CReal := CReal.ofRat (min bA.ymin bB.ymin - 1)
  let pz : CReal := CReal.ofRat (min bA.zmin bB.zmin - 1)
  let p : Pt3 := (px, py, pz)
  obtain ⟨cell, hcell, hmem⟩ := grid3D_cover
    (sortedCuts_sortDedupCuts (all.flatMap fun b => [b.xmin, b.xmax]))
    (sortedCuts_sortDedupCuts (all.flatMap fun b => [b.ymin, b.ymax]))
    (sortedCuts_sortDedupCuts (all.flatMap fun b => [b.zmin, b.zmax])) p
  have hA := boxGrid_box_const bA bB boxesC hcell (b := bA) (by simp) hmem
  have hB := boxGrid_box_const bA bB boxesC hcell (b := bB) (by simp) hmem
  have hnotA : ¬ BoxSet3 bA p := by
    intro h; unfold BoxSet3 InBox3 at h; dsimp only [p, px] at h
    have := (CReal.ofRat_le_iff _ _).mp h.1; grind
  have hnotB : ¬ BoxSet3 bB p := by
    intro h; unfold BoxSet3 InBox3 at h; dsimp only [p, px] at h
    have := (CReal.ofRat_le_iff _ _).mp h.1; grind
  have hnfA : boxOnFaceRat bA cell.probe = false := by
    apply Bool.eq_false_iff.mpr; intro ht; exact hnotA (hA.2.mpr ht).1
  have hnfB : boxOnFaceRat bB cell.probe = false := by
    apply Bool.eq_false_iff.mpr; intro ht; exact hnotB (hB.2.mpr ht).1
  have hoff : cell ∈ boxGridOffCells bA bB boxesC := by
    unfold boxGridOffCells; rw [List.mem_filter]; exact ⟨hcell, by simp [hnfA, hnfB]⟩
  exact List.length_pos_of_mem hoff

/-- **Automatic Box-CSG `RaySamplesCertOk` Discharge:** whenever the finite off-boundary grid
probes satisfy `RegOp` parity, `boxGridRaySamples` unconditionally discharges `RaySamplesCertOk`! -/
public theorem boxGridRaySamples_certOk (op : BoolOp) (bA bB : Box3Rat) (boxesC : List Box3Rat)
    (hPar : ∀ cell ∈ boxGridOffCells bA bB boxesC,
      boxUnionContainsRat boxesC cell.probe =
        regOpBitBool (boolOpCode op) (boxContainsRat bA cell.probe)
          (boxContainsRat bB cell.probe)) :
    RaySamplesCertOk op (boxGridRaySamples bA bB boxesC) := by
  refine ⟨?_, fun s hs => ?_⟩
  · unfold boxGridRaySamples
    rw [List.length_map]
    exact boxGridOffCells_nonempty bA bB boxesC
  · unfold boxGridRaySamples at hs
    obtain ⟨cell, hcm, rfl⟩ := List.mem_map.mp hs
    exact mkRaySample_valid_entry op _ _ _ 0 (hPar cell hcm)

/-- Decidable Boolean check discharging `boxGridRaySamples_certOk` for concrete box instances! -/
@[expose] public def boxGridParityBool (op : BoolOp) (bA bB : Box3Rat)
    (boxesC : List Box3Rat) : Bool :=
  (boxGridOffCells bA bB boxesC).all fun cell =>
    boxUnionContainsRat boxesC cell.probe ==
      regOpBitBool (boolOpCode op) (boxContainsRat bA cell.probe) (boxContainsRat bB cell.probe)

public theorem boxGridRaySamples_certOk_of_bool (op : BoolOp) (bA bB : Box3Rat)
    (boxesC : List Box3Rat) (h : boxGridParityBool op bA bB boxesC = true) :
    RaySamplesCertOk op (boxGridRaySamples bA bB boxesC) := by
  apply boxGridRaySamples_certOk
  intro cell hcm
  have h1 := (List.all_eq_true.mp h) cell hcm
  exact beq_iff_eq.mp h1

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 boxStrictWf_to_wf
#assert_std3 boxSet3_isClosed3
#assert_std3 interior_boxSet3_eq_open
#assert_std3 boxSet3_isRegularClosed
#assert_std3 boundary_boxSet3_eq_faces
#assert_std3 isRegularClosed_empty
#assert_std3 isRegularClosed_union
#assert_std3 isRegularClosed_boxUnionSet3
#assert_std3 boxSheet_isWatertight
#assert_std3 boxBRepRef_watertight
#assert_std3 boxListBRepRef_watertight
#assert_std3 boxBRepRef_geomBoundary_eq
#assert_std3 boxBRepRef_ctrlInBox
#assert_std3 boxBRepRef_geomBoundary_sub_box
#assert_std3 mem_insertCut
#assert_std3 sortedCuts_insertCut
#assert_std3 sortedCuts_sortDedupCuts
#assert_std3 mem_sortDedupCuts
#assert_std3 strataOfSorted_cover
#assert_std3 strataOfSorted_const
#assert_std3 grid3D_cover
#assert_std3 grid3D_box_const
#assert_std3 mkRaySample_bits
#assert_std3 mkRaySample_valid_entry
#assert_std3 raySamplesCertOk_canonical
#assert_std3 raySamplesCoverSolids_of_realized_table
#assert_std3 raySamplesCoverSolids_of_cellWitnesses
#assert_std3 raySamplesCertOk_of_cellWitnesses
#assert_std3 boxGridRaySamples_cover
#assert_std3 boxGridOffCells_nonempty
#assert_std3 boxGridRaySamples_certOk
#assert_std3 boxGridRaySamples_certOk_of_bool

end LeanQbe.T.Examples.BRep.Proofs
