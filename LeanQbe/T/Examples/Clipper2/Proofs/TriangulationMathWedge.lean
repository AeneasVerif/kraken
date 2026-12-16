/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
public import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMathWedge: Track A visibility-wedge
  zero-crossing proof complementing `TriangulationMath` (`visibilityWedge_zero_crossings`).

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact `Int` / `Rat` Helpers (Building on `MicroKit`) -/

private theorem w_eq2D_iff (a b : Point64) : a.eq2D b = true ↔ a.x = b.x ∧ a.y = b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem w_eq2D_false_iff (a b : Point64) : a.eq2D b = false ↔ a.x ≠ b.x ∨ a.y ≠ b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]

private theorem w_triSign_lt0_iff {z : Int} : triSign z < 0 ↔ z < 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]
    exact ⟨fun h => absurd h (d_false rfl), fun hn => absurd (Int.lt_trans hn hp) (Int.lt_irrefl _)⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun _ => hn, fun _ => d_true rfl⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hn⟩

private theorem w_r_intCast_lt {a b : Int} : ((a : Rat) < (b : Rat)) ↔ a < b := by
  rw [Rat.lt_iff_sub_pos, ← Rat.intCast_sub, Rat.intCast_pos, Int.sub_pos]

private theorem w_r_intCast_eq_zero {a : Int} (h : (a : Rat) = 0) : a = 0 := Rat.intCast_inj.mp h

private theorem w_r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem w_r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem w_r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem w_r_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := rat_add_le_add ha hb; rwa [Rat.zero_add] at h

private theorem w_r_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := Rat.add_le_add_left (c := a).mpr hb; rw [Rat.add_zero] at h1
  exact rat_lt_of_lt_of_le ha h1

private theorem w_r_add_pos_of_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Rat.add_comm]; exact w_r_add_pos_of_pos_of_nonneg hb ha

private theorem w_r_lt_of_le_ne {a b : Rat} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  Rat.not_le.mp fun h => h2 (Rat.le_antisymm h1 h)

private theorem w_r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 := Rat.add_lt_add_right (c := -a).mpr h; rwa [Rat.add_neg_cancel, Rat.zero_add] at h1

private theorem w_r_mul_nonpos_r {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h1 : 0 ≤ -b := by have h := Rat.neg_le_neg hb; rwa [Rat.neg_zero] at h
  have h2 := Rat.mul_nonneg ha h1; rw [Rat.mul_neg] at h2
  have h3 := Rat.neg_le_neg h2; rwa [Rat.neg_neg, Rat.neg_zero] at h3

private theorem w_r_pos_of_mul_pos {a b : Rat} (ha : 0 < a) (hab : 0 < a * b) : 0 < b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr hab (w_r_mul_nonpos_r (Rat.le_of_lt ha) hle)

private theorem w_r_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right; have h1 := congrArg (a⁻¹ * ·) h
    rwa [Rat.mul_zero, ← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1

private theorem w_r_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem w_r_div_in_01 {num den : Rat} (hnum : 0 ≤ num) (hle : num ≤ den) (hden : 0 < den) :
    0 ≤ num / den ∧ num / den ≤ 1 := by
  refine ⟨Rat.div_def num den ▸ Rat.mul_nonneg hnum (Rat.le_of_lt (Rat.inv_pos.mpr hden)), ?_⟩
  have h1 := rat_mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr hden))
  rwa [← Rat.div_def, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hden)] at h1

private theorem w_r_div_lt_one {num den : Rat} (hlt : num < den) (hden : 0 < den) :
    num / den < 1 := by
  have h1 := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr hden)
  rwa [← Rat.div_def, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hden)] at h1

private theorem w_r_seg_eq_aff (s a b : Rat) : a + s * (b - a) = (1 - s) * a + s * b := by
  rw [w_r_mul_sub, w_r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_comm (s * b), Rat.add_assoc]

private theorem w_r_aff_sub (s a b c : Rat) :
    ((1 - s) * a + s * b) - c = (1 - s) * (a - c) + s * (b - c) := by grind
private theorem w_r_seg_aff_0 (l s a b : Rat) :
    (1 - l) * (a + s * (b - a)) + l * a = a + ((1 - l) * s) * (b - a) := by grind
private theorem w_r_seg_aff_1 (l s a b : Rat) :
    (1 - l) * (a + s * (b - a)) + l * b = a + ((1 - l) * s + l) * (b - a) := by grind
private theorem w_r_aff_mul (w μ a b c : Rat) :
    (1 - μ) * (w * (a - c)) + μ * (w * (b - c)) = w * (((1 - μ) * a + μ * b) - c) := by grind
private theorem w_r_det_lin (u v s x1 y1 x2 y2 : Rat) :
    u * ((1 - s) * y1 + s * y2) - v * ((1 - s) * x1 + s * x2) =
      (1 - s) * (u * y1 - v * x1) + s * (u * y2 - v * x2) := by grind
private theorem w_r_det_elim (u v x1 y1 x2 y2 : Rat) :
    u * (x1 * y2 - y1 * x2) = x1 * (u * y2 - v * x2) - x2 * (u * y1 - v * x1) := by grind
private theorem w_r_det_elim_plus (u v x1 y1 x2 y2 : Rat) :
    u * (x1 * y2 - y1 * x2) = x1 * (u * y2 - v * x2) + x2 * (x1 * v - y1 * u) := by grind

private theorem w_i_cross2_origin (ax ay bx by_ cx cy : Int) :
    (bx - ax) * (cy - by_) - (by_ - ay) * (cx - bx) =
    (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax) := by
  have h1 : cy - by_ = (cy - ay) - (by_ - ay) := (i_sub_sub_cancel cy by_ ay).symm
  have h2 : cx - bx = (cx - ax) - (bx - ax) := (i_sub_sub_cancel cx bx ax).symm
  rw [h1, h2, Int.mul_sub (bx - ax) (cy - ay) (by_ - ay),
    Int.mul_sub (by_ - ay) (cx - ax) (bx - ax), Int.mul_comm (by_ - ay) (bx - ax)]
  exact i_sub_sub_cancel _ _ _

private theorem w_r_cross2_origin (a b c : Point64) :
    (cross2 a b c : Rat) = ((b.x : Rat) - (a.x : Rat)) * ((c.y : Rat) - (a.y : Rat)) -
      ((b.y : Rat) - (a.y : Rat)) * ((c.x : Rat) - (a.x : Rat)) := by
  unfold cross2; rw [w_i_cross2_origin a.x a.y b.x b.y c.x c.y,
    Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul,
    Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub]

private theorem w_r_cross2Q_origin_id (ax ay bx by_ qx qy : Rat) :
    (bx - ax) * (qy - by_) - (by_ - ay) * (qx - bx) =
    (bx - ax) * (qy - ay) - (by_ - ay) * (qx - ax) := by grind

private theorem w_r_cross2Q_origin (a b : Point64) (q : PointQ) :
    cross2Q a b q = ((b.x : Rat) - (a.x : Rat)) * (q.y - (a.y : Rat)) -
      ((b.y : Rat) - (a.y : Rat)) * (q.x - (a.x : Rat)) := by
  unfold cross2Q; rw [Rat.intCast_sub, Rat.intCast_sub]
  exact w_r_cross2Q_origin_id a.x a.y b.x b.y q.x q.y

private theorem w_r_cross2Q_pt (a b c : Point64) :
    cross2Q a b ⟨c.x, c.y, 0⟩ = (cross2 a b c : Rat) := by
  unfold cross2Q cross2; dsimp only
  rw [Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul,
    Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub]

private theorem seg_exit_param (f0 f1 : Rat) (h0 : 0 < f0) :
    let lam : Rat := if f1 < 0 then f0 / (f0 - f1) else 1
    0 < lam ∧ lam ≤ 1 ∧ (f1 < 0 → lam < 1 ∧ (1 - lam) * f0 + lam * f1 = 0) ∧
    (∀ μ : Rat, 0 ≤ μ → μ ≤ lam → 0 ≤ (1 - μ) * f0 + μ * f1) := by
  dsimp only
  have hlin : ∀ μ : Rat, (1 - μ) * f0 + μ * f1 = f0 - μ * (f0 - f1) := fun μ => by
    rw [w_r_sub_mul, Rat.one_mul, w_r_mul_sub, Rat.sub_eq_add_neg f0 (μ * f0),
      Rat.sub_eq_add_neg f0 (μ * f0 - μ * f1), Rat.neg_sub, Rat.sub_eq_add_neg (μ * f1),
      Rat.add_assoc, Rat.add_comm (-(μ * f0)) (μ * f1)]
  by_cases h1 : f1 < 0
  · rw [ite_eq_left h1]
    have hden : 0 < f0 - f1 := by
      rw [Rat.sub_eq_add_neg]; exact w_r_add_pos_of_pos_of_nonneg h0 (Rat.le_of_lt (w_r_neg_pos h1))
    have hne := rat_ne_zero_of_pos hden
    have hlt_den : f0 < f0 - f1 := by
      rw [Rat.sub_eq_add_neg]
      have h := Rat.add_lt_add_left (c := f0).mpr (w_r_neg_pos h1); rwa [Rat.add_zero] at h
    have hlt1 := w_r_div_lt_one hlt_den hden
    refine ⟨Rat.div_def f0 (f0 - f1) ▸ Rat.mul_pos h0 (Rat.inv_pos.mpr hden), Rat.le_of_lt hlt1,
      fun _ => ⟨hlt1, by rw [hlin, Rat.div_mul_cancel hne, Rat.sub_self]⟩, fun μ _ hle => ?_⟩
    rw [hlin, ← Rat.le_iff_sub_nonneg]
    have hm := rat_mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hden)
    rwa [Rat.div_mul_cancel hne] at hm
  · rw [ite_eq_right h1]
    exact ⟨rat_intCast_lt (d_true rfl : (0 : Int) < 1), Rat.le_refl, fun h => False.elim (h1 h),
      fun μ hμ0 hμ1 => w_r_add_nonneg
        (Rat.mul_nonneg ((Rat.le_iff_sub_nonneg μ 1).mp hμ1) (Rat.le_of_lt h0))
        (Rat.mul_nonneg hμ0 (Rat.not_lt.mp h1))⟩

private theorem rat_collinear_y (ax ay bx by_ ux uy d : Rat) (hne : d * (bx - ax) ≠ 0)
    (hcr : (bx - ax) * (uy - by_) - (by_ - ay) * (ux - bx) = 0) :
    uy = ay + (d * (ux - ax) / (d * (bx - ax))) * (by_ - ay) := by
  have hbx : bx - ax ≠ 0 := fun h => hne (by rw [h, Rat.mul_zero])
  have hcr2 : (bx - ax) * (uy - ay) = (by_ - ay) * (ux - ax) := by
    have h := w_r_cross2Q_origin_id ax ay bx by_ ux uy; rw [hcr] at h
    have h2 := congrArg (· + (by_ - ay) * (ux - ax)) h.symm
    rwa [Rat.sub_add_cancel, Rat.zero_add] at h2
  have hcancel : (d * (ux - ax)) / (d * (bx - ax)) = (ux - ax) / (bx - ax) := by
    have h := congrArg (· * (d * (bx - ax))⁻¹)
      (show d * (ux - ax) = ((ux - ax) / (bx - ax)) * (d * (bx - ax)) by
        rw [Rat.mul_comm d (bx - ax), ← Rat.mul_assoc, Rat.div_mul_cancel hbx, Rat.mul_comm])
    rwa [← Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at h
  rw [hcancel]
  have hmul : ((ux - ax) / (bx - ax)) * (by_ - ay) = uy - ay := by
    have h := congrArg (· * (bx - ax)⁻¹) hcr2
    rw [Rat.mul_comm (bx - ax), Rat.mul_assoc, Rat.mul_inv_cancel _ hbx, Rat.mul_one,
      Rat.mul_assoc, ← Rat.div_def, Rat.mul_comm (by_ - ay)] at h
    exact h.symm
  rw [hmul, Rat.add_comm ay, Rat.sub_add_cancel]

/-! ## 1. Visibility Wedge Zero-Crossings (`visibilityWedge_zero_crossings`) -/

private theorem cross2Q_linear_seg (u v a b : Point64) (q : PointQ) (s : Rat)
    (hqx : q.x = (a.x : Rat) + s * ((b.x - a.x : Int) : Rat))
    (hqy : q.y = (a.y : Rat) + s * ((b.y - a.y : Int) : Rat)) :
    cross2Q u v q = (1 - s) * (cross2 u v a : Rat) + s * (cross2 u v b : Rat) := by
  rw [w_r_cross2Q_origin, w_r_cross2_origin, w_r_cross2_origin, hqx, hqy,
    Rat.intCast_sub, Rat.intCast_sub, w_r_seg_eq_aff, w_r_seg_eq_aff, w_r_aff_sub, w_r_aff_sub,
    w_r_det_lin]

private theorem cross2Q_mid_linear (a b : Point64) (q1 q2 q : PointQ) (lam : Rat)
    (hqx : q.x = (1 - lam) * q1.x + lam * q2.x) (hqy : q.y = (1 - lam) * q1.y + lam * q2.y) :
    cross2Q a b q = (1 - lam) * cross2Q a b q1 + lam * cross2Q a b q2 := by
  rw [w_r_cross2Q_origin, w_r_cross2Q_origin, w_r_cross2Q_origin, hqx, hqy,
    w_r_aff_sub, w_r_aff_sub, w_r_det_lin]

private theorem onClosedSegQ_of_collinear_x (a b : Point64) (q : PointQ)
    (hdx : a.x < b.x) (hcr : cross2Q a b q = 0)
    (hlo : (a.x : Rat) ≤ q.x) (hhi : q.x ≤ (b.x : Rat)) : onClosedSegQ q a b := by
  have hdQ : (0 : Rat) < ((b.x - a.x : Int) : Rat) := Rat.intCast_pos.mpr (Int.sub_pos.mpr hdx)
  have hne := rat_ne_zero_of_pos hdQ
  have hs_le : q.x - (a.x : Rat) ≤ ((b.x - a.x : Int) : Rat) := by
    rw [Rat.intCast_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact Rat.add_le_add_right.mpr hhi
  have hs := w_r_div_in_01 ((Rat.le_iff_sub_nonneg _ _).mp hlo) hs_le hdQ
  refine ⟨(q.x - (a.x : Rat)) / ((b.x - a.x : Int) : Rat), hs.1, hs.2, ?_, ?_⟩
  · rw [Rat.div_mul_cancel hne, Rat.add_comm (a.x : Rat), Rat.sub_add_cancel]
  · rw [w_r_cross2Q_origin] at hcr
    have hmul : ((b.x : Rat) - (a.x : Rat)) * (q.y - (a.y : Rat)) =
        ((b.y : Rat) - (a.y : Rat)) * (q.x - (a.x : Rat)) := by
      have h := congrArg (· + ((b.y : Rat) - (a.y : Rat)) * (q.x - (a.x : Rat))) hcr
      rwa [Rat.sub_add_cancel, Rat.zero_add] at h
    rw [Rat.intCast_sub] at hne; rw [Rat.intCast_sub, Rat.intCast_sub]
    have hdiv := congrArg (· * ((b.x : Rat) - (a.x : Rat))⁻¹) hmul
    rw [Rat.mul_comm ((b.x : Rat) - (a.x : Rat)), Rat.mul_assoc, Rat.mul_inv_cancel _ hne,
      Rat.mul_one, Rat.mul_assoc, ← Rat.div_def, Rat.mul_comm ((b.y : Rat) - (a.y : Rat))] at hdiv
    rw [← hdiv, Rat.add_comm (a.y : Rat), Rat.sub_add_cancel]

private theorem canonical_y_bounds {e : TriEdge} (hc : e.canonical) :
    e.vT.y ≤ e.vL.y ∧ e.vL.y ≤ e.vB.y ∧ e.vT.y ≤ e.vR.y ∧ e.vR.y ≤ e.vB.y := by
  have htb := hc.2.1; cases hc.2.2 with
  | inl h =>
    rw [((w_eq2D_iff _ _).mp h.1).2, ((w_eq2D_iff _ _).mp h.2).2]
    exact ⟨htb, Int.le_refl _, Int.le_refl _, htb⟩
  | inr h =>
    rw [((w_eq2D_iff _ _).mp h.1).2, ((w_eq2D_iff _ _).mp h.2).2]
    exact ⟨Int.le_refl _, htb, htb, Int.le_refl _⟩

private theorem edgeYAtX_sub_y {e : TriEdge} {x y0 : Int} {py : Rat} (hne : e.vL.x ≠ e.vR.x) :
    edgeYAtX e x y0 - py =
      (-cross2Q e.vL e.vR ⟨(x : Rat), py, 0⟩) / ((e.vR.x - e.vL.x : Int) : Rat) := by
  have hdx : e.vR.x - e.vL.x ≠ 0 := fun h => hne (Int.sub_eq_zero.mp h).symm
  have hneQ : ((e.vR.x - e.vL.x : Int) : Rat) ≠ 0 := fun h => hdx (w_r_intCast_eq_zero h)
  unfold edgeYAtX; dsimp only
  rw [beq_false_of_ne hdx, ite_eq_right Bool.false_ne_true, w_r_cross2Q_origin]
  dsimp only; rw [Rat.neg_sub, ← Rat.intCast_sub e.vR.x e.vL.x, ← Rat.intCast_sub e.vR.y e.vL.y,
    ← Rat.intCast_sub x e.vL.x, Rat.intCast_mul]
  let dxQ : Rat := ((e.vR.x - e.vL.x : Int) : Rat)
  let dyQ : Rat := ((e.vR.y - e.vL.y : Int) : Rat)
  let xQ : Rat := ((x - e.vL.x : Int) : Rat)
  have h : ((e.vL.y : Rat) + dyQ * xQ / dxQ - py) * dxQ =
      dyQ * xQ - dxQ * (py - (e.vL.y : Rat)) := by
    rw [w_r_sub_mul, Rat.add_mul, Rat.div_mul_cancel hneQ, w_r_mul_sub, Rat.mul_comm dxQ,
      Rat.mul_comm dxQ, Rat.sub_eq_add_neg (dyQ * xQ), Rat.neg_sub, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (dyQ * xQ),
      ← Rat.add_assoc ((e.vL.y : Rat) * dxQ), Rat.add_comm _ (dyQ * xQ)]
  have h2 := congrArg (· / dxQ) h; rwa [w_r_mul_div_cancel hneQ] at h2

private theorem isCandidateEdgeBelow_mk (vAbove : Point64) (e : TriEdge)
    (hxL : e.vL.x ≤ vAbove.x) (hxR : vAbove.x ≤ e.vR.x) (hyB : vAbove.y ≤ e.vB.y)
    (hnotH : e.vB.y = e.vT.y → e.vB.y > vAbove.y)
    (hneB : e.vB.eq2D vAbove = false) (hneT : e.vT.eq2D vAbove = false)
    (hside : (e.vL.x = e.vR.x ∧ vAbove.y ≤ e.vT.y) ∨
             (e.vL.x ≠ e.vR.x ∧ 0 ≤ cross2 e.vL vAbove e.vR)) :
    isCandidateEdgeBelow vAbove e = true := by
  unfold isCandidateEdgeBelow; dsimp only
  have h1 : (decide (e.vL.x ≤ vAbove.x) && decide (e.vR.x ≥ vAbove.x)) = true := by
    rw [decide_eq_true hxL, decide_eq_true hxR]; rfl
  have h3 : (!(e.vB.y == e.vT.y) || decide (e.vB.y > vAbove.y)) = true := by
    by_cases hh : e.vB.y = e.vT.y
    · rw [decide_eq_true (hnotH hh), Bool.or_true]
    · rw [beq_false_of_ne hh]; rfl
  have h6 : ((e.vL.x == e.vR.x && decide (e.vT.y ≥ vAbove.y)) ||
      (e.vL.x != e.vR.x && !decide (crossProductSign64 e.vL vAbove e.vR < 0))) = true := by
    cases hside with
    | inl hs => rw [beq_iff_eq.mpr hs.1, decide_eq_true hs.2]; rfl
    | inr hs =>
      have hnl : ¬crossProductSign64 e.vL vAbove e.vR < 0 := by
        rw [crossProductSign64_exact, w_triSign_lt0_iff]; exact Int.not_lt.mpr hs.2
      rw [bne_iff_ne.mpr hs.1, decide_eq_false hnl, Bool.not_false, Bool.and_true, Bool.or_true]
  rw [h1, decide_eq_true hyB, h3, hneB, hneT, h6]; rfl

private theorem w_bool_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · exact absurd h Bool.false_ne_true

private theorem isCandidateEdgeBelow_unpack (vAbove : Point64) (e : TriEdge)
    (h : isCandidateEdgeBelow vAbove e = true) :
    e.vL.x ≤ vAbove.x ∧ vAbove.x ≤ e.vR.x ∧ vAbove.y ≤ e.vB.y ∧
    e.vB.eq2D vAbove = false ∧ e.vT.eq2D vAbove = false ∧
    ((e.vL.x = e.vR.x ∧ vAbove.y ≤ e.vT.y) ∨
     (e.vL.x ≠ e.vR.x ∧ 0 ≤ cross2 e.vL vAbove e.vR)) := by
  unfold isCandidateEdgeBelow at h; dsimp only at h
  have h1 := Bool.and_eq_true_iff.mp h; have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1; have h4 := Bool.and_eq_true_iff.mp h3.1
  have h5 := Bool.and_eq_true_iff.mp h4.1; have h6 := Bool.and_eq_true_iff.mp h5.1
  refine ⟨of_decide_eq_true h6.1, of_decide_eq_true h6.2, of_decide_eq_true h5.2,
    w_bool_not_true h3.2, w_bool_not_true h2.2, ?_⟩
  cases Bool.or_eq_true_iff.mp h1.2 with
  | inl hv =>
    have hvp := Bool.and_eq_true_iff.mp hv
    exact Or.inl ⟨beq_iff_eq.mp hvp.1, of_decide_eq_true hvp.2⟩
  | inr hnv =>
    have hnvp := Bool.and_eq_true_iff.mp hnv
    have hnl := of_decide_eq_false (w_bool_not_true hnvp.2)
    rw [crossProductSign64_exact, w_triSign_lt0_iff] at hnl
    exact Or.inr ⟨bne_iff_ne.mp hnvp.1, Int.not_lt.mp hnl⟩

private theorem vert_ray_end_ne (vAbove : Point64) (e : TriEdge) (hcE : e.canonical)
    (hnoVAbove : ¬ onClosedSegQ ⟨vAbove.x, vAbove.y, 0⟩ e.vL e.vR)
    (u : Point64) (hu : u = e.vB ∨ u = e.vT) : u.eq2D vAbove = false := by
  rw [Bool.eq_false_iff]; intro h; apply hnoVAbove
  have hux := (w_eq2D_iff u vAbove).mp h
  have hmem : (e.vL.x = vAbove.x ∧ e.vL.y = vAbove.y) ∨
      (e.vR.x = vAbove.x ∧ e.vR.y = vAbove.y) := by
    cases hu with
    | inl hB =>
      rw [hB] at hux; cases hcE.2.2 with
      | inl hc =>
        have hp := (w_eq2D_iff _ _).mp hc.1; exact Or.inl ⟨hp.1.trans hux.1, hp.2.trans hux.2⟩
      | inr hc =>
        have hp := (w_eq2D_iff _ _).mp hc.2; exact Or.inr ⟨hp.1.trans hux.1, hp.2.trans hux.2⟩
    | inr hT =>
      rw [hT] at hux; cases hcE.2.2 with
      | inl hc =>
        have hp := (w_eq2D_iff _ _).mp hc.2; exact Or.inr ⟨hp.1.trans hux.1, hp.2.trans hux.2⟩
      | inr hc =>
        have hp := (w_eq2D_iff _ _).mp hc.1; exact Or.inl ⟨hp.1.trans hux.1, hp.2.trans hux.2⟩
  cases hmem with
  | inl hm =>
    exact ⟨0, Rat.le_refl, rat_intCast_le (d_true rfl : (0 : Int) ≤ 1),
      by dsimp only; rw [hm.1, Rat.zero_mul, Rat.add_zero],
      by dsimp only; rw [hm.2, Rat.zero_mul, Rat.add_zero]⟩
  | inr hm =>
    exact ⟨1, rat_intCast_le (d_true rfl : (0 : Int) ≤ 1), Rat.le_refl,
      by dsimp only; rw [hm.1, Rat.one_mul, Rat.intCast_sub, Rat.add_comm, Rat.sub_add_cancel],
      by dsimp only; rw [hm.2, Rat.one_mul, Rat.intCast_sub, Rat.add_comm, Rat.sub_add_cancel]⟩

private theorem vert_ray_free_of_min (vAbove : Point64) (activeEdges : List TriEdge)
    (eBelow : TriEdge) (hcanon : ∀ e ∈ activeEdges, e.canonical)
    (hmin : ∀ e ∈ activeEdges, isCandidateEdgeBelow vAbove e = true →
      edgeYAtX eBelow vAbove.x vAbove.y ≤ edgeYAtX e vAbove.x vAbove.y)
    (hnoVAbove : ∀ e ∈ activeEdges, ¬ onClosedSegQ ⟨vAbove.x, vAbove.y, 0⟩ e.vL e.vR)
    (e : TriEdge) (he : e ∈ activeEdges) (py : Rat)
    (hpyLo : (vAbove.y : Rat) < py) (hpyHi : py < edgeYAtX eBelow vAbove.x vAbove.y) :
    ¬ onClosedSegQ ⟨vAbove.x, py, 0⟩ e.vL e.vR := by
  intro ⟨s, hs0, hs1, hqx, hqy⟩; dsimp only at hqx hqy
  have hcE := hcanon e he; have hyb := canonical_y_bounds hcE
  have h1s := (Rat.le_iff_sub_nonneg s 1).mp hs1
  have hxLe : e.vL.x ≤ vAbove.x ∧ vAbove.x ≤ e.vR.x := by
    have hd := Int.sub_nonneg.mpr hcE.1
    have hnn := Rat.mul_nonneg hs0 (Rat.intCast_nonneg.mpr hd)
    have h2 := rat_mul_le_mul_of_nonneg_right hs1 (Rat.intCast_nonneg.mpr hd)
    rw [Rat.one_mul, Rat.intCast_sub] at h2
    refine ⟨(rat_le_iff_int _ _).mp ?_, (rat_le_iff_int _ _).mp ?_⟩
    · rw [hqx]; have h := Rat.add_le_add_left (c := (e.vL.x : Rat)).mpr hnn; rwa [Rat.add_zero] at h
    · rw [hqx]; have h := Rat.add_le_add_right (c := (e.vL.x : Rat)).mpr h2
      rw [Rat.sub_add_cancel, Rat.add_comm] at h; rwa [Rat.intCast_sub]
  have hy_le_B : py ≤ (e.vB.y : Rat) := by
    rw [hqy, Rat.intCast_sub, w_r_seg_eq_aff]
    have h3 := rat_add_le_add
      (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hyb.2.1) h1s)
      (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hyb.2.2.2) hs0)
    rwa [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul] at h3
  have hyB := Int.le_of_lt (w_r_intCast_lt.mp (rat_lt_of_lt_of_le hpyLo hy_le_B))
  have hnotHorzAt : e.vB.y = e.vT.y → e.vB.y > vAbove.y := fun hh => by
    rw [Int.le_antisymm hyb.2.1 (hh ▸ hyb.1), Int.le_antisymm hyb.2.2.2 (hh ▸ hyb.2.2.1),
      Int.sub_self] at hqy
    have hpyB : py = (e.vB.y : Rat) := by
      rw [hqy, show ((0 : Int) : Rat) = 0 from rfl, Rat.mul_zero, Rat.add_zero]
    exact w_r_intCast_lt.mp (hpyB ▸ hpyLo)
  have hneB := vert_ray_end_ne vAbove e hcE (hnoVAbove e he) e.vB (Or.inl rfl)
  have hneT := vert_ray_end_ne vAbove e hcE (hnoVAbove e he) e.vT (Or.inr rfl)
  by_cases hvert : e.vL.x = e.vR.x
  · have hLx := Int.le_antisymm hxLe.1 (hvert ▸ hxLe.2)
    have hTy_ge : vAbove.y ≤ e.vT.y := Int.not_lt.mp fun hlt => by
      apply hnoVAbove e he
      have hdQ : (0 : Rat) < ((e.vB.y - e.vT.y : Int) : Rat) :=
        Rat.intCast_pos.mpr (Int.sub_pos.mpr (Int.lt_of_lt_of_le hlt hyB))
      have hneD := rat_ne_zero_of_pos hdQ
      cases hcE.2.2 with
      | inl hc =>
        have hLy := ((w_eq2D_iff _ _).mp hc.1).2; have hRy := ((w_eq2D_iff _ _).mp hc.2).2
        have hd := w_r_div_in_01 (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr hyB))
          (rat_intCast_le (Int.sub_le_sub_left (Int.le_of_lt hlt) e.vB.y)) hdQ
        refine ⟨_, hd.1, hd.2, ?_, ?_⟩
        · dsimp only; rw [← hvert, hLx, Int.sub_self, show ((0 : Int) : Rat) = 0 from rfl,
            Rat.mul_zero, Rat.add_zero]
        · dsimp only; rw [hLy, hRy, ← Int.neg_sub e.vB.y e.vT.y, Rat.intCast_neg, Rat.mul_neg,
            Rat.div_mul_cancel hneD, Rat.intCast_sub, Rat.neg_sub,
            Rat.add_comm (e.vB.y : Rat), Rat.sub_add_cancel]
      | inr hc =>
        have hLy := ((w_eq2D_iff _ _).mp hc.1).2; have hRy := ((w_eq2D_iff _ _).mp hc.2).2
        have hd := w_r_div_in_01 (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr (Int.le_of_lt hlt)))
          (rat_intCast_le (Int.sub_le_sub_right hyB e.vT.y)) hdQ
        refine ⟨_, hd.1, hd.2, ?_, ?_⟩
        · dsimp only; rw [← hvert, hLx, Int.sub_self, show ((0 : Int) : Rat) = 0 from rfl,
            Rat.mul_zero, Rat.add_zero]
        · dsimp only; rw [hLy, hRy, Rat.div_mul_cancel hneD, Rat.intCast_sub,
            Rat.add_comm (e.vT.y : Rat), Rat.sub_add_cancel]
    have hle := hmin e he (isCandidateEdgeBelow_mk vAbove e hxLe.1 hxLe.2 hyB hnotHorzAt hneB hneT
      (Or.inl ⟨hvert, hTy_ge⟩))
    have heY : edgeYAtX e vAbove.x vAbove.y = (e.vT.y : Rat) := by
      unfold edgeYAtX; dsimp only
      rw [hvert, Int.sub_self, beq_self_eq_true, ite_eq_left rfl, ite_eq_left hTy_ge]
    have hTy_le_py : (e.vT.y : Rat) ≤ py := by
      rw [hqy, Rat.intCast_sub, w_r_seg_eq_aff]
      have h3 := rat_add_le_add
        (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hyb.1) h1s)
        (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hyb.2.2.1) hs0)
      rwa [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul] at h3
    rw [heY] at hle; exact Rat.not_le.mpr hpyHi (Rat.le_trans hle hTy_le_py)
  · have hdxPos := Int.sub_pos.mpr (i_lt_of_le_ne hcE.1 hvert)
    have hdQ : (0 : Rat) < ((e.vR.x - e.vL.x : Int) : Rat) := Rat.intCast_pos.mpr hdxPos
    have hneD := rat_ne_zero_of_pos hdQ
    have hs_val : s = ((vAbove.x - e.vL.x : Int) : Rat) / ((e.vR.x - e.vL.x : Int) : Rat) := by
      have h1 := congrArg (· - (e.vL.x : Rat)) hqx
      rw [Rat.add_comm (e.vL.x : Rat), Rat.add_sub_cancel, ← Rat.intCast_sub] at h1
      have h2 := congrArg (· / ((e.vR.x - e.vL.x : Int) : Rat)) h1
      rw [w_r_mul_div_cancel hneD] at h2; exact h2.symm
    have hpy_eq : py = edgeYAtX e vAbove.x vAbove.y := by
      unfold edgeYAtX; dsimp only
      rw [beq_false_of_ne (Int.ne_of_gt hdxPos), ite_eq_right Bool.false_ne_true, hqy, hs_val,
        Rat.intCast_mul, Rat.div_def, Rat.mul_assoc,
        Rat.mul_comm _ (((e.vR.y - e.vL.y : Int) : Rat)),
        ← Rat.mul_assoc, Rat.mul_comm ((vAbove.x - e.vL.x : Int) : Rat), ← Rat.div_def]
    have hcr_pos : 0 < cross2 e.vL vAbove e.vR := by
      have hdiff := edgeYAtX_sub_y (e := e) (x := vAbove.x) (y0 := vAbove.y)
        (py := (vAbove.y : Rat)) hvert
      rw [w_r_cross2Q_pt, cross2_swap_mid e.vL e.vR vAbove, Rat.intCast_neg, Rat.neg_neg] at hdiff
      have hposD : 0 < ((cross2 e.vL vAbove e.vR : Int) : Rat) /
          ((e.vR.x - e.vL.x : Int) : Rat) := by
        rw [← hdiff, ← hpy_eq]; exact (Rat.lt_iff_sub_pos _ _).mp hpyLo
      have hmul := Rat.mul_pos hposD hdQ
      rw [Rat.div_mul_cancel hneD] at hmul; exact Rat.intCast_pos.mp hmul
    have hle := hmin e he (isCandidateEdgeBelow_mk vAbove e hxLe.1 hxLe.2 hyB hnotHorzAt hneB hneT
      (Or.inr ⟨hvert, Int.le_of_lt hcr_pos⟩))
    rw [← hpy_eq] at hle; exact Rat.not_le.mpr hpyHi hle

private theorem initWedgeTarget_props (vAbove : Point64) (eBelow : TriEdge)
    (heC : eBelow.canonical) (heByB : vAbove.y ≤ eBelow.vB.y)
    (heBneB : eBelow.vB.eq2D vAbove = false) (heBneT : eBelow.vT.eq2D vAbove = false) :
    let vInit := initWedgeTarget vAbove eBelow
    vAbove.y ≤ vInit.y ∧ (vInit.x ≠ vAbove.x ∨ vInit.y ≠ vAbove.y) ∧
    (vInit.eq2D eBelow.vL = true ∨ vInit.eq2D eBelow.vR = true) := by
  have hBne := (w_eq2D_false_iff _ _).mp heBneB; have hTne := (w_eq2D_false_iff _ _).mp heBneT
  have hL_ne : eBelow.vL.x ≠ vAbove.x ∨ eBelow.vL.y ≠ vAbove.y := by
    cases heC.2.2 with
    | inl hc => have hp := (w_eq2D_iff _ _).mp hc.1; rw [hp.1, hp.2]; exact hBne
    | inr hc => have hp := (w_eq2D_iff _ _).mp hc.1; rw [hp.1, hp.2]; exact hTne
  have hR_ne : eBelow.vR.x ≠ vAbove.x ∨ eBelow.vR.y ≠ vAbove.y := by
    cases heC.2.2 with
    | inl hc => have hp := (w_eq2D_iff _ _).mp hc.2; rw [hp.1, hp.2]; exact hTne
    | inr hc => have hp := (w_eq2D_iff _ _).mp hc.2; rw [hp.1, hp.2]; exact hBne
  have hB_or : eBelow.vB.eq2D eBelow.vL = true ∨ eBelow.vB.eq2D eBelow.vR = true := by
    cases heC.2.2 with
    | inl hc =>
      left; have hp := (w_eq2D_iff _ _).mp hc.1; exact (w_eq2D_iff _ _).mpr ⟨hp.1.symm, hp.2.symm⟩
    | inr hc =>
      right; have hp := (w_eq2D_iff _ _).mp hc.2; exact (w_eq2D_iff _ _).mpr ⟨hp.1.symm, hp.2.symm⟩
  have hT_or : eBelow.vT.eq2D eBelow.vL = true ∨ eBelow.vT.eq2D eBelow.vR = true := by
    cases heC.2.2 with
    | inl hc =>
      right; have hp := (w_eq2D_iff _ _).mp hc.2; exact (w_eq2D_iff _ _).mpr ⟨hp.1.symm, hp.2.symm⟩
    | inr hc =>
      left; have hp := (w_eq2D_iff _ _).mp hc.1; exact (w_eq2D_iff _ _).mpr ⟨hp.1.symm, hp.2.symm⟩
  dsimp only; unfold initWedgeTarget
  by_cases c1 : (eBelow.vL.x == vAbove.x && decide (eBelow.vL.y ≥ vAbove.y)) = true
  · rw [ite_eq_left c1]
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp c1).2, hL_ne,
      Or.inl ((w_eq2D_iff _ _).mpr ⟨rfl, rfl⟩)⟩
  · rw [ite_eq_right c1]
    by_cases c2 : (eBelow.vR.x == vAbove.x && decide (eBelow.vR.y ≥ vAbove.y)) = true
    · rw [ite_eq_left c2]
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp c2).2, hR_ne,
        Or.inr ((w_eq2D_iff _ _).mpr ⟨rfl, rfl⟩)⟩
    · rw [ite_eq_right c2]
      by_cases c3 : eBelow.vT.y ≤ vAbove.y
      · rw [ite_eq_left c3]; exact ⟨heByB, hBne, hB_or⟩
      · rw [ite_eq_right c3]; have hvTgt := Int.le_of_lt (Int.not_le.mp c3)
        by_cases c4 : eBelow.vB.y = eBelow.vT.y
        · rw [c4, beq_self_eq_true, ite_eq_left rfl]; have hyb := canonical_y_bounds heC
          by_cases c5 : (eBelow.vL.x - vAbove.x).natAbs ≤ (eBelow.vR.x - vAbove.x).natAbs
          · rw [ite_eq_left c5]
            exact ⟨Int.le_trans hvTgt hyb.1, hL_ne, Or.inl ((w_eq2D_iff _ _).mpr ⟨rfl, rfl⟩)⟩
          · rw [ite_eq_right c5]
            exact ⟨Int.le_trans hvTgt hyb.2.2.1, hR_ne, Or.inr ((w_eq2D_iff _ _).mpr ⟨rfl, rfl⟩)⟩
        · rw [beq_false_of_ne c4, ite_eq_right Bool.false_ne_true]; exact ⟨hvTgt, hTne, hT_or⟩

private theorem w_r_wedge_line_core (lx ly rx ry ax ay ix iy px py : Rat)
    (h1 : (rx - lx) * (py - ly) - (ry - ly) * (px - lx) = 0)
    (h2 : (rx - lx) * (iy - ly) - (ry - ly) * (ix - lx) = 0) :
    (rx - lx) * ((ix - ax) * (py - iy) - (iy - ay) * (px - ix)) =
      (ix - px) * ((ax - lx) * (ry - ly) - (ay - ly) * (rx - lx)) := by grind

private theorem wedge_line_id (vAbove vInit : Point64) (eBelow : TriEdge) (pS : PointQ)
    (hcr0 : cross2Q eBelow.vL eBelow.vR pS = 0) (hInit0 : cross2 eBelow.vL eBelow.vR vInit = 0) :
    ((eBelow.vR.x - eBelow.vL.x : Int) : Rat) * cross2Q vAbove vInit pS =
      ((vInit.x : Rat) - pS.x) * ((cross2 eBelow.vL vAbove eBelow.vR : Int) : Rat) := by
  rw [w_r_cross2Q_origin] at hcr0
  have hI0 : ((eBelow.vR.x : Rat) - (eBelow.vL.x : Rat)) * ((vInit.y : Rat) - (eBelow.vL.y : Rat)) -
      ((eBelow.vR.y : Rat) - (eBelow.vL.y : Rat)) * ((vInit.x : Rat) - (eBelow.vL.x : Rat)) =
      0 := by
    rw [← w_r_cross2_origin, hInit0]; rfl
  unfold cross2Q; rw [Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, w_r_cross2_origin]
  exact w_r_wedge_line_core eBelow.vL.x eBelow.vL.y eBelow.vR.x eBelow.vR.y
    vAbove.x vAbove.y vInit.x vInit.y pS.x pS.y hcr0 hI0

private theorem wedge_transverse_in_contra (vAbove vBest : Point64) (eBelow e : TriEdge)
    (hvB_y : vAbove.y ≤ vBest.y) (hbx0 : vBest.x ≠ vAbove.x)
    (hvert_empty : ∀ u, (u = e.vL ∨ u = e.vR) → (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vBest.x ∨ u.y ≠ vBest.y) → inClosedWedge vAbove eBelow vBest u = false)
    (u : Point64) (hu : u = e.vL ∨ u = e.vR)
    (hucD : wDir vAbove vBest * cross2 vAbove vBest u > 0)
    (hu_in : wDir vAbove vBest * (u.x - vAbove.x) ≥ 0 ∧ cross2 eBelow.vL u eBelow.vR ≥ 0) :
    False := by
  have hdir_vB := wDir_mul_pos hbx0
  have huy_ge : vAbove.y ≤ u.y := Int.not_lt.mp fun hy => by
    have h1 : wDir vAbove vBest * cross2 vAbove vBest u =
        (wDir vAbove vBest * (vBest.x - vAbove.x)) * (u.y - vAbove.y) -
        (vBest.y - vAbove.y) * (wDir vAbove vBest * (u.x - vAbove.x)) := by
      unfold cross2; rw [w_i_cross2_origin, Int.mul_sub, Int.mul_assoc,
        Int.mul_left_comm (wDir vAbove vBest) (vBest.y - vAbove.y)]
    have hlt0 : wDir vAbove vBest * cross2 vAbove vBest u < 0 := by
      rw [h1, Int.sub_eq_add_neg]
      have h2 := Int.add_lt_add_of_lt_of_le (Int.mul_neg_of_pos_of_neg hdir_vB (i_sub_neg hy))
        (Int.neg_nonpos_of_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hvB_y) hu_in.1))
      rwa [Int.add_zero] at h2
    exact Int.lt_irrefl 0 (Int.lt_trans hucD hlt0)
  have hne1 : u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y :=
    if hx : u.x = vAbove.x then Or.inr fun hy => by
      have h0 : cross2 vAbove vBest u = 0 := by
        unfold cross2; rw [w_i_cross2_origin, hx, hy, Int.sub_self, Int.sub_self,
          Int.mul_zero, Int.mul_zero, Int.sub_self]
      rw [h0, Int.mul_zero] at hucD; exact Int.lt_irrefl 0 hucD
    else Or.inl hx
  have hne2 : u.x ≠ vBest.x ∨ u.y ≠ vBest.y :=
    if hx : u.x = vBest.x then Or.inr fun hy => by
      have h0 : cross2 vAbove vBest u = 0 := by
        unfold cross2
        rw [hx, hy, Int.sub_self, Int.sub_self, Int.mul_zero, Int.mul_zero, Int.sub_self]
      rw [h0, Int.mul_zero] at hucD; exact Int.lt_irrefl 0 hucD
    else Or.inl hx
  have hf := hvert_empty u hu hne1 hne2
  have ht : inClosedWedge vAbove eBelow vBest u = true := by
    rw [inClosedWedge_iff]; refine ⟨huy_ge, fun _ => hu_in.2, ?_⟩
    rw [ite_eq_right hbx0]; exact ⟨hu_in.1, Or.inl hucD⟩
  exact Bool.false_ne_true (hf.symm.trans ht)

private theorem wedge_transverse_exit_eB
    (vAbove vInit vBest : Point64) (eBelow : TriEdge) (pS : PointQ)
    (heBxL : eBelow.vL.x ≤ vAbove.x) (heBxR : vAbove.x ≤ eBelow.vR.x)
    (heB_nv : eBelow.vL.x < eBelow.vR.x) (hcr_vA : 0 < cross2 eBelow.vL vAbove eBelow.vR)
    (hvInit_on : vInit.eq2D eBelow.vL = true ∨ vInit.eq2D eBelow.vR = true)
    (hbx0 : vBest.x ≠ vAbove.x)
    (hdir_vI : wDir vAbove vBest * (vInit.x - vAbove.x) > 0)
    (hdir_vI_cr : wDir vAbove vBest * cross2 vAbove vInit vBest ≥ 0)
    (hpS_crB : 0 < (wDir vAbove vBest : Rat) * cross2Q vAbove vBest pS)
    (hpS_dirx : 0 ≤ (wDir vAbove vBest : Rat) * (pS.x - (vAbove.x : Rat)))
    (hcr0 : cross2Q eBelow.vL eBelow.vR pS = 0) :
    onClosedSegQ pS eBelow.vL eBelow.vR := by
  have hdir_or := wDir_cases vAbove vBest; have hdir_vB := wDir_mul_pos hbx0
  have hdir_sq : (wDir vAbove vBest : Rat) * (wDir vAbove vBest : Rat) = 1 := by
    rw [← Rat.intCast_mul]; exact hdir_or.elim (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
  have hident : ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat) *
        ((wDir vAbove vBest : Rat) * cross2Q vAbove vInit pS) =
      ((wDir vAbove vBest * (vInit.x - vAbove.x) : Int) : Rat) *
        ((wDir vAbove vBest : Rat) * cross2Q vAbove vBest pS) +
      ((wDir vAbove vBest : Rat) * (pS.x - (vAbove.x : Rat))) *
        ((wDir vAbove vBest * cross2 vAbove vInit vBest : Int) : Rat) := by
    have hcore : ((vBest.x : Rat) - (vAbove.x : Rat)) * cross2Q vAbove vInit pS =
        ((vInit.x : Rat) - (vAbove.x : Rat)) * cross2Q vAbove vBest pS +
        (pS.x - (vAbove.x : Rat)) * (cross2 vAbove vInit vBest : Rat) := by
      rw [w_r_cross2Q_origin, w_r_cross2Q_origin, w_r_cross2_origin]
      exact w_r_det_elim_plus ((vBest.x : Rat) - (vAbove.x : Rat))
        ((vBest.y : Rat) - (vAbove.y : Rat)) ((vInit.x : Rat) - (vAbove.x : Rat))
        ((vInit.y : Rat) - (vAbove.y : Rat)) (pS.x - (vAbove.x : Rat)) (pS.y - (vAbove.y : Rat))
    let w : Rat := (wDir vAbove vBest : Rat)
    have hfact : ∀ a b : Rat, (w * a) * (w * b) = (w * w) * (a * b) := fun a b => by
      rw [Rat.mul_assoc, ← Rat.mul_assoc a w b, Rat.mul_comm a w, Rat.mul_assoc w a b,
        ← Rat.mul_assoc]
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_sub]
    change (w * _) * (w * _) = (w * _) * (w * _) + (w * _) * (w * _)
    rw [hfact, hfact, hfact, hdir_sq, Rat.one_mul, Rat.one_mul, Rat.one_mul]; exact hcore
  have hpcI := w_r_pos_of_mul_pos (Rat.intCast_pos.mpr hdir_vB) (hident.symm ▸
    w_r_add_pos_of_pos_of_nonneg (Rat.mul_pos (Rat.intCast_pos.mpr hdir_vI) hpS_crB)
      (Rat.mul_nonneg hpS_dirx (Rat.intCast_nonneg.mpr hdir_vI_cr)))
  have hInit_on_eB : cross2 eBelow.vL eBelow.vR vInit = 0 := by
    cases hvInit_on with
    | inl h1 =>
      have hp := (w_eq2D_iff _ _).mp h1
      unfold cross2; rw [w_i_cross2_origin, hp.1, hp.2, Int.sub_self, Int.sub_self,
        Int.mul_zero, Int.mul_zero, Int.sub_self]
    | inr h2 =>
      have hp := (w_eq2D_iff _ _).mp h2
      unfold cross2
      rw [hp.1, hp.2, Int.sub_self, Int.sub_self, Int.mul_zero, Int.mul_zero, Int.sub_self]
  have hline_id := wedge_line_id vAbove vInit eBelow pS hcr0 hInit_on_eB
  have hmul := Rat.mul_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr heB_nv)) hpcI
  have hdir_le : 0 < (wDir vAbove vBest : Rat) * ((vInit.x : Rat) - pS.x) := by
    have hre : ((eBelow.vR.x - eBelow.vL.x : Int) : Rat) *
        ((wDir vAbove vBest : Rat) * cross2Q vAbove vInit pS) =
        (wDir vAbove vBest : Rat) *
          (((eBelow.vR.x - eBelow.vL.x : Int) : Rat) * cross2Q vAbove vInit pS) := by
      rw [← Rat.mul_assoc, Rat.mul_comm _ (wDir vAbove vBest : Rat), Rat.mul_assoc]
    rw [hre, hline_id, ← Rat.mul_assoc, Rat.mul_comm _ ((cross2 _ _ _ : Int) : Rat)] at hmul
    exact w_r_pos_of_mul_pos (Rat.intCast_pos.mpr hcr_vA) hmul
  have hIb : eBelow.vL.x ≤ vInit.x ∧ vInit.x ≤ eBelow.vR.x := by
    cases hvInit_on with
    | inl h1 => rw [((w_eq2D_iff _ _).mp h1).1]; exact ⟨Int.le_refl _, Int.le_of_lt heB_nv⟩
    | inr h2 => rw [((w_eq2D_iff _ _).mp h2).1]; exact ⟨Int.le_of_lt heB_nv, Int.le_refl _⟩
  apply onClosedSegQ_of_collinear_x eBelow.vL eBelow.vR pS heB_nv hcr0
  · cases hdir_or with
    | inl h =>
      rw [h, show ((-1 : Int) : Rat) = -1 from rfl, Rat.neg_mul, Rat.one_mul, Rat.neg_sub]
        at hdir_le
      exact Rat.le_trans (rat_intCast_le hIb.1)
        (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mpr hdir_le))
    | inr h =>
      rw [h, show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul] at hpS_dirx
      exact Rat.le_trans (rat_intCast_le heBxL) ((Rat.le_iff_sub_nonneg _ _).mpr hpS_dirx)
  · cases hdir_or with
    | inl h =>
      rw [h, show ((-1 : Int) : Rat) = -1 from rfl, Rat.neg_mul, Rat.one_mul, Rat.neg_sub]
        at hpS_dirx
      exact Rat.le_trans ((Rat.le_iff_sub_nonneg _ _).mpr hpS_dirx) (rat_intCast_le heBxR)
    | inr h =>
      rw [h, show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul] at hdir_le
      exact Rat.le_trans (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mpr hdir_le))
        (rat_intCast_le hIb.2)

private theorem wedge_transverse_contra
    (vAbove vInit vBest : Point64) (eBelow e : TriEdge) (q : PointQ) (s : Rat)
    (heBxL : eBelow.vL.x ≤ vAbove.x) (heBxR : vAbove.x ≤ eBelow.vR.x)
    (heB_nv : eBelow.vL.x < eBelow.vR.x) (hcr_vA : 0 < cross2 eBelow.vL vAbove eBelow.vR)
    (hvInit_on : vInit.eq2D eBelow.vL = true ∨ vInit.eq2D eBelow.vR = true)
    (hvB_y : vAbove.y ≤ vBest.y) (hbx0 : vBest.x ≠ vAbove.x)
    (hdir_vI : wDir vAbove vBest * (vInit.x - vAbove.x) > 0)
    (hdir_vI_cr : wDir vAbove vBest * cross2 vAbove vInit vBest ≥ 0)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hqxE : q.x = (e.vL.x : Rat) + s * ((e.vR.x - e.vL.x : Int) : Rat))
    (hqyE : q.y = (e.vL.y : Rat) + s * ((e.vR.y - e.vL.y : Int) : Rat))
    (hq_on_ray : cross2Q vAbove vBest q = 0)
    (hqx_lo : 0 < (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat)))
    (hq_above_eB : 0 < -cross2Q eBelow.vL eBelow.vR q)
    (hray_free : ∀ py : Rat, (vAbove.y : Rat) < py → py < edgeYAtX eBelow vAbove.x vAbove.y →
      ¬ onClosedSegQ ⟨vAbove.x, py, 0⟩ e.vL e.vR)
    (hnoCrossB : ∀ p : PointQ, onOpenSegQ p e.vL e.vR → ¬ onClosedSegQ p eBelow.vL eBelow.vR)
    (hvert_empty : ∀ u, (u = e.vL ∨ u = e.vR) → (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vBest.x ∨ u.y ≠ vBest.y) → inClosedWedge vAbove eBelow vBest u = false)
    (u : Point64) (su : Rat) (hu : u = e.vL ∧ su = 0 ∨ u = e.vR ∧ su = 1)
    (hucD : wDir vAbove vBest * cross2 vAbove vBest u > 0) : False := by
  have hdir_vB := wDir_mul_pos hbx0
  have habove_int : ∀ p : Point64,
      -cross2Q eBelow.vL eBelow.vR ⟨p.x, p.y, 0⟩ = (cross2 eBelow.vL p eBelow.vR : Rat) :=
    fun p => by
      rw [w_r_cross2Q_pt, cross2_swap_mid eBelow.vL eBelow.vR p, Rat.intCast_neg, Rat.neg_neg]
  have he_lin := cross2Q_linear_seg vAbove vBest e.vL e.vR q s hqxE hqyE
  rw [hq_on_ray] at he_lin
  by_cases hu_in : wDir vAbove vBest * (u.x - vAbove.x) ≥ 0 ∧ cross2 eBelow.vL u eBelow.vR ≥ 0
  · exact wedge_transverse_in_contra vAbove vBest eBelow e hvB_y hbx0 hvert_empty u
      (hu.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hucD hu_in
  · let fx0 : Rat := (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat))
    let fx1 : Rat := (wDir vAbove vBest : Rat) * ((u.x : Rat) - (vAbove.x : Rat))
    let fb0 : Rat := -cross2Q eBelow.vL eBelow.vR q
    let fb1 : Rat := (cross2 eBelow.vL u eBelow.vR : Rat)
    have hlx := seg_exit_param fx0 fx1 hqx_lo; have hlb := seg_exit_param fb0 fb1 hq_above_eB
    let lx : Rat := if fx1 < 0 then fx0 / (fx0 - fx1) else 1
    let lb : Rat := if fb1 < 0 then fb0 / (fb0 - fb1) else 1
    have hfx1_lt : fx1 < 0 ↔ wDir vAbove vBest * (u.x - vAbove.x) < 0 := by
      change (wDir vAbove vBest : Rat) * ((u.x : Rat) - (vAbove.x : Rat)) < 0 ↔ _
      rw [← Rat.intCast_sub, ← Rat.intCast_mul]; exact w_r_intCast_lt
    let lStar : Rat := min lx lb
    have hl_pos : 0 < lStar := by
      change 0 < (if lx ≤ lb then lx else lb); by_cases h : lx ≤ lb
      · rw [ite_eq_left h]; exact hlx.1
      · rw [ite_eq_right h]; exact hlb.1
    have hl_lex : lStar ≤ lx := by
      change (if lx ≤ lb then lx else lb) ≤ lx; by_cases h : lx ≤ lb
      · rw [ite_eq_left h]; exact Rat.le_refl
      · rw [ite_eq_right h]; exact Rat.le_of_lt (Rat.not_le.mp h)
    have hl_leb : lStar ≤ lb := by
      change (if lx ≤ lb then lx else lb) ≤ lb; by_cases h : lx ≤ lb
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; exact Rat.le_refl
    have hl_lt1 : lStar < 1 := by
      by_cases hx : fx1 < 0
      · exact rat_lt_of_le_of_lt hl_lex (hlx.2.2.1 hx).1
      · have hnegB : cross2 eBelow.vL u eBelow.vR < 0 :=
          Int.not_le.mp fun hge => hu_in ⟨Int.not_lt.mp (mt hfx1_lt.mpr hx), hge⟩
        exact rat_lt_of_le_of_lt hl_leb (hlb.2.2.1 (rat_intCast_lt hnegB)).1
    let pS : PointQ :=
      ⟨(1 - lStar) * q.x + lStar * (u.x : Rat), (1 - lStar) * q.y + lStar * (u.y : Rat), 0⟩
    have h1l_pos := (Rat.lt_iff_sub_pos lStar 1).mp hl_lt1
    have hpS_openE : onOpenSegQ pS e.vL e.vR := by
      have hs_ne_u : s ≠ su := fun heq => by
        cases hu with
        | inl h =>
          rw [heq, h.2, w_r_sub_zero, Rat.one_mul, Rat.zero_mul, Rat.add_zero] at he_lin
          rw [h.1, w_r_intCast_eq_zero he_lin.symm, Int.mul_zero] at hucD
          exact Int.lt_irrefl 0 hucD
        | inr h =>
          rw [heq, h.2, Rat.sub_self, Rat.zero_mul, Rat.zero_add, Rat.one_mul] at he_lin
          rw [h.1, w_r_intCast_eq_zero he_lin.symm, Int.mul_zero] at hucD
          exact Int.lt_irrefl 0 hucD
      refine ⟨(1 - lStar) * s + lStar * su, ?_, ?_, ?_, ?_⟩
      · cases hu with
        | inl h =>
          rw [h.2, Rat.mul_zero, Rat.add_zero]
          exact Rat.mul_pos h1l_pos (w_r_lt_of_le_ne hs0 (Ne.symm (h.2 ▸ hs_ne_u)))
        | inr h =>
          rw [h.2, Rat.mul_one]
          exact w_r_add_pos_of_nonneg_of_pos (Rat.mul_nonneg (Rat.le_of_lt h1l_pos) hs0) hl_pos
      · cases hu with
        | inl h =>
          rw [h.2, Rat.mul_zero, Rat.add_zero]
          have h1 := rat_mul_le_mul_of_nonneg_left hs1 (Rat.le_of_lt h1l_pos)
          rw [Rat.mul_one] at h1
          exact rat_lt_of_le_of_lt h1 ((Rat.lt_iff_sub_pos _ _).mpr (by
            rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.sub_eq_add_neg, Rat.add_comm lStar,
              ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]; exact hl_pos))
        | inr h =>
          rw [h.2, Rat.mul_one]
          have h1 := Rat.mul_lt_mul_of_pos_left (w_r_lt_of_le_ne hs1 (h.2 ▸ hs_ne_u)) h1l_pos
          rw [Rat.mul_one] at h1
          have h2 := Rat.add_lt_add_right (c := lStar).mpr h1; rwa [Rat.sub_add_cancel] at h2
      · cases hu with
        | inl h =>
          change (1 - lStar) * q.x + lStar * (u.x : Rat) = _
          rw [h.1, h.2, hqxE, Rat.mul_zero, Rat.add_zero, Rat.intCast_sub, w_r_seg_aff_0]
        | inr h =>
          change (1 - lStar) * q.x + lStar * (u.x : Rat) = _
          rw [h.1, h.2, hqxE, Rat.mul_one, Rat.intCast_sub, w_r_seg_aff_1]
      · cases hu with
        | inl h =>
          change (1 - lStar) * q.y + lStar * (u.y : Rat) = _
          rw [h.1, h.2, hqyE, Rat.mul_zero, Rat.add_zero, Rat.intCast_sub, w_r_seg_aff_0]
        | inr h =>
          change (1 - lStar) * q.y + lStar * (u.y : Rat) = _
          rw [h.1, h.2, hqyE, Rat.mul_one, Rat.intCast_sub, w_r_seg_aff_1]
    have hpS_crB : 0 < (wDir vAbove vBest : Rat) * cross2Q vAbove vBest pS := by
      have hlin := cross2Q_mid_linear vAbove vBest q ⟨u.x, u.y, 0⟩ pS lStar rfl rfl
      rw [hq_on_ray, w_r_cross2Q_pt, Rat.mul_zero, Rat.zero_add] at hlin
      rw [hlin, ← Rat.mul_assoc, Rat.mul_comm (wDir vAbove vBest : Rat) lStar, Rat.mul_assoc,
        ← Rat.intCast_mul]
      exact Rat.mul_pos hl_pos (Rat.intCast_pos.mpr hucD)
    have hdir_aff : ∀ μ : Rat, (1 - μ) * fx0 + μ * fx1 =
        (wDir vAbove vBest : Rat) * (((1 - μ) * q.x + μ * (u.x : Rat)) - (vAbove.x : Rat)) :=
      fun μ => w_r_aff_mul (wDir vAbove vBest : Rat) μ q.x (u.x : Rat) (vAbove.x : Rat)
    have hpS_dirx : 0 ≤ (wDir vAbove vBest : Rat) * (pS.x - (vAbove.x : Rat)) := by
      have h1 := hlx.2.2.2 lStar (Rat.le_of_lt hl_pos) hl_lex; rwa [hdir_aff] at h1
    have hpS_eB_lin : -cross2Q eBelow.vL eBelow.vR pS = (1 - lStar) * fb0 + lStar * fb1 := by
      have hlin := cross2Q_mid_linear eBelow.vL eBelow.vR q ⟨u.x, u.y, 0⟩ pS lStar rfl rfl
      rw [hlin, Rat.neg_add, ← Rat.mul_neg, ← Rat.mul_neg, habove_int u]
    have hpS_eB : 0 ≤ -cross2Q eBelow.vL eBelow.vR pS :=
      hpS_eB_lin.symm ▸ hlb.2.2.2 lStar (Rat.le_of_lt hl_pos) hl_leb
    by_cases hcase : lx ≤ lb
    · have hleq : lStar = lx := by change (if lx ≤ lb then lx else lb) = lx; rw [ite_eq_left hcase]
      have hxv : fx1 < 0 := Classical.byContradiction fun hx => by
        have h1 : lx = 1 := by change (if fx1 < 0 then _ else 1) = 1; rw [ite_eq_right hx]
        rw [hleq, h1] at hl_lt1; exact Rat.lt_irrefl hl_lt1
      have hpS_x : pS.x = (vAbove.x : Rat) := by
        have hz : (1 - lx) * fx0 + lx * fx1 = 0 := (hlx.2.2.1 hxv).2
        rw [← hleq, hdir_aff] at hz
        have hneW : (wDir vAbove vBest : Rat) ≠ 0 :=
          (wDir_cases vAbove vBest).elim
            (fun h => by rw [h]; exact fun hc => d_false rfl (w_r_intCast_eq_zero hc))
            (fun h => by rw [h]; exact fun hc => d_false rfl (w_r_intCast_eq_zero hc))
        have h := congrArg (· + (vAbove.x : Rat)) ((w_r_mul_eq_zero hz).resolve_left hneW)
        rwa [Rat.sub_add_cancel, Rat.zero_add] at h
      have hpS_yGt : (vAbove.y : Rat) < pS.y := by
        have h1 : (wDir vAbove vBest : Rat) * cross2Q vAbove vBest pS =
            ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat) *
              (pS.y - (vAbove.y : Rat)) := by
          rw [w_r_cross2Q_origin, hpS_x, Rat.sub_self, Rat.mul_zero, w_r_sub_zero,
            ← Rat.mul_assoc, Rat.intCast_mul, Rat.intCast_sub]
        rw [h1] at hpS_crB
        rw [Rat.lt_iff_sub_pos]; exact w_r_pos_of_mul_pos (Rat.intCast_pos.mpr hdir_vB) hpS_crB
      have hdQ : (0 : Rat) < ((eBelow.vR.x - eBelow.vL.x : Int) : Rat) :=
        Rat.intCast_pos.mpr (Int.sub_pos.mpr heB_nv)
      have hpS_eq : cross2Q eBelow.vL eBelow.vR ⟨(vAbove.x : Rat), pS.y, 0⟩ =
          cross2Q eBelow.vL eBelow.vR pS := by
        rw [w_r_cross2Q_origin, w_r_cross2Q_origin, hpS_x]
      have hdiff := edgeYAtX_sub_y (e := eBelow) (x := vAbove.x) (y0 := vAbove.y)
        (py := pS.y) (Int.ne_of_lt heB_nv)
      rw [hpS_eq] at hdiff
      have hpS_yLe : pS.y ≤ edgeYAtX eBelow vAbove.x vAbove.y := by
        rw [Rat.le_iff_sub_nonneg, hdiff, Rat.div_def]
        exact Rat.mul_nonneg hpS_eB (Rat.le_of_lt (Rat.inv_pos.mpr hdQ))
      by_cases hstrict : pS.y < edgeYAtX eBelow vAbove.x vAbove.y
      · rcases hpS_openE with ⟨s1, hs10, hs11, hpx1, hpy1⟩
        exact hray_free pS.y hpS_yGt hstrict
          ⟨s1, Rat.le_of_lt hs10, Rat.le_of_lt hs11, hpS_x ▸ hpx1, hpy1⟩
      · have hyeq := Rat.le_antisymm hpS_yLe (Rat.not_lt.mp hstrict)
        have hcr0 : cross2Q eBelow.vL eBelow.vR pS = 0 := by
          rw [← hyeq, Rat.sub_self] at hdiff
          have hmul := congrArg (· * ((eBelow.vR.x - eBelow.vL.x : Int) : Rat)) hdiff.symm
          rw [Rat.div_mul_cancel (rat_ne_zero_of_pos hdQ), Rat.zero_mul] at hmul
          have h := congrArg (- ·) hmul; rwa [Rat.neg_neg] at h
        exact hnoCrossB pS hpS_openE (onClosedSegQ_of_collinear_x eBelow.vL eBelow.vR pS heB_nv hcr0
          (hpS_x.symm ▸ rat_intCast_le heBxL) (hpS_x.symm ▸ rat_intCast_le heBxR))
    · have hleq : lStar = lb := by change (if lx ≤ lb then lx else lb) = lb; rw [ite_eq_right hcase]
      have hbv : fb1 < 0 := Classical.byContradiction fun hb => by
        have h1 : lb = 1 := by change (if fb1 < 0 then _ else 1) = 1; rw [ite_eq_right hb]
        rw [hleq, h1] at hl_lt1; exact Rat.lt_irrefl hl_lt1
      have hcr0 : cross2Q eBelow.vL eBelow.vR pS = 0 := by
        have hz : (1 - lb) * fb0 + lb * fb1 = 0 := (hlb.2.2.1 hbv).2
        rw [← hleq, ← hpS_eB_lin] at hz
        have h := congrArg (- ·) hz; rwa [Rat.neg_neg] at h
      exact hnoCrossB pS hpS_openE (wedge_transverse_exit_eB vAbove vInit vBest eBelow pS
        heBxL heBxR heB_nv hcr_vA hvInit_on hbx0 hdir_vI hdir_vI_cr hpS_crB hpS_dirx hcr0)

private theorem wedge_col_cases (vAbove vBest : Point64) (e : TriEdge) (s : Rat)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (he_lin : (0 : Rat) = (1 - s) * (cross2 vAbove vBest e.vL : Rat) +
      s * (cross2 vAbove vBest e.vR : Rat))
    (hLp : ¬ wDir vAbove vBest * cross2 vAbove vBest e.vL > 0)
    (hRp : ¬ wDir vAbove vBest * cross2 vAbove vBest e.vR > 0) :
    (cross2 vAbove vBest e.vL = 0 ∧ cross2 vAbove vBest e.vR = 0) ∨
    (s = 0 ∧ cross2 vAbove vBest e.vL = 0) ∨ (s = 1 ∧ cross2 vAbove vBest e.vR = 0) := by
  have hLle : (wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vL : Rat) ≤ 0 := by
    rw [← Rat.intCast_mul]; exact rat_intCast_le (Int.not_lt.mp hLp)
  have hRle : (wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vR : Rat) ≤ 0 := by
    rw [← Rat.intCast_mul]; exact rat_intCast_le (Int.not_lt.mp hRp)
  have ht1 := w_r_mul_nonpos_r ((Rat.le_iff_sub_nonneg s 1).mp hs1) hLle
  have ht2 := w_r_mul_nonpos_r hs0 hRle
  have hsum : (1 - s) * ((wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vL : Rat)) +
      s * ((wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vR : Rat)) = 0 := by
    have h := congrArg ((wDir vAbove vBest : Rat) * ·) he_lin.symm
    rwa [Rat.mul_zero, Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc,
      Rat.mul_comm (wDir vAbove vBest : Rat) (1 - s),
      Rat.mul_comm (wDir vAbove vBest : Rat) s, Rat.mul_assoc, Rat.mul_assoc] at h
  have h10 : (1 - s) * ((wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vL : Rat)) = 0 :=
    Rat.le_antisymm ht1 (by
      have h := Rat.add_le_add_left (c := (1 - s) *
        ((wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vL : Rat))).mpr ht2
      rwa [hsum, Rat.add_zero] at h)
  have h20 : s * ((wDir vAbove vBest : Rat) * (cross2 vAbove vBest e.vR : Rat)) = 0 := by
    rwa [h10, Rat.zero_add] at hsum
  have hz_of : ∀ z : Int, (wDir vAbove vBest : Rat) * (z : Rat) = 0 → z = 0 := fun z hz => by
    have hneW : (wDir vAbove vBest : Rat) ≠ 0 :=
      (wDir_cases vAbove vBest).elim
        (fun h => by rw [h]; exact fun hc => d_false rfl (w_r_intCast_eq_zero hc))
        (fun h => by rw [h]; exact fun hc => d_false rfl (w_r_intCast_eq_zero hc))
    exact w_r_intCast_eq_zero ((w_r_mul_eq_zero hz).resolve_left hneW)
  by_cases hs0e : s = 0
  · rw [hs0e, w_r_sub_zero, Rat.one_mul] at h10; exact Or.inr (Or.inl ⟨hs0e, hz_of _ h10⟩)
  · by_cases hs1e : s = 1
    · rw [hs1e, Rat.one_mul] at h20; exact Or.inr (Or.inr ⟨hs1e, hz_of _ h20⟩)
    · have h1s_ne : 1 - s ≠ 0 := fun h0 => hs1e (by
        have h := congrArg (· + s) h0; rw [Rat.sub_add_cancel, Rat.zero_add] at h; exact h.symm)
      exact Or.inl ⟨hz_of _ ((w_r_mul_eq_zero h10).resolve_left h1s_ne),
        hz_of _ ((w_r_mul_eq_zero h20).resolve_left hs0e)⟩

private theorem wedge_col_not_open (vAbove vBest : Point64) (eBelow e : TriEdge)
    (hvB_y : vAbove.y ≤ vBest.y) (hbx0 : vBest.x ≠ vAbove.x)
    (hcr_vA : 0 < cross2 eBelow.vL vAbove eBelow.vR)
    (hcr_vB : 0 ≤ cross2 eBelow.vL vBest eBelow.vR)
    (hvert_empty : ∀ u, (u = e.vL ∨ u = e.vR) → (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vBest.x ∨ u.y ≠ vBest.y) → inClosedWedge vAbove eBelow vBest u = false)
    (u : Point64) (hu : u = e.vL ∨ u = e.vR) (hcr0 : cross2 vAbove vBest u = 0)
    (hlo : 0 < wDir vAbove vBest * (u.x - vAbove.x))
    (hhi : wDir vAbove vBest * (u.x - vAbove.x) < wDir vAbove vBest * (vBest.x - vAbove.x)) :
    False := by
  have hdir_vB := wDir_mul_pos hbx0
  have hcr_orig : (vBest.x - vAbove.x) * (u.y - vAbove.y) =
      (vBest.y - vAbove.y) * (u.x - vAbove.x) := by
    unfold cross2 at hcr0; rw [w_i_cross2_origin] at hcr0; exact Int.sub_eq_zero.mp hcr0
  have huy_ge : vAbove.y ≤ u.y := Int.not_lt.mp fun hy => by
    have h1 : (wDir vAbove vBest * (vBest.x - vAbove.x)) * (u.y - vAbove.y) =
        (wDir vAbove vBest * (u.x - vAbove.x)) * (vBest.y - vAbove.y) := by
      rw [Int.mul_assoc, hcr_orig, Int.mul_comm (vBest.y - vAbove.y) (u.x - vAbove.x),
        ← Int.mul_assoc]
    exact Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hlo) (Int.sub_nonneg.mpr hvB_y))
      (h1 ▸ Int.mul_neg_of_pos_of_neg hdir_vB (i_sub_neg hy))
  have hu_above : 0 ≤ cross2 eBelow.vL u eBelow.vR := by
    have hdB := Rat.intCast_pos.mpr hdir_vB
    have hneDB : (wDir vAbove vBest : Rat) * ((vBest.x : Rat) - (vAbove.x : Rat)) ≠ 0 := by
      rw [← Rat.intCast_sub, ← Rat.intCast_mul]; exact rat_ne_zero_of_pos hdB
    let lu : Rat := ((wDir vAbove vBest * (u.x - vAbove.x) : Int) : Rat) /
        ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat)
    have hl0 : 0 < lu := rat_div_pos hlo hdir_vB
    have hl1 : lu < 1 := w_r_div_lt_one (rat_intCast_lt hhi) hdB
    have huxQ : (u.x : Rat) = (vAbove.x : Rat) + lu * ((vBest.x - vAbove.x : Int) : Rat) := by
      change (u.x : Rat) = (vAbove.x : Rat) +
        (((wDir vAbove vBest * (u.x - vAbove.x) : Int) : Rat) /
         ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat)) *
        ((vBest.x - vAbove.x : Int) : Rat)
      rw [Rat.intCast_mul, Rat.intCast_mul]
      have hneD : ((vBest.x - vAbove.x : Int) : Rat) ≠ 0 := fun h0 =>
        hneDB (by rw [← Rat.intCast_sub, h0, Rat.mul_zero])
      have hneP : (wDir vAbove vBest : Rat) * ((vBest.x - vAbove.x : Int) : Rat) ≠ 0 := by
        rwa [Rat.intCast_sub]
      have hcancel : ((wDir vAbove vBest : Rat) * ((u.x - vAbove.x : Int) : Rat)) /
          ((wDir vAbove vBest : Rat) * ((vBest.x - vAbove.x : Int) : Rat)) =
          ((u.x - vAbove.x : Int) : Rat) / ((vBest.x - vAbove.x : Int) : Rat) := by
        have h := congrArg (· * ((wDir vAbove vBest : Rat) * ((vBest.x - vAbove.x : Int) : Rat))⁻¹)
          (show (wDir vAbove vBest : Rat) * ((u.x - vAbove.x : Int) : Rat) =
            (((u.x - vAbove.x : Int) : Rat) / ((vBest.x - vAbove.x : Int) : Rat)) *
              ((wDir vAbove vBest : Rat) * ((vBest.x - vAbove.x : Int) : Rat)) by
            rw [Rat.mul_comm (wDir vAbove vBest : Rat) ((vBest.x - vAbove.x : Int) : Rat),
              ← Rat.mul_assoc, Rat.div_mul_cancel hneD, Rat.mul_comm])
        rwa [← Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hneP, Rat.mul_one] at h
      rw [hcancel, Rat.div_mul_cancel hneD, Rat.intCast_sub, Rat.add_comm (vAbove.x : Rat),
        Rat.sub_add_cancel]
    have huyQ : (u.y : Rat) = (vAbove.y : Rat) + lu * ((vBest.y - vAbove.y : Int) : Rat) := by
      have hcrQ : ((vBest.x : Rat) - (vAbove.x : Rat)) * ((u.y : Rat) - (vBest.y : Rat)) -
          ((vBest.y : Rat) - (vAbove.y : Rat)) * ((u.x : Rat) - (vBest.x : Rat)) = 0 := by
        have h0 : ((cross2 vAbove vBest u : Int) : Rat) = 0 := by rw [hcr0]; rfl
        unfold cross2 at h0
        rwa [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul,
          Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub] at h0
      have h := rat_collinear_y vAbove.x vAbove.y vBest.x vBest.y u.x u.y
        (wDir vAbove vBest : Rat) hneDB hcrQ
      change (u.y : Rat) = (vAbove.y : Rat) +
        (((wDir vAbove vBest * (u.x - vAbove.x) : Int) : Rat) /
         ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat)) *
        ((vBest.y - vAbove.y : Int) : Rat)
      rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub]
      exact h
    have hlin := cross2Q_linear_seg eBelow.vL eBelow.vR vAbove vBest ⟨u.x, u.y, 0⟩ lu huxQ huyQ
    rw [cross2_swap_mid eBelow.vL eBelow.vR vAbove, cross2_swap_mid eBelow.vL eBelow.vR vBest,
      Rat.intCast_neg, Rat.intCast_neg] at hlin
    have hab : (cross2 eBelow.vL u eBelow.vR : Rat) =
        -cross2Q eBelow.vL eBelow.vR ⟨u.x, u.y, 0⟩ := by
      rw [w_r_cross2Q_pt, cross2_swap_mid eBelow.vL eBelow.vR u, Rat.intCast_neg, Rat.neg_neg]
    rw [hlin, Rat.neg_add, Rat.mul_neg, Rat.mul_neg, Rat.neg_neg, Rat.neg_neg] at hab
    exact Int.le_of_lt (w_r_intCast_lt.mp (hab ▸ w_r_add_pos_of_pos_of_nonneg
      (Rat.mul_pos ((Rat.lt_iff_sub_pos lu 1).mp hl1) (Rat.intCast_pos.mpr hcr_vA))
      (Rat.mul_nonneg (Rat.le_of_lt hl0) (Rat.intCast_nonneg.mpr hcr_vB))))
  have hdist : distSqrInt vAbove u < distSqrInt vAbove vBest := by
    have hdir_sq : wDir vAbove vBest * wDir vAbove vBest = 1 :=
      (wDir_cases vAbove vBest).elim (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
    have hsq_diff : ∀ d p q : Int, d * d = 1 → p * p - q * q = (d * p - d * q) * (d * p + d * q) :=
      fun d p q hd => by
        have h : (d * p - d * q) * (d * p + d * q) = (d * d) * (p * p - q * q) := by grind
        rw [h, hd, Int.one_mul]
    have hpx : 0 < (vBest.x - vAbove.x) * (vBest.x - vAbove.x) -
        (u.x - vAbove.x) * (u.x - vAbove.x) := by
      rw [hsq_diff (wDir vAbove vBest) _ _ hdir_sq]
      exact Int.mul_pos (Int.sub_pos.mpr hhi) (Int.add_pos hdir_vB hlo)
    have h1 : (wDir vAbove vBest * (vBest.x - vAbove.x)) * (vBest.y - u.y) =
        (wDir vAbove vBest * (vBest.x - vAbove.x) - wDir vAbove vBest * (u.x - vAbove.x)) *
        (vBest.y - vAbove.y) := by
      have hid : ∀ d bx by_ ux uy ax ay : Int,
          (bx - ax) * (uy - ay) = (by_ - ay) * (ux - ax) →
          (d * (bx - ax)) * (by_ - uy) = (d * (bx - ax) - d * (ux - ax)) * (by_ - ay) := by grind
      exact hid _ _ _ _ _ _ _ hcr_orig
    have hnn_y : 0 ≤ (wDir vAbove vBest * (vBest.x - vAbove.x)) * (vBest.y - u.y) := by
      rw [h1]
      exact Int.mul_nonneg (Int.sub_nonneg.mpr (Int.le_of_lt hhi)) (Int.sub_nonneg.mpr hvB_y)
    have hle_y : u.y ≤ vBest.y := Int.not_lt.mp fun hgt =>
      Int.not_lt.mpr hnn_y (Int.mul_neg_of_pos_of_neg hdir_vB (i_sub_neg hgt))
    have hdy : (vBest.y - vAbove.y) * (vBest.y - vAbove.y) - (u.y - vAbove.y) * (u.y - vAbove.y) =
        (vBest.y - u.y) * ((vBest.y - vAbove.y) + (u.y - vAbove.y)) := by grind
    have hpy : 0 ≤ (vBest.y - vAbove.y) * (vBest.y - vAbove.y) -
        (u.y - vAbove.y) * (u.y - vAbove.y) := by
      rw [hdy]; exact Int.mul_nonneg (Int.sub_nonneg.mpr hle_y)
        (Int.add_nonneg (Int.sub_nonneg.mpr hvB_y) (Int.sub_nonneg.mpr huy_ge))
    unfold distSqrInt; exact Int.add_lt_add_of_lt_of_le (Int.sub_pos.mp hpx) (Int.sub_nonneg.mp hpy)
  have hne1 : u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y := Or.inl fun hx => by
    rw [hx, Int.sub_self, Int.mul_zero] at hlo; exact Int.lt_irrefl 0 hlo
  have hne2 : u.x ≠ vBest.x ∨ u.y ≠ vBest.y :=
    Or.inl fun hx => by rw [hx] at hhi; exact Int.lt_irrefl _ hhi
  have hf := hvert_empty u hu hne1 hne2
  have ht : inClosedWedge vAbove eBelow vBest u = true := by
    rw [inClosedWedge_iff]; refine ⟨huy_ge, fun _ => hu_above, ?_⟩
    rw [ite_eq_right hbx0]; exact ⟨Int.le_of_lt hlo, Or.inr ⟨hcr0, Int.le_of_lt hdist⟩⟩
  exact Bool.false_ne_true (hf.symm.trans ht)

private theorem wedge_collinear_contra
    (vAbove vBest : Point64) (eBelow e : TriEdge) (q : PointQ) (s : Rat)
    (heC : e.canonical) (hvB_y : vAbove.y ≤ vBest.y) (hbx0 : vBest.x ≠ vAbove.x)
    (hcr_vA : 0 < cross2 eBelow.vL vAbove eBelow.vR)
    (hcr_vB : 0 ≤ cross2 eBelow.vL vBest eBelow.vR)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hqxE : q.x = (e.vL.x : Rat) + s * ((e.vR.x - e.vL.x : Int) : Rat))
    (he_lin : (0 : Rat) = (1 - s) * (cross2 vAbove vBest e.vL : Rat) +
      s * (cross2 vAbove vBest e.vR : Rat))
    (hqx_lo : 0 < (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat)))
    (hqx_hi : (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat)) <
      ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat))
    (hLp : ¬ wDir vAbove vBest * cross2 vAbove vBest e.vL > 0)
    (hRp : ¬ wDir vAbove vBest * cross2 vAbove vBest e.vR > 0)
    (hnoVAbove : ¬ onClosedSegQ ⟨vAbove.x, vAbove.y, 0⟩ e.vL e.vR)
    (hvert_empty : ∀ u, (u = e.vL ∨ u = e.vR) → (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vBest.x ∨ u.y ≠ vBest.y) → inClosedWedge vAbove eBelow vBest u = false) :
    False := by
  have hu_not_open := wedge_col_not_open vAbove vBest eBelow e hvB_y hbx0 hcr_vA hcr_vB hvert_empty
  rcases wedge_col_cases vAbove vBest e s hs0 hs1 he_lin hLp hRp with
    ⟨hcL0, hcR0⟩ | ⟨hs0e, hcL0⟩ | ⟨hs1e, hcR0⟩
  · have hLnm : ¬ (0 < wDir vAbove vBest * (e.vL.x - vAbove.x) ∧
        wDir vAbove vBest * (e.vL.x - vAbove.x) < wDir vAbove vBest * (vBest.x - vAbove.x)) :=
      fun h => hu_not_open e.vL (Or.inl rfl) hcL0 h.1 h.2
    have hRnm : ¬ (0 < wDir vAbove vBest * (e.vR.x - vAbove.x) ∧
        wDir vAbove vBest * (e.vR.x - vAbove.x) < wDir vAbove vBest * (vBest.x - vAbove.x)) :=
      fun h => hu_not_open e.vR (Or.inr rfl) hcR0 h.1 h.2
    have hqx_bt : (e.vL.x : Rat) ≤ q.x ∧ q.x ≤ (e.vR.x : Rat) := by
      have hd := Int.sub_nonneg.mpr heC.1
      have hnn := Rat.mul_nonneg hs0 (Rat.intCast_nonneg.mpr hd)
      have h2 := rat_mul_le_mul_of_nonneg_right hs1 (Rat.intCast_nonneg.mpr hd)
      rw [Rat.one_mul, Rat.intCast_sub] at h2
      refine ⟨?_, ?_⟩
      · rw [hqxE]
        have h := Rat.add_le_add_left (c := (e.vL.x : Rat)).mpr hnn; rwa [Rat.add_zero] at h
      · rw [hqxE]; have h := Rat.add_le_add_right (c := (e.vL.x : Rat)).mpr h2
        rw [Rat.sub_add_cancel, Rat.add_comm] at h; rwa [Rat.intCast_sub]
    have hspan : e.vL.x ≤ vAbove.x ∧ vAbove.x ≤ e.vR.x ∧ e.vL.x < e.vR.x := by
      cases wDir_cases vAbove vBest with
      | inl h =>
        rw [h, show ((-1 : Int) : Rat) = -1 from rfl, Rat.neg_mul, Rat.one_mul, Rat.neg_sub]
          at hqx_lo hqx_hi
        rw [Int.neg_mul, Int.one_mul, Int.neg_sub] at hqx_hi
        rw [h, Int.neg_mul, Int.one_mul, Int.neg_sub, Int.neg_mul, Int.one_mul, Int.neg_sub]
          at hLnm hRnm
        have hqLtA := (Rat.lt_iff_sub_pos _ _).mpr hqx_lo
        have hBLtQ : (vBest.x : Rat) < q.x := by
          rw [Rat.intCast_sub] at hqx_hi
          have h1 := Rat.add_lt_add_left (c := -(vAbove.x : Rat)).mpr hqx_hi
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.add_assoc,
            Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add] at h1
          have h2 := Rat.add_lt_add_left (c := q.x + (vBest.x : Rat)).mpr h1
          rwa [Rat.add_assoc, Rat.add_comm (vBest.x : Rat) (-q.x), ← Rat.add_assoc,
            Rat.add_neg_cancel, Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
        have hLltA := w_r_intCast_lt.mp (rat_lt_of_le_of_lt hqx_bt.1 hqLtA)
        have hBltR := w_r_intCast_lt.mp (rat_lt_of_lt_of_le hBLtQ hqx_bt.2)
        have hAleR := Int.not_lt.mp fun hlt =>
          hRnm ⟨Int.sub_pos.mpr hlt, Int.sub_lt_sub_left hBltR vAbove.x⟩
        exact ⟨Int.le_of_lt hLltA, hAleR, Int.lt_of_lt_of_le hLltA hAleR⟩
      | inr h =>
        rw [h, show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul] at hqx_lo hqx_hi
        rw [Int.one_mul] at hqx_hi; rw [h, Int.one_mul, Int.one_mul] at hLnm hRnm
        have hALtQ := (Rat.lt_iff_sub_pos _ _).mpr hqx_lo
        have hQLtB : q.x < (vBest.x : Rat) := by
          rw [Rat.intCast_sub] at hqx_hi
          have h1 := Rat.add_lt_add_right (c := (vAbove.x : Rat)).mpr hqx_hi
          rwa [Rat.sub_add_cancel, Rat.sub_add_cancel] at h1
        have hLltB := w_r_intCast_lt.mp (rat_lt_of_le_of_lt hqx_bt.1 hQLtB)
        have hAltR := w_r_intCast_lt.mp (rat_lt_of_lt_of_le hALtQ hqx_bt.2)
        have hLleA := Int.not_lt.mp fun hgt =>
          hLnm ⟨Int.sub_pos.mpr hgt, Int.sub_lt_sub_right hLltB vAbove.x⟩
        exact ⟨hLleA, Int.le_of_lt hAltR, Int.lt_of_le_of_lt hLleA hAltR⟩
    apply hnoVAbove
    have hcolE : cross2 e.vL e.vR vAbove = 0 := by
      have hidQ : (((vBest.x - vAbove.x) * cross2 e.vL e.vR vAbove : Int) : Rat) =
          (((e.vL.x - vAbove.x) * cross2 vAbove vBest e.vR -
            (e.vR.x - vAbove.x) * cross2 vAbove vBest e.vL : Int) : Rat) := by
        rw [cross2_cyc e.vL e.vR vAbove, cross2_cyc e.vR vAbove e.vL,
          Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
          Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub,
          w_r_cross2_origin, w_r_cross2_origin, w_r_cross2_origin]
        exact w_r_det_elim _ _ _ _ _ _
      rw [hcL0, hcR0, Int.mul_zero, Int.mul_zero, Int.sub_self] at hidQ
      exact (Int.mul_eq_zero.mp (w_r_intCast_eq_zero hidQ)).resolve_left
        (fun h0 => hbx0 (Int.sub_eq_zero.mp h0))
    exact onClosedSegQ_of_collinear_x e.vL e.vR ⟨vAbove.x, vAbove.y, 0⟩ hspan.2.2
      (by rw [w_r_cross2Q_pt, hcolE]; rfl) (rat_intCast_le hspan.1) (rat_intCast_le hspan.2.1)
  · rw [hs0e, Rat.zero_mul, Rat.add_zero] at hqxE; rw [hqxE] at hqx_lo hqx_hi
    rw [← Rat.intCast_sub, ← Rat.intCast_mul] at hqx_lo hqx_hi
    exact hu_not_open e.vL (Or.inl rfl) hcL0 (w_r_intCast_lt.mp hqx_lo) (w_r_intCast_lt.mp hqx_hi)
  · have hqxR : q.x = (e.vR.x : Rat) := by
      rw [hs1e, Rat.one_mul, Rat.intCast_sub, Rat.add_comm (e.vL.x : Rat), Rat.sub_add_cancel]
        at hqxE
      exact hqxE
    rw [hqxR] at hqx_lo hqx_hi; rw [← Rat.intCast_sub, ← Rat.intCast_mul] at hqx_lo hqx_hi
    exact hu_not_open e.vR (Or.inr rfl) hcR0 (w_r_intCast_lt.mp hqx_lo) (w_r_intCast_lt.mp hqx_hi)

private theorem wedgeScan_preserves_above (vAbove : Point64) (eBelow : TriEdge)
    (cs : List Point64) (cur : Point64)
    (h : eBelow.vL.x ≠ eBelow.vR.x → 0 ≤ cross2 eBelow.vL cur eBelow.vR) :
    eBelow.vL.x ≠ eBelow.vR.x →
      0 ≤ cross2 eBelow.vL (cs.foldl (wedgeConsider vAbove eBelow) cur) eBelow.vR := by
  induction cs generalizing cur with
  | nil => exact h
  | cons u _ ih =>
    rw [List.foldl_cons]; apply ih
    by_cases hsame : u.x = cur.x ∧ u.y = cur.y
    · have heq : wedgeConsider vAbove eBelow cur u = cur := by
        unfold wedgeConsider; rw [(w_eq2D_iff u cur).mpr hsame, Bool.or_true, ite_eq_left rfl]
      rw [heq]; exact h
    · have hne2D : u.x ≠ cur.x ∨ u.y ≠ cur.y :=
        if hx : u.x = cur.x then Or.inr (fun hy => hsame ⟨hx, hy⟩) else Or.inl hx
      cases wedgeConsider_eq_or vAbove eBelow cur u with
      | inl heq => rw [heq]; exact h
      | inr heq =>
        rw [heq]; exact ((wedgeConsider_updates_iff vAbove eBelow cur u hne2D).mp heq).2.2.1

private theorem wedgeScan_edge_verts_empty (vAbove vBest : Point64) (eBelow : TriEdge)
    (activeEdges : List TriEdge) (hcanon : ∀ e ∈ activeEdges, e.canonical)
    (hvBest_empty : ∀ u ∈ activeEdgeVerts activeEdges, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vBest.x ∨ u.y ≠ vBest.y) → inClosedWedge vAbove eBelow vBest u = false)
    (e : TriEdge) (he : e ∈ activeEdges) (u : Point64) (hu : u = e.vL ∨ u = e.vR)
    (hne1 : u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) (hne2 : u.x ≠ vBest.x ∨ u.y ≠ vBest.y) :
    inClosedWedge vAbove eBelow vBest u = false := by
  have hmB : e.vB ∈ activeEdgeVerts activeEdges := List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self⟩
  have hmT : e.vT ∈ activeEdgeVerts activeEdges :=
    List.mem_flatMap.mpr ⟨e, he, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hex : ∃ w ∈ activeEdgeVerts activeEdges, w.x = u.x ∧ w.y = u.y := by
    cases hu with
    | inl hL =>
      rw [hL]; cases (hcanon e he).2.2 with
      | inl hc =>
        exact ⟨e.vB, hmB, ((w_eq2D_iff _ _).mp hc.1).1.symm, ((w_eq2D_iff _ _).mp hc.1).2.symm⟩
      | inr hc =>
        exact ⟨e.vT, hmT, ((w_eq2D_iff _ _).mp hc.1).1.symm, ((w_eq2D_iff _ _).mp hc.1).2.symm⟩
    | inr hR =>
      rw [hR]; cases (hcanon e he).2.2 with
      | inl hc =>
        exact ⟨e.vT, hmT, ((w_eq2D_iff _ _).mp hc.2).1.symm, ((w_eq2D_iff _ _).mp hc.2).2.symm⟩
      | inr hc =>
        exact ⟨e.vB, hmB, ((w_eq2D_iff _ _).mp hc.2).1.symm, ((w_eq2D_iff _ _).mp hc.2).2.symm⟩
  rcases hex with ⟨w, hw, hwx, hwy⟩
  rw [inClosedWedge_congr_q vAbove eBelow vBest u w hwx.symm hwy.symm]
  exact hvBest_empty w hw (by rw [hwx, hwy]; exact hne1) (by rw [hwx, hwy]; exact hne2)

private theorem visibilityWedge_vert_contra (vAbove vBest : Point64)
    (activeEdges : List TriEdge) (eBelow e : TriEdge) (q : PointQ) (t s : Rat)
    (heBelow_mem : eBelow ∈ activeEdges) (heBelow_c : eBelow.canonical)
    (heBxL : eBelow.vL.x ≤ vAbove.x) (heBxR : vAbove.x ≤ eBelow.vR.x)
    (heBneT : eBelow.vT.eq2D vAbove = false)
    (heBside : (eBelow.vL.x = eBelow.vR.x ∧ vAbove.y ≤ eBelow.vT.y) ∨
      (eBelow.vL.x ≠ eBelow.vR.x ∧ 0 ≤ cross2 eBelow.vL vAbove eBelow.vR))
    (hvBest_ok : vAbove.y ≤ vBest.y ∧ (vBest.x ≠ vAbove.x ∨ vBest.y ≠ vAbove.y))
    (hvBest_above : eBelow.vL.x ≠ eBelow.vR.x → 0 ≤ cross2 eBelow.vL vBest eBelow.vR)
    (hvBest_empty : ∀ u ∈ activeEdgeVerts activeEdges, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vBest.x ∨ u.y ≠ vBest.y) → inClosedWedge vAbove eBelow vBest u = false)
    (hray_free : ∀ py : Rat, (vAbove.y : Rat) < py → py < edgeYAtX eBelow vAbove.x vAbove.y →
      ¬ onClosedSegQ ⟨vAbove.x, py, 0⟩ e.vL e.vR)
    (hbx0 : vBest.x = vAbove.x) (ht0 : 0 < t) (ht1 : t < 1)
    (hqx : q.x = (vAbove.x : Rat) + t * ((vBest.x - vAbove.x : Int) : Rat))
    (hqy : q.y = (vAbove.y : Rat) + t * ((vBest.y - vAbove.y : Int) : Rat))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hqxE : q.x = (e.vL.x : Rat) + s * ((e.vR.x - e.vL.x : Int) : Rat))
    (hqyE : q.y = (e.vL.y : Rat) + s * ((e.vR.y - e.vL.y : Int) : Rat)) : False := by
  have hby_gt := i_lt_of_le_ne hvBest_ok.1 (hvBest_ok.2.elim (fun h => absurd hbx0 h) Ne.symm)
  have hqxV : q.x = (vAbove.x : Rat) := by
    rw [hqx, hbx0, Int.sub_self, show ((0 : Int) : Rat) = 0 from rfl, Rat.mul_zero, Rat.add_zero]
  have hqyLo : (vAbove.y : Rat) < q.y := by
    rw [hqy]
    have h := Rat.add_lt_add_left (c := (vAbove.y : Rat)).mpr
      (Rat.mul_pos ht0 (Rat.intCast_pos.mpr (Int.sub_pos.mpr hby_gt)))
    rwa [Rat.add_zero] at h
  have hqyHi : q.y < (vBest.y : Rat) := by
    rw [hqy]
    have h1 := Rat.mul_lt_mul_of_pos_right ht1 (Rat.intCast_pos.mpr (Int.sub_pos.mpr hby_gt))
    rw [Rat.one_mul, Rat.intCast_sub] at h1
    have h2 := Rat.add_lt_add_right (c := (vAbove.y : Rat)).mpr h1
    rw [Rat.sub_add_cancel, Rat.add_comm] at h2; rwa [Rat.intCast_sub]
  have hvB_le : (vBest.y : Rat) ≤ edgeYAtX eBelow vAbove.x vAbove.y := by
    cases heBside with
    | inl hv =>
      unfold edgeYAtX; dsimp only
      rw [hv.1, Int.sub_self, beq_self_eq_true, ite_eq_left rfl, ite_eq_left hv.2]
      have hvTx : eBelow.vT.x = vAbove.x := by
        have hLx := Int.le_antisymm heBxL (hv.1 ▸ heBxR)
        cases heBelow_c.2.2 with
        | inl hc => exact ((w_eq2D_iff _ _).mp hc.2).1.symm.trans (hv.1.symm.trans hLx)
        | inr hc => exact ((w_eq2D_iff _ _).mp hc.1).1.symm.trans hLx
      by_cases hle : vBest.y ≤ eBelow.vT.y
      · exact rat_intCast_le hle
      · exfalso; have hltT := Int.not_le.mp hle
        have hf := hvBest_empty eBelow.vT
          (List.mem_flatMap.mpr ⟨eBelow, heBelow_mem, List.mem_cons_of_mem _ List.mem_cons_self⟩)
          ((w_eq2D_false_iff _ _).mp heBneT) (Or.inr (Int.ne_of_lt hltT))
        have ht : inClosedWedge vAbove eBelow vBest eBelow.vT = true := by
          rw [inClosedWedge_iff]; refine ⟨hv.2, fun h => absurd hv.1 h, ?_⟩
          rw [ite_eq_left hbx0]; exact ⟨hvTx, Int.le_of_lt hltT⟩
        exact Bool.false_ne_true (hf.symm.trans ht)
    | inr hnv =>
      have hdQ : (0 : Rat) < ((eBelow.vR.x - eBelow.vL.x : Int) : Rat) :=
        Rat.intCast_pos.mpr (Int.sub_pos.mpr (i_lt_of_le_ne heBelow_c.1 hnv.1))
      have hdiff := edgeYAtX_sub_y (e := eBelow) (x := vAbove.x) (y0 := vAbove.y)
        (py := (vBest.y : Rat)) hnv.1
      rw [← hbx0, w_r_cross2Q_pt, cross2_swap_mid eBelow.vL eBelow.vR vBest,
        Rat.intCast_neg, Rat.neg_neg] at hdiff
      rw [← hbx0, Rat.le_iff_sub_nonneg, hdiff, Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (hvBest_above hnv.1))
        (Rat.le_of_lt (Rat.inv_pos.mpr hdQ))
  exact hray_free q.y hqyLo (rat_lt_of_lt_of_le hqyHi hvB_le) ⟨s, hs0, hs1, hqxV ▸ hqxE, hqyE⟩

public section

/--
  **TRACK A THEOREM 2 (`visibilityWedge_zero_crossings`)**:
  When `(vAbove, pDown)` and `eBelow` are unobstructed (selected by `selectEdgeBelow`, no active
  edge contains `vAbove` or crosses `eBelow`), the exact wedge-minimum vertex `vBest` yields a
  segment `(vAbove, vBest)` with ZERO intersections against any active edge on `(vAbove, vBest)`.
-/
theorem visibilityWedge_zero_crossings
    (vAbove : Point64) (activeEdges : List TriEdge) (eBelow : TriEdge)
    (hcanon : ∀ e ∈ activeEdges, e.canonical)
    (hsel : selectEdgeBelow vAbove activeEdges = some eBelow)
    (hnoVAbove : ∀ e ∈ activeEdges, ¬ onClosedSegQ ⟨vAbove.x, vAbove.y, 0⟩ e.vL e.vR)
    (hnoCrossBelow : ∀ e ∈ activeEdges, e ≠ eBelow →
      ∀ q : PointQ, onOpenSegQ q e.vL e.vR → ¬ onClosedSegQ q eBelow.vL eBelow.vR) :
    let vInit := initWedgeTarget vAbove eBelow
    let vBest := wedgeScan vAbove eBelow vInit (activeEdgeVerts activeEdges)
    (vAbove.y ≤ vBest.y ∧ (vBest.x ≠ vAbove.x ∨ vBest.y ≠ vAbove.y)) ∧
    ∀ e ∈ activeEdges, ∀ q : PointQ,
      onOpenSegQ q vAbove vBest → ¬ onClosedSegQ q e.vL e.vR := by
  intro vInit vBest
  have hselP :=
    selectEdgeBelow_minimizes_y vAbove activeEdges (fun e he => (hcanon e he).1) eBelow hsel
  have heBelow_mem := hselP.1; have heBelow_c := hcanon eBelow heBelow_mem
  have hcU := isCandidateEdgeBelow_unpack vAbove eBelow hselP.2.1
  have heBxL := hcU.1; have heBxR := hcU.2.1; have heByB := hcU.2.2.1
  have heBneB := hcU.2.2.2.1; have heBneT := hcU.2.2.2.2.1; have heBside := hcU.2.2.2.2.2
  have hray_free := vert_ray_free_of_min vAbove activeEdges eBelow hcanon hselP.2.2 hnoVAbove
  have hvInit_props := initWedgeTarget_props vAbove eBelow heBelow_c heByB heBneB heBneT
  have hscan := wedgeScan_empty_wedge vAbove eBelow (activeEdgeVerts activeEdges) vInit
    hvInit_props.1 hvInit_props.2.1
  have hvBest_ok := hscan.1; have hvBest_nest := hscan.2.1; have hvBest_empty := hscan.2.2
  refine ⟨hvBest_ok, ?_⟩
  have hvBest_above : eBelow.vL.x ≠ eBelow.vR.x → 0 ≤ cross2 eBelow.vL vBest eBelow.vR := by
    apply wedgeScan_preserves_above vAbove eBelow (activeEdgeVerts activeEdges) vInit; intro _
    cases hvInit_props.2.2 with
    | inl h1 =>
      have hp := (w_eq2D_iff _ _).mp h1
      unfold cross2; rw [hp.1, hp.2, Int.sub_self, Int.sub_self, Int.zero_mul, Int.zero_mul,
        Int.sub_self]; exact Int.le_refl 0
    | inr h2 =>
      have hp := (w_eq2D_iff _ _).mp h2
      unfold cross2; rw [hp.1, hp.2, Int.sub_self, Int.sub_self, Int.mul_zero, Int.mul_zero,
        Int.sub_self]; exact Int.le_refl 0
  have hvBest_in_init : inClosedWedge vAbove eBelow vInit vBest = true := by
    apply hvBest_nest vBest; rw [inClosedWedge_iff]; refine ⟨hvBest_ok.1, hvBest_above, ?_⟩
    by_cases hx : vBest.x = vAbove.x
    · rw [ite_eq_left hx]; exact ⟨hx, Int.le_refl _⟩
    · rw [ite_eq_right hx]
      exact ⟨Int.le_of_lt (wDir_mul_pos hx), Or.inr ⟨cross2_eq_zero_r vAbove vBest, Int.le_refl _⟩⟩
  have hvert_empty := wedgeScan_edge_verts_empty vAbove vBest eBelow activeEdges hcanon hvBest_empty
  intro e he q ⟨t, ht0, ht1, hqx, hqy⟩ ⟨s, hs0, hs1, hqxE, hqyE⟩
  by_cases hbx0 : vBest.x = vAbove.x
  · exact visibilityWedge_vert_contra vAbove vBest activeEdges eBelow e q t s
      heBelow_mem heBelow_c heBxL heBxR heBneT heBside hvBest_ok hvBest_above hvBest_empty
      (hray_free e he) hbx0 ht0 ht1 hqx hqy hs0 hs1 hqxE hqyE
  · have heB_nv : eBelow.vL.x < eBelow.vR.x := by
      cases heBside with
      | inl hv =>
        exfalso; apply hbx0
        have hLx := Int.le_antisymm heBxL (hv.1 ▸ heBxR)
        have hIx : vInit.x = vAbove.x := hvInit_props.2.2.elim
          (fun h1 => ((w_eq2D_iff _ _).mp h1).1.trans hLx)
          (fun h2 => ((w_eq2D_iff _ _).mp h2).1.trans (hv.1.symm.trans hLx))
        have hbi := (inClosedWedge_iff vAbove eBelow vInit vBest).mp hvBest_in_init
        rw [ite_eq_left hIx] at hbi; exact hbi.2.2.1
      | inr hnv => exact i_lt_of_le_ne heBelow_c.1 hnv.1
    have hInit_neX : vInit.x ≠ vAbove.x := fun hx => hbx0 (by
      have hbi := (inClosedWedge_iff vAbove eBelow vInit vBest).mp hvBest_in_init
      rw [ite_eq_left hx] at hbi; exact hbi.2.2.1)
    have hcr_vA : 0 < cross2 eBelow.vL vAbove eBelow.vR := by
      cases heBside with
      | inl hv => exact absurd hv.1 (Int.ne_of_lt heB_nv)
      | inr hnv =>
        refine i_lt_of_le_ne hnv.2 (Ne.symm fun h0 => hnoVAbove eBelow heBelow_mem ?_)
        exact onClosedSegQ_of_collinear_x eBelow.vL eBelow.vR ⟨vAbove.x, vAbove.y, 0⟩ heB_nv
          (by rw [w_r_cross2Q_pt, cross2_swap_mid eBelow.vL eBelow.vR vAbove, h0]; rfl)
          (rat_intCast_le heBxL) (rat_intCast_le heBxR)
    have hcr_vB := hvBest_above (Int.ne_of_lt heB_nv)
    have hq_above_eB : 0 < -cross2Q eBelow.vL eBelow.vR q := by
      have hlin := cross2Q_linear_seg eBelow.vL eBelow.vR vAbove vBest q t hqx hqy
      rw [cross2_swap_mid eBelow.vL eBelow.vR vAbove, cross2_swap_mid eBelow.vL eBelow.vR vBest,
        Rat.intCast_neg, Rat.intCast_neg] at hlin
      rw [hlin, Rat.neg_add, Rat.mul_neg, Rat.mul_neg, Rat.neg_neg, Rat.neg_neg]
      exact w_r_add_pos_of_pos_of_nonneg
        (Rat.mul_pos ((Rat.lt_iff_sub_pos t 1).mp ht1) (Rat.intCast_pos.mpr hcr_vA))
        (Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.intCast_nonneg.mpr hcr_vB))
    have he_ne_below : e ≠ eBelow := fun heq => by
      have hlin := cross2Q_linear_seg eBelow.vL eBelow.vR e.vL e.vR q s hqxE hqyE
      rw [heq, cross2_eq_zero_mid, cross2_eq_zero_r, show ((0 : Int) : Rat) = 0 from rfl,
        Rat.mul_zero, Rat.mul_zero, Rat.add_zero] at hlin
      rw [hlin, Rat.neg_zero] at hq_above_eB; exact Rat.lt_irrefl hq_above_eB
    have hdir_vB := wDir_mul_pos hbx0
    have hbi := (inClosedWedge_iff vAbove eBelow vInit vBest).mp hvBest_in_init
    rw [ite_eq_right hInit_neX] at hbi
    have hdir_eq_I : wDir vAbove vInit = wDir vAbove vBest := by
      have h1 := hbi.2.2.1; unfold wDir at h1 ⊢
      by_cases hI : vInit.x < vAbove.x
      · rw [ite_eq_left hI] at h1 ⊢; rw [Int.neg_mul, Int.one_mul, Int.neg_sub] at h1
        rw [ite_eq_left (i_lt_of_le_ne (Int.sub_nonneg.mp h1) hbx0)]
      · rw [ite_eq_right hI] at h1 ⊢; rw [Int.one_mul] at h1
        rw [ite_eq_right (Int.not_lt.mpr (Int.sub_nonneg.mp h1))]
    rw [hdir_eq_I] at hbi
    have hdir_vI : wDir vAbove vBest * (vInit.x - vAbove.x) > 0 :=
      hdir_eq_I ▸ wDir_mul_pos hInit_neX
    have hdir_vI_cr : wDir vAbove vBest * cross2 vAbove vInit vBest ≥ 0 :=
      hbi.2.2.2.elim Int.le_of_lt (fun h => by rw [h.1, Int.mul_zero]; exact Int.le_refl 0)
    have hq_on_ray : cross2Q vAbove vBest q = 0 := by
      have h := cross2Q_linear_seg vAbove vBest vAbove vBest q t hqx hqy
      rwa [cross2_eq_zero_mid, cross2_eq_zero_r, show ((0 : Int) : Rat) = 0 from rfl,
        Rat.mul_zero, Rat.mul_zero, Rat.add_zero] at h
    have he_lin := cross2Q_linear_seg vAbove vBest e.vL e.vR q s hqxE hqyE
    rw [hq_on_ray] at he_lin
    have hqx_val : (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat)) =
        t * ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat) := by
      rw [hqx, Rat.add_comm (vAbove.x : Rat), Rat.add_sub_cancel, Rat.intCast_mul,
        ← Rat.mul_assoc, Rat.mul_comm (wDir vAbove vBest : Rat) t, Rat.mul_assoc]
    have hqx_lo : 0 < (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat)) := by
      rw [hqx_val]; exact Rat.mul_pos ht0 (Rat.intCast_pos.mpr hdir_vB)
    have hqx_hi : (wDir vAbove vBest : Rat) * (q.x - (vAbove.x : Rat)) <
        ((wDir vAbove vBest * (vBest.x - vAbove.x) : Int) : Rat) := by
      rw [hqx_val]; have h1 := Rat.mul_lt_mul_of_pos_right ht1 (Rat.intCast_pos.mpr hdir_vB)
      rwa [Rat.one_mul] at h1
    by_cases hLp : wDir vAbove vBest * cross2 vAbove vBest e.vL > 0
    · exact wedge_transverse_contra vAbove vInit vBest eBelow e q s heBxL heBxR heB_nv hcr_vA
        hvInit_props.2.2 hvBest_ok.1 hbx0 hdir_vI hdir_vI_cr hs0 hs1 hqxE hqyE hq_on_ray hqx_lo
        hq_above_eB (hray_free e he) (hnoCrossBelow e he he_ne_below) (hvert_empty e he)
        e.vL 0 (Or.inl ⟨rfl, rfl⟩) hLp
    · by_cases hRp : wDir vAbove vBest * cross2 vAbove vBest e.vR > 0
      · exact wedge_transverse_contra vAbove vInit vBest eBelow e q s heBxL heBxR heB_nv hcr_vA
          hvInit_props.2.2 hvBest_ok.1 hbx0 hdir_vI hdir_vI_cr hs0 hs1 hqxE hqyE hq_on_ray hqx_lo
          hq_above_eB (hray_free e he) (hnoCrossBelow e he he_ne_below) (hvert_empty e he)
          e.vR 1 (Or.inr ⟨rfl, rfl⟩) hRp
      · exact wedge_collinear_contra vAbove vBest eBelow e q s (hcanon e he) hvBest_ok.1 hbx0
          hcr_vA hcr_vB hs0 hs1 hqxE he_lin hqx_lo hqx_hi hLp hRp (hnoVAbove e he)
          (hvert_empty e he)

end

end LeanQbe.T.Examples.Clipper2.Proofs
