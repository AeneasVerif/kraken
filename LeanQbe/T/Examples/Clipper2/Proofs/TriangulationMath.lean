/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMathFlip

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMath: Track A machine-checked geometric
  correctness, sweep area conservation, and `HorizontalBetween` scanline proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Triangulation` (complemented by `TriangulationMathWedge` and
  `TriangulationMathSector`):
  1. `triSegsIntersect_shared_endpoints`, `triSegsIntersect_complete_spec`,
     `triSegsIntersect_iff_exact`, `issue1069b_tjunction_detected`.
  2. `compareEdgeYAtX_exact`, `selectEdgeBelow_minimizes_y`, `wedgeConsider_nested`,
     `wedgeScan_empty_wedge`.
  3. `dot2_pos_iff_strictly_between`.
  4. Regression witnesses (`#1062a`, `#1069a`, `InCircle` > 53-bit double precision).
  5. `triMesh_area_conservation_and_positive_orientation`, `isHorzBetween_iff`,
     `horizontalBetweenAllVerts_prevents_tjunction`, `horizontalBetweenSorted_eq_allVerts`.

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact `Int` / `triSign` / `Rat` Helpers (Building on `MicroKit`) -/

private theorem t_i_lt_of_sub_neg {a b : Int} (h : a - b < 0) : a < b :=
  Int.sub_pos.mp (by rw [← Int.neg_sub a b]; exact Int.neg_pos_of_neg h)

private theorem t_i_eq_zero_of_sq_add {a b : Int} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha := int_sq_nonneg a; have hb := int_sq_nonneg b
  have ha0 : a * a = 0 := Int.le_antisymm (Int.not_lt.mp fun hlt => by
    have h0 := Int.add_lt_add_of_lt_of_le hlt hb
    rw [h, Int.add_zero] at h0; exact Int.lt_irrefl 0 h0) ha
  have hb0 : b * b = 0 := by rw [ha0, Int.zero_add] at h; exact h
  exact ⟨(Int.mul_eq_zero.mp ha0).elim id id, (Int.mul_eq_zero.mp hb0).elim id id⟩

private theorem t_i_add_neg_self (c : Int) : c + -c = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_self]

private theorem t_triSign_pos_iff {z : Int} : triSign z = 1 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem t_triSign_neg_iff {z : Int} : triSign z = -1 ↔ z < 0 := by
  have h := t_triSign_pos_iff (z := -z); rw [triSign_neg] at h
  refine ⟨fun h1 => Int.neg_pos.mp (h.mp (by rw [h1]; rfl)), fun h1 => ?_⟩
  have h2 := congrArg (- ·) (h.mpr (Int.neg_pos_of_neg h1)); rwa [Int.neg_neg] at h2

private theorem t_triSign_zero_iff {z : Int} : triSign z = 0 ↔ z = 0 :=
  ⟨triSign_eq_zero, fun h => by rw [h]; rfl⟩

private theorem t_triSign_gt0_iff {z : Int} : triSign z > 0 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => d_true rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem t_triSign_lt0_iff {z : Int} : triSign z < 0 ↔ z < 0 := by
  have h := t_triSign_gt0_iff (z := -z); rw [triSign_neg] at h
  exact ⟨fun h1 => Int.neg_pos.mp (h.mp (Int.neg_pos_of_neg h1)),
         fun h1 => Int.neg_pos.mp (h.mpr (Int.neg_pos_of_neg h1))⟩

private theorem t_triSign_mul_pos_of_pos {x y : Int} (h : x * y > 0) :
    triSign x * triSign y > 0 := by
  cases Int.lt_trichotomy x 0 with
  | inl hx =>
    have hy : y < 0 := Int.not_le.mp fun hge =>
      Int.not_lt.mpr (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hx) hge) h
    rw [t_triSign_neg_iff.mpr hx, t_triSign_neg_iff.mpr hy]; exact d_true rfl
  | inr hx => cases hx with
    | inl hx => rw [hx, Int.zero_mul] at h; exact absurd h (Int.lt_irrefl 0)
    | inr hx =>
      have hy : 0 < y := Int.not_le.mp fun hle =>
        Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hx) hle) h
      rw [t_triSign_pos_iff.mpr hx, t_triSign_pos_iff.mpr hy]; exact d_true rfl

private theorem t_eq2D_iff (a b : Point64) : a.eq2D b = true ↔ a.x = b.x ∧ a.y = b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem t_eq2D_false_iff (a b : Point64) : a.eq2D b = false ↔ a.x ≠ b.x ∨ a.y ≠ b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]

private theorem t_r_div_lt_one {num den : Rat} (hlt : num < den) (hden : 0 < den) :
    num / den < 1 := by
  have h1 := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr hden)
  rwa [← Rat.div_def, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hden)] at h1

private theorem t_r_add_div_eq {a b c d : Rat} (hd : d ≠ 0) :
    a + (b * d + c) / d = a + b + c / d := by
  rw [Rat.div_def, Rat.add_mul, Rat.mul_assoc b d d⁻¹, Rat.mul_inv_cancel d hd, Rat.mul_one,
    ← Rat.div_def, ← Rat.add_assoc]

private theorem t_r_div_sub_div {n1 d1 n2 d2 : Rat} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    n2 / d2 - n1 / d1 = (n2 * d1 - n1 * d2) / (d1 * d2) := by
  have hprod : d1 * d2 ≠ 0 := fun e => by
    have h := congrArg (d1⁻¹ * ·) e
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hd1, Rat.one_mul, Rat.mul_zero] at h; exact hd2 h
  have h1 : (n2 / d2 - n1 / d1) * (d1 * d2) = n2 * d1 - n1 * d2 := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.div_def, Rat.div_def,
      show n2 * d2⁻¹ * (d1 * d2) = n2 * d1 by
        rw [Rat.mul_comm d1 d2, ← Rat.mul_assoc (n2 * d2⁻¹) d2 d1, Rat.mul_assoc n2 d2⁻¹ d2,
          Rat.inv_mul_cancel d2 hd2, Rat.mul_one],
      show n1 * d1⁻¹ * (d1 * d2) = n1 * d2 by
        rw [← Rat.mul_assoc (n1 * d1⁻¹) d1 d2, Rat.mul_assoc n1 d1⁻¹ d1,
          Rat.inv_mul_cancel d1 hd1, Rat.mul_one], ← Rat.sub_eq_add_neg]
  have h2 := congrArg (· * (d1 * d2)⁻¹) h1
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hprod, Rat.mul_one, ← Rat.div_def] at h2

private theorem t_r_eq_div_of_mul {a b d : Rat} (hd : d ≠ 0) (h : a = d * b) : a / d = b := by
  rw [h, Rat.div_def, Rat.mul_comm d b, Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one]

private theorem t_r_add_sub_add (y a b : Rat) : (y + a) - (y + b) = a - b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.add_assoc y a,
    Rat.add_left_comm a (-y), ← Rat.add_assoc y (-y), Rat.add_neg_cancel, Rat.zero_add]

private theorem cross2_origin (a b c : Point64) :
    cross2 a b c = (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) := by
  unfold cross2
  have h : ∀ ax ay bx by_ cx cy : Int,
      (bx - ax) * (cy - by_) - (by_ - ay) * (cx - bx) =
      (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax) := fun ax ay bx by_ cx cy => by
    have h1 : cy - by_ = (cy - ay) - (by_ - ay) := (i_sub_sub_cancel cy by_ ay).symm
    have h2 : cx - bx = (cx - ax) - (bx - ax) := (i_sub_sub_cancel cx bx ax).symm
    rw [h1, h2, Int.mul_sub (bx - ax) (cy - ay) (by_ - ay),
      Int.mul_sub (by_ - ay) (cx - ax) (bx - ax), Int.mul_comm (by_ - ay) (bx - ax)]
    exact i_sub_sub_cancel _ _ _
  exact h a.x a.y b.x b.y c.x c.y

private theorem t_det_elim (u v x1 y1 x2 y2 : Int) :
    u * (x1 * y2 - y1 * x2) = x1 * (u * y2 - v * x2) - x2 * (u * y1 - v * x1) := by grind

private theorem t_det_elim_y (u v x1 y1 x2 y2 : Int) :
    v * (x1 * y2 - y1 * x2) = y1 * (u * y2 - v * x2) - y2 * (u * y1 - v * x1) := by grind

private theorem cross2_swap_first (a b c : Point64) : cross2 a b c = -cross2 b a c := by
  rw [cross2_cyc a b c, cross2_swap_mid b c a]

private theorem t_cross2_col_sym_x (a b c d : Point64) :
    (d.x - c.x) * cross2 a b c = (a.x - c.x) * cross2 c d b - (b.x - c.x) * cross2 c d a := by
  rw [← cross2_cyc c a b, cross2_origin, cross2_origin, cross2_origin]
  exact t_det_elim (d.x - c.x) (d.y - c.y) (a.x - c.x) (a.y - c.y) (b.x - c.x) (b.y - c.y)

private theorem t_cross2_col_sym_y (a b c d : Point64) :
    (d.y - c.y) * cross2 a b c = (a.y - c.y) * cross2 c d b - (b.y - c.y) * cross2 c d a := by
  rw [← cross2_cyc c a b, cross2_origin, cross2_origin, cross2_origin]
  exact t_det_elim_y (d.x - c.x) (d.y - c.y) (a.x - c.x) (a.y - c.y) (b.x - c.x) (b.y - c.y)

private theorem t_cross2_col_sym_x2 (a b c d : Point64) :
    (d.x - c.x) * cross2 a b d = (a.x - d.x) * cross2 c d b - (b.x - d.x) * cross2 c d a := by
  have h := t_cross2_col_sym_x a b d c
  rw [← Int.neg_sub d.x c.x, Int.neg_mul, cross2_swap_first d c b, cross2_swap_first d c a,
    Int.mul_neg, Int.mul_neg, Int.sub_neg] at h
  have h3 := congrArg (- ·) h
  rwa [Int.neg_neg, Int.neg_add, Int.neg_neg, ← Int.sub_eq_add_neg] at h3

private theorem t_cross2_col_sym_y2 (a b c d : Point64) :
    (d.y - c.y) * cross2 a b d = (a.y - d.y) * cross2 c d b - (b.y - d.y) * cross2 c d a := by
  have h := t_cross2_col_sym_y a b d c
  rw [← Int.neg_sub d.y c.y, Int.neg_mul, cross2_swap_first d c b, cross2_swap_first d c a,
    Int.mul_neg, Int.mul_neg, Int.sub_neg] at h
  have h3 := congrArg (- ·) h
  rwa [Int.neg_neg, Int.neg_add, Int.neg_neg, ← Int.sub_eq_add_neg] at h3

private theorem t_proj_x (dx dy bx by_ : Int) :
    (dx * bx + dy * by_) * dx = (dx * dx + dy * dy) * bx - dy * (bx * dy - by_ * dx) := by grind

private theorem t_proj_y (dx dy bx by_ : Int) :
    (dx * bx + dy * by_) * dy = (dx * dx + dy * dy) * by_ + dx * (bx * dy - by_ * dx) := by grind

private theorem t_wedge_ident (vAbove vBest u q : Point64) :
    (u.x - vAbove.x) * cross2 vAbove vBest q =
      (q.x - vAbove.x) * cross2 vAbove vBest u +
      (vBest.x - vAbove.x) * cross2 vAbove u q := by
  rw [cross2_origin, cross2_origin, cross2_origin]
  have h := t_det_elim (vBest.x - vAbove.x) (vBest.y - vAbove.y)
    (u.x - vAbove.x) (u.y - vAbove.y) (q.x - vAbove.x) (q.y - vAbove.y)
  have h2 := congrArg (· + (q.x - vAbove.x) *
      ((vBest.x - vAbove.x) * (u.y - vAbove.y) - (vBest.y - vAbove.y) * (u.x - vAbove.x))) h
  rw [Int.sub_add_cancel] at h2; rw [Int.add_comm]; exact h2.symm

@[expose] public def wDir (vAbove vBest : Point64) : Int := if vBest.x < vAbove.x then -1 else 1

public theorem wDir_cases (a b : Point64) : wDir a b = -1 ∨ wDir a b = 1 := by
  unfold wDir; by_cases h : b.x < a.x
  · rw [ite_eq_left h]; exact Or.inl rfl
  · rw [ite_eq_right h]; exact Or.inr rfl

public theorem wDir_mul_pos {a b : Point64} (hne : b.x ≠ a.x) : wDir a b * (b.x - a.x) > 0 := by
  unfold wDir; by_cases h : b.x < a.x
  · rw [ite_eq_left h, Int.neg_mul, Int.one_mul, Int.neg_sub]; exact Int.sub_pos.mpr h
  · rw [ite_eq_right h, Int.one_mul]
    exact Int.sub_pos.mpr (i_lt_of_le_ne (Int.not_lt.mp h) hne.symm)

private theorem wDir_eq_of_mul_nonneg {a b u : Point64}
    (hu : u.x ≠ a.x) (h : 0 ≤ wDir a b * (u.x - a.x)) : wDir a u = wDir a b := by
  unfold wDir at h ⊢; by_cases h1 : b.x < a.x
  · rw [ite_eq_left h1] at h ⊢; rw [Int.neg_mul, Int.one_mul, Int.neg_sub] at h
    rw [ite_eq_left (i_lt_of_le_ne (Int.sub_nonneg.mp h) hu)]
  · rw [ite_eq_right h1] at h ⊢; rw [Int.one_mul] at h
    rw [ite_eq_right (Int.not_lt.mpr (Int.sub_nonneg.mp h))]

private theorem wDir_mul_pos_of_nonneg {a b u : Point64}
    (hu : u.x ≠ a.x) (h : 0 ≤ wDir a b * (u.x - a.x)) : 0 < wDir a b * (u.x - a.x) := by
  cases wDir_cases a b with
  | inl hd =>
    rw [hd, Int.neg_mul, Int.one_mul, Int.neg_sub] at h ⊢
    exact Int.sub_pos.mpr (i_lt_of_le_ne (Int.sub_nonneg.mp h) hu)
  | inr hd =>
    rw [hd, Int.one_mul] at h ⊢; exact Int.sub_pos.mpr (i_lt_of_le_ne (Int.sub_nonneg.mp h) hu.symm)

private theorem ite_mem_pair {p : Prop} [Decidable p] {α : Type} {a b x y : α}
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) :
    (if p then a else b) = x ∨ (if p then a else b) = y := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

public theorem wedgeConsider_eq_or (vAbove : Point64) (eBelow : TriEdge) (cur u : Point64) :
    wedgeConsider vAbove eBelow cur u = cur ∨ wedgeConsider vAbove eBelow cur u = u := by
  unfold wedgeConsider
  exact ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inl rfl)
    (ite_mem_pair (ite_mem_pair (Or.inr rfl) (Or.inl rfl))
      (ite_mem_pair (ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inr rfl) (Or.inl rfl)))
        (ite_mem_pair (Or.inl rfl) (ite_mem_pair (Or.inr rfl) (Or.inl rfl)))))))

private theorem bel_check_false_iff (eBelow : TriEdge) (q : Point64) :
    (eBelow.vL.x != eBelow.vR.x && decide (crossProductSign64 eBelow.vL q eBelow.vR < 0)) = false ↔
    (eBelow.vL.x ≠ eBelow.vR.x → 0 ≤ cross2 eBelow.vL q eBelow.vR) := by
  rw [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    crossProductSign64_exact, t_triSign_lt0_iff]
  exact ⟨fun h hne => h.elim (fun e => absurd e hne) Int.not_lt.mp,
         fun h => if e : eBelow.vL.x = eBelow.vR.x then Or.inl e
                  else Or.inr (Int.not_lt.mpr (h e))⟩

private theorem t_if_false_eq_true {p : Prop} [Decidable p] {b : Bool} :
    (if p then false else b) = true ↔ ¬p ∧ b = true := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun e => absurd e Bool.false_ne_true, fun e => absurd h e.1⟩
  · rw [ite_eq_right h]; exact ⟨fun hb => ⟨h, hb⟩, (·.2)⟩

private theorem t_if_self_eq_other {α : Type} {p : Prop} [Decidable p] {x y : α} (hne : x ≠ y)
    {t : α} : (if p then x else t) = y ↔ ¬p ∧ t = y := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun e => absurd e hne, fun e => absurd h e.1⟩
  · rw [ite_eq_right h]; exact ⟨fun ht => ⟨h, ht⟩, (·.2)⟩

private theorem t_if_other_eq_self {α : Type} {p : Prop} [Decidable p] {x y : α} (hne : x ≠ y) :
    (if p then y else x) = y ↔ p := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun e => absurd e hne, fun hp => absurd hp h⟩

public theorem inClosedWedge_iff (vAbove : Point64) (eBelow : TriEdge) (vBest q : Point64) :
    inClosedWedge vAbove eBelow vBest q = true ↔
      vAbove.y ≤ q.y ∧ (eBelow.vL.x ≠ eBelow.vR.x → 0 ≤ cross2 eBelow.vL q eBelow.vR) ∧
      if vBest.x = vAbove.x then q.x = vAbove.x ∧ q.y ≤ vBest.y
      else 0 ≤ wDir vAbove vBest * (q.x - vAbove.x) ∧
        (0 < wDir vAbove vBest * cross2 vAbove vBest q ∨
         (cross2 vAbove vBest q = 0 ∧ distSqrInt vAbove q ≤ distSqrInt vAbove vBest)) := by
  unfold inClosedWedge
  rw [t_if_false_eq_true, t_if_false_eq_true, Int.not_lt, Bool.not_eq_true, bel_check_false_iff]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  by_cases hbx0 : vBest.x = vAbove.x
  · rw [hbx0, beq_self_eq_true, ite_eq_left rfl, ite_eq_left rfl,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  · rw [beq_false_of_ne hbx0, ite_eq_right Bool.false_ne_true, ite_eq_right hbx0]
    unfold wDir; by_cases hbxL : vBest.x < vAbove.x
    · rw [ite_eq_left hbxL, ite_eq_left hbxL, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
        crossProductSign64_exact, t_triSign_lt0_iff, t_triSign_zero_iff,
        Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul, Int.neg_sub]
      exact ⟨fun h => ⟨Int.sub_nonneg.mpr h.1,
          h.2.elim (fun hc => Or.inl (Int.neg_pos_of_neg hc)) Or.inr⟩,
        fun h => ⟨Int.sub_nonneg.mp h.1,
          h.2.elim (fun hc => Or.inl (Int.neg_pos.mp hc)) Or.inr⟩⟩
    · rw [ite_eq_right hbxL, ite_eq_right hbxL, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
        crossProductSign64_exact, t_triSign_gt0_iff, t_triSign_zero_iff, Int.one_mul, Int.one_mul]
      exact ⟨fun h => ⟨Int.sub_nonneg.mpr h.1, h.2⟩, fun h => ⟨Int.sub_nonneg.mp h.1, h.2⟩⟩

public theorem wedgeConsider_updates_iff (vAbove : Point64) (eBelow : TriEdge)
    (vBest u : Point64) (hne2D : u.x ≠ vBest.x ∨ u.y ≠ vBest.y) :
    wedgeConsider vAbove eBelow vBest u = u ↔
      (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) ∧ vAbove.y ≤ u.y ∧
      (eBelow.vL.x ≠ eBelow.vR.x → 0 ≤ cross2 eBelow.vL u eBelow.vR) ∧
      if vBest.x = vAbove.x then u.x = vAbove.x ∧ u.y < vBest.y
      else 0 ≤ wDir vAbove vBest * (u.x - vAbove.x) ∧
        (0 < wDir vAbove vBest * cross2 vAbove vBest u ∨
         (cross2 vAbove vBest u = 0 ∧ distSqrInt vAbove u < distSqrInt vAbove vBest)) := by
  have hne : vBest ≠ u := fun e => (e ▸ hne2D).elim (· rfl) (· rfl)
  unfold wedgeConsider
  rw [(t_eq2D_false_iff u vBest).mpr hne2D, Bool.or_false,
    t_if_self_eq_other hne, t_if_self_eq_other hne, t_if_self_eq_other hne,
    Bool.not_eq_true, t_eq2D_false_iff, Int.not_lt, Bool.not_eq_true, bel_check_false_iff]
  apply and_congr_right; intro _; apply and_congr_right; intro _; apply and_congr_right; intro _
  by_cases hbx0 : vBest.x = vAbove.x
  · rw [hbx0, beq_self_eq_true, ite_eq_left rfl, ite_eq_left rfl,
      t_if_other_eq_self hne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  · rw [beq_false_of_ne hbx0, ite_eq_right Bool.false_ne_true, ite_eq_right hbx0]
    unfold wDir; by_cases hbxL : vBest.x < vAbove.x
    · rw [ite_eq_left hbxL, ite_eq_left hbxL, t_if_self_eq_other hne, t_if_other_eq_self hne,
        Int.not_lt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        decide_eq_true_eq, crossProductSign64_exact, t_triSign_lt0_iff, t_triSign_zero_iff,
        Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul, Int.neg_sub]
      exact ⟨fun h => ⟨Int.sub_nonneg.mpr h.1,
          h.2.elim (fun hc => Or.inl (Int.neg_pos_of_neg hc)) Or.inr⟩,
        fun h => ⟨Int.sub_nonneg.mp h.1,
          h.2.elim (fun hc => Or.inl (Int.neg_pos.mp hc)) Or.inr⟩⟩
    · rw [ite_eq_right hbxL, ite_eq_right hbxL, t_if_self_eq_other hne, t_if_other_eq_self hne,
        Int.not_lt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        decide_eq_true_eq, crossProductSign64_exact, t_triSign_gt0_iff, t_triSign_zero_iff,
        Int.one_mul, Int.one_mul]
      exact ⟨fun h => ⟨Int.sub_nonneg.mpr h.1, h.2⟩, fun h => ⟨Int.sub_nonneg.mp h.1, h.2⟩⟩

public theorem inClosedWedge_congr_q (vAbove : Point64) (eBelow : TriEdge)
    (vBest u w : Point64) (hx : u.x = w.x) (hy : u.y = w.y) :
    inClosedWedge vAbove eBelow vBest u = inClosedWedge vAbove eBelow vBest w := by
  have h1 : ∀ a b, crossProductSign64 a b u = crossProductSign64 a b w :=
    fun a b => by unfold crossProductSign64; rw [hx, hy]
  have h2 : ∀ a b, crossProductSign64 a u b = crossProductSign64 a w b :=
    fun a b => by unfold crossProductSign64; rw [hx, hy]
  have h3 : ∀ a, distSqrInt a u = distSqrInt a w := fun a => by unfold distSqrInt; rw [hx, hy]
  unfold inClosedWedge; rw [hx, hy, h1, h2, h3]

private theorem triSegs_col_sym (a b c d : Point64)
    (hle : cross2 a b c * cross2 a b d ≤ 0) (h3 : cross2 c d a = 0) (h4 : cross2 c d b = 0) :
    cross2 a b c = 0 ∧ cross2 a b d = 0 := by
  by_cases hcd : c.x = d.x ∧ c.y = d.y
  · have heq : cross2 a b c = cross2 a b d := by unfold cross2; rw [hcd.1, hcd.2]
    have h0 : cross2 a b d = 0 :=
      (Int.mul_eq_zero.mp (Int.le_antisymm (heq ▸ hle) (int_sq_nonneg _))).elim id id
    exact ⟨heq.trans h0, h0⟩
  · have hdx : d.x - c.x ≠ 0 ∨ d.y - c.y ≠ 0 :=
      if hx : d.x - c.x = 0 then
        Or.inr (fun hy => hcd ⟨(Int.sub_eq_zero.mp hx).symm, (Int.sub_eq_zero.mp hy).symm⟩)
      else Or.inl hx
    cases hdx with
    | inl hne =>
      have h1 := t_cross2_col_sym_x a b c d; have h2 := t_cross2_col_sym_x2 a b c d
      rw [h3, h4, Int.mul_zero, Int.mul_zero, Int.sub_zero] at h1 h2
      exact ⟨(Int.mul_eq_zero.mp h1).resolve_left hne, (Int.mul_eq_zero.mp h2).resolve_left hne⟩
    | inr hne =>
      have h1 := t_cross2_col_sym_y a b c d; have h2 := t_cross2_col_sym_y2 a b c d
      rw [h3, h4, Int.mul_zero, Int.mul_zero, Int.sub_zero] at h1 h2
      exact ⟨(Int.mul_eq_zero.mp h1).resolve_left hne, (Int.mul_eq_zero.mp h2).resolve_left hne⟩

private theorem triSegs_inter_skel (s1 s2 s3 s4 : Int) :
    (if (s1 == 0 && s2 == 0) = true then IntersectKind.collinear
     else if s1 * s2 > 0 then IntersectKind.none
     else if (s3 == 0 && s4 == 0) = true then IntersectKind.collinear
     else if s3 * s4 > 0 then IntersectKind.none else IntersectKind.intersect) = .intersect ↔
    (if ((s1 == 0 && s2 == 0) || decide (s1 * s2 > 0)) = true then false
     else !(s3 == 0 && s4 == 0) && decide (s3 * s4 ≤ 0)) = true := by
  by_cases h12 : (s1 == 0 && s2 == 0) = true
  · rw [ite_eq_left h12, h12, Bool.true_or, ite_eq_left rfl]
    exact ⟨(fun h => by cases h), fun h => absurd h Bool.false_ne_true⟩
  · rw [ite_eq_right h12, Bool.eq_false_iff.mpr h12, Bool.false_or]
    by_cases hg1 : s1 * s2 > 0
    · rw [ite_eq_left hg1, decide_eq_true hg1, ite_eq_left rfl]
      exact ⟨(fun h => by cases h), fun h => absurd h Bool.false_ne_true⟩
    · rw [ite_eq_right hg1, decide_eq_false hg1, ite_eq_right Bool.false_ne_true]
      by_cases h34 : (s3 == 0 && s4 == 0) = true
      · rw [ite_eq_left h34, h34, Bool.not_true, Bool.false_and]
        exact ⟨(fun h => by cases h), fun h => absurd h Bool.false_ne_true⟩
      · rw [ite_eq_right h34, Bool.eq_false_iff.mpr h34, Bool.not_false, Bool.true_and]
        by_cases hg2 : s3 * s4 > 0
        · rw [ite_eq_left hg2, decide_eq_false (Int.not_le.mpr hg2)]
          exact ⟨(fun h => by cases h), fun h => absurd h Bool.false_ne_true⟩
        · rw [ite_eq_right hg2, decide_eq_true (Int.not_lt.mp hg2)]
          exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem triSegsIntersect_inter_iff (a b c d : Point64) :
    triSegsIntersect a b c d = .intersect ↔
      sharesEndpoint2D a b c d = false ∧ SegsIntersectSpecQ a b c d true := by
  rw [← segmentsIntersect_iff_exact a b c d true]; unfold triSegsIntersect segmentsIntersect
  cases sharesEndpoint2D a b c d
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
    exact (triSegs_inter_skel _ _ _ _).trans ⟨fun h => ⟨rfl, h⟩, (·.2)⟩
  · rw [ite_eq_left rfl]; exact ⟨(fun h => by cases h), fun h => absurd h.1.symm Bool.false_ne_true⟩

private theorem triSegsIntersect_col_iff (a b c d : Point64) :
    triSegsIntersect a b c d = .collinear ↔
      sharesEndpoint2D a b c d = false ∧ cross2 a b c = 0 ∧ cross2 a b d = 0 := by
  unfold triSegsIntersect; cases sharesEndpoint2D a b c d
  · rw [ite_eq_right Bool.false_ne_true, crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, crossProductSign64_exact]
    by_cases h12 : cross2 a b c = 0 ∧ cross2 a b d = 0
    · rw [ite_eq_left (show (triSign (cross2 a b c) == 0 && triSign (cross2 a b d) == 0) = true by
        rw [h12.1, h12.2]; rfl)]
      exact ⟨fun _ => ⟨rfl, h12⟩, fun _ => rfl⟩
    · have h12F : ¬((triSign (cross2 a b c) == 0 && triSign (cross2 a b d) == 0) = true) :=
        fun h => by
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, t_triSign_zero_iff,
            t_triSign_zero_iff] at h
          exact h12 h
      rw [ite_eq_right h12F]
      by_cases hg1 : triSign (cross2 a b c) * triSign (cross2 a b d) > 0
      · rw [ite_eq_left hg1]; exact ⟨(fun h => by cases h), fun h => absurd h.2 h12⟩
      · rw [ite_eq_right hg1]
        have hle1 := Int.not_lt.mp fun hp => hg1 (t_triSign_mul_pos_of_pos hp)
        have h34F : ¬((triSign (cross2 c d a) == 0 && triSign (cross2 c d b) == 0) = true) :=
          fun ht => by
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, t_triSign_zero_iff,
              t_triSign_zero_iff] at ht
            exact h12 (triSegs_col_sym a b c d hle1 ht.1 ht.2)
        rw [ite_eq_right h34F]
        by_cases hg2 : triSign (cross2 c d a) * triSign (cross2 c d b) > 0
        · rw [ite_eq_left hg2]; exact ⟨(fun h => by cases h), fun h => absurd h.2 h12⟩
        · rw [ite_eq_right hg2]; exact ⟨(fun h => by cases h), fun h => absurd h.2 h12⟩
  · rw [ite_eq_left rfl]; exact ⟨(fun h => by cases h), fun h => absurd h.1.symm Bool.false_ne_true⟩

private theorem triSegsIntersect_none_iff (a b c d : Point64) :
    triSegsIntersect a b c d = .none ↔
      sharesEndpoint2D a b c d = true ∨
      (¬(cross2 a b c = 0 ∧ cross2 a b d = 0) ∧ ¬SegsIntersectSpecQ a b c d true) := by
  have hinter := triSegsIntersect_inter_iff a b c d; have hcol := triSegsIntersect_col_iff a b c d
  cases hk : triSegsIntersect a b c d
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases hsh : sharesEndpoint2D a b c d
    · exact Or.inr ⟨(fun hc => by have h := hcol.mpr ⟨hsh, hc⟩; rw [hk] at h; cases h),
        (fun hi => by have h := hinter.mpr ⟨hsh, hi⟩; rw [hk] at h; cases h)⟩
    · exact Or.inl rfl
  · refine ⟨(fun h => by cases h), fun h => False.elim ?_⟩
    exact h.elim (fun h1 => Bool.false_ne_true ((hcol.mp hk).1.symm.trans h1)) (·.1 (hcol.mp hk).2)
  · refine ⟨(fun h => by cases h), fun h => False.elim ?_⟩
    exact h.elim (fun h1 => Bool.false_ne_true ((hinter.mp hk).1.symm.trans h1))
      (·.2 (hinter.mp hk).2)

private theorem compareEdgeY_form (e : TriEdge) (x yAbove : Int) (hle : e.vL.x ≤ e.vR.x) :
    let dx := e.vR.x - e.vL.x
    let nd : Int × Int :=
      if dx == 0 then ((if e.vT.y ≥ yAbove then e.vT.y else yAbove) - yAbove, 1)
      else ((e.vL.y - yAbove) * dx + (e.vR.y - e.vL.y) * (x - e.vL.x), dx)
    0 < nd.2 ∧
    (if dx == 0 then ((if e.vT.y ≥ yAbove then e.vT.y else yAbove : Int) : Rat)
     else (e.vL.y : Rat) + (((e.vR.y - e.vL.y) * (x - e.vL.x) : Int) : Rat) / (dx : Rat)) =
    (yAbove : Rat) + (nd.1 : Rat) / (nd.2 : Rat) := by
  dsimp only; by_cases h0 : e.vR.x - e.vL.x = 0
  · rw [h0, beq_self_eq_true, ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨d_true rfl, ?_⟩
    have hinv1 : ((1 : Int) : Rat)⁻¹ = 1 := by
      have h := Rat.mul_inv_cancel (1 : Rat)
        (rat_ne_zero_of_pos (rat_intCast_lt (d_true rfl : (0 : Int) < 1)))
      rwa [Rat.one_mul] at h
    rw [Rat.div_def, hinv1, Rat.mul_one, Rat.intCast_sub, Rat.add_comm (yAbove : Rat),
      Rat.sub_add_cancel]
  · rw [beq_false_of_ne h0, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    have hpos := i_lt_of_le_ne (Int.sub_nonneg.mpr hle) (Ne.symm h0)
    refine ⟨hpos, ?_⟩
    rw [Rat.intCast_add, Rat.intCast_mul (e.vL.y - yAbove),
      t_r_add_div_eq (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hpos)),
      Rat.intCast_sub e.vL.y yAbove, Rat.add_comm (yAbove : Rat), Rat.sub_add_cancel]

private def selectEdgeBelowStep (vAbove : Point64) (best : Option TriEdge) (e : TriEdge) :
    Option TriEdge :=
  if isCandidateEdgeBelow vAbove e then
    match best with
    | none => some e
    | some eb => if compareEdgeYAtX e eb vAbove.x vAbove.y < 0 then some e else some eb
  else best

private theorem i_col_same_side_sq (bx by_ cx cy : Int)
    (hcr : bx * cy = by_ * cx) (hdist : bx * bx + by_ * by_ = cx * cx + cy * cy) :
    (bx * bx - cx * cx) * (bx * bx + by_ * by_) = 0 := by grind

private theorem i_sq_eq_of_same_sign (u v : Int) (he : u * u = v * v)
    (hs : (u ≤ 0 ∧ v ≤ 0) ∨ (0 ≤ u ∧ 0 ≤ v)) : u = v := by
  have hf : (u - v) * (u + v) = 0 := by
    have h : (u - v) * (u + v) = u * u - v * v := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u, Int.add_comm (u * v),
        Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm (u * v) (-(v * v)),
        t_i_add_neg_self, Int.add_zero, ← Int.sub_eq_add_neg]
    rw [h, he, Int.sub_self]
  cases Int.mul_eq_zero.mp hf with
  | inl h1 => exact Int.sub_eq_zero.mp h1
  | inr h2 =>
    cases hs with
    | inl h =>
      have hu0 : u = 0 := Int.le_antisymm h.1 (Int.not_lt.mp fun hlt => by
        have h0 := Int.add_lt_add_of_lt_of_le hlt h.2; rw [h2, Int.add_zero] at h0
        exact Int.lt_irrefl 0 h0)
      exact hu0.trans (by rw [hu0, Int.zero_add] at h2; exact h2.symm)
    | inr h =>
      have hu0 : u = 0 := Int.le_antisymm (Int.not_lt.mp fun hlt => by
        have h0 := Int.add_lt_add_of_lt_of_le hlt h.2; rw [h2, Int.add_zero] at h0
        exact Int.lt_irrefl 0 h0) h.1
      exact hu0.trans (by rw [hu0, Int.zero_add] at h2; exact h2.symm)

private theorem col_same_side_eq_dist (a b c : Point64)
    (hby : a.y ≤ b.y) (hcy : a.y ≤ c.y)
    (hside : (b.x ≤ a.x ∧ c.x ≤ a.x) ∨ (b.x ≥ a.x ∧ c.x ≥ a.x))
    (hcol : cross2 a b c = 0) (hdist : distSqrInt a b = distSqrInt a c) :
    b.x = c.x ∧ b.y = c.y := by
  rw [cross2_origin] at hcol; unfold distSqrInt at hdist
  have hsqx := i_col_same_side_sq (b.x - a.x) (b.y - a.y) (c.x - a.x) (c.y - a.y)
    (Int.sub_eq_zero.mp hcol) hdist
  by_cases h0 : (b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y) = 0
  · have h12 := t_i_eq_zero_of_sq_add h0; have h34 := t_i_eq_zero_of_sq_add (hdist.symm.trans h0)
    exact ⟨(Int.sub_eq_zero.mp h12.1).trans (Int.sub_eq_zero.mp h34.1).symm,
           (Int.sub_eq_zero.mp h12.2).trans (Int.sub_eq_zero.mp h34.2).symm⟩
  · have hdx2 := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hsqx).resolve_right h0)
    have hdy2 : (b.y - a.y) * (b.y - a.y) = (c.y - a.y) * (c.y - a.y) := by
      have h := congrArg (· + -((c.x - a.x) * (c.x - a.x))) (hdx2 ▸ hdist)
      rwa [Int.add_comm ((c.x - a.x) * _), Int.add_assoc, t_i_add_neg_self, Int.add_zero,
        Int.add_comm ((c.x - a.x) * _), Int.add_assoc, t_i_add_neg_self, Int.add_zero] at h
    have hx_sub := i_sq_eq_of_same_sign (b.x - a.x) (c.x - a.x) hdx2 (hside.elim
      (fun h => Or.inl ⟨Int.sub_nonpos_of_le h.1, Int.sub_nonpos_of_le h.2⟩)
      (fun h => Or.inr ⟨Int.sub_nonneg.mpr h.1, Int.sub_nonneg.mpr h.2⟩))
    have hy_sub := i_sq_eq_of_same_sign (b.y - a.y) (c.y - a.y) hdy2
      (Or.inr ⟨Int.sub_nonneg.mpr hby, Int.sub_nonneg.mpr hcy⟩)
    exact ⟨by have h := congrArg (· + a.x) hx_sub
              rwa [Int.sub_add_cancel, Int.sub_add_cancel] at h,
           by have h := congrArg (· + a.y) hy_sub
              rwa [Int.sub_add_cancel, Int.sub_add_cancel] at h⟩

private theorem wedge_rejects (vAbove : Point64) (eBelow : TriEdge) (cur u : Point64)
    (hcy : vAbove.y ≤ cur.y) (hune1 : u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y)
    (hune2 : u.x ≠ cur.x ∨ u.y ≠ cur.y) :
    (wedgeConsider vAbove eBelow cur u = cur → inClosedWedge vAbove eBelow cur u = false) ∧
    (wedgeConsider vAbove eBelow cur u = u → inClosedWedge vAbove eBelow u cur = false) := by
  have hne : cur ≠ u := fun e => (e ▸ hune2).elim (· rfl) (· rfl)
  constructor
  · intro hstay; rw [Bool.eq_false_iff]; intro hin
    have hcw := (inClosedWedge_iff vAbove eBelow cur u).mp hin
    have hupd : wedgeConsider vAbove eBelow cur u = u := by
      rw [wedgeConsider_updates_iff vAbove eBelow cur u hune2]
      refine ⟨hune1, hcw.1, hcw.2.1, ?_⟩
      have hbody := hcw.2.2
      by_cases hcx0 : cur.x = vAbove.x
      · rw [ite_eq_left hcx0] at hbody ⊢
        exact ⟨hbody.1, i_lt_of_le_ne hbody.2
          (hune2.elim (fun hx => absurd (hbody.1.trans hcx0.symm) hx) id)⟩
      · rw [ite_eq_right hcx0] at hbody ⊢
        refine ⟨hbody.1, hbody.2.elim Or.inl fun hcd => Or.inr ⟨hcd.1, ?_⟩⟩
        by_cases hdeq : distSqrInt vAbove u = distSqrInt vAbove cur
        · exfalso
          have hside : (cur.x ≤ vAbove.x ∧ u.x ≤ vAbove.x) ∨
              (cur.x ≥ vAbove.x ∧ u.x ≥ vAbove.x) := by
            have h1 := hbody.1; unfold wDir at h1
            by_cases hL : cur.x < vAbove.x
            · rw [ite_eq_left hL, Int.neg_mul, Int.one_mul, Int.neg_sub] at h1
              exact Or.inl ⟨Int.le_of_lt hL, Int.sub_nonneg.mp h1⟩
            · rw [ite_eq_right hL, Int.one_mul] at h1
              exact Or.inr ⟨Int.not_lt.mp hL, Int.sub_nonneg.mp h1⟩
          have hxy := col_same_side_eq_dist vAbove cur u hcy hcw.1 hside hcd.1 hdeq.symm
          exact hune2.elim (· hxy.1.symm) (· hxy.2.symm)
        · exact i_lt_of_le_ne hcd.2 hdeq
    exact hne (hstay.symm.trans hupd)
  · intro htake; rw [Bool.eq_false_iff]; intro hin
    have hcond := ((wedgeConsider_updates_iff vAbove eBelow cur u hune2).mp htake).2.2.2
    have hbody := ((inClosedWedge_iff vAbove eBelow u cur).mp hin).2.2
    by_cases hcx0 : cur.x = vAbove.x
    · rw [ite_eq_left hcx0] at hcond; rw [ite_eq_left hcond.1] at hbody
      exact Int.not_lt.mpr hbody.2 hcond.2
    · rw [ite_eq_right hcx0] at hcond
      by_cases hux0 : u.x = vAbove.x
      · rw [ite_eq_left hux0] at hbody; exact hcx0 hbody.1
      · rw [ite_eq_right hux0] at hbody
        rw [wDir_eq_of_mul_nonneg hux0 hcond.1, cross2_swap_mid vAbove u cur, Int.mul_neg] at hbody
        cases hcond.2 with
        | inl h1 => cases hbody.2 with
          | inl h2 => exact Int.lt_irrefl 0 (Int.lt_trans h2 (Int.neg_neg_of_pos h1))
          | inr h2 => rw [Int.neg_eq_zero.mp h2.1, Int.mul_zero] at h1; exact Int.lt_irrefl 0 h1
        | inr h1 => cases hbody.2 with
          | inl h2 => rw [h1.1, Int.mul_zero, Int.neg_zero] at h2; exact Int.lt_irrefl 0 h2
          | inr h2 => exact Int.not_lt.mpr h2.2 h1.2

private theorem distSqrInt_pos {a b : Point64} (hne : a.x ≠ b.x ∨ a.y ≠ b.y) :
    0 < distSqrInt a b := by
  unfold distSqrInt
  exact i_lt_of_le_ne (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) fun h0 => by
    have hxy := t_i_eq_zero_of_sq_add h0.symm
    exact hne.elim (· (Int.sub_eq_zero.mp hxy.1).symm) (· (Int.sub_eq_zero.mp hxy.2).symm)

private theorem i_dot_proj_id (ax ay bx by_ cx cy : Int) :
    (cx - ax) * (bx - ax) + (cy - ay) * (by_ - ay) =
      ((bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay)) +
      ((bx - ax) * (cx - bx) + (by_ - ay) * (cy - by_)) := by grind

private theorem i_dist_sq_split (ax ay bx by_ cx cy : Int) :
    (cx - ax) * (cx - ax) + (cy - ay) * (cy - ay) =
      ((bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay)) +
      ((bx - ax) * (cx - bx) + (by_ - ay) * (cy - by_)) +
      (((cx - bx) * (cx - bx) + (cy - by_) * (cy - by_)) +
       ((bx - ax) * (cx - bx) + (by_ - ay) * (cy - by_))) := by grind

private theorem r_affine_dot_id (t ax ay cx cy : Rat) :
    (t * (cx - ax)) * ((cx - (ax + t * (cx - ax)))) +
    (t * (cy - ay)) * ((cy - (ay + t * (cy - ay)))) =
    t * (1 - t) * ((cx - ax) * (cx - ax) + (cy - ay) * (cy - ay)) := by grind

public section

/-! ## 1. Complete `triSegsIntersect` Specification & Shared-Endpoint Overlap Detection -/

theorem triSegsIntersect_shared_endpoints (a b c d : Point64)
    (h : a.eq2D c = true ∨ a.eq2D d = true ∨ b.eq2D c = true ∨ b.eq2D d = true) :
    triSegsIntersect a b c d = .none := by
  unfold triSegsIntersect sharesEndpoint2D
  have hsh : (((a.eq2D c || a.eq2D d) || b.eq2D c) || b.eq2D d) = true := by
    rcases h with h | h | h | h
    · rw [h, Bool.true_or, Bool.true_or, Bool.true_or]
    · rw [h, Bool.or_true, Bool.true_or, Bool.true_or]
    · rw [h, Bool.or_true, Bool.true_or]
    · rw [h, Bool.or_true]
  rw [ite_eq_left hsh]

/--
  **TRACK A THEOREM 1 (`triSegsIntersect` Complete Specification — Zero Hypotheses)**:
  Unconditionally characterizes ALL THREE outcomes (`.intersect`, `.collinear`, `.none`) for
  ALL `a b c d : Point64` (including shared endpoints AND zero-length segments), and shows
  `fixupPairTriggers` catches shared-endpoint collinear overlaps via `pointStrictlyOnSegment`.
-/
theorem triSegsIntersect_complete_spec (a b c d : Point64) :
    (triSegsIntersect a b c d = .intersect ↔
      sharesEndpoint2D a b c d = false ∧ SegsIntersectSpecQ a b c d true) ∧
    (triSegsIntersect a b c d = .collinear ↔
      sharesEndpoint2D a b c d = false ∧ cross2 a b c = 0 ∧ cross2 a b d = 0) ∧
    (triSegsIntersect a b c d = .none ↔
      sharesEndpoint2D a b c d = true ∨
      (¬(cross2 a b c = 0 ∧ cross2 a b d = 0) ∧ ¬SegsIntersectSpecQ a b c d true)) ∧
    ((a.eq2D b = true ∨ c.eq2D d = true) → triSegsIntersect a b c d ≠ .intersect) ∧
    (pointStrictlyOnSegment c a b = true ∨ pointStrictlyOnSegment d a b = true ∨
     pointStrictlyOnSegment a c d = true ∨ pointStrictlyOnSegment b c d = true →
      fixupPairTriggers a b c d = true) := by
  refine ⟨triSegsIntersect_inter_iff a b c d, triSegsIntersect_col_iff a b c d,
    triSegsIntersect_none_iff a b c d, fun hdeg hi => ?_, fun h => ?_⟩
  · have hspec := ((triSegsIntersect_inter_iff a b c d).mp hi).2; unfold SegsIntersectSpecQ at hspec
    cases hdeg with
    | inl h1 =>
      have hxy := (t_eq2D_iff a b).mp h1
      exact hspec.1 (by
        rw [hxy.1, hxy.2, Int.sub_self, Int.sub_self, Int.zero_mul, Int.mul_zero, Int.sub_self])
    | inr h2 =>
      have hxy := (t_eq2D_iff c d).mp h2
      exact hspec.1 (by
        rw [hxy.1, hxy.2, Int.sub_self, Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_self])
  · unfold fixupPairTriggers
    rcases h with h | h | h | h
    · rw [h, Bool.or_true, Bool.true_or]
    · rw [h, Bool.or_true]
    · rw [h, Bool.or_true, Bool.true_or, Bool.true_or, Bool.true_or]
    · rw [h, Bool.or_true, Bool.true_or, Bool.true_or]

theorem triSegsIntersect_iff_exact (a b c d : Point64)
    (hnoShare : a.eq2D c = false ∧ a.eq2D d = false ∧ b.eq2D c = false ∧ b.eq2D d = false) :
    triSegsIntersect a b c d = .intersect ↔ SegsIntersectSpecQ a b c d true := by
  have hsh : sharesEndpoint2D a b c d = false := by
    unfold sharesEndpoint2D; rw [hnoShare.1, hnoShare.2.1, hnoShare.2.2.1, hnoShare.2.2.2]; rfl
  have h := triSegsIntersect_inter_iff a b c d; rw [hsh] at h
  exact h.trans ⟨(·.2), fun p => ⟨rfl, p⟩⟩

theorem issue1069b_tjunction_detected :
    let vEdgeA : Point64 := ⟨246, 96, 0⟩; let vEdgeB : Point64 := ⟨246, 246, 0⟩
    let hole1A : Point64 := ⟨171, 287, 0⟩; let hole1B : Point64 := ⟨246, 157, 0⟩
    triSegsIntersect vEdgeA vEdgeB hole1A hole1B = .intersect ∧
    triSegsIntersect hole1A hole1B vEdgeA vEdgeB = .intersect ∧
    triSegsIntersect vEdgeB vEdgeA hole1B hole1A = .intersect ∧
    fixupPairTriggers ⟨0, 10, 0⟩ ⟨20, 10, 0⟩ ⟨0, 10, 0⟩ ⟨10, 10, 0⟩ = true := by
  decide

/-! ## 2. Exact Minimum Vertical Y & Visibility Wedge Subsumption -/

theorem compareEdgeYAtX_exact (e1 e2 : TriEdge) (x yAbove : Int)
    (h1 : e1.vL.x ≤ e1.vR.x) (h2 : e2.vL.x ≤ e2.vR.x) :
    compareEdgeYAtX e1 e2 x yAbove = -1 ↔ edgeYAtX e1 x yAbove < edgeYAtX e2 x yAbove := by
  unfold compareEdgeYAtX edgeYAtX; dsimp only
  have hf1 := compareEdgeY_form e1 x yAbove h1; have hf2 := compareEdgeY_form e2 x yAbove h2
  let nd1 : Int × Int := if (e1.vR.x - e1.vL.x == 0) = true then
      ((if e1.vT.y ≥ yAbove then e1.vT.y else yAbove) - yAbove, 1)
    else ((e1.vL.y - yAbove) * (e1.vR.x - e1.vL.x) + (e1.vR.y - e1.vL.y) * (x - e1.vL.x),
          e1.vR.x - e1.vL.x)
  let nd2 : Int × Int := if (e2.vR.x - e2.vL.x == 0) = true then
      ((if e2.vT.y ≥ yAbove then e2.vT.y else yAbove) - yAbove, 1)
    else ((e2.vL.y - yAbove) * (e2.vR.x - e2.vL.x) + (e2.vR.y - e2.vL.y) * (x - e2.vL.x),
          e2.vR.x - e2.vL.x)
  rw [hf1.2, hf2.2, Rat.lt_iff_sub_pos]
  change triSign (nd1.1 * nd2.2 - nd2.1 * nd1.2) = -1 ↔
    0 < ((yAbove : Rat) + (nd2.1 : Rat) / (nd2.2 : Rat)) -
        ((yAbove : Rat) + (nd1.1 : Rat) / (nd1.2 : Rat))
  rw [t_r_add_sub_add, t_r_div_sub_div (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hf1.1))
      (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hf2.1)),
    ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub, ← Rat.intCast_mul, t_triSign_neg_iff]
  have hpQ : (0 : Rat) < ((nd1.2 * nd2.2 : Int) : Rat) :=
    Rat.intCast_pos.mpr (Int.mul_pos hf1.1 hf2.1)
  constructor
  · intro hlt; rw [Rat.div_def]
    exact Rat.mul_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr (t_i_lt_of_sub_neg hlt)))
      (Rat.inv_pos.mpr hpQ)
  · intro hpos; have hmul := Rat.mul_pos hpos hpQ
    rw [Rat.div_mul_cancel (rat_ne_zero_of_pos hpQ)] at hmul
    exact i_sub_neg (Int.sub_pos.mp (Rat.intCast_pos.mp hmul))

theorem selectEdgeBelow_minimizes_y (vAbove : Point64) (activeEdges : List TriEdge)
    (hcanon : ∀ e ∈ activeEdges, e.vL.x ≤ e.vR.x)
    (eBelow : TriEdge) (hsel : selectEdgeBelow vAbove activeEdges = some eBelow) :
    eBelow ∈ activeEdges ∧ isCandidateEdgeBelow vAbove eBelow = true ∧
    ∀ e ∈ activeEdges, isCandidateEdgeBelow vAbove e = true →
      edgeYAtX eBelow vAbove.x vAbove.y ≤ edgeYAtX e vAbove.x vAbove.y := by
  suffices ∀ (es : List TriEdge) (acc : Option TriEdge),
      (∀ e ∈ es, e.vL.x ≤ e.vR.x) →
      (∀ eb, acc = some eb → eb.vL.x ≤ eb.vR.x ∧ isCandidateEdgeBelow vAbove eb = true) →
      ∀ res, es.foldl (selectEdgeBelowStep vAbove) acc = some res →
      (res ∈ es ∨ acc = some res) ∧ isCandidateEdgeBelow vAbove res = true ∧
      (∀ eb, acc = some eb → edgeYAtX res vAbove.x vAbove.y ≤ edgeYAtX eb vAbove.x vAbove.y) ∧
      (∀ e ∈ es, isCandidateEdgeBelow vAbove e = true →
        edgeYAtX res vAbove.x vAbove.y ≤ edgeYAtX e vAbove.x vAbove.y) by
    have hr := this activeEdges none hcanon (fun _ h => by cases h) eBelow hsel
    exact ⟨hr.1.elim id (fun h => by cases h), hr.2.1, hr.2.2.2⟩
  intro es; induction es with
  | nil =>
    intro acc _ hacc res hfold; rw [List.foldl_nil] at hfold
    exact ⟨Or.inr hfold, (hacc res hfold).2,
      fun eb heb => by rw [heb] at hfold; cases hfold; exact Rat.le_refl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    intro acc hcan hacc res hfold
    rw [List.foldl_cons] at hfold; unfold selectEdgeBelowStep at hfold
    have hhd_le := hcan hd List.mem_cons_self
    have htl_can : ∀ e ∈ tl, e.vL.x ≤ e.vR.x := fun e he => hcan e (List.mem_cons_of_mem hd he)
    by_cases hchd : isCandidateEdgeBelow vAbove hd = true
    · rw [ite_eq_left hchd] at hfold
      cases acc with
      | none =>
        have hr := ih (some hd) htl_can (fun _ h => by cases h; exact ⟨hhd_le, hchd⟩) res hfold
        exact ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem hd h))
            (fun h => by cases h; exact Or.inl List.mem_cons_self),
          hr.2.1, (fun _ h => by cases h),
          fun e he hce => (List.mem_cons.mp he).elim (· ▸ hr.2.2.1 hd rfl) (hr.2.2.2 e · hce)⟩
      | some eb =>
        dsimp only at hfold; have heb := hacc eb rfl
        have hlt_iff : compareEdgeYAtX hd eb vAbove.x vAbove.y < 0 ↔
            edgeYAtX hd vAbove.x vAbove.y < edgeYAtX eb vAbove.x vAbove.y := by
          rw [← compareEdgeYAtX_exact hd eb vAbove.x vAbove.y hhd_le heb.1]
          unfold compareEdgeYAtX; dsimp only; rw [t_triSign_lt0_iff, t_triSign_neg_iff]
        by_cases hcmp : compareEdgeYAtX hd eb vAbove.x vAbove.y < 0
        · rw [ite_eq_left hcmp] at hfold
          have hr := ih (some hd) htl_can (fun _ h => by cases h; exact ⟨hhd_le, hchd⟩) res hfold
          exact ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem hd h))
              (fun h => by cases h; exact Or.inl List.mem_cons_self),
            hr.2.1, (fun _ h => by
              cases h; exact Rat.le_trans (hr.2.2.1 hd rfl) (Rat.le_of_lt (hlt_iff.mp hcmp))),
            fun e he hce => (List.mem_cons.mp he).elim (· ▸ hr.2.2.1 hd rfl) (hr.2.2.2 e · hce)⟩
        · rw [ite_eq_right hcmp] at hfold
          have hge := Rat.not_lt.mp (mt hlt_iff.mpr hcmp)
          have hr := ih (some eb) htl_can (fun _ h => by cases h; exact heb) res hfold
          exact ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem hd h)) Or.inr, hr.2.1, hr.2.2.1,
            fun e he hce => (List.mem_cons.mp he).elim
              (· ▸ Rat.le_trans (hr.2.2.1 eb rfl) hge) (hr.2.2.2 e · hce)⟩
    · rw [ite_eq_right hchd] at hfold; have hr := ih acc htl_can hacc res hfold
      exact ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem hd h)) Or.inr, hr.2.1, hr.2.2.1,
        fun e he hce => (List.mem_cons.mp he).elim (fun eq => absurd (eq ▸ hce) hchd)
          (hr.2.2.2 e · hce)⟩

theorem wedgeConsider_nested (vAbove : Point64) (eBelow : TriEdge) (vBest u q : Point64)
    (hvBest_y : vAbove.y ≤ vBest.y)
    (hvBest_ne : vBest.x ≠ vAbove.x ∨ vBest.y ≠ vAbove.y) :
    let vNew := wedgeConsider vAbove eBelow vBest u
    (vAbove.y ≤ vNew.y ∧ (vNew.x ≠ vAbove.x ∨ vNew.y ≠ vAbove.y)) ∧
    (inClosedWedge vAbove eBelow vNew q = true → inClosedWedge vAbove eBelow vBest q = true) := by
  dsimp only
  by_cases hsame : u.x = vBest.x ∧ u.y = vBest.y
  · have hstay : wedgeConsider vAbove eBelow vBest u = vBest := by
      unfold wedgeConsider; rw [(t_eq2D_iff u vBest).mpr hsame, Bool.or_true, ite_eq_left rfl]
    rw [hstay]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
  · have hne2D : u.x ≠ vBest.x ∨ u.y ≠ vBest.y :=
      if hx : u.x = vBest.x then Or.inr (fun hy => hsame ⟨hx, hy⟩) else Or.inl hx
    cases wedgeConsider_eq_or vAbove eBelow vBest u with
    | inl hstay => rw [hstay]; exact ⟨⟨hvBest_y, hvBest_ne⟩, id⟩
    | inr htake =>
      rw [htake]
      have hupdAll := (wedgeConsider_updates_iff vAbove eBelow vBest u hne2D).mp htake
      have hcond := hupdAll.2.2.2
      refine ⟨⟨hupdAll.2.1, hupdAll.1⟩, fun hq => ?_⟩
      rw [inClosedWedge_iff] at hq ⊢; have hqbody := hq.2.2; refine ⟨hq.1, hq.2.1, ?_⟩
      by_cases hbx0 : vBest.x = vAbove.x
      · rw [ite_eq_left hbx0] at hcond ⊢; rw [ite_eq_left hcond.1] at hqbody
        exact ⟨hqbody.1, Int.le_trans hqbody.2 (Int.le_of_lt hcond.2)⟩
      · rw [ite_eq_right hbx0] at hcond ⊢
        have hvxD := wDir_mul_pos hbx0
        have hu_c : 0 ≤ wDir vAbove vBest * cross2 vAbove vBest u :=
          hcond.2.elim Int.le_of_lt (fun h => by rw [h.1, Int.mul_zero]; exact Int.le_refl 0)
        by_cases hux0 : u.x = vAbove.x
        · rw [ite_eq_left hux0] at hqbody
          refine ⟨by rw [hqbody.1, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0, ?_⟩
          have hcq : cross2 vAbove vBest q = (vBest.x - vAbove.x) * (q.y - vAbove.y) := by
            rw [cross2_origin, hqbody.1, Int.sub_self, Int.mul_zero, Int.sub_zero]
          by_cases hqy0 : q.y = vAbove.y
          · right; refine ⟨by rw [hcq, hqy0, Int.sub_self, Int.mul_zero], ?_⟩
            unfold distSqrInt
            rw [hqbody.1, hqy0, Int.sub_self, Int.sub_self, Int.zero_mul, Int.add_zero]
            exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
          · left; rw [hcq, ← Int.mul_assoc]
            exact Int.mul_pos hvxD (Int.sub_pos.mpr (i_lt_of_le_ne hq.1 (Ne.symm hqy0)))
        · rw [ite_eq_right hux0, wDir_eq_of_mul_nonneg hux0 hcond.1] at hqbody
          refine ⟨hqbody.1, ?_⟩
          have huxPos := wDir_mul_pos_of_nonneg hux0 hcond.1
          have hq_c : 0 ≤ wDir vAbove vBest * cross2 vAbove u q :=
            hqbody.2.elim Int.le_of_lt (fun h => by rw [h.1, Int.mul_zero]; exact Int.le_refl 0)
          have hdir_sq : wDir vAbove vBest * wDir vAbove vBest = 1 :=
            (wDir_cases vAbove vBest).elim (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
          have hmul_d : ∀ d x y : Int, (d * x) * (d * y) = (d * d) * (x * y) := fun d x y => by
            rw [Int.mul_assoc d x, Int.mul_left_comm x d, ← Int.mul_assoc d d]
          have hident : (wDir vAbove vBest * (u.x - vAbove.x)) *
                (wDir vAbove vBest * cross2 vAbove vBest q) =
              (wDir vAbove vBest * (q.x - vAbove.x)) * (wDir vAbove vBest * cross2 vAbove vBest u) +
              (wDir vAbove vBest * (vBest.x - vAbove.x)) *
                (wDir vAbove vBest * cross2 vAbove u q) := by
            rw [hmul_d, hmul_d, hmul_d, hdir_sq, Int.one_mul, Int.one_mul, Int.one_mul,
              t_wedge_ident]
          have ht1 := Int.mul_nonneg hqbody.1 hu_c
          have ht2 := Int.mul_nonneg (Int.le_of_lt hvxD) hq_c
          have hcq_nn : 0 ≤ wDir vAbove vBest * cross2 vAbove vBest q := Int.not_lt.mp fun hneg =>
            Int.not_lt.mpr (hident ▸ Int.add_nonneg ht1 ht2) (Int.mul_neg_of_pos_of_neg huxPos hneg)
          by_cases hcq0 : cross2 vAbove vBest q = 0
          · right; refine ⟨hcq0, ?_⟩
            have hsum0 : (wDir vAbove vBest * (q.x - vAbove.x)) *
                (wDir vAbove vBest * cross2 vAbove vBest u) +
                (wDir vAbove vBest * (vBest.x - vAbove.x)) *
                (wDir vAbove vBest * cross2 vAbove u q) = 0 := by
              rw [← hident, hcq0, Int.mul_zero, Int.mul_zero]
            have ht2z : (wDir vAbove vBest * (vBest.x - vAbove.x)) *
                (wDir vAbove vBest * cross2 vAbove u q) = 0 :=
              Int.le_antisymm (Int.not_lt.mp fun hlt => by
                have h0 := Int.add_lt_add_of_le_of_lt ht1 hlt; rw [hsum0, Int.add_zero] at h0
                exact Int.lt_irrefl 0 h0) ht2
            have ht2_0 := (Int.mul_eq_zero.mp ht2z).resolve_left (Int.ne_of_gt hvxD)
            have hq_dle : distSqrInt vAbove q ≤ distSqrInt vAbove u :=
              hqbody.2.elim (fun hgt => absurd (ht2_0 ▸ hgt) (Int.lt_irrefl 0)) (·.2)
            by_cases hqx0 : q.x = vAbove.x
            · have hqy0 : q.y = vAbove.y := by
                have h1 : (vBest.x - vAbove.x) * (q.y - vAbove.y) = 0 := by
                  rw [cross2_origin, hqx0, Int.sub_self, Int.mul_zero, Int.sub_zero] at hcq0
                  exact hcq0
                exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp h1).resolve_left
                  (fun h => hbx0 (Int.sub_eq_zero.mp h)))
              unfold distSqrInt
              rw [hqx0, hqy0, Int.sub_self, Int.sub_self, Int.zero_mul, Int.add_zero]
              exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
            · have hqxPos := wDir_mul_pos_of_nonneg hqx0 hqbody.1
              have ht1z : (wDir vAbove vBest * (q.x - vAbove.x)) *
                  (wDir vAbove vBest * cross2 vAbove vBest u) = 0 := by
                rw [ht2z, Int.add_zero] at hsum0; exact hsum0
              have ht1_0 := (Int.mul_eq_zero.mp ht1z).resolve_left (Int.ne_of_gt hqxPos)
              exact Int.le_trans hq_dle (Int.le_of_lt
                (hcond.2.elim (fun hgt => absurd (ht1_0 ▸ hgt) (Int.lt_irrefl 0)) (·.2)))
          · left
            have hne0 : wDir vAbove vBest * cross2 vAbove vBest q ≠ 0 := fun h0 =>
              hcq0 ((Int.mul_eq_zero.mp h0).resolve_left
                ((wDir_cases vAbove vBest).elim (fun hd => by rw [hd]; exact d_false rfl)
                  (fun hd => by rw [hd]; exact d_false rfl)))
            exact i_lt_of_le_ne hcq_nn hne0.symm

theorem wedgeScan_empty_wedge (vAbove : Point64) (eBelow : TriEdge)
    (candidates : List Point64) (vBestInit : Point64)
    (hinit_y : vAbove.y ≤ vBestInit.y)
    (hinit_ne : vBestInit.x ≠ vAbove.x ∨ vBestInit.y ≠ vAbove.y) :
    let vStar := wedgeScan vAbove eBelow vBestInit candidates
    (vAbove.y ≤ vStar.y ∧ (vStar.x ≠ vAbove.x ∨ vStar.y ≠ vAbove.y)) ∧
    (∀ q, inClosedWedge vAbove eBelow vStar q = true →
      inClosedWedge vAbove eBelow vBestInit q = true) ∧
    ∀ u ∈ candidates, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
      (u.x ≠ vStar.x ∨ u.y ≠ vStar.y) → inClosedWedge vAbove eBelow vStar u = false := by
  unfold wedgeScan
  suffices ∀ (seen rem : List Point64) (cur : Point64),
      vAbove.y ≤ cur.y → (cur.x ≠ vAbove.x ∨ cur.y ≠ vAbove.y) →
      (∀ u ∈ seen, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) → (u.x ≠ cur.x ∨ u.y ≠ cur.y) →
        inClosedWedge vAbove eBelow cur u = false) →
      let vStar := rem.foldl (wedgeConsider vAbove eBelow) cur
      (vAbove.y ≤ vStar.y ∧ (vStar.x ≠ vAbove.x ∨ vStar.y ≠ vAbove.y)) ∧
      (∀ q, inClosedWedge vAbove eBelow vStar q = true →
        inClosedWedge vAbove eBelow cur q = true) ∧
      ∀ u ∈ seen ++ rem, (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
        (u.x ≠ vStar.x ∨ u.y ≠ vStar.y) → inClosedWedge vAbove eBelow vStar u = false by
    exact this [] candidates vBestInit hinit_y hinit_ne (fun _ h => by cases h)
  intro seen rem; induction rem generalizing seen with
  | nil =>
    intro cur hcy hcne hinv; rw [List.foldl_nil, List.append_nil]
    exact ⟨⟨hcy, hcne⟩, fun _ => id, hinv⟩
  | cons hd tl ih =>
    intro cur hcy hcne hinv; rw [List.foldl_cons]
    let cur' := wedgeConsider vAbove eBelow cur hd
    have hnestAll := wedgeConsider_nested vAbove eBelow cur hd
    have hinv' : ∀ u ∈ seen ++ [hd], (u.x ≠ vAbove.x ∨ u.y ≠ vAbove.y) →
        (u.x ≠ cur'.x ∨ u.y ≠ cur'.y) → inClosedWedge vAbove eBelow cur' u = false := by
      intro u hu hne1 hne2
      cases List.mem_append.mp hu with
      | inl hs =>
        by_cases huc2 : u.x = cur.x ∧ u.y = cur.y
        · have hcur'_eq : cur' = hd := (wedgeConsider_eq_or vAbove eBelow cur hd).elim
            (fun h => absurd h (fun e => by
              have hne2' : u.x ≠ (wedgeConsider vAbove eBelow cur hd).x ∨
                  u.y ≠ (wedgeConsider vAbove eBelow cur hd).y := hne2
              rw [e] at hne2'; exact hne2'.elim (· huc2.1) (· huc2.2))) id
          rw [inClosedWedge_congr_q vAbove eBelow cur' u cur huc2.1 huc2.2, hcur'_eq]
          have hd_ne2 : hd.x ≠ cur.x ∨ hd.y ≠ cur.y := by
            rw [← hcur'_eq]
            exact hne2.elim (fun h => Or.inl fun e => h (huc2.1.trans e.symm))
              (fun h => Or.inr fun e => h (huc2.2.trans e.symm))
          exact (wedge_rejects vAbove eBelow cur hd hcy
            (hcur'_eq ▸ (hnestAll cur hcy hcne).1.2) hd_ne2).2 hcur'_eq
        · have huc_ne2 : u.x ≠ cur.x ∨ u.y ≠ cur.y :=
            if hx : u.x = cur.x then Or.inr (fun hy => huc2 ⟨hx, hy⟩) else Or.inl hx
          rw [Bool.eq_false_iff]; intro hin
          have hold := (hnestAll u hcy hcne).2 hin; rw [hinv u hs hne1 huc_ne2] at hold; cases hold
      | inr hhd =>
        have heq := List.mem_singleton.mp hhd; subst heq
        have hstay : cur' = cur := (wedgeConsider_eq_or vAbove eBelow cur u).elim id
          (fun h => absurd h (fun e => by
            have hne2' : u.x ≠ (wedgeConsider vAbove eBelow cur u).x ∨
                u.y ≠ (wedgeConsider vAbove eBelow cur u).y := hne2
            rw [e] at hne2'; exact hne2'.elim (· rfl) (· rfl)))
        rw [hstay] at hne2 ⊢; exact (wedge_rejects vAbove eBelow cur u hcy hne1 hne2).1 hstay
    have hrec := ih (seen ++ [hd]) cur'
      (hnestAll cur hcy hcne).1.1 (hnestAll cur hcy hcne).1.2 hinv'
    exact ⟨hrec.1, fun q hq => (hnestAll q hcy hcne).2 (hrec.2.1 q hq),
      fun u hu hne1 hne2 => hrec.2.2 u (by rw [List.append_assoc]; exact hu) hne1 hne2⟩

@[expose] def onOpenSegQ (q : PointQ) (a b : Point64) : Prop :=
  ∃ t : Rat, 0 < t ∧ t < 1 ∧
    q.x = (a.x : Rat) + t * ((b.x - a.x : Int) : Rat) ∧
    q.y = (a.y : Rat) + t * ((b.y - a.y : Int) : Rat)

@[expose] def onClosedSegQ (q : PointQ) (a b : Point64) : Prop :=
  ∃ s : Rat, 0 ≤ s ∧ s ≤ 1 ∧
    q.x = (a.x : Rat) + s * ((b.x - a.x : Int) : Rat) ∧
    q.y = (a.y : Rat) + s * ((b.y - a.y : Int) : Rat)

@[expose] def cross2Q (a b : Point64) (q : PointQ) : Rat :=
  ((b.x - a.x : Int) : Rat) * (q.y - (b.y : Rat)) -
  ((b.y - a.y : Int) : Rat) * (q.x - (b.x : Rat))

/-! ## 3. Collinear Betweenness (`dot2_pos_iff_strictly_between`) -/

theorem dot2_pos_iff_strictly_between (a b c : Point64) (hcol : cross2 a b c = 0) :
    dot2 a b c > 0 ↔ (a.x ≠ c.x ∨ a.y ≠ c.y) ∧ onOpenSegQ ⟨b.x, b.y, 0⟩ a c := by
  have hdot_eq : dot2 a b c = (b.x - a.x) * (c.x - b.x) + (b.y - a.y) * (c.y - b.y) := rfl
  constructor
  · intro hpos
    have hdot : 0 < (b.x - a.x) * (c.x - b.x) + (b.y - a.y) * (c.y - b.y) := hdot_eq ▸ hpos
    have hab2 : 0 < distSqrInt a b := by
      by_cases h0 : a.x = b.x ∧ a.y = b.y
      · rw [h0.1, h0.2, Int.sub_self, Int.sub_self, Int.zero_mul, Int.zero_mul,
          Int.add_zero] at hdot
        exact absurd hdot (Int.lt_irrefl 0)
      · exact distSqrInt_pos (if hx : a.x = b.x then Or.inr (fun hy => h0 ⟨hx, hy⟩) else Or.inl hx)
    have hbc2 : 0 < distSqrInt b c := by
      by_cases h0 : b.x = c.x ∧ b.y = c.y
      · rw [h0.1, h0.2, Int.sub_self, Int.sub_self, Int.mul_zero, Int.mul_zero,
          Int.add_zero] at hdot
        exact absurd hdot (Int.lt_irrefl 0)
      · exact distSqrInt_pos (if hx : b.x = c.x then Or.inr (fun hy => h0 ⟨hx, hy⟩) else Or.inl hx)
    have hproj := i_dot_proj_id a.x a.y b.x b.y c.x c.y
    have hproj_pos : 0 < (c.x - a.x) * (b.x - a.x) + (c.y - a.y) * (b.y - a.y) :=
      hproj.symm ▸ Int.add_pos hab2 hdot
    have hproj_lt : (c.x - a.x) * (b.x - a.x) + (c.y - a.y) * (b.y - a.y) < distSqrInt a c := by
      rw [hproj, show distSqrInt a c = _ from i_dist_sq_split a.x a.y b.x b.y c.x c.y]
      have h := Int.add_lt_add_left (Int.add_pos hbc2 hdot)
        (distSqrInt a b + ((b.x - a.x) * (c.x - b.x) + (b.y - a.y) * (c.y - b.y)))
      rwa [Int.add_zero] at h
    have hac_pos := Int.lt_trans hproj_pos hproj_lt
    have hneAC : a.x ≠ c.x ∨ a.y ≠ c.y :=
      if hx : a.x = c.x then Or.inr fun hy => Int.lt_irrefl 0 (by
        have hz : distSqrInt a c = 0 := by
          unfold distSqrInt; rw [hx, hy, Int.sub_self, Int.sub_self, Int.zero_mul, Int.add_zero]
        exact hz ▸ hac_pos)
      else Or.inl hx
    have hdenQ : (0 : Rat) < (distSqrInt a c : Rat) := Rat.intCast_pos.mpr hac_pos
    have hneD := rat_ne_zero_of_pos hdenQ
    let num : Int := (c.x - a.x) * (b.x - a.x) + (c.y - a.y) * (b.y - a.y)
    let t : Rat := (num : Rat) / (distSqrInt a c : Rat)
    refine ⟨hneAC, t, rat_div_pos hproj_pos hac_pos, t_r_div_lt_one (rat_intCast_lt hproj_lt) hdenQ,
      ?_, ?_⟩
    · have hid : num * (c.x - a.x) = distSqrInt a c * (b.x - a.x) := by
        have h := t_proj_x (c.x - a.x) (c.y - a.y) (b.x - a.x) (b.y - a.y)
        rw [← cross2_origin, hcol, Int.mul_zero, Int.sub_zero] at h; exact h
      have hdiv : t * ((c.x - a.x : Int) : Rat) = ((b.x - a.x : Int) : Rat) := by
        change ((num : Rat) / (distSqrInt a c : Rat)) * _ = _
        rw [Rat.div_def, Rat.mul_comm (num : Rat), Rat.mul_assoc,
          Rat.mul_comm (distSqrInt a c : Rat)⁻¹, ← Rat.div_def]
        exact t_r_eq_div_of_mul hneD (by rw [← Rat.intCast_mul, ← Rat.intCast_mul, hid])
      change (b.x : Rat) = (a.x : Rat) + t * ((c.x - a.x : Int) : Rat)
      rw [hdiv, Rat.intCast_sub, Rat.add_comm (a.x : Rat), Rat.sub_add_cancel]
    · have hid : num * (c.y - a.y) = distSqrInt a c * (b.y - a.y) := by
        have h := t_proj_y (c.x - a.x) (c.y - a.y) (b.x - a.x) (b.y - a.y)
        rw [← cross2_origin, hcol, Int.mul_zero, Int.add_zero] at h; exact h
      have hdiv : t * ((c.y - a.y : Int) : Rat) = ((b.y - a.y : Int) : Rat) := by
        change ((num : Rat) / (distSqrInt a c : Rat)) * _ = _
        rw [Rat.div_def, Rat.mul_comm (num : Rat), Rat.mul_assoc,
          Rat.mul_comm (distSqrInt a c : Rat)⁻¹, ← Rat.div_def]
        exact t_r_eq_div_of_mul hneD (by rw [← Rat.intCast_mul, ← Rat.intCast_mul, hid])
      change (b.y : Rat) = (a.y : Rat) + t * ((c.y - a.y : Int) : Rat)
      rw [hdiv, Rat.intCast_sub, Rat.add_comm (a.y : Rat), Rat.sub_add_cancel]
  · intro h; rcases h.2 with ⟨t, ht0, ht1, hbx, hby⟩; dsimp only at hbx hby
    have hdotQ : (dot2 a b c : Rat) = t * (1 - t) * (distSqrInt a c : Rat) := by
      rw [hdot_eq]; unfold distSqrInt
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_mul,
        Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub,
        Rat.intCast_sub, Rat.intCast_sub, hbx, hby, Rat.intCast_sub, Rat.intCast_sub,
        Rat.add_comm (a.x : Rat) (t * _), Rat.add_sub_cancel,
        Rat.add_comm (a.y : Rat) (t * _), Rat.add_sub_cancel,
        Rat.add_comm (t * ((c.x : Rat) - (a.x : Rat))) (a.x : Rat),
        Rat.add_comm (t * ((c.y : Rat) - (a.y : Rat))) (a.y : Rat)]
      exact r_affine_dot_id t a.x a.y c.x c.y
    have hpos := Rat.mul_pos (Rat.mul_pos ht0 ((Rat.lt_iff_sub_pos t 1).mp ht1))
      (Rat.intCast_pos.mpr (distSqrInt_pos h.1))
    rw [← hdotQ] at hpos; exact Rat.intCast_pos.mp hpos

/-! ## 4. Regression Witnesses (`#1062a`, `#1069a`, `InCircle` > 53-bit double precision) -/

theorem issue1062a_wedge_selects_visible :
    let vAbove : Point64 := ⟨-2700229, -5621712, 0⟩
    let vHole : Point64 := ⟨-2672816, -4765748, 0⟩
    let eBelow : TriEdge :=
      { vL := ⟨-3431731, -4370000, 0⟩, vR := ⟨-2167194, -4370000, 0⟩,
        vB := ⟨-3431731, -4370000, 0⟩, vT := ⟨-2167194, -4370000, 0⟩ }
    let eHole : TriEdge :=
      { vL := vHole, vR := ⟨-2600000, -4900000, 0⟩,
        vB := vHole, vT := ⟨-2600000, -4900000, 0⟩ }
    createInnerLocMinTarget vAbove [eBelow, eHole] = some vHole := by
  decide

theorem issue1069a_wedge_selects_visible :
    let vAbove : Point64 := ⟨150, 100, 0⟩
    let eBelow : TriEdge :=
      { vL := ⟨100, 200, 0⟩, vR := ⟨190, 200, 0⟩,
        vB := ⟨100, 200, 0⟩, vT := ⟨190, 200, 0⟩ }
    let eMid : TriEdge :=
      { vL := ⟨160, 150, 0⟩, vR := ⟨250, 120, 0⟩,
        vB := ⟨160, 150, 0⟩, vT := ⟨250, 120, 0⟩ }
    createInnerLocMinTarget vAbove [eBelow, eMid] = some ⟨160, 150, 0⟩ := by
  decide

theorem inCircleDet_exceeds_double_small_coords :
    let pA : Point64 := ⟨0, 0, 0⟩
    let pB : Point64 := ⟨100000000, 0, 0⟩
    let pC : Point64 := ⟨0, 100000000, 0⟩
    let pD : Point64 := ⟨100000000, 100000000, 0⟩
    let pD_in : Point64 := ⟨99999999, 100000000, 0⟩
    inCircleDet pA pB pC pD = 0 ∧
    inCircleDet pA pB pC pD_in > 0 ∧
    inCircleSign pA pB pC pD_in = 1 := by
  decide

end

/-! ## 5. End-to-End Doubled Area Conservation & `HorizontalBetween` Scanline -/

private theorem pathsArea2_cons (p : Path64) (ps : List Path64) :
    pathsArea2 (p :: ps) = shoelace2 p + pathsArea2 ps := by
  unfold pathsArea2; rw [List.foldl_cons, Int.zero_add]
  exact tmesh_list_foldl_add_shift ps shoelace2 _

private theorem pathsArea2_map_reverse (paths : List Path64) :
    pathsArea2 (paths.map Array.reverse) = -pathsArea2 paths := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, pathsArea2_cons, pathsArea2_cons, shoelace2_reverse, ih, Int.neg_add]

private theorem pathsArea2_normalize (paths : List Path64) :
    pathsArea2 (normalizePathsOrientation paths) = ((pathsArea2 paths).natAbs : Int) := by
  unfold normalizePathsOrientation
  by_cases h : pathsArea2 paths < 0
  · rw [ite_eq_left h, pathsArea2_map_reverse]
    rcases Int.natAbs_eq (pathsArea2 paths) with he | he
    · exact absurd (he ▸ Int.natCast_nonneg _) (Int.not_le.mpr h)
    · conv => lhs; rw [he]; rw [Int.neg_neg]
  · rw [ite_eq_right h]; exact (Int.natAbs_of_nonneg (Int.not_lt.mp h)).symm

private theorem pathsArea2_listEraseIdx (ps : List Path64) (i : Nat) (p : Path64)
    (h : ps[i]? = some p) : pathsArea2 ps = shoelace2 p + pathsArea2 (listEraseIdx ps i) := by
  induction ps generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact pathsArea2_cons p xs
    | succ k =>
      rw [List.getElem?_cons_succ] at h; unfold listEraseIdx
      rw [pathsArea2_cons, pathsArea2_cons, ih k h, ← Int.add_assoc,
        Int.add_comm (shoelace2 x) (shoelace2 p), Int.add_assoc]

private theorem pathsArea2_listSetIdx (ps : List Path64) (i : Nat) (p q : Path64)
    (h : ps[i]? = some p) :
    pathsArea2 (listSetIdx ps i q) = pathsArea2 ps - shoelace2 p + shoelace2 q := by
  induction ps generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases h; unfold listSetIdx
      rw [pathsArea2_cons, pathsArea2_cons, Int.sub_eq_add_neg, Int.add_comm (shoelace2 p),
        Int.add_assoc (pathsArea2 xs) (shoelace2 p), t_i_add_neg_self, Int.add_zero, Int.add_comm]
    | succ k =>
      rw [List.getElem?_cons_succ] at h; unfold listSetIdx
      rw [pathsArea2_cons, pathsArea2_cons, ih k h, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_assoc, Int.add_assoc, Int.add_assoc]

private theorem listSetIdx_getElem?_ne {α : Type} (l : List α) (i j : Nat) (v : α) (hne : i ≠ j) :
    (listSetIdx l i v)[j]? = l[j]? := by
  induction l generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => cases j with
      | zero => exact absurd rfl hne
      | succ _ => rfl
    | succ i' => cases j with
      | zero => rfl
      | succ j' => exact ih i' j' (fun e => hne (congrArg Nat.succ e))

private theorem trisArea2_cons (t : Tri64) (ts : List Tri64) :
    trisArea2 (t :: ts) = cross2 t.a t.b t.c + trisArea2 ts := by
  unfold trisArea2; rw [List.foldl_cons, Int.zero_add]
  exact tmesh_list_foldl_add_shift ts (fun t => cross2 t.a t.b t.c) _

private def SweepConserves (st st' : SweepState) : Prop :=
  trisArea2 st'.emittedTris + pathsArea2 st'.remPolys =
    trisArea2 st.emittedTris + pathsArea2 st.remPolys ∧
  ((∀ t ∈ st.emittedTris, cross2 t.a t.b t.c > 0) →
    ∀ t ∈ st'.emittedTris, cross2 t.a t.b t.c > 0)

private theorem applySweepStep_stripCollinear (st : SweepState) (pi vi : Nat) :
    SweepConserves st (applySweepStep st (.stripCollinear pi vi)) := by
  unfold applySweepStep; dsimp only
  cases hp : st.remPolys[pi]? with
  | none => exact ⟨rfl, id⟩
  | some p =>
    dsimp only
    by_cases hbad : (decide (p.size < 3) || decide (vi ≥ p.size)) = true
    · rw [ite_eq_left hbad]; exact ⟨rfl, id⟩
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
      have h3p : 3 ≤ p.size := Nat.not_lt.mp hbad.1
      have hvi : vi < p.size := Nat.not_le.mp hbad.2
      by_cases hcr : (crossProductSign64 p[(vi + p.size - 1) % p.size]! p[vi]!
          p[(vi + 1) % p.size]! == 0) = true
      · rw [ite_eq_left hcr]
        have hcr0 : cross2 p[(vi + p.size - 1) % p.size]! p[vi]! p[(vi + 1) % p.size]! = 0 := by
          rw [beq_iff_eq, crossProductSign64_exact, t_triSign_zero_iff] at hcr; exact hcr
        by_cases hm3 : p.size = 3
        · rw [hm3, beq_self_eq_true, ite_eq_left rfl]
          have hcyc : cross2 p[0]! p[1]! p[2]! = 0 := by
            rw [hm3] at hcr0
            rcases tmesh_n_lt3_cases (hm3 ▸ hvi) with rfl | rfl | rfl
            · exact (cross2_cyc p[0]! p[1]! p[2]!).trans ((cross2_cyc p[1]! p[2]! p[0]!).trans hcr0)
            · exact hcr0
            · exact (cross2_cyc p[0]! p[1]! p[2]!).trans hcr0
          have her := pathsArea2_listEraseIdx st.remPolys pi p hp
          rw [shoelace2_tri p hm3, hcyc, Int.zero_add] at her; exact ⟨by rw [← her], id⟩
        · rw [beq_false_of_ne hm3, ite_eq_right (d_false rfl)]
          have h1 := shoelace2_eraseAtPath p vi
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h3p (Ne.symm hm3))) hvi
          rw [hcr0, Int.add_zero] at h1
          have h2 := pathsArea2_listSetIdx st.remPolys pi p (eraseAtPath p vi) hp
          rw [h1, Int.sub_add_cancel] at h2; exact ⟨by rw [h2], id⟩
      · rw [ite_eq_right hcr]; exact ⟨rfl, id⟩

private theorem applySweepStep_bridgeHole (st : SweepState) (oi hi ov hv : Nat) :
    SweepConserves st (applySweepStep st (.bridgeHole oi hi ov hv)) := by
  unfold applySweepStep; dsimp only
  by_cases heq : oi = hi
  · rw [heq, beq_self_eq_true, ite_eq_left rfl]; exact ⟨rfl, id⟩
  · rw [beq_false_of_ne heq, ite_eq_right (d_false rfl)]
    cases ho : st.remPolys[oi]? with
    | none => exact ⟨rfl, id⟩
    | some outer =>
      cases hh : st.remPolys[hi]? with
      | none => exact ⟨rfl, id⟩
      | some hole =>
        dsimp only
        by_cases hsm : (decide (outer.size < 3) || decide (hole.size < 3)) = true
        · rw [ite_eq_left hsm]; exact ⟨rfl, id⟩
        · rw [ite_eq_right hsm]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsm
          have hsp := shoelace2_spliceHoleBridge outer hole ov hv
            (Nat.not_lt.mp hsm.1) (Nat.not_lt.mp hsm.2)
          have hset :=
            pathsArea2_listSetIdx st.remPolys oi outer (spliceHoleBridge outer hole ov hv) ho
          have her := pathsArea2_listEraseIdx _ hi hole
            (by rw [listSetIdx_getElem?_ne st.remPolys oi hi
              (spliceHoleBridge outer hole ov hv) heq, hh])
          refine ⟨?_, id⟩
          have hcancel : pathsArea2
              (listEraseIdx (listSetIdx st.remPolys oi (spliceHoleBridge outer hole ov hv)) hi) =
              pathsArea2 st.remPolys := by
            rw [hsp, ← Int.add_assoc, Int.sub_add_cancel] at hset
            have h1 : pathsArea2 (listEraseIdx
                (listSetIdx st.remPolys oi (spliceHoleBridge outer hole ov hv)) hi) +
                shoelace2 hole = pathsArea2 st.remPolys + shoelace2 hole := by
              rw [Int.add_comm _ (shoelace2 hole), ← her, hset]
            have h2 := congrArg (· + -shoelace2 hole) h1
            rwa [Int.add_assoc, Int.add_assoc, t_i_add_neg_self, Int.add_zero, Int.add_zero] at h2
          exact congrArg (trisArea2 st.emittedTris + ·) hcancel

private theorem applySweepStep_emitEar (st : SweepState) (pi vi : Nat) :
    SweepConserves st (applySweepStep st (.emitEar pi vi)) := by
  unfold applySweepStep; dsimp only
  cases hp : st.remPolys[pi]? with
  | none => exact ⟨rfl, id⟩
  | some p =>
    dsimp only
    by_cases hbad : (decide (p.size < 4) || decide (vi ≥ p.size)) = true
    · rw [ite_eq_left hbad]; exact ⟨rfl, id⟩
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
      by_cases hpos : crossProductSign64 p[(vi + p.size - 1) % p.size]! p[vi]!
          p[(vi + 1) % p.size]! > 0
      · rw [ite_eq_left hpos]
        have hpos2 : cross2 p[(vi + p.size - 1) % p.size]! p[vi]! p[(vi + 1) % p.size]! > 0 := by
          rwa [crossProductSign64_exact, t_triSign_gt0_iff] at hpos
        have h1 := shoelace2_eraseAtPath p vi (Nat.not_lt.mp hbad.1) (Nat.not_le.mp hbad.2)
        have h2 := pathsArea2_listSetIdx st.remPolys pi p (eraseAtPath p vi) hp
        refine ⟨?_, fun hall t ht => (List.mem_cons.mp ht).elim (fun eq => eq ▸ hpos2) (hall t)⟩
        change trisArea2 (_ :: _) + _ = _; rw [trisArea2_cons, h2, h1]
        have hre : ∀ c T P e : Int, c + T + (P - (e + c) + e) = T + P := fun c T P e => by
          rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc P (-e + -c) e,
            Int.add_comm (-e + -c) e, ← Int.add_assoc e (-e) (-c), t_i_add_neg_self, Int.zero_add,
            Int.add_comm c T, Int.add_assoc T c, Int.add_comm P (-c), ← Int.add_assoc c (-c) P,
            t_i_add_neg_self, Int.zero_add]
        exact hre _ _ _ _
      · rw [ite_eq_right hpos]; exact ⟨rfl, id⟩

private theorem applySweepStep_closeTri (st : SweepState) (pi : Nat) :
    SweepConserves st (applySweepStep st (.closeTri pi)) := by
  unfold applySweepStep; dsimp only
  cases hp : st.remPolys[pi]? with
  | none => exact ⟨rfl, id⟩
  | some p =>
    dsimp only
    by_cases hok : (p.size == 3 && decide (crossProductSign64 p[0]! p[1]! p[2]! > 0)) = true
    · rw [ite_eq_left hok]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, crossProductSign64_exact,
        t_triSign_gt0_iff] at hok
      have h1 := shoelace2_tri p hok.1
      have h2 := pathsArea2_listEraseIdx st.remPolys pi p hp
      refine ⟨?_, fun hall t ht => (List.mem_cons.mp ht).elim (fun eq => eq ▸ hok.2) (hall t)⟩
      change trisArea2 (_ :: _) + _ = _
      rw [trisArea2_cons, h2, h1, Int.add_comm (cross2 p[0]! p[1]! p[2]!), Int.add_assoc]
    · rw [ite_eq_right hok]; exact ⟨rfl, id⟩

public section

/--
  **TRACK A THEOREM 6 (`triMesh_area_conservation_and_positive_orientation`)**:
  End-to-end exact doubled area conservation and strict positive orientation across the full
  Clipper2 triangulation pipeline: orientation normalization + ear/sweep decomposition +
  `forceLegalLoop` Constrained Delaunay refinement yields a valid, locally Delaunay mesh whose
  total doubled triangle area equals `|∑ p, shoelace2 p|` and every triangle has `cross2 > 0`!
-/
theorem triMesh_area_conservation_and_positive_orientation (paths : List Path64)
    (steps : List SweepStep) (m0 : TriMesh)
    (hst0 : let stEnd := runSweepSteps { remPolys := normalizePathsOrientation paths, emittedTris
      := [] } steps
      stEnd.remPolys = [] ∧ m0.valid ∧ meshArea2 m0 = trisArea2 stEnd.emittedTris) :
    let stEnd :=
      runSweepSteps { remPolys := normalizePathsOrientation paths, emittedTris := [] } steps
    let (mFinal, stFinal) := forceLegalLoop m0 (allLooseEdges m0)
    stFinal = [] ∧
    (∀ t ∈ stEnd.emittedTris, cross2 t.a t.b t.c > 0) ∧
    (∀ ti, ti < mFinal.tris.size →
      cross2 mFinal.verts[mFinal.tris[ti]!.a]! mFinal.verts[mFinal.tris[ti]!.b]!
        mFinal.verts[mFinal.tris[ti]!.c]! > 0) ∧
    meshArea2 mFinal = ((pathsArea2 paths).natAbs : Int) ∧
    locallyDelaunayMesh mFinal := by
  have hstep : ∀ st step, SweepConserves st (applySweepStep st step) := fun st step => by
    cases step with
    | stripCollinear pi vi => exact applySweepStep_stripCollinear st pi vi
    | bridgeHole oi hi ov hv => exact applySweepStep_bridgeHole st oi hi ov hv
    | emitEar pi vi => exact applySweepStep_emitEar st pi vi
    | closeTri pi => exact applySweepStep_closeTri st pi
  have hrun : ∀ (ss : List SweepStep) (st : SweepState),
      SweepConserves st (runSweepSteps st ss) := by
    intro ss; induction ss with
    | nil => intro st; exact ⟨rfl, id⟩
    | cons s tl ih =>
      intro st; unfold runSweepSteps; rw [List.foldl_cons]
      have h1 := hstep st s; have h2 := ih (applySweepStep st s)
      exact ⟨h2.1.trans h1.1, fun hall => h2.2 (h1.2 hall)⟩
  dsimp only at hst0 ⊢
  let st0 : SweepState := { remPolys := normalizePathsOrientation paths, emittedTris := [] }
  have hrun0 := hrun steps st0
  have hsum := hrun0.1; rw [hst0.1] at hsum
  have htr_area :
      trisArea2 (runSweepSteps st0 steps).emittedTris = ((pathsArea2 paths).natAbs : Int) := by
    have hz1 : trisArea2 [] = 0 := rfl; have hz2 : pathsArea2 [] = 0 := rfl
    rwa [hz1, hz2, Int.add_zero, Int.zero_add, pathsArea2_normalize] at hsum
  have hfl := forceLegalLoop_terminates_and_locally_delaunay m0 hst0.2.1
  rcases hres : forceLegalLoop m0 (allLooseEdges m0) with ⟨mFinal, stFinal⟩
  rw [hres] at hfl; dsimp only at hfl ⊢
  exact ⟨hfl.1, hrun0.2 (fun _ h => by cases h), hfl.2.2.2.2.2.1,
    by rw [hfl.2.2.2.1, hst0.2.2, htr_area], hfl.2.2.2.2.2.2⟩

theorem isHorzBetween_iff (res : TriEdge) (y l r : Int) :
    isHorzBetween res y l r = true ↔
      res.vL.y = y ∧ res.vR.y = y ∧ res.vL.x ≥ l ∧ res.vR.x ≤ r ∧
      (res.vL.x ≠ l ∨ res.vR.x ≠ r) := by
  unfold isHorzBetween
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, bne_iff_ne, bne_iff_ne]
  exact ⟨fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩⟩

theorem horizontalBetweenAllVerts_prevents_tjunction (v1 v2 : Point64)
    (activeEdges : List TriEdge) (allVertices : List SweepVertex) :
    horizontalBetweenAllVerts v1 v2 activeEdges allVertices = false ↔
      (∀ e ∈ activeEdges, ¬(e.vL.y = v1.y ∧ e.vR.y = v1.y ∧
        e.vL.x < max v1.x v2.x ∧ e.vR.x > min v1.x v2.x ∧
        (e.vL.x ≠ min v1.x v2.x ∨ e.vR.x ≠ max v1.x v2.x))) ∧
      (∀ w ∈ allVertices, w.hasEdges = true → w.pt.y = v1.y →
        ¬(min v1.x v2.x < w.pt.x ∧ w.pt.x < max v1.x v2.x)) := by
  unfold horizontalBetweenAllVerts isHorzOverlapping
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  exact ⟨fun h =>
      ⟨fun e he h5 => h.1 e he ⟨⟨⟨⟨h5.1, h5.2.1⟩, h5.2.2.1⟩, h5.2.2.2.1⟩, h5.2.2.2.2⟩,
       fun w hw hE hy h2 => h.2 w hw ⟨⟨⟨hE, hy⟩, h2.1⟩, h2.2⟩⟩,
    fun h =>
      ⟨fun e he h5 => h.1 e he ⟨h5.1.1.1.1, h5.1.1.1.2, h5.1.1.2, h5.1.2, h5.2⟩,
       fun w hw h4 => h.2 w hw h4.1.1.1 h4.1.1.2 ⟨h4.1.2, h4.2⟩⟩⟩

def vertsSortedByScan : List SweepVertex → Prop
  | [] => True
  | w :: ws =>
    (∀ w' ∈ ws, w'.pt.y < w.pt.y ∨ (w'.pt.y = w.pt.y ∧ w.pt.x ≤ w'.pt.x)) ∧
    vertsSortedByScan ws

theorem horizontalBetweenSorted_eq_allVerts (v1 v2 : Point64) (activeEdges : List TriEdge)
    (sortedVertices : List SweepVertex) (hsort : vertsSortedByScan sortedVertices) :
    horizontalBetweenSorted v1 v2 activeEdges sortedVertices =
      horizontalBetweenAllVerts v1 v2 activeEdges sortedVertices := by
  unfold horizontalBetweenSorted horizontalBetweenAllVerts; dsimp only
  suffices ∀ (vs : List SweepVertex), vertsSortedByScan vs →
      horizontalBetweenSortedScan v1.y (min v1.x v2.x) (max v1.x v2.x) vs =
      vs.any (fun w => w.hasEdges && w.pt.y == v1.y &&
        decide (min v1.x v2.x < w.pt.x) && decide (w.pt.x < max v1.x v2.x)) by
    rw [this sortedVertices hsort]
  intro vs; induction vs with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro hcons; unfold horizontalBetweenSortedScan; rw [List.any_cons]
    by_cases hskip : (decide (w.pt.y > v1.y) ||
        (w.pt.y == v1.y && decide (w.pt.x ≤ min v1.x v2.x))) = true
    · rw [ite_eq_left hskip, ih hcons.2]
      have hfalse : (w.hasEdges && (w.pt.y == v1.y) && decide (min v1.x v2.x < w.pt.x) &&
          decide (w.pt.x < max v1.x v2.x)) = false := by
        rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          decide_eq_true_eq] at hskip
        rw [Bool.eq_false_iff]; intro ht
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, decide_eq_true_eq] at ht
        exact hskip.elim (fun hgt => Int.lt_irrefl v1.y (ht.1.1.2 ▸ hgt))
          (fun hle => Int.not_le.mpr ht.1.2 hle.2)
      rw [hfalse, Bool.false_or]
    · rw [ite_eq_right hskip]
      rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq,
        not_or, not_and] at hskip
      by_cases hin : (w.pt.y == v1.y && decide (w.pt.x < max v1.x v2.x)) = true
      · rw [ite_eq_left hin, ih hcons.2]
        rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
        rw [hin.1, beq_self_eq_true, decide_eq_true (Int.not_le.mp (hskip.2 hin.1)),
          decide_eq_true hin.2, Bool.and_true, Bool.and_true, Bool.and_true]
        cases w.hasEdges <;> rfl
      · rw [ite_eq_right hin]
        rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at hin
        have hwF : (w.hasEdges && (w.pt.y == v1.y) && decide (min v1.x v2.x < w.pt.x) &&
            decide (w.pt.x < max v1.x v2.x)) = false := by
          rw [Bool.eq_false_iff]; intro ht
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq, decide_eq_true_eq] at ht
          exact hin ht.1.1.2 ht.2
        have hwsF : ws.any (fun w' => w'.hasEdges && (w'.pt.y == v1.y) &&
            decide (min v1.x v2.x < w'.pt.x) && decide (w'.pt.x < max v1.x v2.x)) = false := by
          rw [List.any_eq_false]; intro w' hw' ht
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq, decide_eq_true_eq] at ht
          rcases hcons.1 w' hw' with hlt | hle
          · exact Int.not_lt.mpr (ht.1.1.2 ▸ Int.not_lt.mp hskip.1) hlt
          · exact Int.not_le.mpr (Int.lt_of_le_of_lt hle.2 ht.2)
              (Int.not_lt.mp (hin (hle.1.symm.trans ht.1.1.2)))
        rw [hwF, hwsF]; rfl

end

end LeanQbe.T.Examples.Clipper2.Proofs
