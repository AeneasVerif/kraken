/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.EngineSandwich
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepBaseMath
import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineSandwichMath:
  Machine-checked pure-rational geometric guarantees for Clipper2's integer-snapped
  `K`-pass sweep-line union (`EngineSandwich`):
  1. `ringWindQ_halfPlane_zero`: closed rational ring in any open half-plane has winding `0`.
  2. `winding_homotopy_invariant`: `L_∞ ≤ δ` vertex perturbation preserves winding at every
     query point `q` with squared clearance `> 2 δ²` from every original edge.
  3. `snapUnion1_erosion_dilation_sandwich`, `snapUnionK_erosion_dilation_sandwich`, and
     `snapUnionK_clipper64_constants`: exact `K`-pass erosion/dilation sandwich theorem
     (instantiated at `δ = 1/2, 3/2` and `K = 1, 8`).
  4. `snapUnionK_hausdorff_boundary_bound` & `snapUnion_untouched_edge_exact`: one-sided
     Hausdorff boundary inclusion (`L_∞ ≤ K δ`, `dist² ≤ 2 (K δ)²`) and zero-drift exactness.
  5. `snapRing_area_error_bound` & `snapSubdivRing_area_error_bound`: linear perimeter-weighted
     doubled area error bound.

  Zero `sorry`, zero `omega`, zero `grind`, `#print axioms <= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure-Rational Algebra, Distance, and Segment Micro-Helpers -/

private theorem r_pos_of_nn_ne {x : Rat} (h0 : 0 ≤ x) (hne : x ≠ 0) : 0 < x :=
  rat_lt_of_le_ne h0 hne.symm

private theorem r_mul_lt_right {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [Rat.lt_iff_sub_pos, ← rat_sub_mul]; exact Rat.mul_pos ((Rat.lt_iff_sub_pos a b).mp h) hc

private theorem r_lt_of_sq_lt_sq {a b : Rat} (hb : 0 ≤ b) (h : a * a < b * b) : a < b :=
  if hle : b ≤ a then absurd (rat_sq_le_sq hb hle) (Rat.not_le.mpr h) else Rat.not_le.mp hle

private theorem r_le_of_sq_le_sq {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hlt : b < a
  · exact absurd (rat_lt_of_le_of_lt (rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hb)
      (r_mul_lt_right hlt (rat_lt_of_le_of_lt hb hlt))) (Rat.not_lt.mpr h)
  · exact Rat.not_lt.mp hlt

private theorem r_sq_le_of_abs_le {x d : Rat} (h : ratAbs x ≤ d) : x * x ≤ d * d := by
  rw [← ratAbs_sq x]; exact rat_sq_le_sq (ratAbs_nonneg x) h

private theorem r_sq_add_zero_iff (a b : Rat) : a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => by rw [ha, hb]; simp [Rat.add_zero]⟩
  have ha0 : a * a = 0 := by
    by_cases ha : a * a = 0
    · exact ha
    · exact absurd h (rat_ne_zero_of_pos (rat_lt_of_lt_of_le
        (r_pos_of_nn_ne (rat_sq_nonneg a) ha) (rat_le_add_of_nonneg_right (rat_sq_nonneg b))))
  have hb0 : b * b = 0 := by rwa [ha0, Rat.zero_add] at h
  exact ⟨(rat_mul_eq_zero ha0).elim id id, (rat_mul_eq_zero hb0).elim id id⟩

private theorem r_sq_add_expand (u v : Rat) :
    (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm v u, rat_two_mul,
    Rat.add_assoc, ← Rat.add_assoc (u * v), ← Rat.add_assoc]

private theorem r_lagrange_id (ux uy vx vy : Rat) :
    (ux * vx + uy * vy) * (ux * vx + uy * vy) + (ux * vy - uy * vx) * (ux * vy - uy * vx) =
    (ux * ux + uy * uy) * (vx * vx + vy * vy) := by
  have h1 : (ux * vx + uy * vy) * (ux * vx + uy * vy) =
      ux * ux * (vx * vx) + 2 * (ux * vx * (uy * vy)) + uy * uy * (vy * vy) := by
    rw [r_sq_add_expand, rat_mul4 ux vx ux vx, rat_mul4 uy vy uy vy]
  have h2 : (ux * vy - uy * vx) * (ux * vy - uy * vx) =
      ux * ux * (vy * vy) - 2 * (ux * vx * (uy * vy)) + uy * uy * (vx * vx) := by
    rw [rat_sq_sub_expand, rat_mul4 ux vy ux vy, rat_mul4 uy vx uy vx]
    have hm : ux * vy * (uy * vx) = ux * vx * (uy * vy) := by
      rw [rat_mul4 ux vy uy vx, Rat.mul_comm vy vx, ← rat_mul4 ux vx uy vy]
    rw [hm]
  rw [h1, h2]
  have hcancel : ∀ a b c d e : Rat, (a + b + c) + (d - b + e) = (a + d) + (e + c) :=
    fun a b c d e => by
      rw [Rat.sub_eq_add_neg d b]
      have h0 : a + b + c + (d + -b + e) = (a + d) + (e + c) + (b + -b) := by
        simp only [Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
      rw [h0, Rat.add_neg_cancel, Rat.add_zero]
  rw [hcancel, ← Rat.mul_add, ← Rat.mul_add, ← Rat.add_mul]

private theorem r_cauchy_schwarz_sq (ux uy vx vy : Rat) :
    (ux * vx + uy * vy) * (ux * vx + uy * vy) ≤
    (ux * ux + uy * uy) * (vx * vx + vy * vy) := by
  rw [← r_lagrange_id ux uy vx vy]
  exact rat_le_add_of_nonneg_right (rat_sq_nonneg (ux * vy - uy * vx))

private theorem r_foldl_shift {α : Type} (f : α → Rat) (l : List α) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => exact (Rat.add_zero init).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x), Rat.zero_add, Rat.add_assoc]

private theorem r_foldl_cons {α : Type} (f : α → Rat) (x : α) (xs : List α) :
    (x :: xs).foldl (fun acc y => acc + f y) 0 =
    f x + xs.foldl (fun acc y => acc + f y) 0 := by
  simp only [List.foldl_cons, Rat.zero_add]; exact r_foldl_shift f xs (f x)

private theorem r_foldl_append {α : Type} (f : α → Rat) (l1 l2 : List α) :
    (l1 ++ l2).foldl (fun acc y => acc + f y) 0 =
    l1.foldl (fun acc y => acc + f y) 0 + l2.foldl (fun acc y => acc + f y) 0 := by
  rw [List.foldl_append]; exact r_foldl_shift f l2 _

private theorem r_foldl_nonneg {α : Type} (f : α → Rat) (l : List α)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ l.foldl (fun acc y => acc + f y) 0 := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [r_foldl_cons]
    exact rat_add_nonneg (hf x (List.mem_cons_self ..))
      (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem ptQDistSq_nonneg (a b : PtQ) : 0 ≤ ptQDistSq a b :=
  rat_add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)

private theorem ptQDistSq_symm (a b : PtQ) : ptQDistSq a b = ptQDistSq b a := by
  unfold ptQDistSq
  have h : ∀ u v : Rat, (u - v) * (u - v) = (v - u) * (v - u) := fun u v => by
    rw [← rat_neg_sub v u, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rw [h a.x b.x, h a.y b.y]

private theorem ptQDistSq_eq_zero_iff (a b : PtQ) : ptQDistSq a b = 0 ↔ a = b := by
  unfold ptQDistSq; rw [r_sq_add_zero_iff]
  refine ⟨fun ⟨hx, hy⟩ => ?_, fun h => by subst h; exact ⟨Rat.sub_self, Rat.sub_self⟩⟩
  have ex := rat_eq_of_sub_zero hx; have ey := rat_eq_of_sub_zero hy
  cases a; cases b; dsimp only at ex ey; subst ex ey; rfl

private theorem ptQWithinLinf_symm {a b : PtQ} {δ : Rat} (h : PtQWithinLinf a b δ) :
    PtQWithinLinf b a δ :=
  ⟨by rw [← rat_neg_sub b.x a.x, ratAbs_neg]; exact h.1,
   by rw [← rat_neg_sub b.y a.y, ratAbs_neg]; exact h.2⟩

private theorem ptQWithinLinf_trans {a b c : PtQ} {r1 r2 : Rat}
    (h1 : PtQWithinLinf a b r1) (h2 : PtQWithinLinf b c r2) :
    PtQWithinLinf a c (r1 + r2) :=
  ⟨Rat.le_trans (ratAbs_sub_le_tri c.x b.x a.x) (Rat.add_comm r1 r2 ▸ rat_add_le_add h2.1 h1.1),
   Rat.le_trans (ratAbs_sub_le_tri c.y b.y a.y) (Rat.add_comm r1 r2 ▸ rat_add_le_add h2.2 h1.2)⟩

private theorem ptQDistSq_le_two_sq_of_withinLinf {a b : PtQ} {δ : Rat}
    (h : PtQWithinLinf a b δ) : ptQDistSq a b ≤ 2 * δ * δ := by
  rw [ptQDistSq_symm]; unfold ptQDistSq
  have h2 : 2 * δ * δ = δ * δ + δ * δ := by rw [Rat.mul_assoc, rat_two_mul]
  exact h2.symm ▸ rat_add_le_add (r_sq_le_of_abs_le h.1) (r_sq_le_of_abs_le h.2)

private theorem ptQLinfDist_le_of_withinLinf {a b : PtQ} {δ : Rat}
    (h : PtQWithinLinf a b δ) : ptQLinfDist a b ≤ δ :=
  let hs := ptQWithinLinf_symm h; rat_max_le hs.1 hs.2

private theorem ptQDistSq_reverse_tri (q p' p : PtQ) {r1 r2 : Rat}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hp'p : ptQDistSq p' p ≤ 2 * r1 * r1)
    (hqp : 2 * (r1 + r2) * (r1 + r2) < ptQDistSq q p) :
    2 * r2 * r2 < ptQDistSq q p' := by
  by_cases hle : ptQDistSq q p' ≤ 2 * r2 * r2
  · exfalso
    let ax := q.x - p'.x; let ay := q.y - p'.y
    let bx := p'.x - p.x; let by_ := p'.y - p.y
    have hA : ax * ax + ay * ay ≤ 2 * r2 * r2 := hle
    have hB : bx * bx + by_ * by_ ≤ 2 * r1 * r1 := hp'p
    have hAB : (ax * ax + ay * ay) * (bx * bx + by_ * by_) ≤
        (2 * r1 * r2) * (2 * r1 * r2) := by
      have h1 := rat_mul_le_mul_of_nonneg_left hB (ptQDistSq_nonneg q p')
      have h2 := rat_mul_le_mul_of_nonneg_right hA
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hr1) hr1)
      have heq : (2 * r2 * r2) * (2 * r1 * r1) = (2 * r1 * r2) * (2 * r1 * r2) := by
        rw [rat_mul4 (2 * r2) r2 (2 * r1) r1, rat_mul4 2 r2 2 r1, Rat.mul_comm r2 r1,
          Rat.mul_assoc (2 * 2), ← rat_mul4 2 (r1 * r2) 2 (r1 * r2), ← Rat.mul_assoc 2 r1 r2]
      exact Rat.le_trans (Rat.le_trans h1 h2) (heq ▸ Rat.le_refl)
    have hdot : ax * bx + ay * by_ ≤ 2 * r1 * r2 :=
      r_le_of_sq_le_sq (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hr1) hr2)
        (Rat.le_trans (r_cauchy_schwarz_sq ax ay bx by_) hAB)
    have hexp : ptQDistSq q p =
        (ax * ax + ay * ay) + 2 * (ax * bx + ay * by_) + (bx * bx + by_ * by_) := by
      unfold ptQDistSq
      rw [← rat_sub_add_sub q.x p'.x p.x, ← rat_sub_add_sub q.y p'.y p.y,
        r_sq_add_expand ax bx, r_sq_add_expand ay by_, Rat.mul_add 2]
      simp only [Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
    have hsum : ptQDistSq q p ≤ 2 * (r1 + r2) * (r1 + r2) := by
      rw [hexp]
      have h1 := rat_add_le_add (rat_add_le_add hA
        (rat_mul_le_mul_of_nonneg_left hdot (by decide : (0 : Rat) ≤ 2))) hB
      have hrhs : 2 * r2 * r2 + 2 * (2 * r1 * r2) + 2 * r1 * r1 =
          2 * (r1 + r2) * (r1 + r2) := by
        rw [Rat.mul_assoc 2 (r1 + r2) (r1 + r2), r_sq_add_expand r1 r2,
          Rat.mul_add 2, Rat.mul_add 2, ← Rat.mul_assoc 2 r1 r1,
          ← Rat.mul_assoc 2 r2 r2, ← Rat.mul_assoc 2 r1 r2]
        simp only [Rat.add_assoc, Rat.add_comm]
      exact hrhs ▸ h1
    exact Rat.not_le.mpr hqp hsum
  · exact Rat.not_le.mp hle

private theorem ptQLerp_zero (a b : PtQ) : ptQLerp a b 0 = a := by
  unfold ptQLerp; cases a; simp [Rat.zero_mul, Rat.add_zero]

private theorem ptQLerp_one (a b : PtQ) : ptQLerp a b 1 = b := by
  unfold ptQLerp; cases b; simp [Rat.one_mul, rat_add_sub_cancel_left]

private theorem ptQLerp_comp (a b : PtQ) (t1 t2 u : Rat) :
    ptQLerp (ptQLerp a b t1) (ptQLerp a b t2) u = ptQLerp a b (t1 + u * (t2 - t1)) := by
  have hc : ∀ x y : Rat, (x + t1 * (y - x)) + u * ((x + t2 * (y - x)) - (x + t1 * (y - x))) =
      x + (t1 + u * (t2 - t1)) * (y - x) := fun x y => by
    rw [rat_add_sub_add_left, ← rat_sub_mul, Rat.add_mul, Rat.mul_assoc, Rat.add_assoc]
  unfold ptQLerp; dsimp only; rw [hc a.x b.x, hc a.y b.y]

private theorem onClosedSegQ_of_lerp_ends {a b a' b' : PtQ} {u : Rat}
    (ha' : OnClosedSegQ a' a b) (hb' : OnClosedSegQ b' a b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    OnClosedSegQ (ptQLerp a' b' u) a b := by
  rcases ha' with ⟨t1, h10, h11, rfl⟩; rcases hb' with ⟨t2, h20, h21, rfl⟩
  have hb := rat_lerp_bounds t1 t2 u hu0 hu1
  have hmin : 0 ≤ min t1 t2 := by
    change 0 ≤ if t1 ≤ t2 then t1 else t2
    exact if h : t1 ≤ t2 then ite_eq_left h ▸ h10 else ite_eq_right h ▸ h20
  exact ⟨t1 + u * (t2 - t1), Rat.le_trans hmin hb.1, Rat.le_trans hb.2 (rat_max_le h11 h21),
    ptQLerp_comp a b t1 t2 u⟩

private theorem ptQWithinLinf_lerp {a b a' b' : PtQ} {t δ : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : PtQWithinLinf a a' δ) (hb : PtQWithinLinf b b' δ) :
    PtQWithinLinf (ptQLerp a b t) (ptQLerp a' b' t) δ := by
  have h1t : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
  have hc : ∀ x y x' y' : Rat, ratAbs (x' - x) ≤ δ → ratAbs (y' - y) ≤ δ →
      ratAbs ((x' + t * (y' - x')) - (x + t * (y - x))) ≤ δ := fun x y x' y' hx hy => by
    have hid : (x' + t * (y' - x')) - (x + t * (y - x)) =
        (1 - t) * (x' - x) + t * (y' - y) := by
      rw [rat_sub_mul 1 t, Rat.one_mul, rat_mul_sub t y' x', rat_mul_sub t y x,
        rat_mul_sub t x' x, rat_mul_sub t y' y]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
    rw [hid]
    have htri := ratAbs_add_le ((1 - t) * (x' - x)) (t * (y' - y))
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg h1t, ratAbs_of_nonneg ht0] at htri
    have hsum := rat_add_le_add (rat_mul_le_mul_of_nonneg_left hx h1t)
      (rat_mul_le_mul_of_nonneg_left hy ht0)
    rw [← Rat.add_mul, rat_sub_add_cancel, Rat.one_mul] at hsum
    exact Rat.le_trans htri hsum
  exact ⟨hc a.x b.x a'.x b'.x ha.1 hb.1, hc a.y b.y a'.y b'.y ha.2 hb.2⟩

private theorem onClosedSegQ_of_ptOnClosedSegQ {q a b : PtQ}
    (h : ptOnClosedSegQ q a b = true) : OnClosedSegQ q a b := by
  rcases q with ⟨qx, qy⟩
  unfold ptOnClosedSegQ at h; simp only [decide_eq_true_eq] at h
  rcases h with ⟨hcr, hxlo, hxhi, hylo, hyhi⟩
  by_cases hy : a.y ≠ b.y
  · have tp := rat_param_01 a.y b.y qy hy hylo hyhi
    have hdy := r_sub_ne_zero hy.symm
    refine ⟨(qy - a.y) / (b.y - a.y), tp.1, tp.2, ?_⟩
    unfold ptQLerp; congr 1
    · have hmul : (qx - a.x) * (b.y - a.y) = (qy - a.y) * (b.x - a.x) := by
        unfold crossPtQ at hcr; dsimp only at hcr
        have he := rat_eq_of_sub_zero hcr
        rw [Rat.mul_comm (b.x - a.x), Rat.mul_comm (b.y - a.y)] at he; exact he.symm
      have hdiv : qx - a.x = (qy - a.y) / (b.y - a.y) * (b.x - a.x) := by
        rw [← rat_mul_div_cancel_right hdy (a := qx - a.x), hmul,
          Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (b.x - a.x), ← Rat.mul_assoc]
      rw [← hdiv, rat_add_sub_cancel_left]
    · rw [rat_div_mul_cancel hdy, rat_add_sub_cancel_left]
  · have hyEq : a.y = b.y := Classical.byContradiction hy
    have hqy : qy = a.y := Rat.le_antisymm
      (by rwa [← hyEq, rat_max_eq_left Rat.le_refl] at hyhi)
      (by rwa [← hyEq, rat_min_eq_left Rat.le_refl] at hylo)
    by_cases hx : a.x ≠ b.x
    · have tp := rat_param_01 a.x b.x qx hx hxlo hxhi
      refine ⟨(qx - a.x) / (b.x - a.x), tp.1, tp.2, ?_⟩
      unfold ptQLerp; congr 1
      · rw [rat_div_mul_cancel (r_sub_ne_zero hx.symm), rat_add_sub_cancel_left]
      · rw [← hyEq, Rat.sub_self, Rat.mul_zero, Rat.add_zero, hqy]
    · have hxEq : a.x = b.x := Classical.byContradiction hx
      have hqx : qx = a.x := Rat.le_antisymm
        (by rwa [← hxEq, rat_max_eq_left Rat.le_refl] at hxhi)
        (by rwa [← hxEq, rat_min_eq_left Rat.le_refl] at hxlo)
      refine ⟨0, Rat.le_refl, by decide, ?_⟩
      rw [ptQLerp_zero]; cases a; dsimp only at hqx hqy; subst hqx hqy; rfl

/-! ## 1. Half-Plane Winding Vanishing (`ringWindQ_halfPlane_zero`) -/

private theorem edgeWindQ_rev (a b q : PtQ) : edgeWindQ b a q = -edgeWindQ a b q := by
  by_cases ha : a.y ≤ q.y <;> by_cases hb : b.y ≤ q.y
  · rw [(edgeWindQ_xAt a b q).2.2 (Or.inl ⟨ha, hb⟩),
      (edgeWindQ_xAt b a q).2.2 (Or.inl ⟨hb, ha⟩)]; rfl
  · have hqb := Rat.not_le.mp hb
    have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt ha (h ▸ hqb))
    rw [(edgeWindQ_xAt a b q).1 ha hqb, (edgeWindQ_xAt b a q).2.1 ha hqb, xAtYQ_symm hnh]
    by_cases hx : xAtYQ a b q.y < q.x <;> simp [hx]
  · have hqa := Rat.not_le.mp ha
    have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hb (h ▸ hqa))
    rw [(edgeWindQ_xAt a b q).2.1 hb hqa, (edgeWindQ_xAt b a q).1 hb hqa, xAtYQ_symm hnh]
    by_cases hx : xAtYQ a b q.y < q.x <;> simp [hx]
  · rw [(edgeWindQ_xAt a b q).2.2 (Or.inr ⟨Rat.not_le.mp ha, Rat.not_le.mp hb⟩),
      (edgeWindQ_xAt b a q).2.2 (Or.inr ⟨Rat.not_le.mp hb, Rat.not_le.mp ha⟩)]; rfl

private theorem ringToEdgesAuxQ_verts_mem (first prev : PtQ) (rest : List PtQ) :
    ∀ e ∈ ringToEdgesAuxQ first prev rest,
      e.a ∈ first :: prev :: rest ∧ e.b ∈ first :: prev :: rest := by
  induction rest generalizing prev with
  | nil =>
    intro e he; simp only [ringToEdgesAuxQ, List.mem_singleton] at he; subst he
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩
  | cons next tl ih =>
    intro e he; simp only [ringToEdgesAuxQ, List.mem_cons] at he
    rcases he with rfl | hm
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · have ⟨ha, hb⟩ := ih next e hm
      have lift : ∀ v, v ∈ first :: next :: tl → v ∈ first :: prev :: next :: tl := fun v hv =>
        (List.mem_cons.mp hv).elim (fun h => h ▸ List.mem_cons_self ..)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      exact ⟨lift e.a ha, lift e.b hb⟩

private theorem ringToEdgesQ_verts_mem (ring : List PtQ) :
    ∀ e ∈ ringToEdgesQ ring, e.a ∈ ring ∧ e.b ∈ ring := by
  cases ring with
  | nil => intro _ h; exact nomatch h
  | cons v0 rest =>
    cases rest with
    | nil => intro _ h; exact nomatch h
    | cons v1 tl =>
      intro e he; simp only [ringToEdgesQ, List.mem_cons] at he
      rcases he with rfl | hm
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · exact ringToEdgesAuxQ_verts_mem v0 v1 tl e hm

private theorem ringToEdgesAuxQ_telescope (f : PtQ → Int) (first prev : PtQ) (rest : List PtQ) :
    (ringToEdgesAuxQ first prev rest).foldl (fun acc (e : DirectedEdgeQ) => acc + (f e.b - f e.a))
      0 = f first - f prev := by
  induction rest generalizing prev with
  | nil => simp [ringToEdgesAuxQ]
  | cons next tl ih =>
    simp only [ringToEdgesAuxQ, List.foldl_cons, Int.zero_add]
    rw [foldl_int_shift (fun (e : DirectedEdgeQ) => f e.b - f e.a), ih next, Int.add_comm,
      i_sub_add_sub]

private theorem ringToEdgesQ_telescope (f : PtQ → Int) (ring : List PtQ) :
    (ringToEdgesQ ring).foldl (fun acc (e : DirectedEdgeQ) => acc + (f e.b - f e.a)) 0 = 0 := by
  cases ring with
  | nil => rfl
  | cons v0 rest =>
    cases rest with
    | nil => rfl
    | cons v1 tl =>
      simp only [ringToEdgesQ, List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift (fun (e : DirectedEdgeQ) => f e.b - f e.a),
        ringToEdgesAuxQ_telescope f v0 v1 tl, Int.add_comm, i_sub_add_sub, Int.sub_self]

private theorem halfPlane_xAtYQ_dot_neg {a b q : PtQ} {nx ny : Rat}
    (ha : (a.x - q.x) * nx + (a.y - q.y) * ny < 0)
    (hb : (b.x - q.x) * nx + (b.y - q.y) * ny < 0)
    (hcross : (a.y ≤ q.y ∧ q.y < b.y) ∨ (b.y ≤ q.y ∧ q.y < a.y)) :
    (xAtYQ a b q.y - q.x) * nx < 0 := by
  have hspan : ∀ u v : PtQ,
      (u.x - q.x) * nx + (u.y - q.y) * ny < 0 → (v.x - q.x) * nx + (v.y - q.y) * ny < 0 →
      u.y ≤ q.y → q.y < v.y → (xAtYQ u v q.y - q.x) * nx < 0 := fun u v hu hv h1 h2 => by
    have hdy := (Rat.lt_iff_sub_pos u.y v.y).mp (rat_lt_of_le_of_lt h1 h2)
    have hne := rat_ne_zero_of_pos hdy
    let t := (q.y - u.y) / (v.y - u.y)
    have ht0 : 0 ≤ t := rat_div_nonneg_rat ((Rat.le_iff_sub_nonneg u.y q.y).mp h1) hdy
    have h1t : 0 < 1 - t := by
      dsimp only [t]; rw [rat_one_sub_div hne, rat_sub_sub_cancel]
      exact rat_div_pos_rat ((Rat.lt_iff_sub_pos q.y v.y).mp h2) hdy
    have hcvx : ∀ x y z : Rat, (1 - t) * (x - z) + t * (y - z) = (x - z) + t * (y - x) :=
      fun x y z => by
        rw [rat_sub_mul 1, Rat.one_mul, rat_mul_sub t x z, rat_mul_sub t y z, rat_mul_sub t y x]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        have h0 : x + -z + (-(t * x) + t * z) + (t * y + -(t * z)) =
            x + -z + (t * y + -(t * x)) + (t * z + -(t * z)) := by
          simp only [Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
        rw [h0, Rat.add_neg_cancel, Rat.add_zero]
    have hpx : xAtYQ u v q.y - q.x = (1 - t) * (u.x - q.x) + t * (v.x - q.x) := by
      rw [hcvx u.x v.x q.x]; unfold xAtYQ; dsimp only [t]
      rw [Rat.div_def (q.y - u.y), Rat.div_def ((q.y - u.y) * (v.x - u.x)),
        Rat.mul_assoc (q.y - u.y) (v.x - u.x), Rat.mul_comm (v.x - u.x),
        ← Rat.mul_assoc (q.y - u.y), ← Rat.div_def (q.y - u.y)]
      simp only [Rat.sub_eq_add_neg, Rat.add_assoc]; rw [Rat.add_comm _ (-q.x)]
    have hpy : (1 - t) * (u.y - q.y) + t * (v.y - q.y) = 0 := by
      rw [hcvx u.y v.y q.y]; dsimp only [t]
      rw [rat_div_mul_cancel hne, ← rat_neg_sub q.y u.y, rat_neg_add_self]
    have hcomb : (xAtYQ u v q.y - q.x) * nx =
        (1 - t) * ((u.x - q.x) * nx + (u.y - q.y) * ny) +
        t * ((v.x - q.x) * nx + (v.y - q.y) * ny) := by
      have hz : ((1 - t) * (u.y - q.y) + t * (v.y - q.y)) * ny = 0 := by rw [hpy, Rat.zero_mul]
      rw [hpx, Rat.add_mul, ← Rat.add_zero (_ + _), ← hz, Rat.add_mul,
        Rat.mul_add (1 - t), Rat.mul_add t, Rat.mul_assoc (1 - t), Rat.mul_assoc (1 - t),
        Rat.mul_assoc t, Rat.mul_assoc t]
      simp only [Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
    rw [hcomb]
    have hterm1 : (1 - t) * ((u.x - q.x) * nx + (u.y - q.y) * ny) < 0 := by
      have hp := Rat.mul_pos h1t (rat_neg_pos_of_neg hu)
      rw [Rat.mul_neg] at hp; have hn := rat_neg_of_pos hp; rwa [Rat.neg_neg] at hn
    have hterm2 : t * ((v.x - q.x) * nx + (v.y - q.y) * ny) ≤ 0 := by
      have hnn := Rat.mul_nonneg ht0 (Rat.le_of_lt (rat_neg_pos_of_neg hv))
      rw [Rat.mul_neg] at hnn; have hn := rat_neg_nonpos_of_nonneg hnn; rwa [Rat.neg_neg] at hn
    simpa only [Rat.add_zero] using rat_add_lt_of_lt_of_le hterm1 hterm2
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hspan a b ha hb h1 h2
  · have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt h1 (h ▸ h2))
    rw [← xAtYQ_symm hnh]; exact hspan b a hb ha h1 h2

/--
  HEADLINE THEOREM 1 (`ringWindQ_halfPlane_zero`):
  If every vertex `v` of a closed rational ring `ring` lies strictly in one open half-plane
  `{v | (v.x - q.x) * nx + (v.y - q.y) * ny < 0}`, then the ring's exact winding number around
  `q` is `0`.
-/
public theorem ringWindQ_halfPlane_zero (ring : List PtQ) (q : PtQ) (nx ny : Rat)
    (hhp : ∀ v ∈ ring, (v.x - q.x) * nx + (v.y - q.y) * ny < 0) :
    totalWindingEdgesQ (ringToEdgesQ ring) q = 0 := by
  have hall_zero : ∀ l : List DirectedEdgeQ,
      (∀ e ∈ l, edgeWindQ e.a e.b q = 0) → totalWindingEdgesQ l q = 0 := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons e rest ih =>
      intro h; rw [totalWindingEdgesQ_cons, h e (List.mem_cons_self ..), Int.zero_add]
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  by_cases hnx0 : nx = 0
  · subst hnx0; apply hall_zero; intro e he
    have ⟨ha, hb⟩ := ringToEdgesQ_verts_mem ring e he
    have hha := hhp e.a ha; have hhb := hhp e.b hb
    simp only [Rat.mul_zero, Rat.zero_add] at hha hhb
    by_cases hnyP : 0 < ny
    · have hle : ∀ y : Rat, (y - q.y) * ny < 0 → y ≤ q.y := fun y hy =>
        if h : q.y < y then absurd (Rat.mul_pos ((Rat.lt_iff_sub_pos q.y y).mp h) hnyP)
          (Rat.not_lt.mpr (Rat.le_of_lt hy))
        else Rat.not_lt.mp h
      exact (edgeWindQ_xAt e.a e.b q).2.2 (Or.inl ⟨hle _ hha, hle _ hhb⟩)
    · by_cases hnyN : ny < 0
      · have hgt : ∀ y : Rat, (y - q.y) * ny < 0 → q.y < y := fun y hy =>
          if h : y ≤ q.y then by
            have hnn : 0 ≤ (q.y - y) * (-ny) :=
              Rat.mul_nonneg ((Rat.le_iff_sub_nonneg y q.y).mp h)
                (Rat.le_of_lt (rat_neg_pos_of_neg hnyN))
            rw [← rat_neg_sub y q.y, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hnn
            exact absurd hy (Rat.not_lt.mpr hnn)
          else Rat.not_le.mp h
        exact (edgeWindQ_xAt e.a e.b q).2.2 (Or.inr ⟨hgt _ hha, hgt _ hhb⟩)
      · have hny0 : ny = 0 := Rat.le_antisymm (Rat.not_lt.mp hnyP) (Rat.not_lt.mp hnyN)
        subst hny0; simp at hha
  · by_cases hnxP : 0 < nx
    · let f : PtQ → Int := fun v => if q.y < v.y then 1 else 0
      have hedge : ∀ e ∈ ringToEdgesQ ring, edgeWindQ e.a e.b q = f e.b - f e.a := fun e he => by
        have ⟨ha, hb⟩ := ringToEdgesQ_verts_mem ring e he
        have hlt_x : ∀ hc : (e.a.y ≤ q.y ∧ q.y < e.b.y) ∨ (e.b.y ≤ q.y ∧ q.y < e.a.y),
            xAtYQ e.a e.b q.y < q.x := fun hc => by
          have hd := halfPlane_xAtYQ_dot_neg (hhp e.a ha) (hhp e.b hb) hc
          exact if hge : q.x ≤ xAtYQ e.a e.b q.y then absurd hd (Rat.not_lt.mpr
            (Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hge) (Rat.le_of_lt hnxP)))
            else Rat.not_le.mp hge
        by_cases hay : e.a.y ≤ q.y <;> by_cases hby : e.b.y ≤ q.y
        · rw [(edgeWindQ_xAt e.a e.b q).2.2 (Or.inl ⟨hay, hby⟩)]
          simp [f, Rat.not_lt.mpr hay, Rat.not_lt.mpr hby]
        · have hqb := Rat.not_le.mp hby
          rw [(edgeWindQ_xAt e.a e.b q).1 hay hqb, ite_eq_left (hlt_x (Or.inl ⟨hay, hqb⟩))]
          simp [f, Rat.not_lt.mpr hay, hqb]
        · have hqa := Rat.not_le.mp hay
          rw [(edgeWindQ_xAt e.a e.b q).2.1 hby hqa, ite_eq_left (hlt_x (Or.inr ⟨hby, hqa⟩))]
          simp [f, Rat.not_lt.mpr hby, hqa]
        · have hqa := Rat.not_le.mp hay; have hqb := Rat.not_le.mp hby
          rw [(edgeWindQ_xAt e.a e.b q).2.2 (Or.inr ⟨hqa, hqb⟩)]; simp [f, hqa, hqb]
      have hsum : ∀ l : List DirectedEdgeQ, (∀ e ∈ l, edgeWindQ e.a e.b q = f e.b - f e.a) →
          totalWindingEdgesQ l q = l.foldl (fun acc (e : DirectedEdgeQ) => acc + (f e.b - f e.a))
            0 := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons e rest ih =>
          intro h; rw [totalWindingEdgesQ_cons, h e (List.mem_cons_self ..),
            ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
          simp only [List.foldl_cons, Int.zero_add]
          rw [foldl_int_shift (fun (x : DirectedEdgeQ) => f x.b - f x.a) rest (f e.b - f e.a)]
      rw [hsum (ringToEdgesQ ring) hedge, ringToEdgesQ_telescope f ring]
    · have hnxN : nx < 0 := rat_lt_of_le_ne (Rat.not_lt.mp hnxP) hnx0
      apply hall_zero; intro e he
      have ⟨ha, hb⟩ := ringToEdgesQ_verts_mem ring e he
      have hnot_lt_x : ∀ hc : (e.a.y ≤ q.y ∧ q.y < e.b.y) ∨ (e.b.y ≤ q.y ∧ q.y < e.a.y),
          ¬(xAtYQ e.a e.b q.y < q.x) := fun hc hlt => by
        have hd := halfPlane_xAtYQ_dot_neg (hhp e.a ha) (hhp e.b hb) hc
        have hpos : 0 < (q.x - xAtYQ e.a e.b q.y) * (-nx) :=
          Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp hlt) (rat_neg_pos_of_neg hnxN)
        rw [← rat_neg_sub (xAtYQ e.a e.b q.y) q.x, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hpos
        exact Rat.lt_irrefl (rat_lt_trans hpos hd)
      by_cases hay : e.a.y ≤ q.y <;> by_cases hby : e.b.y ≤ q.y
      · exact (edgeWindQ_xAt e.a e.b q).2.2 (Or.inl ⟨hay, hby⟩)
      · have hqb := Rat.not_le.mp hby
        rw [(edgeWindQ_xAt e.a e.b q).1 hay hqb, ite_eq_right (hnot_lt_x (Or.inl ⟨hay, hqb⟩))]
      · have hqa := Rat.not_le.mp hay
        rw [(edgeWindQ_xAt e.a e.b q).2.1 hby hqa, ite_eq_right (hnot_lt_x (Or.inr ⟨hby, hqa⟩))]
      · exact (edgeWindQ_xAt e.a e.b q).2.2 (Or.inr ⟨Rat.not_le.mp hay, Rat.not_le.mp hby⟩)

/-! ## 2. Winding Homotopy Invariance (`winding_homotopy_invariant`) -/

private def closestParamQ (q a b : PtQ) : Rat :=
  let dx := b.x - a.x; let dy := b.y - a.y; let lenSq := dx * dx + dy * dy
  if lenSq == 0 then 0
  else
    let raw := ((q.x - a.x) * dx + (q.y - a.y) * dy) / lenSq
    if raw ≤ 0 then 0 else if 1 ≤ raw then 1 else raw

private theorem closestParamQ_spec (q a b : PtQ) :
    let t := closestParamQ q a b; let p := ptQLerp a b t
    0 ≤ t ∧ t ≤ 1 ∧
    (a.x - p.x) * (q.x - p.x) + (a.y - p.y) * (q.y - p.y) ≤ 0 ∧
    (b.x - p.x) * (q.x - p.x) + (b.y - p.y) * (q.y - p.y) ≤ 0 := by
  dsimp only
  let dx := b.x - a.x; let dy := b.y - a.y; let lenSq := dx * dx + dy * dy
  have hdot_id : ∀ s : Rat, (dx * (q.x - (a.x + s * dx)) + dy * (q.y - (a.y + s * dy))) =
      ((q.x - a.x) * dx + (q.y - a.y) * dy) - s * lenSq := fun s => by
    dsimp only [lenSq]
    have hs : ∀ u v d : Rat, d * (u - (v + s * d)) = (u - v) * d - s * (d * d) := fun u v d => by
      rw [Rat.sub_eq_add_neg u, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg u v,
        Rat.mul_add, Rat.mul_comm d (u - v), Rat.mul_neg, ← Rat.sub_eq_add_neg,
        rat_mul_left_comm d s d]
    rw [hs q.x a.x dx, hs q.y a.y dy, Rat.mul_add s]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm]
  by_cases hl0 : lenSq = 0
  · have ht : closestParamQ q a b = 0 := by
      unfold closestParamQ; exact ite_eq_left (beq_iff_eq.mpr hl0)
    rw [ht, ptQLerp_zero]
    have ⟨hdx0, hdy0⟩ := (r_sq_add_zero_iff dx dy).mp hl0
    have hax : a.x = b.x := (rat_eq_of_sub_zero hdx0).symm
    have hay : a.y = b.y := (rat_eq_of_sub_zero hdy0).symm
    rw [hax, hay]; simp only [Rat.sub_self, Rat.zero_mul, Rat.add_zero]
    exact ⟨Rat.le_refl, by decide, Rat.le_refl, Rat.le_refl⟩
  · have hlP : 0 < lenSq := r_pos_of_nn_ne (rat_add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)) hl0
    let num := (q.x - a.x) * dx + (q.y - a.y) * dy; let raw := num / lenSq
    have hbase : closestParamQ q a b = if raw ≤ 0 then 0 else if 1 ≤ raw then 1 else raw := by
      unfold closestParamQ; exact ite_eq_right (fun h => hl0 (beq_iff_eq.mp h))
    by_cases hr0 : raw ≤ 0
    · have ht : closestParamQ q a b = 0 := hbase.trans (ite_eq_left hr0)
      rw [ht, ptQLerp_zero]
      have hnum : num ≤ 0 := by
        have h1 := rat_mul_le_mul_of_nonneg_right hr0 (Rat.le_of_lt hlP)
        rwa [rat_div_mul_cancel hl0, Rat.zero_mul] at h1
      refine ⟨Rat.le_refl, by decide, ?_, ?_⟩
      · simp only [Rat.sub_self, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
      · rw [Rat.mul_comm (b.x - a.x), Rat.mul_comm (b.y - a.y)]; exact hnum
    · by_cases hr1 : 1 ≤ raw
      · have ht : closestParamQ q a b = 1 :=
          hbase.trans ((ite_eq_right hr0).trans (ite_eq_left hr1))
        rw [ht, ptQLerp_one]
        have hge : lenSq ≤ num := by
          have h1 := rat_mul_le_mul_of_nonneg_right hr1 (Rat.le_of_lt hlP)
          rwa [rat_div_mul_cancel hl0, Rat.one_mul] at h1
        have haDot : (a.x - b.x) * (q.x - b.x) + (a.y - b.y) * (q.y - b.y) = lenSq - num := by
          have hd := hdot_id 1; simp only [Rat.one_mul] at hd
          rw [rat_add_sub_cancel_left, rat_add_sub_cancel_left] at hd
          have hneg := congrArg (- ·) hd
          rwa [rat_neg_sub, Rat.neg_add, ← Rat.neg_mul, ← Rat.neg_mul,
            rat_neg_sub b.x a.x, rat_neg_sub b.y a.y] at hneg
        refine ⟨by decide, Rat.le_refl, ?_, ?_⟩
        · rw [haDot]; have hn := rat_neg_nonpos_of_nonneg ((Rat.le_iff_sub_nonneg lenSq num).mp hge)
          rwa [rat_neg_sub] at hn
        · simp only [Rat.sub_self, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
      · have ht : closestParamQ q a b = raw :=
          hbase.trans ((ite_eq_right hr0).trans (ite_eq_right hr1))
        rw [ht]
        have horth : dx * (q.x - (a.x + raw * dx)) + dy * (q.y - (a.y + raw * dy)) = 0 := by
          rw [hdot_id raw]; dsimp only [raw]; rw [rat_div_mul_cancel hl0, Rat.sub_self]
        have haDot : (a.x - (a.x + raw * dx)) * (q.x - (a.x + raw * dx)) +
            (a.y - (a.y + raw * dy)) * (q.y - (a.y + raw * dy)) = 0 := by
          have hs : ∀ u v : Rat, u - (u + v) = -v := fun u v => by
            rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hs, hs, Rat.neg_mul, Rat.neg_mul, Rat.mul_assoc, Rat.mul_assoc,
            ← Rat.neg_add, ← Rat.mul_add, horth, Rat.mul_zero, Rat.neg_zero]
        have hbDot : (b.x - (a.x + raw * dx)) * (q.x - (a.x + raw * dx)) +
            (b.y - (a.y + raw * dy)) * (q.y - (a.y + raw * dy)) = 0 := by
          have hs : ∀ u v : Rat, v - (u + raw * (v - u)) = (1 - raw) * (v - u) := fun u v => by
            rw [rat_sub_mul 1, Rat.one_mul, Rat.sub_eq_add_neg v, Rat.neg_add, ← Rat.add_assoc,
              ← Rat.sub_eq_add_neg v u, ← Rat.sub_eq_add_neg]
          rw [hs a.x b.x, hs a.y b.y, Rat.mul_assoc, Rat.mul_assoc,
            ← Rat.mul_add, horth, Rat.mul_zero]
        exact ⟨Rat.le_of_lt (Rat.not_le.mp hr0), Rat.le_of_lt (Rat.not_le.mp hr1),
          haDot ▸ Rat.le_refl, hbDot ▸ Rat.le_refl⟩

private theorem quadWindQ_zero_of_clearance {a b a' b' q : PtQ} {δ : Rat}
    (hδ : 0 ≤ δ) (ha : PtQWithinLinf a a' δ) (hb : PtQWithinLinf b b' δ)
    (hclr : PtQDistSqGtSeg q a b (2 * δ * δ)) :
    edgeWindQ a b q - edgeWindQ a' b' q = edgeWindQ a a' q - edgeWindQ b b' q := by
  let t := closestParamQ q a b; let p := ptQLerp a b t
  have ⟨ht0, ht1, hoptA, hoptB⟩ := closestParamQ_spec q a b
  let nx := q.x - p.x; let ny := q.y - p.y; let dSq := ptQDistSq q p
  have hdSq : 2 * δ * δ < dSq := hclr t ht0 ht1
  have hdSq_pos : 0 < dSq :=
    rat_lt_of_le_of_lt (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hδ) hδ) hdSq
  have hbase : ∀ v : PtQ, (v.x - p.x) * nx + (v.y - p.y) * ny ≤ 0 →
      (v.x - q.x) * nx + (v.y - q.y) * ny ≤ -dSq := fun v hopt => by
    have hsplit : (v.x - q.x) * nx + (v.y - q.y) * ny =
        ((v.x - p.x) * nx + (v.y - p.y) * ny) - dSq := by
      have h1 : (v.x - q.x) * nx = (v.x - p.x) * nx - nx * nx := by
        rw [← rat_sub_sub_cancel v.x q.x p.x, rat_sub_mul]
      have h2 : (v.y - q.y) * ny = (v.y - p.y) * ny - ny * ny := by
        rw [← rat_sub_sub_cancel v.y q.y p.y, rat_sub_mul]
      rw [h1, h2]; dsimp only [dSq, ptQDistSq, nx, ny]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm]
    rw [hsplit]
    have h1 := (Rat.add_le_add_right (c := -dSq)).mpr hopt
    rwa [Rat.zero_add, ← Rat.sub_eq_add_neg] at h1
  have hshift : ∀ v v' : PtQ, PtQWithinLinf v v' δ →
      (v.x - q.x) * nx + (v.y - q.y) * ny ≤ -dSq →
      (v'.x - q.x) * nx + (v'.y - q.y) * ny < 0 := fun v v' hv hvb => by
    let ux := v'.x - v.x; let uy := v'.y - v.y
    have huSq : ux * ux + uy * uy < dSq :=
      rat_lt_of_le_of_lt (ptQDistSq_le_two_sq_of_withinLinf (ptQWithinLinf_symm hv)) hdSq
    have hdot_lt : ux * nx + uy * ny < dSq := r_lt_of_sq_lt_sq (Rat.le_of_lt hdSq_pos)
      (rat_lt_of_le_of_lt (r_cauchy_schwarz_sq ux uy nx ny) (r_mul_lt_right huSq hdSq_pos))
    have hsplit : (v'.x - q.x) * nx + (v'.y - q.y) * ny =
        (ux * nx + uy * ny) + ((v.x - q.x) * nx + (v.y - q.y) * ny) := by
      dsimp only [ux, uy]
      rw [← rat_sub_add_sub v'.x v.x q.x, ← rat_sub_add_sub v'.y v.y q.y, Rat.add_mul, Rat.add_mul]
      simp only [Rat.add_assoc, Rat.add_left_comm]
    rw [hsplit]; have hsum := rat_add_lt_of_lt_of_le hdot_lt hvb; rwa [Rat.add_neg_cancel] at hsum
  have hba := hbase a hoptA; have hbb := hbase b hoptB; have hnegD := rat_neg_of_pos hdSq_pos
  have hquad := ringWindQ_halfPlane_zero [a, b, b', a'] q nx ny fun v hv =>
    (List.mem_cons.mp hv).elim (fun h => h ▸ rat_lt_of_le_of_lt hba hnegD) fun hv =>
    (List.mem_cons.mp hv).elim (fun h => h ▸ rat_lt_of_le_of_lt hbb hnegD) fun hv =>
    (List.mem_cons.mp hv).elim (fun h => h ▸ hshift b b' hb hbb) fun hv =>
      (List.mem_singleton.mp hv) ▸ hshift a a' ha hba
  have hq4 : totalWindingEdgesQ (ringToEdgesQ [a, b, b', a']) q =
      edgeWindQ a b q + (edgeWindQ b b' q + (edgeWindQ b' a' q + edgeWindQ a' a q)) := by
    simp only [ringToEdgesQ, ringToEdgesAuxQ, totalWindingEdgesQ_cons]
    exact congrArg (fun x => edgeWindQ a b q + (edgeWindQ b b' q + (edgeWindQ b' a' q + x)))
      (Int.add_zero _)
  rw [hq4, edgeWindQ_rev a' b' q, edgeWindQ_rev a a' q] at hquad
  have hzero : (edgeWindQ a b q - edgeWindQ a' b' q) -
      (edgeWindQ a a' q - edgeWindQ b b' q) = 0 := by
    rw [← hquad]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_comm]
    congr 1
    rw [Int.add_comm (-edgeWindQ a a' q), Int.add_comm (-edgeWindQ a' b' q) (edgeWindQ b b' q),
      Int.add_assoc, Int.add_comm (-edgeWindQ a' b' q) (-edgeWindQ a a' q)]
  exact i_eq_of_sub_eq_zero hzero

private theorem winding_homotopy_aux {δ : Rat} (hδ : 0 ≤ δ) (q : PtQ)
    (first first' prev prev' : PtQ) (rest rest' : List PtQ)
    (hfirst : PtQWithinLinf first first' δ) (hprev : PtQWithinLinf prev prev' δ)
    (hrest : RingWithinLinfQ δ rest rest')
    (hclr : ∀ e ∈ ringToEdgesAuxQ first prev rest, PtQDistSqGtSeg q e.a e.b (2 * δ * δ)) :
    totalWindingEdgesQ (ringToEdgesAuxQ first prev rest) q -
    totalWindingEdgesQ (ringToEdgesAuxQ first' prev' rest') q =
    edgeWindQ prev prev' q - edgeWindQ first first' q := by
  induction hrest generalizing prev prev' with
  | nil =>
    simp only [ringToEdgesAuxQ, totalWindingEdgesQ_cons]
    have h0 : totalWindingEdgesQ [] q = 0 := rfl; rw [h0, Int.add_zero, Int.add_zero]
    exact quadWindQ_zero_of_clearance hδ hprev hfirst
      (hclr ⟨prev, first⟩ (by simp [ringToEdgesAuxQ]))
  | cons next next' tl tl' hnext _ ih =>
    simp only [ringToEdgesAuxQ, totalWindingEdgesQ_cons]
    have hhead := quadWindQ_zero_of_clearance hδ hprev hnext
      (hclr ⟨prev, next⟩ (by simp [ringToEdgesAuxQ]))
    have htail := ih next next' hnext fun e he => hclr e (by simp [ringToEdgesAuxQ, he])
    have hsplit : ∀ x1 x2 y1 y2 : Int, (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) :=
      fun x1 x2 y1 y2 => by
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]
    rw [hsplit, hhead, htail, i_sub_add_sub]

private theorem winding_homotopy_ringWithinLinf {ring ring' : List PtQ} {δ : Rat} {q : PtQ}
    (hδ : 0 ≤ δ) (hpert : RingWithinLinfQ δ ring ring')
    (hclr : ∀ e ∈ ringToEdgesQ ring, PtQDistSqGtSeg q e.a e.b (2 * δ * δ)) :
    totalWindingEdgesQ (ringToEdgesQ ring') q = totalWindingEdgesQ (ringToEdgesQ ring) q := by
  cases hpert with
  | nil => rfl
  | cons v0 v0' rest rest' hv0 hrest =>
    cases hrest with
    | nil => rfl
    | cons v1 v1' tl tl' hv1 htl =>
      simp only [ringToEdgesQ, totalWindingEdgesQ_cons]
      have hhead := quadWindQ_zero_of_clearance hδ hv0 hv1 (hclr _ (List.mem_cons_self ..))
      have htail := winding_homotopy_aux hδ q v0 v0' v1 v1' tl tl' hv0 hv1 htl
        fun e he => hclr e (List.mem_cons_of_mem _ he)
      have hdiff : (edgeWindQ v0 v1 q + totalWindingEdgesQ (ringToEdgesAuxQ v0 v1 tl) q) -
          (edgeWindQ v0' v1' q + totalWindingEdgesQ (ringToEdgesAuxQ v0' v1' tl') q) = 0 := by
        have hsplit : ∀ x1 x2 y1 y2 : Int, (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) :=
          fun x1 x2 y1 y2 => by
            simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm]
        rw [hsplit, hhead, htail, Int.add_comm, i_sub_add_sub, Int.sub_self]
      exact (i_eq_of_sub_eq_zero hdiff).symm

private theorem ringWithinLinfQ_of_idx (ring ring' : List PtQ) (δ : Rat)
    (hlen : ring.length = ring'.length)
    (hpert : ∀ (i : Nat) (hi : i < ring.length),
      ratAbs ((ring'[i]'(hlen ▸ hi)).x - ring[i].x) ≤ δ ∧
      ratAbs ((ring'[i]'(hlen ▸ hi)).y - ring[i].y) ≤ δ) :
    RingWithinLinfQ δ ring ring' := by
  induction ring generalizing ring' with
  | nil =>
    cases ring' with | nil => exact RingWithinLinfQ.nil | cons _ _ => exact absurd hlen (by simp)
  | cons v vs ih =>
    cases ring' with
    | nil => exact absurd hlen (by simp)
    | cons v' vs' =>
      exact RingWithinLinfQ.cons v v' vs vs' (hpert 0 (Nat.zero_lt_succ _))
        (ih vs' (Nat.succ.inj hlen) fun i hi => hpert (i + 1) (Nat.succ_lt_succ hi))

/--
  HEADLINE THEOREM 2 (`winding_homotopy_invariant`):
  Perturbing every vertex of a closed rational ring `ring` by at most `δ` in both `x` and `y`
  preserves the exact winding number at every point `q` whose squared Euclidean distance to
  every closed edge of `ring` exceeds `2 * δ * δ`.
-/
public theorem winding_homotopy_invariant (ring ring' : List PtQ) (δ : Rat) (q : PtQ)
    (hδ : 0 ≤ δ) (hlen : ring.length = ring'.length)
    (hpert : ∀ (i : Nat) (hi : i < ring.length),
      ratAbs ((ring'[i]'(hlen ▸ hi)).x - ring[i].x) ≤ δ ∧
      ratAbs ((ring'[i]'(hlen ▸ hi)).y - ring[i].y) ≤ δ)
    (hclr : ∀ e ∈ ringToEdgesQ ring, PtQDistSqGtSeg q e.a e.b (2 * δ * δ)) :
    totalWindingEdgesQ (ringToEdgesQ ring') q = totalWindingEdgesQ (ringToEdgesQ ring) q :=
  winding_homotopy_ringWithinLinf hδ (ringWithinLinfQ_of_idx ring ring' δ hlen hpert) hclr

/-! ## 3. Subdivision, `SnapStepQ`, and `unionEdgesExactQ` Envelope Lemmas -/

private theorem xAtYQ_lerp_left {a b : PtQ} {t : Rat} (hnh : a.y ≠ (ptQLerp a b t).y) (y : Rat) :
    xAtYQ a (ptQLerp a b t) y = xAtYQ a b y := by
  unfold ptQLerp at hnh ⊢; dsimp only at hnh ⊢
  have ht0 : t ≠ 0 := fun h => hnh (by rw [h, Rat.zero_mul, Rat.add_zero])
  have hdy : b.y - a.y ≠ 0 := fun h => hnh (by rw [h, Rat.mul_zero, Rat.add_zero])
  unfold xAtYQ; dsimp only
  rw [rat_add_sub_cancel_l a.x, rat_add_sub_cancel_l a.y,
    Rat.mul_comm t (b.x - a.x), Rat.mul_comm t (b.y - a.y), ← Rat.mul_assoc,
    Rat.div_def (_ * t), Rat.div_def ((y - a.y) * (b.x - a.x)),
    rat_mul_inv hdy ht0, Rat.mul_assoc ((y - a.y) * (b.x - a.x)) t,
    Rat.mul_comm (b.y - a.y)⁻¹, ← Rat.mul_assoc t t⁻¹, Rat.mul_inv_cancel t ht0, Rat.one_mul]

private theorem ptQLerp_rev (a b : PtQ) (t : Rat) : ptQLerp b a (1 - t) = ptQLerp a b t := by
  have hc : ∀ u v : Rat, v + (1 - t) * (u - v) = u + t * (v - u) := fun u v => by
    rw [rat_sub_mul 1, Rat.one_mul, rat_mul_sub t u v, rat_mul_sub t v u]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    have h0 : v + (u + -v + (-(t * u) + t * v)) =
        u + (t * v + -(t * u)) + (v + -v) := by
      simp only [Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
    rw [h0, Rat.add_neg_cancel, Rat.add_zero]
  unfold ptQLerp; rw [hc a.x b.x, hc a.y b.y]

private theorem edgeWindQ_split_up {a b q : PtQ} {t : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hab : a.y ≤ b.y) :
    edgeWindQ a (ptQLerp a b t) q + edgeWindQ (ptQLerp a b t) b q = edgeWindQ a b q := by
  let p := ptQLerp a b t
  have hpy := rat_lerp_bounds a.y b.y t ht0 ht1
  rw [rat_min_eq_left hab, rat_max_eq_right hab] at hpy; change a.y ≤ p.y ∧ p.y ≤ b.y at hpy
  by_cases hqa : q.y < a.y
  · have hqp := rat_lt_of_lt_of_le hqa hpy.1; have hqb := rat_lt_of_lt_of_le hqp hpy.2
    rw [(edgeWindQ_xAt a p q).2.2 (Or.inr ⟨hqa, hqp⟩),
      (edgeWindQ_xAt p b q).2.2 (Or.inr ⟨hqp, hqb⟩),
      (edgeWindQ_xAt a b q).2.2 (Or.inr ⟨hqa, hqb⟩)]; rfl
  · have haq := Rat.not_lt.mp hqa
    by_cases hbq : b.y ≤ q.y
    · have hpq := Rat.le_trans hpy.2 hbq
      rw [(edgeWindQ_xAt a p q).2.2 (Or.inl ⟨haq, hpq⟩),
        (edgeWindQ_xAt p b q).2.2 (Or.inl ⟨hpq, hbq⟩),
        (edgeWindQ_xAt a b q).2.2 (Or.inl ⟨haq, hbq⟩)]; rfl
    · have hqb := Rat.not_le.mp hbq
      by_cases hqp : q.y < p.y
      · have hap : a.y ≠ p.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt haq (h ▸ hqp))
        rw [(edgeWindQ_xAt a p q).1 haq hqp, (edgeWindQ_xAt p b q).2.2 (Or.inr ⟨hqp, hqb⟩),
          (edgeWindQ_xAt a b q).1 haq hqb, xAtYQ_lerp_left hap q.y, Int.add_zero]
      · have hpq := Rat.not_lt.mp hqp
        have hpb : p.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hpq (h ▸ hqb))
        have hba : b.y ≠ a.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt haq (h.symm ▸ hqb))
        have hxpb : xAtYQ p b q.y = xAtYQ a b q.y := by
          have hpRev : p = ptQLerp b a (1 - t) := (ptQLerp_rev a b t).symm
          rw [xAtYQ_symm hpb.symm, hpRev, xAtYQ_lerp_left (hpRev ▸ hpb.symm), xAtYQ_symm hba]
        rw [(edgeWindQ_xAt a p q).2.2 (Or.inl ⟨haq, hpq⟩), (edgeWindQ_xAt p b q).1 hpq hqb,
          (edgeWindQ_xAt a b q).1 haq hqb, hxpb, Int.zero_add]

private theorem edgeWindQ_split (a b q : PtQ) {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    edgeWindQ a (ptQLerp a b t) q + edgeWindQ (ptQLerp a b t) b q = edgeWindQ a b q := by
  by_cases hab : a.y ≤ b.y
  · exact edgeWindQ_split_up ht0 ht1 hab
  · have h1t0 : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
    have h1t1 : 1 - t ≤ 1 := by
      rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg 1 (1 - t), rat_neg_sub,
        Rat.add_comm 1, rat_sub_add_cancel]; exact ht0
    have hu := edgeWindQ_split_up (q := q) h1t0 h1t1 (Rat.le_of_lt (Rat.not_le.mp hab))
    rw [ptQLerp_rev a b t] at hu; have hneg := congrArg (- ·) hu
    rwa [Int.neg_add, ← edgeWindQ_rev, ← edgeWindQ_rev, ← edgeWindQ_rev, Int.add_comm] at hneg

private theorem ringToEdgesAuxQ_append_mids (first prev next : PtQ) (mids tl : List PtQ) :
    ringToEdgesAuxQ first prev (mids ++ next :: tl) =
    chainEdgesQ prev mids next ++ ringToEdgesAuxQ first next tl := by
  induction mids generalizing prev with
  | nil => rfl
  | cons p rest ih => simp only [List.cons_append, ringToEdgesAuxQ, chainEdgesQ, ih p]

private theorem ringToEdgesAuxQ_last_mids (first prev : PtQ) (mids : List PtQ) :
    ringToEdgesAuxQ first prev mids = chainEdgesQ prev mids first := by
  induction mids generalizing prev with
  | nil => rfl
  | cons p rest ih => simp only [ringToEdgesAuxQ, chainEdgesQ, ih p]

private theorem subdivEdgeQ_wind {a b : PtQ} {mids : List PtQ} (q : PtQ)
    (h : SubdivEdgeQ a b mids) :
    totalWindingEdgesQ (chainEdgesQ a mids b) q = edgeWindQ a b q := by
  induction h with
  | nil a b => simp only [chainEdgesQ, totalWindingEdgesQ_cons]; exact Int.add_zero _
  | cons a b p t rest ht0 ht1 hp _ ih =>
    rw [chainEdgesQ, totalWindingEdgesQ_cons, ih, hp]; exact edgeWindQ_split a b q ht0 ht1

private theorem subdivEdgeQ_onSeg {a b : PtQ} {mids : List PtQ} (h : SubdivEdgeQ a b mids) :
    ∀ e ∈ chainEdgesQ a mids b, OnClosedSegQ e.a a b ∧ OnClosedSegQ e.b a b := by
  induction h with
  | nil a b =>
    intro e he; simp only [chainEdgesQ, List.mem_singleton] at he; subst he
    exact ⟨⟨0, Rat.le_refl, by decide, (ptQLerp_zero a b).symm⟩,
           ⟨1, by decide, Rat.le_refl, (ptQLerp_one a b).symm⟩⟩
  | cons a b p t rest ht0 ht1 hp _ ih =>
    intro e he; simp only [chainEdgesQ, List.mem_cons] at he
    have hp_on : OnClosedSegQ p a b := ⟨t, ht0, ht1, hp⟩
    have hb_on : OnClosedSegQ b a b := ⟨1, by decide, Rat.le_refl, (ptQLerp_one a b).symm⟩
    rcases he with rfl | hm
    · exact ⟨⟨0, Rat.le_refl, by decide, (ptQLerp_zero a b).symm⟩, hp_on⟩
    · have ⟨ea, eb⟩ := ih e hm
      rcases ea with ⟨u1, h10, h11, h1e⟩; rcases eb with ⟨u2, h20, h21, h2e⟩
      exact ⟨h1e ▸ onClosedSegQ_of_lerp_ends hp_on hb_on h10 h11,
             h2e ▸ onClosedSegQ_of_lerp_ends hp_on hb_on h20 h21⟩

private theorem subdivRingAuxQ_head {first prev : PtQ} {rest subRest : List PtQ}
    (h : SubdivRingAuxQ first prev rest subRest) : ∃ tl, subRest = prev :: tl := by
  cases h with
  | last _ mids _ => exact ⟨mids, rfl⟩
  | step _ _ _ mids subRest _ _ => exact ⟨mids ++ subRest, rfl⟩

private theorem subdivRingAuxQ_props {first prev : PtQ} {rest subRest : List PtQ}
    (h : SubdivRingAuxQ first prev rest subRest) :
    ∀ tl, subRest = prev :: tl →
      (∀ q, totalWindingEdgesQ (ringToEdgesAuxQ first prev tl) q =
        totalWindingEdgesQ (ringToEdgesAuxQ first prev rest) q) ∧
      EdgesOnEnvelopeQ (ringToEdgesAuxQ first prev tl) (ringToEdgesAuxQ first prev rest) := by
  induction h with
  | last prev mids hsub =>
    intro tl htl; injection htl with _ htl'; subst htl'; rw [ringToEdgesAuxQ_last_mids]
    refine ⟨fun q => ?_, fun e he => ⟨⟨prev, first⟩, List.mem_cons_self ..,
      subdivEdgeQ_onSeg hsub e he⟩⟩
    rw [subdivEdgeQ_wind q hsub]; simp only [ringToEdgesAuxQ, totalWindingEdgesQ_cons]
    exact (Int.add_zero _).symm
  | step prev next rest mids subRest hsub hrest ih =>
    intro tl htl; injection htl with _ htl'; subst htl'
    rcases subdivRingAuxQ_head hrest with ⟨tl2, htl2⟩
    have ⟨ihW, ihE⟩ := ih tl2 htl2; rw [htl2, ringToEdgesAuxQ_append_mids]
    refine ⟨fun q => ?_, fun e he => ?_⟩
    · rw [totalWindingEdgesQ_append, subdivEdgeQ_wind q hsub, ihW q]
      simp only [ringToEdgesAuxQ, totalWindingEdgesQ_cons]
    · rcases List.mem_append.mp he with hm | hr
      · exact ⟨⟨prev, next⟩, List.mem_cons_self .., subdivEdgeQ_onSeg hsub e hm⟩
      · rcases ihE e hr with ⟨e0, he0, hon⟩; exact ⟨e0, List.mem_cons_of_mem _ he0, hon⟩

private theorem subdivRingQ_props {ring sub : List PtQ} (h : SubdivRingQ ring sub) :
    (∀ q, totalWindingEdgesQ (ringToEdgesQ sub) q = totalWindingEdgesQ (ringToEdgesQ ring) q) ∧
    EdgesOnEnvelopeQ (ringToEdgesQ sub) (ringToEdgesQ ring) := by
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ h => nomatch h⟩
  | single v => exact ⟨fun _ => rfl, fun _ h => nomatch h⟩
  | ring v0 v1 rest mids subRest hsub hrest =>
    rcases subdivRingAuxQ_head hrest with ⟨tl, htl⟩
    have ⟨hW, hE⟩ := subdivRingAuxQ_props hrest tl htl
    have hsplit : ringToEdgesQ (v0 :: (mids ++ v1 :: tl)) =
        chainEdgesQ v0 mids v1 ++ ringToEdgesAuxQ v0 v1 tl := by
      cases mids with
      | nil => rfl
      | cons p ms =>
        simp only [List.cons_append, ringToEdgesQ, chainEdgesQ, ringToEdgesAuxQ_append_mids]
    rw [htl, hsplit]
    refine ⟨fun q => ?_, fun e he => ?_⟩
    · rw [totalWindingEdgesQ_append, subdivEdgeQ_wind q hsub, hW q]
      simp only [ringToEdgesQ, totalWindingEdgesQ_cons]
    · rcases List.mem_append.mp he with hm | hr
      · exact ⟨⟨v0, v1⟩, List.mem_cons_self .., subdivEdgeQ_onSeg hsub e hm⟩
      · rcases hE e hr with ⟨e0, he0, hon⟩; exact ⟨e0, List.mem_cons_of_mem _ he0, hon⟩

private theorem ringWithinLinfQ_edges_match {δ : Rat} {ring ring' : List PtQ}
    (h : RingWithinLinfQ δ ring ring') :
    ∀ e' ∈ ringToEdgesQ ring', ∃ e ∈ ringToEdgesQ ring,
      PtQWithinLinf e.a e'.a δ ∧ PtQWithinLinf e.b e'.b δ := by
  have haux : ∀ (f f' p p' : PtQ) (r r' : List PtQ),
      PtQWithinLinf f f' δ → PtQWithinLinf p p' δ → RingWithinLinfQ δ r r' →
      ∀ e' ∈ ringToEdgesAuxQ f' p' r', ∃ e ∈ ringToEdgesAuxQ f p r,
        PtQWithinLinf e.a e'.a δ ∧ PtQWithinLinf e.b e'.b δ := by
    intro f f' p p' r r' hf hp hr
    induction hr generalizing p p' with
    | nil =>
      intro e' he'; simp only [ringToEdgesAuxQ, List.mem_singleton] at he'; subst he'
      exact ⟨⟨p, f⟩, List.mem_cons_self .., hp, hf⟩
    | cons n n' tl tl' hn _ ih =>
      intro e' he'; simp only [ringToEdgesAuxQ, List.mem_cons] at he'
      rcases he' with rfl | hm
      · exact ⟨⟨p, n⟩, List.mem_cons_self .., hp, hn⟩
      · rcases ih n n' hn e' hm with ⟨e, he, ha, hb⟩
        exact ⟨e, List.mem_cons_of_mem _ he, ha, hb⟩
  cases h with
  | nil => intro _ hm; exact nomatch hm
  | cons v0 v0' rest rest' hv0 hrest =>
    cases hrest with
    | nil => intro _ hm; exact nomatch hm
    | cons v1 v1' tl tl' hv1 htl =>
      intro e' he'; simp only [ringToEdgesQ, List.mem_cons] at he'
      rcases he' with rfl | hm
      · exact ⟨⟨v0, v1⟩, List.mem_cons_self .., hv0, hv1⟩
      · rcases haux v0 v0' v1 v1' tl tl' hv0 hv1 htl e' hm with ⟨e, he, ha, hb⟩
        exact ⟨e, List.mem_cons_of_mem _ he, ha, hb⟩

private theorem ptQDistSqGtSeg_of_envelope {q : PtQ} {es env : List DirectedEdgeQ} {rSq : Rat}
    (henv : EdgesOnEnvelopeQ es env) (hclr : ∀ e ∈ env, PtQDistSqGtSeg q e.a e.b rSq) :
    ∀ e ∈ es, PtQDistSqGtSeg q e.a e.b rSq := fun e he t ht0 ht1 => by
  rcases henv e he with ⟨e0, he0, ha, hb⟩
  rcases onClosedSegQ_of_lerp_ends ha hb ht0 ht1 with ⟨u, hu0, hu1, huEq⟩
  rw [huEq]; exact hclr e0 he0 u hu0 hu1

private theorem snapStepQ_wind {δ : Rat} {loops loops' : List (List PtQ)} {q : PtQ}
    (hδ : 0 ≤ δ) (hsnap : SnapStepQ δ loops loops')
    (hclr : ∀ e ∈ loopsToEdgesQ loops, PtQDistSqGtSeg q e.a e.b (2 * δ * δ)) :
    totalWindingEdgesQ (loopsToEdgesQ loops') q = totalWindingEdgesQ (loopsToEdgesQ loops) q := by
  induction hsnap with
  | nil => rfl
  | cons r sub r' rest rest' hsub hpert _ ih =>
    unfold loopsToEdgesQ at ih ⊢; simp only [List.flatMap_cons, totalWindingEdgesQ_append]
    have hclrR : ∀ e ∈ ringToEdgesQ r, PtQDistSqGtSeg q e.a e.b (2 * δ * δ) :=
      fun e he => hclr e (List.mem_flatMap.mpr ⟨r, List.mem_cons_self .., he⟩)
    have hclrRest : ∀ e ∈ loopsToEdgesQ rest, PtQDistSqGtSeg q e.a e.b (2 * δ * δ) :=
      fun e he => hclr e (by
        simp only [loopsToEdgesQ, List.flatMap_cons]; exact List.mem_append_right _ he)
    have ⟨hWsub, hEsub⟩ := subdivRingQ_props hsub
    rw [winding_homotopy_ringWithinLinf hδ hpert (ptQDistSqGtSeg_of_envelope hEsub hclrR),
      hWsub q, ih hclrRest]

private theorem snapStepQ_hausdorff {δ : Rat} {loops loops' : List (List PtQ)}
    (hsnap : SnapStepQ δ loops loops') :
    ∀ e' ∈ loopsToEdgesQ loops', ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ∃ e ∈ loopsToEdgesQ loops, ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧
        PtQWithinLinf (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) δ := by
  induction hsnap with
  | nil => intro _ hm; exact nomatch hm
  | cons r sub r' rest rest' hsub hpert _ ih =>
    intro e' he' t ht0 ht1
    simp only [loopsToEdgesQ, List.flatMap_cons, List.mem_append] at he'
    rcases he' with hr' | hrest'
    · rcases ringWithinLinfQ_edges_match hpert e' hr' with ⟨eSub, heSub, ha, hb⟩
      rcases (subdivRingQ_props hsub).2 eSub heSub with ⟨e0, he0, ha0, hb0⟩
      rcases onClosedSegQ_of_lerp_ends ha0 hb0 ht0 ht1 with ⟨u, hu0, hu1, huEq⟩
      refine ⟨e0, List.mem_flatMap.mpr ⟨r, List.mem_cons_self .., he0⟩, u, hu0, hu1, ?_⟩
      rw [← huEq]; exact ptQWithinLinf_symm (ptQWithinLinf_lerp ht0 ht1 ha hb)
    · rcases ih e' hrest' t ht0 ht1 with ⟨e0, he0, u, hu0, hu1, hlinf⟩
      exact ⟨e0, by simp only [loopsToEdgesQ, List.flatMap_cons]; exact List.mem_append_right _ he0,
        u, hu0, hu1, hlinf⟩

private theorem unionEdgesExactQ_edgesOnEnvelope (fr : FillRule) (es : List DirectedEdgeQ) :
    EdgesOnEnvelopeQ (unionEdgesExactQ fr es) es := by
  intro e he
  rcases unionEdgesExactQ_slab he with ⟨yLo, yHi, _, hem, hyLt⟩
  rcases (slabEmitQ_spec fr es yLo yHi hyLt).1 e hem with ⟨e0, he0, hsp, hclip⟩
  have hnh := span_nh hyLt hsp
  have hbds : min e0.a.y e0.b.y ≤ yLo ∧ yHi ≤ max e0.a.y e0.b.y := by
    rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hab := Rat.le_trans h1 (Rat.le_trans (Rat.le_of_lt hyLt) h2)
      rw [rat_min_eq_left hab, rat_max_eq_right hab]; exact ⟨h1, h2⟩
    · have hba := Rat.le_trans h1 (Rat.le_trans (Rat.le_of_lt hyLt) h2)
      rw [rat_min_eq_right hba, rat_max_eq_left hba]; exact ⟨h1, h2⟩
  have hLo : OnClosedSegQ ⟨xAtYQ e0.a e0.b yLo, yLo⟩ e0.a e0.b :=
    onClosedSegQ_of_ptOnClosedSegQ ((ptOnClosedSegQ_iff hnh _).mpr
      ⟨hbds.1, Rat.le_trans (Rat.le_of_lt hyLt) hbds.2, rfl⟩)
  have hHi : OnClosedSegQ ⟨xAtYQ e0.a e0.b yHi, yHi⟩ e0.a e0.b :=
    onClosedSegQ_of_ptOnClosedSegQ ((ptOnClosedSegQ_iff hnh _).mpr
      ⟨Rat.le_trans hbds.1 (Rat.le_of_lt hyLt), hbds.2, rfl⟩)
  refine ⟨e0, he0, ?_⟩
  rcases hclip with h | h <;> rw [h]
  · exact ⟨hLo, hHi⟩
  · exact ⟨hHi, hLo⟩

/-! ## 4. `K`-Pass Hausdorff Bound and Erosion/Dilation Sandwich -/

private theorem snapUnionStateQ_hausdorff {fr : FillRule} {δ : Rat} {k : Nat}
    {es0 esK envK : List DirectedEdgeQ} (h : SnapUnionStateQ fr δ k es0 esK envK) :
    ∀ e' ∈ envK, ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ∃ e ∈ es0, ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧
        PtQWithinLinf (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) ((k : Rat) * δ) := by
  induction h with
  | pass1 loops0 loops0' hsnap =>
    intro e' he' t ht0 ht1
    rcases snapStepQ_hausdorff hsnap e' he' t ht0 ht1 with ⟨e, he, u, hu0, hu1, hlinf⟩
    exact ⟨e, he, u, hu0, hu1, by simpa [Rat.one_mul] using hlinf⟩
  | step k es0 esK envK loopsK loopsK' _ _ henv hsnap ih =>
    intro e' he' t ht0 ht1
    rcases snapStepQ_hausdorff hsnap e' he' t ht0 ht1 with ⟨eK, heK, s, hs0, hs1, h1⟩
    rcases henv eK heK with ⟨eEnv, heEnv, haEnv, hbEnv⟩
    rcases onClosedSegQ_of_lerp_ends haEnv hbEnv hs0 hs1 with ⟨s', hs'0, hs'1, hs'Eq⟩
    rcases ih eEnv heEnv s' hs'0 hs'1 with ⟨e0, he0, u, hu0, hu1, h2⟩
    refine ⟨e0, he0, u, hu0, hu1, ?_⟩; rw [hs'Eq] at h1
    have hrad : δ + (k : Rat) * δ = (((k + 1 : Nat) : Rat) * δ) := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul,
        Rat.add_comm]
    exact hrad ▸ ptQWithinLinf_trans h1 h2

/--
  HEADLINE THEOREM 4a (`snapUnionK_hausdorff_boundary_bound`):
  One-sided Hausdorff boundary inclusion for any `K`-pass snap-and-union chain:
  every point `p'` on every output edge `e' ∈ esK` lies within `L_∞` distance `≤ K * δ`
  and squared Euclidean distance `≤ 2 * (K * δ)²` of some point `p` on an original edge `e ∈ es0`
  (ruling out stray spikes or faraway ghost edges).
-/
public theorem snapUnionK_hausdorff_boundary_bound (fr : FillRule) (δ : Rat) (K : Nat)
    (es0 esK : List DirectedEdgeQ) (hδ : 0 ≤ δ) (hchain : SnapUnionChainQ fr δ K es0 esK) :
    ∀ e' ∈ esK, ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ∃ e ∈ es0, ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧
        ptQDistSq (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) ≤
          2 * ((K : Rat) * δ) * ((K : Rat) * δ) ∧
        ptQLinfDist (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) ≤ (K : Rat) * δ := by
  have _ := hδ
  rcases hchain with ⟨envK, hst⟩
  have henvOut : EdgesOnEnvelopeQ esK envK := by
    cases hst with
    | pass1 _ _ _ => exact unionEdgesExactQ_edgesOnEnvelope _ _
    | step _ _ _ _ _ _ _ _ _ _ => exact unionEdgesExactQ_edgesOnEnvelope _ _
  intro e' he' t ht0 ht1
  rcases henvOut e' he' with ⟨eEnv, heEnv, ha, hb⟩
  rcases onClosedSegQ_of_lerp_ends ha hb ht0 ht1 with ⟨s, hs0, hs1, hsEq⟩
  rcases snapUnionStateQ_hausdorff hst eEnv heEnv s hs0 hs1 with ⟨e0, he0, u, hu0, hu1, hlinf⟩
  rw [← hsEq] at hlinf
  exact ⟨e0, he0, u, hu0, hu1,
    ptQDistSq_le_two_sq_of_withinLinf hlinf, ptQLinfDist_le_of_withinLinf hlinf⟩

/--
  HEADLINE THEOREM 4b (`snapUnion_untouched_edge_exact`):
  When vertex snap shift is `δ = 0` (e.g., integer-aligned / rectilinear edges with exact
  integer crossings), every point on every output edge of `SnapUnionChainQ fr 0 K es0 esK`
  lies directly on an original edge (`ptQDistSq = 0`).
-/
public theorem snapUnion_untouched_edge_exact (fr : FillRule) (K : Nat)
    (es0 esK : List DirectedEdgeQ) (hchain : SnapUnionChainQ fr 0 K es0 esK) :
    ∀ e' ∈ esK, ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ∃ e ∈ es0, ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧
        ptQLerp e'.a e'.b t = ptQLerp e.a e.b u ∧
        ptQDistSq (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) = 0 := by
  intro e' he' t ht0 ht1
  rcases snapUnionK_hausdorff_boundary_bound fr 0 K es0 esK Rat.le_refl hchain
      e' he' t ht0 ht1 with ⟨e, he, u, hu0, hu1, hdsq, _⟩
  simp only [Rat.mul_zero] at hdsq
  have hz : ptQDistSq (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) = 0 :=
    Rat.le_antisymm hdsq (ptQDistSq_nonneg _ _)
  exact ⟨e, he, u, hu0, hu1, (ptQDistSq_eq_zero_iff _ _).mp hz, hz⟩

private theorem off_boundary_of_hausdorff {es0 es' : List DirectedEdgeQ} {q : PtQ} {r R : Rat}
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (hhaus : ∀ e' ∈ es', ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ∃ e ∈ es0, ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧
        PtQWithinLinf (ptQLerp e'.a e'.b t) (ptQLerp e.a e.b u) r)
    (hclr : ∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b (2 * R * R)) :
    ∀ e' ∈ es', ptOnClosedSegQ q e'.a e'.b = false := by
  intro e' he'
  cases h : ptOnClosedSegQ q e'.a e'.b with
  | false => rfl
  | true =>
    exfalso
    rcases onClosedSegQ_of_ptOnClosedSegQ h with ⟨t, ht0, ht1, hq⟩
    rcases hhaus e' he' t ht0 ht1 with ⟨e0, he0, u, hu0, hu1, hlinf⟩
    rw [← hq] at hlinf
    have hle1 : ptQDistSq q (ptQLerp e0.a e0.b u) ≤ 2 * r * r :=
      ptQDistSq_le_two_sq_of_withinLinf hlinf
    have hle2 : 2 * r * r ≤ 2 * R * R := by
      rw [Rat.mul_assoc 2 r r, Rat.mul_assoc 2 R R]
      exact rat_mul_le_mul_of_nonneg_left (rat_sq_le_sq hr hrR) (by decide)
    exact Rat.not_lt.mpr (Rat.le_trans hle1 hle2) (hclr e0 he0 u hu0 hu1)

private theorem snapUnionStateQ_sandwich_gen {fr : FillRule} {δ : Rat} {k : Nat}
    {es0 esK envK : List DirectedEdgeQ} (hδ : 0 ≤ δ)
    (hst : SnapUnionStateQ fr δ k es0 esK envK) (q : PtQ) (R : Rat)
    (hR : (k : Rat) * δ ≤ R) (hclr : ∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b (2 * R * R)) :
    totalWindingEdgesQ esK q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0 := by
  induction hst with
  | pass1 loops0 loops0' hsnap =>
    have hδR : δ ≤ R := by simpa [Rat.one_mul] using hR
    have hclrδ : ∀ e ∈ loopsToEdgesQ loops0, PtQDistSqGtSeg q e.a e.b (2 * δ * δ) :=
      fun e he t ht0 ht1 => by
        have hle : 2 * δ * δ ≤ 2 * R * R := by
          rw [Rat.mul_assoc 2 δ δ, Rat.mul_assoc 2 R R]
          exact rat_mul_le_mul_of_nonneg_left (rat_sq_le_sq hδ hδR) (by decide)
        exact rat_lt_of_le_of_lt hle (hclr e he t ht0 ht1)
    have hoff := off_boundary_of_hausdorff hδ hδR (snapStepQ_hausdorff hsnap) hclr
    rw [unionEdgesExactQ_winding_eq fr _ q hoff, snapStepQ_wind hδ hsnap hclrδ]
  | step k es0 esK envK loopsK loopsK' hprev hwind henv hsnap ih =>
    have hkδ : 0 ≤ (k : Rat) * δ := Rat.mul_nonneg Rat.natCast_nonneg hδ
    have hk1 : (((k + 1 : Nat) : Rat) * δ) = (k : Rat) * δ + δ := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
    rw [hk1] at hR
    have hkR : (k : Rat) * δ ≤ R := Rat.le_trans (rat_le_add_of_nonneg_right hδ) hR
    have hIH := ih hkR hclr
    let r1 := (k : Rat) * δ; let r2 := R - (k : Rat) * δ
    have hδr2 : δ ≤ r2 := by
      dsimp only [r2]
      have h1 := (Rat.add_le_add_right (c := -((k : Rat) * δ))).mpr hR
      rwa [Rat.add_comm ((k : Rat) * δ) δ, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
        ← Rat.sub_eq_add_neg] at h1
    have hr2_nn : 0 ≤ r2 := Rat.le_trans hδ hδr2
    have hr12 : r1 + r2 = R := by dsimp only [r1, r2]; rw [Rat.add_comm, rat_sub_add_cancel]
    have hclrK : ∀ e ∈ loopsToEdgesQ loopsK, PtQDistSqGtSeg q e.a e.b (2 * δ * δ) :=
      fun eK heK t ht0 ht1 => by
        rcases henv eK heK with ⟨eEnv, heEnv, ha, hb⟩
        rcases onClosedSegQ_of_lerp_ends ha hb ht0 ht1 with ⟨s, hs0, hs1, hsEq⟩
        rcases snapUnionStateQ_hausdorff hprev eEnv heEnv s hs0 hs1 with ⟨e0, he0, u, hu0, hu1, hl⟩
        rw [← hsEq] at hl
        have hgt := ptQDistSq_reverse_tri q (ptQLerp eK.a eK.b t) (ptQLerp e0.a e0.b u)
          hkδ hr2_nn (ptQDistSq_le_two_sq_of_withinLinf hl) (hr12 ▸ hclr e0 he0 u hu0 hu1)
        have hle : 2 * δ * δ ≤ 2 * r2 * r2 := by
          rw [Rat.mul_assoc 2 δ δ, Rat.mul_assoc 2 r2 r2]
          exact rat_mul_le_mul_of_nonneg_left (rat_sq_le_sq hδ hδr2) (by decide)
        exact rat_lt_of_le_of_lt hle hgt
    have hst' := SnapUnionStateQ.step k es0 esK envK loopsK loopsK' hprev hwind henv hsnap
    have hoff := off_boundary_of_hausdorff
      (Rat.mul_nonneg Rat.natCast_nonneg hδ) (hk1 ▸ hR) (snapUnionStateQ_hausdorff hst') hclr
    rw [unionEdgesExactQ_winding_eq .nonZero _ q hoff, snapStepQ_wind hδ hsnap hclrK, hwind q, hIH]
    cases fillPred fr (totalWindingEdgesQ es0 q) <;> rfl

/--
  HEADLINE THEOREM 3a (`snapUnion1_erosion_dilation_sandwich`):
  Single-pass (`K = 1`) erosion/dilation sandwich: at every point `q` with squared clearance
  `> 2 * δ * δ` from every input edge of `es0`, the snapped-and-unioned output `es1` has exact
  winding `1` iff `q` was filled under `fr` in `es0`, and `0` otherwise.
-/
public theorem snapUnion1_erosion_dilation_sandwich (fr : FillRule) (δ : Rat)
    (es0 es1 : List DirectedEdgeQ) (q : PtQ) (hδ : 0 ≤ δ)
    (hchain : SnapUnionChainQ fr δ 1 es0 es1)
    (hclr : ∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b (2 * δ * δ)) :
    totalWindingEdgesQ es1 q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0 := by
  rcases hchain with ⟨env1, hst⟩
  exact snapUnionStateQ_sandwich_gen hδ hst q δ (by simp [Rat.one_mul]) hclr

/--
  HEADLINE THEOREM 3b (`snapUnionK_erosion_dilation_sandwich`):
  `K`-pass (`K ≥ 1`) erosion/dilation sandwich: for ANY `SnapUnionChainQ fr δ K es0 esK` and
  ANY point `q` with squared clearance `> 2 * (K * δ)²` from every original edge in `es0`
  (i.e. inside `S ⊖ B_{K√2 δ}` or outside `S ⊕ B_{K√2 δ}`), `esK` agrees exactly with the
  exact rational `FillRule` membership of `es0` (`wind = 1` if filled, `wind = 0` if unfilled).
-/
public theorem snapUnionK_erosion_dilation_sandwich (fr : FillRule) (δ : Rat) (K : Nat)
    (es0 esK : List DirectedEdgeQ) (q : PtQ) (hδ : 0 ≤ δ)
    (hchain : SnapUnionChainQ fr δ K es0 esK)
    (hclr : ∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b (2 * ((K : Rat) * δ) * ((K : Rat) * δ))) :
    totalWindingEdgesQ esK q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0 := by
  rcases hchain with ⟨envK, hst⟩
  exact snapUnionStateQ_sandwich_gen hδ hst q ((K : Rat) * δ) Rat.le_refl hclr

/--
  HEADLINE THEOREM 3c (`snapUnionK_clipper64_constants`):
  Explicit Clipper2 `Clipper64` sandwich clearance constants:
  - Without near-endpoint snapping (`δ = 1/2`): `r² = 1/2` for `K = 1` (`ε = √2/2 ≈ 0.71`),
    `r² = 32` for `K = 8` (`ε = 4√2 ≈ 5.66`).
  - With `733d8da` near-endpoint snapping (`δ = 3/2`): `r² = 9/2` for `K = 1`
    (`ε = 3√2/2 ≈ 2.12`), `r² = 288` for `K = 8` (`ε = 12√2 ≈ 16.97`).
-/
public theorem snapUnionK_clipper64_constants (fr : FillRule) (es0 : List DirectedEdgeQ) (q : PtQ) :
    (∀ es1, SnapUnionChainQ fr ((1 : Rat) / 2) 1 es0 es1 →
      (∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b ((1 : Rat) / 2)) →
      totalWindingEdgesQ es1 q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0) ∧
    (∀ es8, SnapUnionChainQ fr ((1 : Rat) / 2) 8 es0 es8 →
      (∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b (32 : Rat)) →
      totalWindingEdgesQ es8 q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0) ∧
    (∀ es1, SnapUnionChainQ fr ((3 : Rat) / 2) 1 es0 es1 →
      (∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b ((9 : Rat) / 2)) →
      totalWindingEdgesQ es1 q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0) ∧
    (∀ es8, SnapUnionChainQ fr ((3 : Rat) / 2) 8 es0 es8 →
      (∀ e ∈ es0, PtQDistSqGtSeg q e.a e.b (288 : Rat)) →
      totalWindingEdgesQ es8 q = if fillPred fr (totalWindingEdgesQ es0 q) then 1 else 0) := by
  have h2ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (by decide)
  have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := rat_div_nonneg_rat (by decide) (by decide)
  have h3half_nn : (0 : Rat) ≤ (3 : Rat) / 2 := rat_div_nonneg_rat (by decide) (by decide)
  have h1c : ((1 : Nat) : Rat) = 1 := rfl
  have h8eq : ((8 : Nat) : Rat) = (4 : Rat) * 2 :=
    (rat_intCast_mul_eq (a := 4) (b := 2) (c := 8) rfl).symm
  have h8h : ((8 : Nat) : Rat) * ((1 : Rat) / 2) = (4 : Rat) := by
    rw [h8eq, Rat.mul_assoc, rat_mul_div_cancel_left h2ne, Rat.mul_one]
  have h8_3h : ((8 : Nat) : Rat) * ((3 : Rat) / 2) = (12 : Rat) := by
    rw [h8eq, Rat.mul_assoc, rat_mul_div_cancel_left h2ne]
    exact rat_intCast_mul_eq (a := 4) (b := 3) (c := 12) rfl
  have hc1 : 2 * (((1 : Nat) : Rat) * ((1 : Rat) / 2)) * (((1 : Nat) : Rat) * ((1 : Rat) / 2)) =
      (1 : Rat) / 2 := by
    rw [h1c, Rat.one_mul, rat_mul_div_cancel_left h2ne, Rat.one_mul]
  have hc2 : 2 * (((8 : Nat) : Rat) * ((1 : Rat) / 2)) * (((8 : Nat) : Rat) * ((1 : Rat) / 2)) =
      (32 : Rat) := by
    rw [h8h, show (2 : Rat) * 4 = 8 from rat_intCast_mul_eq (a := 2) (b := 4) (c := 8) rfl]
    exact rat_intCast_mul_eq (a := 8) (b := 4) (c := 32) rfl
  have hc3 : 2 * (((1 : Nat) : Rat) * ((3 : Rat) / 2)) * (((1 : Nat) : Rat) * ((3 : Rat) / 2)) =
      (9 : Rat) / 2 := by
    rw [h1c, Rat.one_mul, rat_mul_div_cancel_left h2ne, rat_mul_div_assoc,
      show (3 : Rat) * 3 = 9 from rat_intCast_mul_eq (a := 3) (b := 3) (c := 9) rfl]
  have hc4 : 2 * (((8 : Nat) : Rat) * ((3 : Rat) / 2)) * (((8 : Nat) : Rat) * ((3 : Rat) / 2)) =
      (288 : Rat) := by
    rw [h8_3h, show (2 : Rat) * 12 = 24 from rat_intCast_mul_eq (a := 2) (b := 12) (c := 24) rfl]
    exact rat_intCast_mul_eq (a := 24) (b := 12) (c := 288) rfl
  refine ⟨fun es1 hch hclr => snapUnionK_erosion_dilation_sandwich fr _ 1 es0 es1 q hhalf_nn hch
      (hc1.symm ▸ hclr),
    fun es8 hch hclr => snapUnionK_erosion_dilation_sandwich fr _ 8 es0 es8 q hhalf_nn hch
      (hc2.symm ▸ hclr),
    fun es1 hch hclr => snapUnionK_erosion_dilation_sandwich fr _ 1 es0 es1 q h3half_nn hch
      (hc3.symm ▸ hclr),
    fun es8 hch hclr => snapUnionK_erosion_dilation_sandwich fr _ 8 es0 es8 q h3half_nn hch
      (hc4.symm ▸ hclr)⟩

/--
  Bridge from `CoreMath.getLineIntersectPtExact_spec` to `PtQWithinLinf _ _ (1/2)`:
  exact rounded intersections satisfy `δ = 1/2` per axis.
-/
public theorem getLineIntersectPtExact_withinLinf_half (s1a s1b s2a s2b : Point64) (ip : Point64)
    (hres : getLineIntersectPtExact s1a s1b s2a s2b = some ip) :
    let (ln1a, ln1b) := canonicalizeSeg s1a s1b; let (ln2a, ln2b) := canonicalizeSeg s2a s2b
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let t := (num : Rat) / (det : Rat); let tc := if t ≤ 0 then 0 else if t ≥ 1 then 1 else t
    let pExact : PtQ := ⟨(ln1a.x : Rat) + tc * (dx1 : Rat), (ln1a.y : Rat) + tc * (dy1 : Rat)⟩
    PtQWithinLinf pExact ⟨(ip.x : Rat), (ip.y : Rat)⟩ ((1 : Rat) / 2) := by
  have hsp := getLineIntersectPtExact_spec s1a s1b s2a s2b
  rw [hres] at hsp; dsimp only at hsp ⊢
  exact ⟨ratAbs_le_iff.mpr hsp.2.1, ratAbs_le_iff.mpr hsp.2.2.1⟩

/--
  Bridge from `CoreMath.getLineIntersectPtExactWithSnap_spec` to `PtQWithinLinf _ _ (3/2)`:
  `733d8da` near-endpoint-snapped intersections satisfy `δ = 3/2` per axis.
-/
public theorem getLineIntersectPtExactWithSnap_withinLinf_threeHalf
    (s1a s1b s2a s2b : Point64) (ip : Point64)
    (hres : getLineIntersectPtExactWithSnap s1a s1b s2a s2b = some ip) :
    let (ln1a, ln1b) := canonicalizeSeg s1a s1b; let (ln2a, ln2b) := canonicalizeSeg s2a s2b
    let dx1 := ln1b.x - ln1a.x; let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x; let dy2 := ln2b.y - ln2a.y; let det := dy1 * dx2 - dy2 * dx1
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let t := (num : Rat) / (det : Rat); let tc := if t ≤ 0 then 0 else if t ≥ 1 then 1 else t
    let pExact : PtQ := ⟨(ln1a.x : Rat) + tc * (dx1 : Rat), (ln1a.y : Rat) + tc * (dy1 : Rat)⟩
    PtQWithinLinf pExact ⟨(ip.x : Rat), (ip.y : Rat)⟩ ((3 : Rat) / 2) := by
  have hsp := getLineIntersectPtExactWithSnap_spec s1a s1b s2a s2b
  rw [hres] at hsp; dsimp only at hsp ⊢
  exact ⟨ratAbs_le_iff.mpr hsp.2.1, ratAbs_le_iff.mpr hsp.2.2⟩

/-! ## 5. Linear Perimeter-Weighted Area Error Bound (`snapRing_area_error_bound`) -/

private def area2TermQ (a b : PtQ) : Rat := (a.y + b.y) * (a.x - b.x)

private theorem totalArea2EdgesQ_eq (es : List DirectedEdgeQ) :
    totalArea2EdgesQ es = es.foldl (fun acc e => acc + area2TermQ e.a e.b) 0 := rfl

private theorem area2TermQ_rev (a b : PtQ) : area2TermQ b a = -area2TermQ a b := by
  unfold area2TermQ; rw [Rat.add_comm b.y a.y, ← rat_neg_sub a.x b.x, Rat.mul_neg]

private theorem triArea2_cross_id (a b c : PtQ) :
    area2TermQ a b + area2TermQ b c + area2TermQ c a =
    (b.x - a.x) * (c.y - b.y) - (b.y - a.y) * (c.x - b.x) := by
  unfold area2TermQ
  have hx1 : a.x - b.x = -(b.x - a.x) := (rat_neg_sub b.x a.x).symm
  have hx2 : b.x - c.x = -(c.x - b.x) := (rat_neg_sub c.x b.x).symm
  have hx3 : c.x - a.x = (c.x - b.x) + (b.x - a.x) := (rat_sub_add_sub c.x b.x a.x).symm
  have hy1 : (c.y + a.y) - (a.y + b.y) = c.y - b.y := by
    rw [Rat.add_comm c.y a.y, rat_add_sub_add_left]
  have hy2 : (c.y + a.y) - (b.y + c.y) = -(b.y - a.y) := by
    rw [Rat.add_comm b.y c.y, rat_add_sub_add_left, ← rat_neg_sub b.y a.y]
  rw [hx1, hx2, hx3, Rat.mul_neg, Rat.mul_neg, Rat.mul_add]
  have hgrp : ∀ p q r s : Rat, -p + -q + (r + s) = (s - p) + (r - q) := fun p q r s => by
    simp only [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
  rw [hgrp, ← rat_sub_mul, ← rat_sub_mul, hy1, hy2, Rat.mul_comm (c.y - b.y),
    Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem quadArea2_bound {a b a' b' : PtQ} {δ : Rat}
    (ha : PtQWithinLinf a a' δ) (hb : PtQWithinLinf b b' δ) :
    ratAbs ((area2TermQ a b - area2TermQ a' b') + (area2TermQ b b' - area2TermQ a a')) ≤
    δ * (edgeL1LenQ ⟨a, b⟩ + edgeL1LenQ ⟨a', b'⟩) := by
  have hsplit : (area2TermQ a b - area2TermQ a' b') + (area2TermQ b b' - area2TermQ a a') =
      (area2TermQ a b + area2TermQ b b' + area2TermQ b' a) +
      (area2TermQ a b' + area2TermQ b' a' + area2TermQ a' a) := by
    rw [area2TermQ_rev a b', area2TermQ_rev a' b', area2TermQ_rev a a']
    have h1 : ∀ p q r s t : Rat, p + q + -r + (r + -s + -t) =
        (p - s) + (q - t) + (r + -r) := fun p q r s t => by
      simp only [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]
    rw [h1, Rat.add_neg_cancel, Rat.add_zero]
  rw [hsplit, triArea2_cross_id a b b', triArea2_cross_id a b' a']
  have hT2_eq : (b'.x - a.x) * (a'.y - b'.y) - (b'.y - a.y) * (a'.x - b'.x) =
      (b'.x - a'.x) * (a'.y - a.y) - (b'.y - a'.y) * (a'.x - a.x) := by
    rw [rat_cross_origin_id a.x a.y b'.x b'.y a'.x a'.y,
      ← rat_sub_add_sub b'.x a'.x a.x, ← rat_sub_add_sub b'.y a'.y a.y,
      Rat.add_mul, Rat.add_mul, Rat.mul_comm (a'.y - a.y) (a'.x - a.x), rat_add_sub_add_right]
  rw [hT2_eq]
  have hcrB : ∀ dx dy ux uy : Rat, ratAbs ux ≤ δ → ratAbs uy ≤ δ →
      ratAbs (dx * uy - dy * ux) ≤ δ * (ratAbs dx + ratAbs dy) := fun dx dy ux uy hux huy => by
    have h1 := ratAbs_sub_le (dx * uy) (dy * ux); rw [ratAbs_mul, ratAbs_mul] at h1
    have h2 := rat_add_le_add (rat_mul_le_mul_of_nonneg_left huy (ratAbs_nonneg dx))
      (rat_mul_le_mul_of_nonneg_left hux (ratAbs_nonneg dy))
    rw [Rat.mul_comm (ratAbs dx) δ, Rat.mul_comm (ratAbs dy) δ, ← Rat.mul_add] at h2
    exact Rat.le_trans h1 h2
  rw [Rat.mul_add]
  exact Rat.le_trans (ratAbs_add_le _ _) (rat_add_le_add
    (hcrB (b.x - a.x) (b.y - a.y) (b'.x - b.x) (b'.y - b.y) hb.1 hb.2)
    (hcrB (b'.x - a'.x) (b'.y - a'.y) (a'.x - a.x) (a'.y - a.y) ha.1 ha.2))

private theorem r_tele_split (a1 s1 a2 s2 d0 d1 d2 : Rat) :
    (a1 + s1 - (a2 + s2)) + (d0 - d1) =
    (a1 - a2 + (d2 - d1)) + (s1 - s2 + (d0 - d2)) := by
  have h0 : a1 - a2 + (d2 - d1) + (s1 - s2 + (d0 - d2)) =
      a1 + s1 - (a2 + s2) + (d0 - d1) + (d2 + -d2) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm]
  rw [h0, Rat.add_neg_cancel, Rat.add_zero]

private theorem ringArea2Q_diff_aux {δ : Rat}
    (first first' prev prev' : PtQ) (rest rest' : List PtQ)
    (hfirst : PtQWithinLinf first first' δ) (hprev : PtQWithinLinf prev prev' δ)
    (hrest : RingWithinLinfQ δ rest rest') :
    ratAbs ((totalArea2EdgesQ (ringToEdgesAuxQ first prev rest) -
             totalArea2EdgesQ (ringToEdgesAuxQ first' prev' rest')) +
            (area2TermQ first first' - area2TermQ prev prev')) ≤
    δ * ((ringToEdgesAuxQ first prev rest).foldl (fun acc e => acc + edgeL1LenQ e) 0 +
         (ringToEdgesAuxQ first' prev' rest').foldl (fun acc e => acc + edgeL1LenQ e) 0) := by
  induction hrest generalizing prev prev' with
  | nil =>
    rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq]
    simp only [ringToEdgesAuxQ, r_foldl_cons, List.foldl_nil, Rat.add_zero]
    exact quadArea2_bound hprev hfirst
  | cons next next' tl tl' hnext _ ih =>
    rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq]
    simp only [ringToEdgesAuxQ, r_foldl_cons]
    have hhead := quadArea2_bound hprev hnext; have htail := ih next next' hnext
    rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq] at htail
    rw [r_tele_split _ _ _ _ (area2TermQ first first') (area2TermQ prev prev')
      (area2TermQ next next')]
    have hsum := rat_add_le_add hhead htail; rw [← Rat.mul_add] at hsum
    have hrhs : edgeL1LenQ ⟨prev, next⟩ + edgeL1LenQ ⟨prev', next'⟩ +
        ((ringToEdgesAuxQ first next tl).foldl (fun acc e => acc + edgeL1LenQ e) 0 +
         (ringToEdgesAuxQ first' next' tl').foldl (fun acc e => acc + edgeL1LenQ e) 0) =
        edgeL1LenQ ⟨prev, next⟩ +
          (ringToEdgesAuxQ first next tl).foldl (fun acc e => acc + edgeL1LenQ e) 0 +
        (edgeL1LenQ ⟨prev', next'⟩ +
          (ringToEdgesAuxQ first' next' tl').foldl (fun acc e => acc + edgeL1LenQ e) 0) := by
      simp only [Rat.add_assoc, Rat.add_left_comm]
    exact Rat.le_trans (ratAbs_add_le _ _) (hrhs ▸ hsum)

private theorem snapRing_area_error_tight {ring ring' : List PtQ} {δ : Rat}
    (hpert : RingWithinLinfQ δ ring ring') :
    ratAbs (ringArea2Q ring' - ringArea2Q ring) ≤
    δ * (ringL1PerimQ ring + ringL1PerimQ ring') := by
  rw [← rat_neg_sub (ringArea2Q ring) (ringArea2Q ring'), ratAbs_neg]
  cases hpert with
  | nil =>
    unfold ringArea2Q ringL1PerimQ; simp only [ringToEdgesQ, totalArea2EdgesQ, List.foldl_nil]
    rw [Rat.sub_self, ratAbs_of_nonneg Rat.le_refl, Rat.add_zero, Rat.mul_zero]; exact Rat.le_refl
  | cons v0 v0' rest rest' hv0 hrest =>
    cases hrest with
    | nil =>
      unfold ringArea2Q ringL1PerimQ; simp only [ringToEdgesQ, totalArea2EdgesQ, List.foldl_nil]
      rw [Rat.sub_self, ratAbs_of_nonneg Rat.le_refl, Rat.add_zero, Rat.mul_zero]; exact Rat.le_refl
    | cons v1 v1' tl tl' hv1 htl =>
      unfold ringArea2Q ringL1PerimQ; rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq]
      simp only [ringToEdgesQ, r_foldl_cons]
      have hhead := quadArea2_bound hv0 hv1
      have htail := ringArea2Q_diff_aux v0 v0' v1 v1' tl tl' hv0 hv1 htl
      rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq] at htail
      have hts := r_tele_split (area2TermQ v0 v1)
        ((ringToEdgesAuxQ v0 v1 tl).foldl (fun acc e => acc + area2TermQ e.a e.b) 0)
        (area2TermQ v0' v1')
        ((ringToEdgesAuxQ v0' v1' tl').foldl (fun acc e => acc + area2TermQ e.a e.b) 0)
        (area2TermQ v0 v0') (area2TermQ v0 v0') (area2TermQ v1 v1')
      rw [Rat.sub_self, Rat.add_zero] at hts; rw [hts]
      have hsum := rat_add_le_add hhead htail; rw [← Rat.mul_add] at hsum
      have hrhs : edgeL1LenQ ⟨v0, v1⟩ + edgeL1LenQ ⟨v0', v1'⟩ +
          ((ringToEdgesAuxQ v0 v1 tl).foldl (fun acc e => acc + edgeL1LenQ e) 0 +
           (ringToEdgesAuxQ v0' v1' tl').foldl (fun acc e => acc + edgeL1LenQ e) 0) =
          edgeL1LenQ ⟨v0, v1⟩ +
            (ringToEdgesAuxQ v0 v1 tl).foldl (fun acc e => acc + edgeL1LenQ e) 0 +
          (edgeL1LenQ ⟨v0', v1'⟩ +
            (ringToEdgesAuxQ v0' v1' tl').foldl (fun acc e => acc + edgeL1LenQ e) 0) := by
        simp only [Rat.add_assoc, Rat.add_left_comm]
      exact Rat.le_trans (ratAbs_add_le _ _) (hrhs ▸ hsum)

private theorem ringL1PerimQ_nonneg (ring : List PtQ) : 0 ≤ ringL1PerimQ ring :=
  r_foldl_nonneg edgeL1LenQ (ringToEdgesQ ring) fun _ _ =>
    rat_add_nonneg (ratAbs_nonneg _) (ratAbs_nonneg _)

/--
  HEADLINE THEOREM 5 (`snapRing_area_error_bound`):
  Perturbing every vertex of a closed rational ring `ring` by at most `δ` per axis changes its
  doubled shoelace area by at most `2 * δ * (ringL1PerimQ ring + ringL1PerimQ ring')`
  (linearly bounded by `δ × perimeter`).
-/
public theorem snapRing_area_error_bound (ring ring' : List PtQ) (δ : Rat)
    (hδ : 0 ≤ δ) (hlen : ring.length = ring'.length)
    (hpert : ∀ (i : Nat) (hi : i < ring.length),
      ratAbs ((ring'[i]'(hlen ▸ hi)).x - ring[i].x) ≤ δ ∧
      ratAbs ((ring'[i]'(hlen ▸ hi)).y - ring[i].y) ≤ δ) :
    ratAbs (ringArea2Q ring' - ringArea2Q ring) ≤
      2 * δ * (ringL1PerimQ ring + ringL1PerimQ ring') := by
  have htight := snapRing_area_error_tight (ringWithinLinfQ_of_idx ring ring' δ hlen hpert)
  have hP := rat_add_nonneg (ringL1PerimQ_nonneg ring) (ringL1PerimQ_nonneg ring')
  have h2 : δ ≤ 2 * δ := by rw [rat_two_mul]; exact rat_le_add_of_nonneg_right hδ
  exact Rat.le_trans htight (rat_mul_le_mul_of_nonneg_right h2 hP)

private theorem subdivEdgeQ_area_perim {a b : PtQ} {mids : List PtQ} (h : SubdivEdgeQ a b mids) :
    totalArea2EdgesQ (chainEdgesQ a mids b) = area2TermQ a b ∧
    (chainEdgesQ a mids b).foldl (fun acc e => acc + edgeL1LenQ e) 0 = edgeL1LenQ ⟨a, b⟩ := by
  induction h with
  | nil a b =>
    rw [totalArea2EdgesQ_eq]; simp [chainEdgesQ, Rat.zero_add]
  | cons a b p t rest ht0 ht1 hp _ ih =>
    have h1t : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
    have hsub1 : ∀ u v : Rat, u + t * (v - u) - u = t * (v - u) := fun u v => by
      rw [Rat.add_comm u, r_add_sub_cancel]
    have hsub2 : ∀ u v : Rat, v - (u + t * (v - u)) = (1 - t) * (v - u) := fun u v => by
      rw [rat_sub_mul 1, Rat.one_mul, Rat.sub_eq_add_neg v, Rat.neg_add,
        ← Rat.add_assoc, ← Rat.sub_eq_add_neg v u, ← Rat.sub_eq_add_neg]
    have harea_split : area2TermQ a p + area2TermQ p b = area2TermQ a b := by
      have htri := triArea2_cross_id a p b
      have hcr0 : (p.x - a.x) * (b.y - p.y) - (p.y - a.y) * (b.x - p.x) = 0 := by
        rw [hp]; unfold ptQLerp; dsimp only
        rw [hsub1 a.x b.x, hsub1 a.y b.y, hsub2 a.x b.x, hsub2 a.y b.y,
          rat_mul4 t (b.x - a.x) (1 - t) (b.y - a.y),
          rat_mul4 t (b.y - a.y) (1 - t) (b.x - a.x),
          Rat.mul_comm (b.y - a.y) (b.x - a.x), Rat.sub_self]
      rw [hcr0, area2TermQ_rev a b] at htri
      have h1 := congrArg (· + area2TermQ a b) htri
      rwa [Rat.zero_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
    have hl1_split : edgeL1LenQ ⟨a, p⟩ + edgeL1LenQ ⟨p, b⟩ = edgeL1LenQ ⟨a, b⟩ := by
      unfold edgeL1LenQ; rw [hp]; unfold ptQLerp; dsimp only
      have hc : ∀ u v : Rat,
          ratAbs (u + t * (v - u) - u) + ratAbs (v - (u + t * (v - u))) = ratAbs (v - u) :=
        fun u v => by
          rw [hsub1 u v, hsub2 u v, ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg ht0,
            ratAbs_of_nonneg h1t, ← Rat.add_mul, Rat.add_comm t, rat_sub_add_cancel, Rat.one_mul]
      rw [rat_add4, hc a.x b.x, hc a.y b.y]
    rw [totalArea2EdgesQ_eq] at ih ⊢; simp only [chainEdgesQ, r_foldl_cons]
    exact ⟨by rw [ih.1]; exact harea_split, by rw [ih.2]; exact hl1_split⟩

private theorem subdivRingQ_area_perim {ring sub : List PtQ} (h : SubdivRingQ ring sub) :
    ringArea2Q sub = ringArea2Q ring ∧ ringL1PerimQ sub = ringL1PerimQ ring := by
  have haux : ∀ (first prev : PtQ) (rest subRest : List PtQ),
      SubdivRingAuxQ first prev rest subRest →
      ∀ tl, subRest = prev :: tl →
        totalArea2EdgesQ (ringToEdgesAuxQ first prev tl) =
          totalArea2EdgesQ (ringToEdgesAuxQ first prev rest) ∧
        (ringToEdgesAuxQ first prev tl).foldl (fun acc e => acc + edgeL1LenQ e) 0 =
          (ringToEdgesAuxQ first prev rest).foldl (fun acc e => acc + edgeL1LenQ e) 0 := by
    intro first prev rest subRest hs
    induction hs with
    | last prev mids hsub =>
      intro tl htl; injection htl with _ htl'; subst htl'; rw [ringToEdgesAuxQ_last_mids]
      have ⟨ha, hp⟩ := subdivEdgeQ_area_perim hsub
      rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq]; rw [totalArea2EdgesQ_eq] at ha
      simp only [ringToEdgesAuxQ, r_foldl_cons, List.foldl_nil, Rat.add_zero]
      exact ⟨ha, hp⟩
    | step prev next rest mids subRest hsub hrest ih =>
      intro tl htl; injection htl with _ htl'; subst htl'
      rcases subdivRingAuxQ_head hrest with ⟨tl2, htl2⟩
      have ⟨ihA, ihP⟩ := ih tl2 htl2; have ⟨hA, hP⟩ := subdivEdgeQ_area_perim hsub
      rw [htl2, ringToEdgesAuxQ_append_mids, totalArea2EdgesQ_eq, totalArea2EdgesQ_eq]
      rw [totalArea2EdgesQ_eq] at hA; rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq] at ihA
      refine ⟨?_, ?_⟩
      · rw [r_foldl_append, hA, ihA]; simp only [ringToEdgesAuxQ, r_foldl_cons]
      · rw [r_foldl_append, hP, ihP]; simp only [ringToEdgesAuxQ, r_foldl_cons]
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | single v => exact ⟨rfl, rfl⟩
  | ring v0 v1 rest mids subRest hsub hrest =>
    rcases subdivRingAuxQ_head hrest with ⟨tl, htl⟩
    have ⟨hA, hP⟩ := subdivEdgeQ_area_perim hsub
    have ⟨hAr, hPr⟩ := haux v0 v1 rest subRest hrest tl htl
    have hsplit : ringToEdgesQ (v0 :: (mids ++ v1 :: tl)) =
        chainEdgesQ v0 mids v1 ++ ringToEdgesAuxQ v0 v1 tl := by
      cases mids with
      | nil => rfl
      | cons p ms =>
        simp only [List.cons_append, ringToEdgesQ, chainEdgesQ, ringToEdgesAuxQ_append_mids]
    unfold ringArea2Q ringL1PerimQ
    rw [htl, hsplit, totalArea2EdgesQ_eq, totalArea2EdgesQ_eq]
    rw [totalArea2EdgesQ_eq] at hA; rw [totalArea2EdgesQ_eq, totalArea2EdgesQ_eq] at hAr
    refine ⟨?_, ?_⟩
    · rw [r_foldl_append, hA, hAr]; simp only [ringToEdgesQ, r_foldl_cons]
    · rw [r_foldl_append, hP, hPr]; simp only [ringToEdgesQ, r_foldl_cons]

/--
  Subdivided-and-snapped area error corollary (`snapSubdivRing_area_error_bound`):
  subdividing `ring` along its edges into `sub` and snapping every vertex of `sub` by at most
  `δ` per axis obeys the identical `2 * δ * (ringL1PerimQ ring + ringL1PerimQ ring')` bound.
-/
public theorem snapSubdivRing_area_error_bound (ring sub ring' : List PtQ) (δ : Rat)
    (hδ : 0 ≤ δ) (hsub : SubdivRingQ ring sub) (hpert : RingWithinLinfQ δ sub ring') :
    ratAbs (ringArea2Q ring' - ringArea2Q ring) ≤
      2 * δ * (ringL1PerimQ ring + ringL1PerimQ ring') := by
  have ⟨hA, hP⟩ := subdivRingQ_area_perim hsub; rw [← hA, ← hP]
  have hPer := rat_add_nonneg (ringL1PerimQ_nonneg sub) (ringL1PerimQ_nonneg ring')
  have h2 : δ ≤ 2 * δ := by rw [rat_two_mul]; exact rat_le_add_of_nonneg_right hδ
  exact Rat.le_trans (snapRing_area_error_tight hpert) (rat_mul_le_mul_of_nonneg_right h2 hPer)

end LeanQbe.T.Examples.Clipper2.Proofs
