/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Offset
public import LeanQbe.T.Examples.Clipper2.Ref.OffsetDrift
public import LeanQbe.T.Examples.Clipper2.Ref.OffsetGlobal
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.OffsetArithMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetGlobalMath: Machine-checked global Minkowski-disk
  sandwich theorems for convex-polygon offsetting across all 4 `JoinType`s (`Bevel`, `Round` +
  integer-grid `Offset_Round64`, `Square`, `Miter`) and exact geometric envelopes for all 3
  open-path `EndType` end caps (`Butt`, `Square`, `Round`).

  Headline theorems:
  1. `convexOffset_outer_disk_containment`
  2. `convexOffset_round_inner_sandwich`
  3. `convexOffset_square_and_miter_sandwiches`
  4. `openPath_endCaps_exact_envelopes`
  5. `offsetGlobal_nonvacuous_witnesses`

  Pure Lean 4 (`Init` only), `0` `omega`, `0` `grind`, `0` sorry, strictly `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Rat` & `VecQ` Algebraic Micro-Kit -/

private theorem og_two_mul_half : 2 * ((1 : Rat) / 2) = 1 :=
  rat_mul_div_cancel_left (by decide : (2 : Rat) ≠ 0)
private theorem og_half_add_half : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
  rw [← rat_two_mul, og_two_mul_half]
private theorem og_one_sub_half : (1 : Rat) - (1 : Rat) / 2 = (1 : Rat) / 2 := by
  conv => lhs; arg 1; rw [← og_half_add_half]
  exact rat_add_sub_cancel_l _ _
private theorem og_one_sub_two : (1 : Rat) - 2 * 1 = -1 := by
  rw [Rat.mul_one]; exact (Rat.intCast_sub 1 2).symm
private theorem og_half_nonneg : (0 : Rat) ≤ (1 : Rat) / 2 :=
  rat_div_nonneg (by decide) (by decide)
private theorem og_half_le_one : (1 : Rat) / 2 ≤ 1 :=
  rat_div_le_int (a := 1) (b := 2) (c := 1) (by decide) (by decide)
private theorem og_frac_mul {a b c d p q : Rat} (hp : a * c = p) (hq : b * d = q) :
    (a / b) * (c / d) = p / q := by rw [rat_div_mul_div_eq, hp, hq]
private theorem og_frac_add {a b d s : Rat} (hs : a + b = s) :
    a / d + b / d = s / d := by rw [← rat_add_div, hs]
private theorem og_frac_sub {a b d s : Rat} (hs : a - b = s) :
    a / d - b / d = s / d := by rw [← rat_sub_div, hs]
private theorem og_sq_add (a b : Rat) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, Rat.add_assoc (a * a),
    ← Rat.add_assoc (a * b) (a * b), ← rat_two_mul (a * b), ← Rat.add_assoc]
private theorem og_sq_diff (a b : Rat) : a * a - b * b = (a - b) * (a + b) := by
  rw [rat_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    Rat.sub_eq_add_neg (a * a + a * b), Rat.neg_add, rat_add4,
    Rat.add_assoc (a * a), ← Rat.add_assoc (-(a * b)) (a * b), Rat.neg_add_cancel,
    Rat.zero_add, ← Rat.sub_eq_add_neg]
private theorem og_sq_lt_sq {a b : Rat} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  rw [Rat.lt_iff_sub_pos, og_sq_diff]
  exact Rat.mul_pos ((Rat.lt_iff_sub_pos a b).mp hab)
    (rat_lt_of_lt_of_le (rat_lt_of_le_of_lt ha hab) (rat_le_add_of_nonneg_right ha))
private theorem og_le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b :=
  if hgt : b < a then absurd h (Rat.not_le.mpr (og_sq_lt_sq hb hgt)) else Rat.not_lt.mp hgt
private theorem og_abs_le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    ratAbs a ≤ b := og_le_of_sq_le hb (ratAbs_sq a ▸ h)
private theorem og_mul_nonpos_r {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have := rat_mul_le_mul_of_nonneg_right ha hb; rwa [Rat.zero_mul] at this
private theorem og_mul_nonpos_l {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have := rat_mul_le_mul_of_nonneg_left hb ha; rwa [Rat.mul_zero] at this
private theorem og_mul_neg_r {a b : Rat} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have hp := Rat.mul_pos (rat_neg_pos_of_neg ha) hb
  rw [Rat.neg_mul] at hp; have hlt := rat_neg_of_pos hp; rwa [Rat.neg_neg] at hlt
private theorem og_add_nonpos {a b : Rat} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have := rat_add_le_add ha hb; rwa [Rat.add_zero] at this
private theorem og_sub_add_pair (p1 p2 q1 q2 : Rat) :
    (p1 + p2) - (q1 + q2) = (p1 - q1) + (p2 - q2) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; exact rat_add4 p1 p2 (-q1) (-q2)
private theorem og_sub_five (a b c d e : Rat) :
    (a + b) - (c + d + e) = (a - c) - d + (b - e) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [Rat.add_assoc (-c) (-d) (-e), rat_add4 a b (-c) (-d + -e), Rat.add_comm b (-d + -e),
    Rat.add_assoc (-d) (-e) b, Rat.add_comm (-e) b, ← Rat.add_assoc (a + -c) (-d)]
private theorem og_one_sub_sq_two (t : Rat) :
    1 - (1 - 2 * t) * (1 - 2 * t) = 4 * t * (1 - t) := by
  rw [rat_sq_sub_expand, Rat.one_mul, Rat.one_mul, rat_mul4 2 t 2 t,
    show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm,
    ← Rat.mul_assoc 2 2 t, show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm,
    Rat.sub_eq_add_neg 1, Rat.sub_eq_add_neg 1, Rat.neg_add, Rat.neg_add, Rat.neg_neg,
    ← Rat.add_assoc 1 (-1 + 4 * t), ← Rat.add_assoc 1 (-1), Rat.add_neg_cancel, Rat.zero_add,
    rat_mul_sub (4 * t) 1 t, Rat.mul_one, Rat.mul_assoc 4 t t, Rat.sub_eq_add_neg]
private theorem og_one_sub_two_sq_le {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - 2 * t) * (1 - 2 * t) ≤ 1 :=
  (Rat.le_iff_sub_nonneg _ _).mpr (og_one_sub_sq_two t ▸
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) ht0) ((Rat.le_iff_sub_nonneg t 1).mp ht1))
private theorem og_convex_sq_1d (x y t : Rat) :
    (1 - t) * (x * x) + t * (y * y) -
      ((1 - t) * x + t * y) * ((1 - t) * x + t * y) =
      t * (1 - t) * ((x - y) * (x - y)) := by
  rw [og_sq_add, rat_mul4 (1 - t) x (1 - t) x, rat_mul4 t y t y,
    rat_mul4 (1 - t) x t y, Rat.mul_comm (1 - t) t, ← Rat.mul_assoc 2 (t * (1 - t)) (x * y),
    Rat.mul_comm 2 (t * (1 - t)), Rat.mul_assoc (t * (1 - t)) 2 (x * y), og_sub_five]
  have h1 : (1 - t) * (x * x) - (1 - t) * (1 - t) * (x * x) = t * (1 - t) * (x * x) := by
    rw [← rat_sub_mul]; congr 1
    conv => lhs; arg 1; rw [← Rat.mul_one (1 - t)]
    rw [← rat_mul_sub, Rat.sub_eq_add_neg 1 (1 - t), Rat.sub_eq_add_neg 1 t,
      Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, Rat.mul_comm]
  have h2 : t * (y * y) - t * t * (y * y) = t * (1 - t) * (y * y) := by
    rw [← rat_sub_mul]; congr 1
    conv => lhs; arg 1; rw [← Rat.mul_one t]
    rw [← rat_mul_sub]
  rw [h1, h2, rat_sq_sub_expand x y, Rat.mul_add (t * (1 - t)), rat_mul_sub (t * (1 - t))]
private theorem og_rot_normSq_id (x y c s : Rat) :
    (x * c - y * s) * (x * c - y * s) + (x * s + y * c) * (x * s + y * c) =
      (x * x + y * y) * (c * c + s * s) := by
  rw [rat_sq_sub_expand, og_sq_add, rat_mul4 x c x c, rat_mul4 y s y s,
    rat_mul4 x s x s, rat_mul4 y c y c,
    show (x * c) * (y * s) = (x * s) * (y * c) by
      rw [rat_mul4 x c y s, rat_mul4 x s y c, Rat.mul_comm c s]]
  have hcancel : (x * x * (c * c) - 2 * (x * s * (y * c)) + y * y * (s * s)) +
      (x * x * (s * s) + 2 * (x * s * (y * c)) + y * y * (c * c)) =
      (x * x * (c * c) + x * x * (s * s)) + (y * y * (c * c) + y * y * (s * s)) := by
    rw [rat_add4 (x * x * (c * c) - 2 * (x * s * (y * c))) (y * y * (s * s)),
      Rat.sub_eq_add_neg (x * x * (c * c)),
      rat_add4 (x * x * (c * c)) (-(2 * (x * s * (y * c)))) (x * x * (s * s)),
      Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm (y * y * (s * s))]
  rw [hcancel, ← Rat.mul_add, ← Rat.mul_add, ← Rat.add_mul]
private theorem og_cauchy_schwarz_id (ax ay bx by_ : Rat) :
    (ax * bx + ay * by_) * (ax * bx + ay * by_) +
      (ax * by_ - ay * bx) * (ax * by_ - ay * bx) =
      (ax * ax + ay * ay) * (bx * bx + by_ * by_) := by
  have h := og_rot_normSq_id ax ay by_ bx; rwa [Rat.add_comm, Rat.add_comm (by_ * by_)] at h
private theorem og_e1_normSq : (⟨1, 0⟩ : VecQ).normSq = 1 := by
  unfold VecQ.normSq; dsimp only; rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]
private theorem og_vec_normSq_nonneg (a : VecQ) : 0 ≤ a.normSq :=
  Rat.add_nonneg (rat_sq_nonneg a.x) (rat_sq_nonneg a.y)
private theorem og_vec_sub_add_cancel (v w : VecQ) : (v.add w).sub v = w := by
  cases v; cases w; unfold VecQ.add VecQ.sub; dsimp only
  rw [rat_add_sub_cancel_l, rat_add_sub_cancel_l]
private theorem og_vec_sub_decomp (a b c : VecQ) : a.sub c = (b.sub c).add (a.sub b) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩; rcases c with ⟨cx, cy⟩
  unfold VecQ.add VecQ.sub; dsimp only
  rw [Rat.add_comm (bx - cx), rat_sub_add_sub, Rat.add_comm (by_ - cy), rat_sub_add_sub]
private theorem og_vec_scale_scale (a : VecQ) (s1 s2 : Rat) :
    (a.scale s1).scale s2 = a.scale (s2 * s1) := by
  unfold VecQ.scale; dsimp only; rw [Rat.mul_assoc, Rat.mul_assoc]
private theorem og_vec_dot_symm (a b : VecQ) : a.dot b = b.dot a := by
  unfold VecQ.dot; rw [Rat.mul_comm a.x, Rat.mul_comm a.y]
private theorem og_vec_dot_add_l (a b c : VecQ) : (a.add b).dot c = a.dot c + b.dot c := by
  unfold VecQ.add VecQ.dot; dsimp only; rw [Rat.add_mul, Rat.add_mul]; exact rat_add4 ..
private theorem og_vec_dot_add_r (a b c : VecQ) : a.dot (b.add c) = a.dot b + a.dot c := by
  rw [og_vec_dot_symm, og_vec_dot_add_l, og_vec_dot_symm b a, og_vec_dot_symm c a]
private theorem og_vec_dot_scale_l (s : Rat) (a b : VecQ) :
    (a.scale s).dot b = s * a.dot b := by
  unfold VecQ.scale VecQ.dot; dsimp only; rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
private theorem og_vec_dot_scale_r (s : Rat) (a b : VecQ) :
    a.dot (b.scale s) = s * a.dot b := by
  rw [og_vec_dot_symm, og_vec_dot_scale_l, og_vec_dot_symm]
private theorem og_vec_dot_self (a : VecQ) : a.dot a = a.normSq := rfl
private theorem og_vec_normSq_scale (s : Rat) (a : VecQ) :
    (a.scale s).normSq = s * s * a.normSq := by
  rw [← og_vec_dot_self, og_vec_dot_scale_l, og_vec_dot_symm, og_vec_dot_scale_l,
    og_vec_dot_self, ← Rat.mul_assoc]
private theorem og_vec_normSq_add (a b : VecQ) :
    (a.add b).normSq = a.normSq + 2 * a.dot b + b.normSq := by
  unfold VecQ.add VecQ.normSq VecQ.dot; dsimp only
  rw [og_sq_add, og_sq_add, rat_add4 (a.x * a.x + 2 * (a.x * b.x)) (b.x * b.x),
    rat_add4 (a.x * a.x) (2 * (a.x * b.x)) (a.y * a.y) (2 * (a.y * b.y)), ← Rat.mul_add]
private theorem og_vec_normSq_sub (a b : VecQ) :
    (a.sub b).normSq = a.normSq - 2 * a.dot b + b.normSq := by
  unfold VecQ.sub VecQ.normSq VecQ.dot; dsimp only
  rw [rat_sq_sub_expand, rat_sq_sub_expand,
    rat_add4 (a.x * a.x - 2 * (a.x * b.x)) (b.x * b.x),
    Rat.sub_eq_add_neg (a.x * a.x), Rat.sub_eq_add_neg (a.y * a.y),
    rat_add4 (a.x * a.x) (-(2 * (a.x * b.x))) (a.y * a.y) (-(2 * (a.y * b.y))),
    ← Rat.neg_add, ← Rat.mul_add, ← Rat.sub_eq_add_neg]
private theorem og_vec_perpCW_normSq (u : VecQ) : u.perpCW.normSq = u.normSq := by
  unfold VecQ.perpCW VecQ.normSq; dsimp only
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm]
private theorem og_vec_perpCCW_normSq (u : VecQ) : u.perpCCW.normSq = u.normSq := by
  unfold VecQ.perpCCW VecQ.normSq; dsimp only
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm]
private theorem og_vec_dot_perpCW (u : VecQ) : u.dot u.perpCW = 0 := by
  unfold VecQ.perpCW VecQ.dot; dsimp only
  rw [Rat.mul_neg, Rat.mul_comm u.y u.x, Rat.add_neg_cancel]
private theorem og_vec_dot_perpCCW (u : VecQ) : u.dot u.perpCCW = 0 := by
  unfold VecQ.perpCCW VecQ.dot; dsimp only
  rw [Rat.mul_neg, Rat.mul_comm u.y u.x, Rat.neg_add_cancel]
private theorem og_vec_dot_sq_le (a b : VecQ) :
    a.dot b * a.dot b ≤ a.normSq * b.normSq :=
  og_cauchy_schwarz_id a.x a.y b.x b.y ▸
    rat_le_add_of_nonneg_right (a := a.dot b * a.dot b) (rat_sq_nonneg (a.x * b.y - a.y * b.x))
private theorem og_vec_dot_le_of_normSq {a b : VecQ} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) :
    a.dot b ≤ A * B := by
  apply og_le_of_sq_le (Rat.mul_nonneg hA hB)
  have hmul := Rat.le_trans (rat_mul_le_mul_of_nonneg_right ha (og_vec_normSq_nonneg b))
    (rat_mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg hA hA))
  rw [rat_mul4 A A B B] at hmul; exact Rat.le_trans (og_vec_dot_sq_le a b) hmul
private theorem og_vec_dot_ge_neg_of_normSq {a b : VecQ} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) :
    -(A * B) ≤ a.dot b := by
  have hneg_norm : (a.scale (-1)).normSq ≤ A * A := by
    rw [og_vec_normSq_scale, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul, Rat.one_mul]
    exact ha
  have h := og_vec_dot_le_of_normSq hA hB hneg_norm hb
  rw [og_vec_dot_scale_l, Rat.neg_mul, Rat.one_mul] at h
  have h2 := rat_neg_le_neg h; rwa [Rat.neg_neg] at h2
private theorem og_vec_add_normSq_le {a b : VecQ} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) :
    (a.add b).normSq ≤ (A + B) * (A + B) := by
  rw [og_vec_normSq_add, og_sq_add]
  have hd := rat_mul_le_mul_of_nonneg_left (og_vec_dot_le_of_normSq hA hB ha hb)
    (by decide : (0 : Rat) ≤ 2)
  exact rat_add_le_add (rat_add_le_add ha hd) hb
private theorem og_lerp_zero (p q : VecQ) : lerpQ p q 0 = p := by
  cases p; cases q; unfold lerpQ VecQ.add VecQ.scale; dsimp only
  rw [rat_sub_zero, Rat.one_mul, Rat.one_mul, Rat.zero_mul, Rat.zero_mul,
    Rat.add_zero, Rat.add_zero]
private theorem og_lerp_one (p q : VecQ) : lerpQ p q 1 = q := by
  cases p; cases q; unfold lerpQ VecQ.add VecQ.scale; dsimp only
  rw [Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.one_mul, Rat.one_mul,
    Rat.zero_add, Rat.zero_add]
private theorem og_lerp_sub_lerp (q1 q2 p1 p2 : VecQ) (t : Rat) :
    (lerpQ q1 q2 t).sub (lerpQ p1 p2 t) =
      ((q1.sub p1).scale (1 - t)).add ((q2.sub p2).scale t) := by
  unfold lerpQ VecQ.add VecQ.sub VecQ.scale; dsimp only
  congr 1 <;> (rw [og_sub_add_pair, ← rat_mul_sub, ← rat_mul_sub])
private theorem og_lerp_sub_const (q1 q2 v : VecQ) (t : Rat) :
    (lerpQ q1 q2 t).sub v = ((q1.sub v).scale (1 - t)).add ((q2.sub v).scale t) := by
  have hv : lerpQ v v t = v := by
    cases v; unfold lerpQ VecQ.add VecQ.scale; dsimp only
    rw [← Rat.add_mul, rat_sub_add_cancel, Rat.one_mul, ← Rat.add_mul, rat_sub_add_cancel,
      Rat.one_mul]
  conv => lhs; arg 2; rw [← hv]
  exact og_lerp_sub_lerp q1 q2 v v t
private theorem og_lerp_sub_dot (q1 q2 v n : VecQ) (t : Rat) :
    ((lerpQ q1 q2 t).sub v).dot n =
      (1 - t) * ((q1.sub v).dot n) + t * ((q2.sub v).dot n) := by
  rw [og_lerp_sub_const, og_vec_dot_add_l, og_vec_dot_scale_l, og_vec_dot_scale_l]
private theorem og_lerp_symm_add_sub (v a b : VecQ) (t : Rat) :
    (lerpQ ((v.add a).add b) ((v.add a).sub b) t).sub v =
      a.add (b.scale (1 - 2 * t)) := by
  unfold lerpQ VecQ.add VecQ.sub VecQ.scale; dsimp only
  have h1d : ∀ x y z : Rat,
      ((1 - t) * (x + y + z) + t * (x + y - z)) - x = y + (1 - 2 * t) * z := fun x y z => by
    rw [Rat.mul_add (1 - t), rat_mul_sub t, Rat.sub_eq_add_neg (t * (x + y)),
      rat_add4 ((1 - t) * (x + y)) ((1 - t) * z), ← Rat.add_mul (1 - t) t (x + y),
      rat_sub_add_cancel, Rat.one_mul, ← Rat.neg_mul t z, ← Rat.add_mul (1 - t) (-t) z,
      Rat.sub_eq_add_neg 1 t, Rat.add_assoc 1 (-t) (-t), ← Rat.neg_add,
      ← rat_two_mul t, ← Rat.sub_eq_add_neg, Rat.add_assoc x y, rat_add_sub_cancel_l]
  congr 1; exact h1d v.x a.x b.x; exact h1d v.y a.y b.y
private theorem og_lerp_symm_zero_add_sub (v b : VecQ) (t : Rat) :
    (lerpQ (v.add b) (v.sub b) t).sub v = b.scale (1 - 2 * t) := by
  have hv0 : v.add ⟨0, 0⟩ = v := by
    cases v; unfold VecQ.add; dsimp only; rw [Rat.add_zero, Rat.add_zero]
  have h := og_lerp_symm_add_sub v ⟨0, 0⟩ b t; rw [hv0] at h
  exact h.trans (by unfold VecQ.add; dsimp only; rw [Rat.zero_add, Rat.zero_add])
private theorem og_convex_normSq_le (a b : VecQ) (t Rsq : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a.normSq ≤ Rsq) (hb : b.normSq ≤ Rsq) :
    ((a.scale (1 - t)).add (b.scale t)).normSq ≤ Rsq := by
  have h1mt : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
  have hdiff : ((1 - t) * a.normSq + t * b.normSq) -
      ((a.scale (1 - t)).add (b.scale t)).normSq = t * (1 - t) * (a.sub b).normSq := by
    unfold VecQ.add VecQ.sub VecQ.scale VecQ.normSq; dsimp only
    rw [Rat.mul_add (1 - t), Rat.mul_add t, rat_add4 ((1 - t) * (a.x * a.x)),
      og_sub_add_pair, og_convex_sq_1d, og_convex_sq_1d, ← Rat.mul_add]
  have hcvx : ((a.scale (1 - t)).add (b.scale t)).normSq ≤ (1 - t) * a.normSq + t * b.normSq :=
    (Rat.le_iff_sub_nonneg _ _).mpr
      (hdiff ▸ Rat.mul_nonneg (Rat.mul_nonneg ht0 h1mt) (og_vec_normSq_nonneg (a.sub b)))
  have hbound : (1 - t) * a.normSq + t * b.normSq ≤ Rsq := by
    have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left ha h1mt)
      (rat_mul_le_mul_of_nonneg_left hb ht0)
    rwa [← Rat.add_mul, rat_sub_add_cancel, Rat.one_mul] at h
  exact Rat.le_trans hcvx hbound

/-! ## 1. Convex Half-Planes, Minkowski Disks & Chord Propagation -/

private theorem og_inConvexHalfPlanes_lerp (edges : List (VecQ × VecQ)) (p1 p2 : VecQ) (t : Rat)
    (hp1 : InConvexHalfPlanes edges p1) (hp2 : InConvexHalfPlanes edges p2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : InConvexHalfPlanes edges (lerpQ p1 p2 t) := by
  intro e he; rw [og_lerp_sub_dot]
  exact og_add_nonpos (og_mul_nonpos_l ((Rat.le_iff_sub_nonneg t 1).mp ht1) (hp1 e he))
    (og_mul_nonpos_l ht0 (hp2 e he))
private theorem og_withinDistSq_imp_inMinkowskiDiskSq (P : List VecQ)
    (edges : List (VecQ × VecQ)) (Rsq : Rat) (q : VecQ)
    (hP : ∀ v ∈ P, InConvexHalfPlanes edges v)
    (hq : WithinDistSqOfPolyQ P Rsq q) : InMinkowskiDiskSqQ edges Rsq q := by
  rcases hq with ⟨a, ha, b, hb, t, ht0, ht1, hdist⟩
  exact ⟨lerpQ a b t, og_inConvexHalfPlanes_lerp edges a b t (hP a ha) (hP b hb) ht0 ht1, hdist⟩
private theorem og_withinDist_imp_inMinkowskiDisk (P : List VecQ)
    (edges : List (VecQ × VecQ)) (R : Rat) (q : VecQ)
    (hP : ∀ v ∈ P, InConvexHalfPlanes edges v)
    (hq : WithinDistOfPolyQ P R q) : InMinkowskiDiskQ edges R q :=
  og_withinDistSq_imp_inMinkowskiDiskSq P edges (R * R) q hP hq
private theorem og_withinDistSq_of_vertex (P : List VecQ) (Rsq : Rat) (v q : VecQ)
    (hv : v ∈ P) (hd : (q.sub v).normSq ≤ Rsq) : WithinDistSqOfPolyQ P Rsq q :=
  ⟨v, hv, v, hv, 0, Rat.le_refl, by decide, by rwa [og_lerp_zero]⟩
private theorem og_withinDistSq_chord (P : List VecQ) (Rsq : Rat) (q1 q2 : VecQ) (t : Rat)
    (h1 : ∃ v1 ∈ P, (q1.sub v1).normSq ≤ Rsq) (h2 : ∃ v2 ∈ P, (q2.sub v2).normSq ≤ Rsq)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : WithinDistSqOfPolyQ P Rsq (lerpQ q1 q2 t) := by
  rcases h1 with ⟨v1, hv1, hd1⟩; rcases h2 with ⟨v2, hv2, hd2⟩
  refine ⟨v1, hv1, v2, hv2, t, ht0, ht1, ?_⟩
  rw [og_lerp_sub_lerp]; exact og_convex_normSq_le (q1.sub v1) (q2.sub v2) t Rsq ht0 ht1 hd1 hd2
private theorem og_inMinkowskiDisk_imp_expandedHalfPlanes (edges : List (VecQ × VecQ))
    (R : Rat) (q : VecQ) (hR : 0 ≤ R) (hUnit : ∀ e ∈ edges, e.2.normSq = 1)
    (hq : InMinkowskiDiskQ edges R q) : InExpandedHalfPlanes edges R q := by
  rcases hq with ⟨p, hp, hdist⟩; intro e he; rw [og_vec_sub_decomp q p e.1, og_vec_dot_add_l]
  have h2 : (q.sub p).dot e.2 ≤ R := by
    have h := og_vec_dot_le_of_normSq hR (by decide : (0 : Rat) ≤ 1) hdist
      (by rw [hUnit e he, Rat.one_mul]; exact Rat.le_refl)
    rwa [Rat.mul_one] at h
  have hs := rat_add_le_add (hp e he) h2; rwa [Rat.zero_add] at hs
private theorem og_normalCone_minkowski_dot_le (edges : List (VecQ × VecQ)) (v nk nj u q : VecQ)
    (R : Rat) (hR : 0 ≤ R) (hk : (v, nk) ∈ edges) (hj : (v, nj) ∈ edges)
    (huCone : InNormalConeQ nk nj u) (huUnit : u.normSq = 1)
    (hq : InMinkowskiDiskQ edges R q) : (q.sub v).dot u ≤ R := by
  rcases hq with ⟨p, hp, hdist⟩; rcases huCone with ⟨α, β, hα, hβ, rfl⟩
  rw [og_vec_sub_decomp q p v, og_vec_dot_add_l]
  have h1 : (p.sub v).dot ((nk.scale α).add (nj.scale β)) ≤ 0 := by
    rw [og_vec_dot_add_r, og_vec_dot_scale_r, og_vec_dot_scale_r]
    exact og_add_nonpos (og_mul_nonpos_l hα (hp (v, nk) hk)) (og_mul_nonpos_l hβ (hp (v, nj) hj))
  have h2 : (q.sub p).dot ((nk.scale α).add (nj.scale β)) ≤ R := by
    have h := og_vec_dot_le_of_normSq hR (by decide : (0 : Rat) ≤ 1) hdist
      (by rw [huUnit, Rat.one_mul]; exact Rat.le_refl)
    rwa [Rat.mul_one] at h
  have hs := rat_add_le_add h1 h2; rwa [Rat.zero_add] at hs
private theorem og_normalCone_add (nk nj u1 u2 : VecQ)
    (h1 : InNormalConeQ nk nj u1) (h2 : InNormalConeQ nk nj u2) :
    InNormalConeQ nk nj (u1.add u2) := by
  rcases h1 with ⟨α1, β1, hα1, hβ1, rfl⟩; rcases h2 with ⟨α2, β2, hα2, hβ2, rfl⟩
  refine ⟨α1 + α2, β1 + β2, Rat.add_nonneg hα1 hα2, Rat.add_nonneg hβ1 hβ2, ?_⟩
  unfold VecQ.add VecQ.scale; dsimp only
  congr 1 <;> (rw [Rat.add_mul, Rat.add_mul]; exact rat_add4 ..)
private theorem og_normalCone_scale (nk nj u : VecQ) (s : Rat)
    (hs : 0 ≤ s) (hu : InNormalConeQ nk nj u) : InNormalConeQ nk nj (u.scale s) := by
  rcases hu with ⟨α, β, hα, hβ, rfl⟩
  refine ⟨s * α, s * β, Rat.mul_nonneg hs hα, Rat.mul_nonneg hs hβ, ?_⟩
  unfold VecQ.add VecQ.scale; dsimp only
  congr 1 <;> (rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc])

/-! ## 2. Exact Rotation, Double-Angle Half-Step & Semicircle Half-Plane Theory -/

private theorem og_rotExactVec_scale (c s R : Rat) (v : VecQ) :
    rotExactVec c s (v.scale R) = (rotExactVec c s v).scale R := by
  unfold rotExactVec VecQ.scale; dsimp only; congr 1
  · rw [rat_mul_sub, Rat.mul_assoc, Rat.mul_assoc]
  · rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
private theorem og_rotExactIter_scale (c s R : Rat) (k : Nat) (v : VecQ) :
    rotExactIter c s k (v.scale R) = (rotExactIter c s k v).scale R := by
  induction k with | zero => rfl | succ k ih => unfold rotExactIter; rw [ih, og_rotExactVec_scale]
private theorem og_rotExactVec_normSq (c s : Rat) (hunit : c * c + s * s = 1) (v : VecQ) :
    (rotExactVec c s v).normSq = v.normSq := by
  unfold rotExactVec VecQ.normSq; dsimp only; rw [og_rot_normSq_id, hunit, Rat.mul_one]
private theorem og_rotExactIter_normSq (c s : Rat) (hunit : c * c + s * s = 1)
    (k : Nat) (v : VecQ) : (rotExactIter c s k v).normSq = v.normSq := by
  induction k with
  | zero => rfl | succ k ih => unfold rotExactIter; rw [og_rotExactVec_normSq c s hunit, ih]
private theorem og_rotExactVec_dot_self (c s : Rat) (v : VecQ) :
    v.dot (rotExactVec c s v) = c * v.normSq := by
  unfold rotExactVec VecQ.dot VecQ.normSq; dsimp only
  rw [rat_mul_sub, Rat.mul_add, Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc,
    ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm v.x v.y]
  have h1 : (v.x * v.x * c - v.y * v.x * s) + (v.y * v.x * s + v.y * v.y * c) =
      v.x * v.x * c + v.y * v.y * c := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc (v.x * v.x * c), ← Rat.add_assoc (-(v.y * v.x * s)),
      Rat.neg_add_cancel, Rat.zero_add]
  rw [h1, Rat.mul_comm (v.x * v.x) c, Rat.mul_comm (v.y * v.y) c]
private theorem og_doubleAngle_identities (cH sH : Rat) (hcs : cH * cH + sH * sH = 1) :
    let c := cH * cH - sH * sH; let s := 2 * cH * sH
    c * c + s * s = 1 ∧ 1 + c = 2 * (cH * cH) ∧ 1 - c = 2 * (sH * sH) := by
  dsimp only
  have h1add : 1 + (cH * cH - sH * sH) = 2 * (cH * cH) := by
    rw [← hcs, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (sH * sH) (cH * cH),
      Rat.add_comm (sH * sH) (cH * cH), Rat.add_assoc (cH * cH) (sH * sH),
      Rat.add_neg_cancel, Rat.add_zero, ← rat_two_mul]
  have h1sub : 1 - (cH * cH - sH * sH) = 2 * (sH * sH) := by
    rw [← hcs, Rat.sub_eq_add_neg (cH * cH + sH * sH), Rat.sub_eq_add_neg (cH * cH),
      Rat.neg_add, Rat.neg_neg, Rat.add_comm (cH * cH) (sH * sH), Rat.add_assoc (sH * sH),
      ← Rat.add_assoc (cH * cH) (-(cH * cH)), Rat.add_neg_cancel, Rat.zero_add, ← rat_two_mul]
  refine ⟨?_, h1add, h1sub⟩
  have hsq : (cH * cH - sH * sH) * (cH * cH - sH * sH) + (2 * cH * sH) * (2 * cH * sH) =
      (cH * cH + sH * sH) * (cH * cH + sH * sH) := by
    rw [rat_sq_sub_expand, og_sq_add, rat_mul4 (2 * cH) sH (2 * cH) sH,
      rat_mul4 2 cH 2 cH, show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm,
      Rat.mul_assoc 4 (cH * cH) (sH * sH), show (4 : Rat) = 2 + 2 from Rat.intCast_add 2 2,
      Rat.add_mul 2 2 (cH * cH * (sH * sH))]
    simp only [Rat.sub_eq_add_neg]
    rw [Rat.add_assoc ((cH * cH) * (cH * cH) + -(2 * (cH * cH * (sH * sH)))),
      Rat.add_comm (sH * sH * (sH * sH)), ← Rat.add_assoc,
      Rat.add_assoc ((cH * cH) * (cH * cH)),
      ← Rat.add_assoc (-(2 * (cH * cH * (sH * sH)))),
      Rat.neg_add_cancel, Rat.zero_add, Rat.add_assoc]
  rw [hsq, hcs, Rat.one_mul]

private theorem og_roundChordUnitNormal_spec (v nk : VecQ) (delta cH sH : Rat) (i : Nat)
    (hnk : nk.normSq = 1) (hcH : 0 < cH) (hcs : cH * cH + sH * sH = 1) :
    let c := cH * cH - sH * sH; let s := 2 * cH * sH
    let u := roundChordUnitNormal nk c s cH i
    let qi := v.add (rotExactIter c s i (nk.scale delta))
    let qi1 := v.add (rotExactIter c s (i + 1) (nk.scale delta))
    u.normSq = 1 ∧ (qi.sub v).dot u = delta * cH ∧ (qi1.sub v).dot u = delta * cH ∧
    (∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ((lerpQ qi qi1 t).sub v).dot u = delta * cH ∧
      (delta * cH) * (delta * cH) ≤ ((lerpQ qi qi1 t).sub v).normSq ∧
      ((lerpQ qi qi1 t).sub v).normSq ≤ delta * delta) := by
  rcases og_doubleAngle_identities cH sH hcs with ⟨hunit, h1add, _⟩
  let c := cH * cH - sH * sH; let s := 2 * cH * sH
  let ni := rotExactIter c s i nk; let ni1 := rotExactVec c s ni
  have hni_sq : ni.normSq = 1 := by
    dsimp only [ni]; rw [og_rotExactIter_normSq c s hunit i, hnk]
  have hni1_sq : ni1.normSq = 1 := by
    dsimp only [ni1]; rw [og_rotExactVec_normSq c s hunit, hni_sq]
  have hdot : ni.dot ni1 = c := by
    dsimp only [ni1]; rw [og_rotExactVec_dot_self, hni_sq, Rat.mul_one]
  have hsum_sq : (ni.add ni1).normSq = (2 * cH) * (2 * cH) := by
    rw [og_vec_normSq_add, hni_sq, hni1_sq, hdot, Rat.add_assoc 1 (2 * c) 1,
      Rat.add_comm (2 * c) 1, ← Rat.add_assoc 1 1, ← rat_two_mul 1, Rat.mul_one,
      show 2 + 2 * c = 2 * (1 + c) by rw [Rat.mul_add, Rat.mul_one],
      h1add, rat_mul4 2 cH 2 cH, Rat.mul_assoc 2 2]
  have h2cH_pos : 0 < 2 * cH := Rat.mul_pos (by decide) hcH
  have h2cH_ne : 2 * cH ≠ 0 := rat_ne_zero_of_pos h2cH_pos
  have hdiv_cH : (1 : Rat) / (2 * cH) * (2 * (cH * cH)) = cH := by
    rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc 2 cH cH, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ h2cH_ne, Rat.one_mul]
  have hu_sq : (roundChordUnitNormal nk c s cH i).normSq = 1 := by
    unfold roundChordUnitNormal
    change ((ni.add ni1).scale ((1 : Rat) / (2 * cH))).normSq = 1
    rw [og_vec_normSq_scale, hsum_sq, rat_div_mul_div_eq, Rat.one_mul, Rat.div_def, Rat.one_mul,
      Rat.inv_mul_cancel _ (rat_ne_zero_of_pos (Rat.mul_pos h2cH_pos h2cH_pos))]
  have hni_dot_u : ni.dot (roundChordUnitNormal nk c s cH i) = cH := by
    unfold roundChordUnitNormal; change ni.dot ((ni.add ni1).scale ((1 : Rat) / (2 * cH))) = cH
    rw [og_vec_dot_scale_r, og_vec_dot_add_r, og_vec_dot_self, hni_sq, hdot, h1add, hdiv_cH]
  have hni1_dot_u : ni1.dot (roundChordUnitNormal nk c s cH i) = cH := by
    unfold roundChordUnitNormal; change ni1.dot ((ni.add ni1).scale ((1 : Rat) / (2 * cH))) = cH
    rw [og_vec_dot_scale_r, og_vec_dot_add_r, og_vec_dot_symm ni1 ni, og_vec_dot_self,
      hni1_sq, hdot, Rat.add_comm c 1, h1add, hdiv_cH]
  have hqi_sub : (v.add (rotExactIter c s i (nk.scale delta))).sub v = ni.scale delta := by
    rw [og_vec_sub_add_cancel, og_rotExactIter_scale]
  have hqi1_sub : (v.add (rotExactIter c s (i + 1) (nk.scale delta))).sub v = ni1.scale delta := by
    rw [og_vec_sub_add_cancel, og_rotExactIter_scale]; rfl
  have hqi_dot : ((v.add (rotExactIter c s i (nk.scale delta))).sub v).dot
      (roundChordUnitNormal nk c s cH i) = delta * cH := by
    rw [hqi_sub, og_vec_dot_scale_l, hni_dot_u]
  have hqi1_dot : ((v.add (rotExactIter c s (i + 1) (nk.scale delta))).sub v).dot
      (roundChordUnitNormal nk c s cH i) = delta * cH := by
    rw [hqi1_sub, og_vec_dot_scale_l, hni1_dot_u]
  refine ⟨hu_sq, hqi_dot, hqi1_dot, fun t ht0 ht1 => ?_⟩
  have hlerp_dot : ((lerpQ (v.add (rotExactIter c s i (nk.scale delta)))
      (v.add (rotExactIter c s (i + 1) (nk.scale delta))) t).sub v).dot
      (roundChordUnitNormal nk c s cH i) = delta * cH := by
    rw [og_lerp_sub_dot, hqi_dot, hqi1_dot, ← Rat.add_mul, rat_sub_add_cancel, Rat.one_mul]
  have hlo : (delta * cH) * (delta * cH) ≤
      ((lerpQ (v.add (rotExactIter c s i (nk.scale delta)))
        (v.add (rotExactIter c s (i + 1) (nk.scale delta))) t).sub v).normSq := by
    have hcs2 := og_vec_dot_sq_le
      ((lerpQ (v.add (rotExactIter c s i (nk.scale delta)))
        (v.add (rotExactIter c s (i + 1) (nk.scale delta))) t).sub v)
      (roundChordUnitNormal nk c s cH i)
    rwa [hlerp_dot, hu_sq, Rat.mul_one] at hcs2
  have hhi : ((lerpQ (v.add (rotExactIter c s i (nk.scale delta)))
      (v.add (rotExactIter c s (i + 1) (nk.scale delta))) t).sub v).normSq ≤ delta * delta := by
    rw [og_lerp_sub_const, hqi_sub, hqi1_sub]
    apply og_convex_normSq_le _ _ t (delta * delta) ht0 ht1
    · rw [og_vec_normSq_scale, hni_sq, Rat.mul_one]; exact Rat.le_refl
    · rw [og_vec_normSq_scale, hni1_sq, Rat.mul_one]; exact Rat.le_refl
  exact ⟨hlerp_dot, hlo, hhi⟩
private theorem og_rot_basis_x (ux uy nx ny c s : Rat) :
    (ux * nx + uy * -ny) * c - (ux * ny + uy * nx) * s =
      (ux * c - uy * s) * nx + (ux * s + uy * c) * -ny := by
  rw [Rat.add_mul, Rat.add_mul, rat_sub_mul, Rat.add_mul, Rat.mul_neg, Rat.mul_neg,
    Rat.mul_neg, Rat.neg_mul, Rat.mul_assoc ux nx c, Rat.mul_assoc uy ny c,
    Rat.mul_assoc ux ny s, Rat.mul_assoc uy nx s, Rat.mul_comm nx c, Rat.mul_comm ny c,
    Rat.mul_comm ny s, Rat.mul_comm nx s, ← Rat.mul_assoc ux c nx, ← Rat.mul_assoc uy c ny,
    ← Rat.mul_assoc ux s ny, ← Rat.mul_assoc uy s nx]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [rat_add4 (ux * c * nx) (-(uy * c * ny)) (-(ux * s * ny)) (-(uy * s * nx)),
    Rat.add_comm (-(uy * c * ny)) (-(uy * s * nx)),
    rat_add4 (ux * c * nx) (-(uy * s * nx)) (-(ux * s * ny)) (-(uy * c * ny))]
private theorem og_rot_basis_y (ux uy nx ny c s : Rat) :
    (ux * nx + uy * -ny) * s + (ux * ny + uy * nx) * c =
      (ux * c - uy * s) * ny + (ux * s + uy * c) * nx := by
  rw [Rat.add_mul, Rat.add_mul, rat_sub_mul, Rat.add_mul, Rat.mul_neg, Rat.neg_mul,
    Rat.mul_assoc ux nx s, Rat.mul_assoc uy ny s, Rat.mul_assoc ux ny c, Rat.mul_assoc uy nx c,
    Rat.mul_comm nx s, Rat.mul_comm ny s, Rat.mul_comm ny c, Rat.mul_comm nx c,
    ← Rat.mul_assoc ux s nx, ← Rat.mul_assoc uy s ny, ← Rat.mul_assoc ux c ny,
    ← Rat.mul_assoc uy c nx]
  simp only [Rat.sub_eq_add_neg]
  rw [Rat.add_comm (ux * s * nx) (-(uy * s * ny)),
    rat_add4 (-(uy * s * ny)) (ux * s * nx) (ux * c * ny) (uy * c * nx),
    Rat.add_comm (-(uy * s * ny)) (ux * c * ny)]
private theorem og_rotExactIter_basis (c s : Rat) (k : Nat) (n : VecQ) :
    let u := rotExactIter c s k ⟨1, 0⟩
    rotExactIter c s k n = (n.scale u.x).add (n.perpCCW.scale u.y) := by
  induction k with
  | zero =>
    cases n; unfold rotExactIter VecQ.add VecQ.scale VecQ.perpCCW; dsimp only
    rw [Rat.one_mul, Rat.one_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
  | succ k ih =>
    unfold rotExactIter; dsimp only at ih ⊢; rw [ih]
    generalize rotExactIter c s k ⟨1, 0⟩ = u
    unfold rotExactVec VecQ.add VecQ.scale VecQ.perpCCW; dsimp only
    congr 1; exact og_rot_basis_x u.x u.y n.x n.y c s; exact og_rot_basis_y u.x u.y n.x n.y c s
private theorem og_rotExactIter_dot_perpCCW (c s R : Rat) (k : Nat) (norm : VecQ)
    (hnorm : norm.normSq = 1) :
    (rotExactIter c s k (norm.scale R)).dot norm.perpCCW =
      R * (rotExactIter c s k ⟨1, 0⟩).y := by
  rw [og_rotExactIter_scale, og_vec_dot_scale_l, og_rotExactIter_basis, og_vec_dot_add_l,
    og_vec_dot_scale_l, og_vec_dot_scale_l, og_vec_dot_perpCCW, og_vec_dot_self,
    og_vec_perpCCW_normSq, hnorm, Rat.mul_zero, Rat.zero_add, Rat.mul_one]
private theorem og_first_failure_aux (P : Nat → Prop) [DecidablePred P] :
    ∀ (a n : Nat), P a → ¬ P (a + n) →
      ∃ j : Nat, a ≤ j ∧ j < a + n ∧ (∀ i, a ≤ i → i ≤ j → P i) ∧ ¬ P (j + 1)
  | a, 0, hPa, hPn => absurd hPa (Nat.add_zero a ▸ hPn)
  | a, n + 1, hPa, hPn => by
    by_cases hPa1 : P (a + 1)
    · have hPn' : ¬ P ((a + 1) + n) := by rwa [Nat.add_assoc, Nat.add_comm 1 n]
      rcases og_first_failure_aux P (a + 1) n hPa1 hPn' with ⟨j, hj1, hjlt, hall, hfail⟩
      refine ⟨j, Nat.le_trans (Nat.le_succ a) hj1, ?_, fun i hai hij => ?_, hfail⟩
      · rwa [Nat.add_assoc, Nat.add_comm 1 n] at hjlt
      · exact if heq : i = a then heq ▸ hPa
          else hall i (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hai (Ne.symm heq))) hij
    · exact ⟨a, Nat.le_refl a, Nat.lt_add_of_pos_right (Nat.succ_pos n),
        fun i hai hij => (Nat.le_antisymm hij hai) ▸ hPa, hPa1⟩
private theorem og_first_failure (P : Nat → Prop) [DecidablePred P] {a b : Nat}
    (hab : a ≤ b) (hPa : P a) (hPb : ¬ P b) :
    ∃ j : Nat, a ≤ j ∧ j < b ∧ (∀ i, a ≤ i → i ≤ j → P i) ∧ ¬ P (j + 1) := by
  have hPb' : ¬ P (a + (b - a)) := by rwa [Nat.add_sub_cancel' hab]
  rcases og_first_failure_aux P a (b - a) hPa hPb' with ⟨j, haj, hjlt, hall, hfail⟩
  rw [Nat.add_sub_cancel' hab] at hjlt; exact ⟨j, haj, hjlt, hall, hfail⟩
private theorem og_rotExactIter_y_step_le (cH sH : Rat) (k : Nat)
    (hsH : 0 ≤ sH) (hcs : cH * cH + sH * sH = 1) :
    let c := cH * cH - sH * sH; let s := 2 * cH * sH
    ratAbs ((rotExactIter c s (k + 1) ⟨1, 0⟩).y - (rotExactIter c s k ⟨1, 0⟩).y) ≤ 2 * sH := by
  rcases og_doubleAngle_identities cH sH hcs with ⟨hunit, _, h1sub⟩
  let c := cH * cH - sH * sH; let s := 2 * cH * sH; let u := rotExactIter c s k ⟨1, 0⟩
  have hu_sq : u.normSq = 1 := by
    dsimp only [u]; rw [og_rotExactIter_normSq c s hunit k, og_e1_normSq]
  have hdiff_sq : ((rotExactVec c s u).sub u).normSq = (2 * sH) * (2 * sH) := by
    rw [og_vec_normSq_sub, og_rotExactVec_normSq c s hunit, hu_sq, og_vec_dot_symm,
      og_rotExactVec_dot_self, hu_sq, Rat.mul_one,
      Rat.sub_eq_add_neg 1 (2 * c), Rat.add_assoc 1 (-(2 * c)) 1,
      Rat.add_comm (-(2 * c)) 1, ← Rat.add_assoc 1 1, ← rat_two_mul 1, Rat.mul_one,
      ← Rat.sub_eq_add_neg, show 2 - 2 * c = 2 * (1 - c) by rw [rat_mul_sub 2 1 c, Rat.mul_one],
      h1sub, ← Rat.mul_assoc 2 2 (sH * sH), rat_mul4 2 sH 2 sH]
  have hy_sq : ((rotExactVec c s u).y - u.y) * ((rotExactVec c s u).y - u.y) ≤
      (2 * sH) * (2 * sH) := by
    rw [← hdiff_sq]; unfold VecQ.sub VecQ.normSq; dsimp only
    have h := rat_add_le_add (rat_sq_nonneg ((rotExactVec c s u).x - u.x))
      (Rat.le_refl (a := ((rotExactVec c s u).y - u.y) * ((rotExactVec c s u).y - u.y)))
    rwa [Rat.zero_add] at h
  exact og_abs_le_of_sq_le (Rat.mul_nonneg (by decide) hsH) hy_sq
private theorem og_rotExactIter_y_drift (cH sH : Rat) (hsH : 0 ≤ sH)
    (hcs : cH * cH + sH * sH = 1) :
    let c := cH * cH - sH * sH; let s := 2 * cH * sH
    ∀ {a b : Nat}, a ≤ b →
      ratAbs ((rotExactIter c s b ⟨1, 0⟩).y - (rotExactIter c s a ⟨1, 0⟩).y) ≤
        ((b - a : Nat) : Rat) * (2 * sH)
  | a, 0, hab => by
    have h0 : a = 0 := Nat.le_zero.mp hab; subst h0; simp only [Rat.sub_self, Nat.sub_self]
    rw [ratAbs_of_nonneg Rat.le_refl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    exact Rat.le_refl
  | a, m + 1, hab => by
    by_cases heq : a = m + 1
    · subst heq; simp only [Rat.sub_self, Nat.sub_self]
      rw [ratAbs_of_nonneg Rat.le_refl, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
      exact Rat.le_refl
    · have ham : a ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab heq)
      have htri := ratAbs_sub_le_tri
        (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) (m + 1) ⟨1, 0⟩).y
        (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) m ⟨1, 0⟩).y
        (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) a ⟨1, 0⟩).y
      have hsum := Rat.le_trans htri (rat_add_le_add
        (og_rotExactIter_y_step_le cH sH m hsH hcs) (og_rotExactIter_y_drift cH sH hsH hcs ham))
      rw [Nat.succ_sub ham, Nat.succ_eq_add_one, Rat.natCast_add,
        show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_comm]
      exact hsum
private theorem og_quad_gt_c {x y c s : Rat}
    (hxy : x * x + y * y = 1) (hcs : c * c + s * s = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hlt : x * c < y * s) : c < y := by
  have hsq : (x * c) * (x * c) < (y * s) * (y * s) := og_sq_lt_sq (Rat.mul_nonneg hx hc) hlt
  rw [rat_mul4 x c x c, rat_mul4 y s y s] at hsq
  have hx2 : x * x = 1 - y * y := by
    have := congrArg (· - y * y) hxy
    rwa [Rat.sub_eq_add_neg (x * x + y * y), Rat.add_assoc, Rat.add_neg_cancel,
      Rat.add_zero] at this
  rw [hx2, rat_sub_mul, Rat.one_mul] at hsq
  have h2 : c * c < y * y := by
    have hadd := Rat.add_lt_add_right (c := y * y * (c * c)).mpr hsq
    rwa [rat_sub_add_cancel, ← Rat.mul_add, Rat.add_comm (s * s), hcs, Rat.mul_one] at hadd
  exact if hle : y ≤ c then absurd h2 (Rat.not_lt.mpr (rat_sq_le_sq hy hle)) else Rat.not_le.mp hle
private theorem og_semicircle_y_nonneg (cH sH : Rat) (steps : Nat)
    (hcH : 0 < cH) (hsH : 0 ≤ sH) (hcs : cH * cH + sH * sH = 1)
    (hc_nn : 0 ≤ cH * cH - sH * sH)
    (hendX : (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) steps ⟨1, 0⟩).x ≤ 0)
    (hendY : 0 ≤ (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) steps ⟨1, 0⟩).y)
    (hlen : steps ≤ 4 ∨ (steps : Rat) * sH ≤ 2 * (cH * cH - sH * sH)) :
    ∀ k ≤ steps, 0 ≤ (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) k ⟨1, 0⟩).y := by
  rcases og_doubleAngle_identities cH sH hcs with ⟨hunit0, _, _⟩
  let c := cH * cH - sH * sH; let s := 2 * cH * sH
  have hunit : c * c + s * s = 1 := hunit0
  let u : Nat → VecQ := fun k => rotExactIter c s k ⟨1, 0⟩
  have hs_nn : 0 ≤ s := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt hcH)) hsH
  have hu_sq : ∀ k, (u k).x * (u k).x + (u k).y * (u k).y = 1 := fun k => by
    change (rotExactIter c s k ⟨1, 0⟩).normSq = 1
    rw [og_rotExactIter_normSq c s hunit k, og_e1_normSq]
  have hu0 : u 0 = ⟨1, 0⟩ := rfl
  have hu1 : u 1 = ⟨c, s⟩ := by
    change rotExactVec c s ⟨1, 0⟩ = ⟨c, s⟩; unfold rotExactVec; dsimp only
    rw [Rat.one_mul, Rat.zero_mul, rat_sub_zero, Rat.one_mul, Rat.zero_mul, Rat.add_zero]
  have hu2_y : (u 2).y = 2 * c * s := by
    change (rotExactVec c s (u 1)).y = 2 * c * s; rw [hu1]; unfold rotExactVec; dsimp only
    rw [Rat.mul_comm s c, ← rat_two_mul, ← Rat.mul_assoc]
  have hy0 : 0 ≤ (u 0).y := by rw [hu0]; exact Rat.le_refl
  have hy1 : 0 ≤ (u 1).y := by rw [hu1]; exact hs_nn
  have hy2 : 0 ≤ (u 2).y := by
    rw [hu2_y]; exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) hc_nn) hs_nn
  intro k hk
  by_cases hky : 0 ≤ (u k).y
  · exact hky
  · exfalso
    rcases og_first_failure (fun i => 0 ≤ (u i).y) (Nat.zero_le k) hy0 hky with
      ⟨a, _, hak, hya_all, hya1_neg⟩
    have hya_nn : 0 ≤ (u a).y := hya_all a (Nat.zero_le a) (Nat.le_refl a)
    have ha_lt_steps : a < steps := Nat.lt_of_lt_of_le hak hk
    have hya1_lt : (u (a + 1)).y < 0 := Rat.not_le.mp hya1_neg
    have hxa_lt : (u a).x < 0 :=
      if hge : 0 ≤ (u a).x then
        absurd (Rat.add_nonneg (Rat.mul_nonneg hge hs_nn) (Rat.mul_nonneg hya_nn hc_nn)) hya1_neg
      else Rat.not_le.mp hge
    have hxa1_le : (u (a + 1)).x ≤ 0 := by
      change (u a).x * c - (u a).y * s ≤ 0; rw [Rat.sub_eq_add_neg]
      exact og_add_nonpos (og_mul_nonpos_r (Rat.le_of_lt hxa_lt) hc_nn)
        (rat_neg_nonpos_of_nonneg (Rat.mul_nonneg hya_nn hs_nn))
    rcases hlen with hsmall | hbound
    · have ha_ge2 : 2 ≤ a := by
        cases a with
        | zero => exact absurd hy1 hya1_neg
        | succ a' => cases a' with
          | zero => exact absurd hy2 hya1_neg
          | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have ha1_lt_steps : a + 1 < steps :=
        Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ha_lt_steps) (fun heq => hya1_neg (heq ▸ hendY))
      have hst : steps = 4 :=
        Nat.le_antisymm hsmall (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ ha_ge2)
          ha1_lt_steps))
      have ha1_lt4 : a + 1 < 4 := hst ▸ ha1_lt_steps
      have ha_eq : a = 2 := Nat.le_antisymm
        (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ ha1_lt4)) ha_ge2
      subst hst; subst ha_eq
      have hy4_le : (u 4).y ≤ 0 :=
        og_add_nonpos (og_mul_nonpos_r hxa1_le hs_nn) (og_mul_nonpos_r (Rat.le_of_lt hya1_lt) hc_nn)
      have hc0 : c = 0 := by
        by_cases hcp : 0 < c
        · have hlt : (u 4).y < 0 := by
            change (u 3).x * s + (u 3).y * c < 0; rw [Rat.add_comm]
            have h := rat_add_lt_of_lt_of_le (og_mul_neg_r hya1_lt hcp)
              (og_mul_nonpos_r hxa1_le hs_nn)
            rwa [Rat.add_zero] at h
          exact absurd (Rat.le_antisymm hy4_le hendY) (fun e => Rat.lt_irrefl (e ▸ hlt))
        · exact Rat.le_antisymm (Rat.not_lt.mp hcp) hc_nn
      have hs1 : s = 1 := by
        have hs2 : s * s = 1 := by rw [← hunit, hc0, Rat.zero_mul, Rat.zero_add]
        exact Rat.le_antisymm
          (og_le_of_sq_le (by decide : (0 : Rat) ≤ 1) (by rw [hs2, Rat.one_mul]; exact Rat.le_refl))
          (og_le_of_sq_le hs_nn (by rw [hs2, Rat.one_mul]; exact Rat.le_refl))
      have hx4_pos : 0 < (u 4).x := by
        change 0 < (u 3).x * c - (u 3).y * s
        rw [hc0, hs1, Rat.mul_zero, Rat.mul_one, rat_zero_sub]; exact rat_neg_pos_of_neg hya1_lt
      exact (Rat.not_le.mpr hx4_pos) hendX
    · have hc_pos : 0 < c := by
        by_cases hcp : 0 < c
        · exact hcp
        · exfalso
          have hc0 : c = 0 := Rat.le_antisymm (Rat.not_lt.mp hcp) hc_nn
          have hsH_pos : 0 < sH := by
            by_cases hs0 : sH = 0
            · have hcH2 : cH * cH = 1 := by rw [← hcs, hs0, Rat.zero_mul, Rat.add_zero]
              have hc1 : c = 1 := by dsimp only [c]; rw [hcH2, hs0, Rat.zero_mul, rat_sub_zero]
              rw [hc1] at hc0; exact absurd hc0 (by decide)
            · exact rat_lt_of_le_ne hsH (Ne.symm hs0)
          have hpos := Rat.mul_pos (rat_natCast_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) ha_lt_steps))
            hsH_pos
          have hbd : (steps : Rat) * sH ≤ 2 * c := hbound
          rw [hc0, Rat.mul_zero] at hbd; exact (Rat.not_le.mpr hpos) hbd
      have hx0_nn : 0 ≤ (u 0).x := by rw [hu0]; decide
      rcases og_first_failure (fun i => 0 ≤ (u i).x) (Nat.zero_le a) hx0_nn
          (Rat.not_le.mpr hxa_lt) with ⟨i1, _, hi1_lt_a, hxi1_all, hxi1p_neg⟩
      have hi1_lt : (u i1).x * c < (u i1).y * s := by
        have hp : 0 < -((u i1).x * c - (u i1).y * s) := rat_neg_pos_of_neg (Rat.not_le.mp hxi1p_neg)
        rw [rat_neg_sub] at hp; exact (Rat.lt_iff_sub_pos _ _).mpr hp
      have hyi1_gt_c : c < (u i1).y :=
        og_quad_gt_c (hu_sq i1) hunit (hxi1_all i1 (Nat.zero_le i1) (Nat.le_refl i1))
          (hya_all i1 (Nat.zero_le i1) (Nat.le_of_lt hi1_lt_a)) hc_nn hi1_lt
      rcases og_first_failure (fun i => (u i).y < 0) (Nat.succ_le_of_lt ha_lt_steps)
          hya1_lt (Rat.not_lt.mpr hendY) with ⟨i4, ha1_le_i4, hi4_lt_st, hyi4_all, hyi4p_nn_not⟩
      have hyi4_lt : (u i4).y < 0 := hyi4_all i4 ha1_le_i4 (Nat.le_refl i4)
      have hxi4_pos : 0 < (u i4).x := by
        by_cases hle : (u i4).x ≤ 0
        · have hlt : (u (i4 + 1)).y < 0 := by
            change (u i4).x * s + (u i4).y * c < 0; rw [Rat.add_comm]
            have h := rat_add_lt_of_lt_of_le (og_mul_neg_r hyi4_lt hc_pos)
              (og_mul_nonpos_r hle hs_nn)
            rwa [Rat.add_zero] at h
          exact absurd (Rat.not_lt.mp hyi4p_nn_not) (Rat.not_le.mpr hlt)
        · exact Rat.not_le.mp hle
      rcases og_first_failure (fun i => (u i).x ≤ 0) ha1_le_i4 hxa1_le
          (Rat.not_le.mpr hxi4_pos) with ⟨i3, ha1_le_i3, hi3_lt_i4, hxi3_all, hxi3p_pos_not⟩
      have hxi3_le : (u i3).x ≤ 0 := hxi3_all i3 ha1_le_i3 (Nat.le_refl i3)
      have hyi3_lt : (u i3).y < 0 := hyi4_all i3 ha1_le_i3 (Nat.le_of_lt hi3_lt_i4)
      have hi3_lt_neg : (-(u i3).x) * c < (-(u i3).y) * s := by
        have hpos : 0 < (u i3).x * c - (u i3).y * s := Rat.not_le.mp hxi3p_pos_not
        rw [Rat.lt_iff_sub_pos, Rat.neg_mul, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg,
          Rat.add_comm, ← Rat.sub_eq_add_neg]; exact hpos
      have hsq_neg : (-(u i3).x) * (-(u i3).x) + (-(u i3).y) * (-(u i3).y) = 1 := by
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        exact hu_sq i3
      have hny3_gt_c : c < -(u i3).y :=
        og_quad_gt_c hsq_neg hunit
          (by have := rat_neg_le_neg hxi3_le; rwa [Rat.neg_zero] at this)
          (Rat.le_of_lt (rat_neg_pos_of_neg hyi3_lt)) hc_nn hi3_lt_neg
      have hi1_le_i3 : i1 ≤ i3 :=
        Nat.le_trans (Nat.le_of_lt hi1_lt_a) (Nat.le_trans (Nat.le_succ a) ha1_le_i3)
      have hi3_le_st : i3 ≤ steps := Nat.le_of_lt (Nat.lt_trans hi3_lt_i4 hi4_lt_st)
      have hd1 := og_rotExactIter_y_drift cH sH hsH hcs (Nat.zero_le i1)
      have hd2 := og_rotExactIter_y_drift cH sH hsH hcs hi1_le_i3
      have hd3 := og_rotExactIter_y_drift cH sH hsH hcs hi3_le_st
      have hb1 : c < ((i1 : Nat) : Rat) * (2 * sH) := by
        have hsub : (u i1).y - (u 0).y = (u i1).y := by rw [hu0]; exact rat_sub_zero _
        rw [Nat.sub_zero, hsub] at hd1; exact rat_lt_of_lt_of_le hyi1_gt_c (ratAbs_le_iff.mp hd1).2
      have hb2 : 2 * c < ((i3 - i1 : Nat) : Rat) * (2 * sH) := by
        have hsum : 2 * c < (u i1).y - (u i3).y := by
          rw [rat_two_mul, Rat.sub_eq_add_neg]
          exact rat_add_lt_of_lt_of_le hyi1_gt_c (Rat.le_of_lt hny3_gt_c)
        have hneg := rat_neg_le_neg (ratAbs_le_iff.mp hd2).1
        rw [Rat.neg_neg, rat_neg_sub] at hneg; exact rat_lt_of_lt_of_le hsum hneg
      have hb3 : c < ((steps - i3 : Nat) : Rat) * (2 * sH) := by
        have hsum : c < (u steps).y - (u i3).y := by
          rw [Rat.sub_eq_add_neg]
          have h := rat_add_lt_of_lt_of_le hny3_gt_c hendY; rwa [Rat.add_zero, Rat.add_comm] at h
        exact rat_lt_of_lt_of_le hsum (ratAbs_le_iff.mp hd3).2
      have htot_lt : 4 * c < (steps : Rat) * (2 * sH) := by
        have h123 := rat_add_lt_of_lt_of_le (rat_add_lt_of_lt_of_le hb1 (Rat.le_of_lt hb2))
          (Rat.le_of_lt hb3)
        have hL : c + 2 * c + c = 4 * c := by
          rw [Rat.add_comm c (2 * c), Rat.add_assoc (2 * c), ← rat_two_mul c,
            ← Rat.add_mul 2 2 c, show (2 : Rat) + 2 = 4 from (Rat.intCast_add 2 2).symm]
        have hN : i1 + (i3 - i1) + (steps - i3) = steps := by
          rw [Nat.add_sub_cancel' hi1_le_i3, Nat.add_sub_cancel' hi3_le_st]
        have hR : ((i1 : Nat) : Rat) * (2 * sH) + ((i3 - i1 : Nat) : Rat) * (2 * sH) +
            ((steps - i3 : Nat) : Rat) * (2 * sH) = (steps : Rat) * (2 * sH) := by
          rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.natCast_add, ← Rat.natCast_add, hN]
        rwa [hL, hR] at h123
      have htot_le : (steps : Rat) * (2 * sH) ≤ 4 * c := by
        have h1 := rat_mul_le_mul_of_nonneg_left hbound (by decide : (0 : Rat) ≤ 2)
        rwa [← Rat.mul_assoc 2 (steps : Rat) sH, Rat.mul_comm 2 (steps : Rat),
          Rat.mul_assoc (steps : Rat) 2 sH, ← Rat.mul_assoc 2 2 c,
          show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm] at h1
      exact (Rat.not_le.mpr htot_lt) htot_le

/-! ## 3. Exact `DoSquare` & `DoMiter` Vertex Envelopes -/

private theorem og_clamp01Q_bounds (t : Rat) : 0 ≤ clamp01Q t ∧ clamp01Q t ≤ 1 := by
  unfold clamp01Q
  by_cases h1 : t ≤ 0
  · rw [ite_eq_left h1]; exact ⟨Rat.le_refl, by decide⟩
  · rw [ite_eq_right h1]
    by_cases h2 : t ≥ 1
    · rw [ite_eq_left h2]; exact ⟨by decide, Rat.le_refl⟩
    · rw [ite_eq_right h2]
      exact ⟨Rat.le_of_lt (Rat.not_le.mp h1), Rat.le_of_lt (Rat.not_le.mp h2)⟩
private theorem og_lerp_eq_add_mul (a b t : Rat) : a + t * (b - a) = (1 - t) * a + t * b := by
  rw [rat_mul_sub t b a, rat_sub_mul 1 t a, Rat.one_mul, Rat.sub_eq_add_neg (t * b),
    Rat.sub_eq_add_neg a, Rat.add_comm (t * b) (-(t * a)), ← Rat.add_assoc]
private theorem og_tangentSeg_bounds (v u : VecQ) (delta lam : Rat)
    (hu : u.normSq = 1) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let ptQ := v.add (u.scale (ratAbs delta))
    let p := lerpQ (ptQ.add (u.perpCW.scale delta)) (ptQ.sub (u.perpCW.scale delta)) lam
    (p.sub v).dot u = ratAbs delta ∧
    delta * delta ≤ (p.sub v).normSq ∧ (p.sub v).normSq ≤ 2 * delta * delta := by
  dsimp only
  let ptQ := v.add (u.scale (ratAbs delta))
  let p := lerpQ (ptQ.add (u.perpCW.scale delta)) (ptQ.sub (u.perpCW.scale delta)) lam
  have hsub : p.sub v = (u.scale (ratAbs delta)).add (u.perpCW.scale ((1 - 2 * lam) * delta)) := by
    dsimp only [p, ptQ]; rw [og_lerp_symm_add_sub, og_vec_scale_scale]
  have hnorm : (p.sub v).normSq =
      delta * delta + (1 - 2 * lam) * (1 - 2 * lam) * (delta * delta) := by
    rw [hsub, og_vec_normSq_add, og_vec_normSq_scale, og_vec_normSq_scale,
      og_vec_dot_scale_l, og_vec_dot_scale_r, og_vec_dot_perpCW, og_vec_perpCW_normSq, hu,
      Rat.mul_one, Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero,
      ratAbs_sq, rat_mul4 (1 - 2 * lam) delta (1 - 2 * lam) delta]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub, og_vec_dot_add_l, og_vec_dot_scale_l, og_vec_dot_scale_l, og_vec_dot_self,
      og_vec_dot_symm u.perpCW u, og_vec_dot_perpCW, hu, Rat.mul_one, Rat.mul_zero, Rat.add_zero]
  · rw [hnorm]
    exact rat_le_add_of_nonneg_right
      (Rat.mul_nonneg (rat_sq_nonneg (1 - 2 * lam)) (rat_sq_nonneg delta))
  · rw [hnorm]
    have h2 := rat_mul_le_mul_of_nonneg_right (og_one_sub_two_sq_le h0 h1) (rat_sq_nonneg delta)
    rw [Rat.one_mul] at h2
    have hsum := rat_add_le_add (Rat.le_refl (a := delta * delta)) h2
    rwa [← rat_two_mul, ← Rat.mul_assoc 2 delta delta] at hsum
private theorem og_doSquareQ_both_bounds (v pk nk u : VecQ) (delta : Rat)
    (hu : u.normSq = 1) :
    let (p1, p2) := doSquareQ v pk nk u delta
    (p1.sub v).dot u = ratAbs delta ∧ delta * delta ≤ (p1.sub v).normSq ∧
    (p1.sub v).normSq ≤ 2 * delta * delta ∧
    (p2.sub v).dot u = ratAbs delta ∧ delta * delta ≤ (p2.sub v).normSq ∧
    (p2.sub v).normSq ≤ 2 * delta * delta := by
  let ptQ := v.add (u.scale (ratAbs delta))
  let pt1 := ptQ.add (u.perpCW.scale delta); let pt2 := ptQ.sub (u.perpCW.scale delta)
  have hmid : lerpQ pt1 pt2 ((1 : Rat) / 2) = ptQ := by
    have h1d : ∀ a b : Rat, (1 : Rat) / 2 * (a + b) + (1 : Rat) / 2 * (a - b) = a := fun a b => by
      rw [Rat.mul_add, rat_mul_sub, Rat.sub_eq_add_neg,
        rat_add4 ((1 : Rat) / 2 * a) ((1 : Rat) / 2 * b),
        Rat.add_neg_cancel, Rat.add_zero, ← Rat.add_mul, og_half_add_half, Rat.one_mul]
    change lerpQ pt1 pt2 ((1 : Rat) / 2) = ⟨ptQ.x, ptQ.y⟩
    unfold pt1 pt2 lerpQ VecQ.add VecQ.sub VecQ.scale; dsimp only; rw [og_one_sub_half]
    congr 1; exact h1d ptQ.x (delta * u.perpCW.x); exact h1d ptQ.y (delta * u.perpCW.y)
  have hrefl : ∀ lam : Rat, (lerpQ pt1 pt2 lam).reflect ptQ = lerpQ pt1 pt2 (1 - lam) := by
    intro lam; unfold VecQ.reflect lerpQ pt1 pt2 VecQ.add VecQ.sub VecQ.scale; dsimp only
    have h1d : ∀ a b : Rat,
        a + (a - ((1 - lam) * (a + b) + lam * (a - b))) =
          (1 - (1 - lam)) * (a + b) + (1 - lam) * (a - b) := fun a b => by
      have h1ml : 1 - (1 - lam) = lam := by
        rw [Rat.sub_eq_add_neg 1 (1 - lam), Rat.sub_eq_add_neg 1 lam, Rat.neg_add, Rat.neg_neg,
          ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [h1ml, Rat.mul_add (1 - lam), rat_mul_sub lam, Rat.mul_add lam, rat_mul_sub (1 - lam)]
      have hL : (1 - lam) * a + (1 - lam) * b + (lam * a - lam * b) =
          a + ((1 - lam) * b - lam * b) := by
        rw [Rat.sub_eq_add_neg (lam * a), rat_add4 ((1 - lam) * a) ((1 - lam) * b),
          ← Rat.add_mul (1 - lam) lam a, rat_sub_add_cancel, Rat.one_mul, ← Rat.sub_eq_add_neg]
      have hR : lam * a + lam * b + ((1 - lam) * a - (1 - lam) * b) =
          a + (lam * b - (1 - lam) * b) := by
        rw [Rat.sub_eq_add_neg ((1 - lam) * a), rat_add4 (lam * a) (lam * b),
          ← Rat.add_mul lam (1 - lam) a, Rat.add_comm lam (1 - lam), rat_sub_add_cancel,
          Rat.one_mul, ← Rat.sub_eq_add_neg]
      rw [hL, hR, Rat.sub_eq_add_neg a (a + _), Rat.neg_add, ← Rat.add_assoc a (-a),
        Rat.add_neg_cancel, Rat.zero_add, rat_neg_sub]
    congr 1; exact h1d ptQ.x (delta * u.perpCW.x); exact h1d ptQ.y (delta * u.perpCW.y)
  have hex : ∃ lam : Rat, 0 ≤ lam ∧ lam ≤ 1 ∧
      (doSquareQ v pk nk u delta).1 = lerpQ pt1 pt2 lam := by
    unfold doSquareQ lineIntersectClampedQ; dsimp only
    let dx1 := pt2.x - pt1.x; let dy1 := pt2.y - pt1.y
    let pt3 := pk.add (nk.scale delta); let pt4 := v.add (nk.scale delta)
    let dx2 := pt4.x - pt3.x; let dy2 := pt4.y - pt3.y; let det := dy1 * dx2 - dy2 * dx1
    by_cases hdet : (det == 0) = true
    · rw [ite_eq_left hdet]; exact ⟨(1 : Rat) / 2, og_half_nonneg, og_half_le_one, hmid.symm⟩
    · rw [ite_eq_right hdet]
      let tc := clamp01Q (((pt1.x - pt3.x) * dy2 - (pt1.y - pt3.y) * dx2) / det)
      have htc := og_clamp01Q_bounds (((pt1.x - pt3.x) * dy2 - (pt1.y - pt3.y) * dx2) / det)
      refine ⟨tc, htc.1, htc.2, ?_⟩
      unfold lerpQ VecQ.add VecQ.scale; dsimp only [dx1, dy1]
      congr 1; exact og_lerp_eq_add_mul pt1.x pt2.x tc; exact og_lerp_eq_add_mul pt1.y pt2.y tc
  rcases hex with ⟨lam, h0, h1, hp1⟩
  have hp2 : (doSquareQ v pk nk u delta).2 = lerpQ pt1 pt2 (1 - lam) := by
    change (doSquareQ v pk nk u delta).1.reflect ptQ = _; rw [hp1, hrefl]
  have hb1 := og_tangentSeg_bounds v u delta lam hu h0 h1
  have h1m0 : 0 ≤ 1 - lam := (Rat.le_iff_sub_nonneg lam 1).mp h1
  have h1m1 : 1 - lam ≤ 1 := by
    have h := rat_add_le_add (Rat.le_refl (a := (1 : Rat))) (rat_neg_nonpos_of_nonneg h0)
    rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at h
  have hb2 := og_tangentSeg_bounds v u delta (1 - lam) hu h1m0 h1m1
  dsimp only; rw [hp1, hp2]
  exact ⟨hb1.1, hb1.2.1, hb1.2.2, hb2.1, hb2.2.1, hb2.2.2⟩

private theorem og_doMiterQ_exact_bounds (v nk nj : VecQ) (delta miterLimit : Rat)
    (hML : 0 < miterLimit) (hnk : nk.normSq = 1) (hnj : nj.normSq = 1)
    (hgate : 2 / (miterLimit * miterLimit) ≤ 1 + nk.dot nj) :
    let M := doMiterQ v nk nj delta
    (M.sub v).dot nk = delta ∧ (M.sub v).dot nj = delta ∧
    delta * delta ≤ (M.sub v).normSq ∧
    (M.sub v).normSq ≤ (miterLimit * delta) * (miterLimit * delta) := by
  have hML2 : 0 < miterLimit * miterLimit := Rat.mul_pos hML hML
  have h2ML2 : 0 < 2 / (miterLimit * miterLimit) := rat_div_pos_rat (by decide) hML2
  have hden_pos : 0 < 1 + nk.dot nj := rat_lt_of_lt_of_le h2ML2 hgate
  have hden_ne : 1 + nk.dot nj ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hsub : (doMiterQ v nk nj delta).sub v = (nk.add nj).scale (delta / (1 + nk.dot nj)) := by
    unfold doMiterQ; rw [og_vec_sub_add_cancel, Rat.add_comm (nk.dot nj) 1]
  have hdotk : ((doMiterQ v nk nj delta).sub v).dot nk = delta := by
    rw [hsub, og_vec_dot_scale_l, og_vec_dot_add_l, og_vec_dot_self, hnk, og_vec_dot_symm nj nk,
      rat_div_mul_cancel hden_ne]
  have hdotj : ((doMiterQ v nk nj delta).sub v).dot nj = delta := by
    rw [hsub, og_vec_dot_scale_l, og_vec_dot_add_l, og_vec_dot_self, hnj,
      Rat.add_comm (nk.dot nj) 1, rat_div_mul_cancel hden_ne]
  have hnorm : ((doMiterQ v nk nj delta).sub v).normSq = 2 * delta * delta / (1 + nk.dot nj) := by
    rw [hsub, og_vec_normSq_scale, og_vec_normSq_add, hnk, hnj,
      Rat.add_assoc 1 (2 * nk.dot nj) 1, Rat.add_comm (2 * nk.dot nj) 1, ← Rat.add_assoc 1 1,
      ← rat_two_mul 1, Rat.mul_one,
      show 2 + 2 * nk.dot nj = 2 * (1 + nk.dot nj) by rw [Rat.mul_add, Rat.mul_one],
      rat_div_mul_div_eq, Rat.div_def, Rat.div_def, rat_mul_inv hden_ne hden_ne,
      Rat.mul_assoc (delta * delta), Rat.mul_comm ((1 + nk.dot nj)⁻¹ * (1 + nk.dot nj)⁻¹),
      ← Rat.mul_assoc (2 * (1 + nk.dot nj)), Rat.mul_assoc 2 (1 + nk.dot nj) (1 + nk.dot nj)⁻¹,
      Rat.mul_inv_cancel _ hden_ne, Rat.mul_one, ← Rat.mul_assoc (delta * delta),
      Rat.mul_comm (delta * delta) 2, ← Rat.mul_assoc 2 delta delta]
  have hlo : delta * delta ≤ ((doMiterQ v nk nj delta).sub v).normSq := by
    have hcs := og_vec_dot_sq_le ((doMiterQ v nk nj delta).sub v) nk
    rwa [hdotk, hnk, Rat.mul_one] at hcs
  have hhi : ((doMiterQ v nk nj delta).sub v).normSq ≤
      (miterLimit * delta) * (miterLimit * delta) := by
    rw [hnorm, rat_mul4 miterLimit delta miterLimit delta]
    have hinv : 2 / (1 + nk.dot nj) ≤ miterLimit * miterLimit := by
      have h1 := rat_div_le_left (by decide : (0 : Rat) ≤ 2) h2ML2 hgate
      have hR : 2 / (2 / (miterLimit * miterLimit)) = miterLimit * miterLimit := by
        rw [Rat.div_def, Rat.div_def,
          rat_mul_inv (by decide) (rat_ne_zero_of_pos (Rat.inv_pos.mpr hML2)), Rat.inv_inv,
          ← Rat.mul_assoc, Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
      rwa [hR] at h1
    have hm := rat_mul_le_mul_of_nonneg_right hinv (rat_sq_nonneg delta)
    rwa [Rat.div_def, Rat.mul_assoc 2 (1 + nk.dot nj)⁻¹, Rat.mul_comm (1 + nk.dot nj)⁻¹,
      ← Rat.mul_assoc 2, ← Rat.div_def, ← Rat.mul_assoc 2 delta delta] at hm
  exact ⟨hdotk, hdotj, hlo, hhi⟩

/-! ## 4. Public Headline Theorems Closing Milestone 3B (`OffsetGlobal`) -/

public section

/--
  **Headline Theorem 1 (`convexOffset_outer_disk_containment`)**:
  For ANY convex polygon `P` (`edges` supporting half-planes) and `delta : Rat`, every vertex
  and chord point of `bevelOffsetPolyQ` and `roundArcOffsetVertsQ` satisfies
  `WithinDistOfPolyQ P delta` and `InMinkowskiDiskQ edges delta`
  (`Offset_Bevel(P, delta) ⊆ P ⊕ B_delta`, `Offset_Round(P, delta) ⊆ P ⊕ B_delta`).
-/
theorem convexOffset_outer_disk_containment
    (P : List VecQ) (edges : List (VecQ × VecQ)) (delta : Rat)
    (corners : List ConvexCornerQ) (roundSpecs : List RoundCornerSpecQ)
    (hP : ∀ v ∈ P, InConvexHalfPlanes edges v)
    (hBevel : ∀ c ∈ corners, c.v ∈ P ∧ c.nk.normSq = 1 ∧ c.nj.normSq = 1)
    (hRound : ∀ s ∈ roundSpecs,
      s.corner.v ∈ P ∧ s.corner.nk.normSq = 1 ∧ s.cStep * s.cStep + s.sStep * s.sStep = 1) :
    (∀ q ∈ bevelOffsetPolyQ corners delta,
      WithinDistOfPolyQ P delta q ∧ InMinkowskiDiskQ edges delta q) ∧
    (∀ q1 ∈ bevelOffsetPolyQ corners delta, ∀ q2 ∈ bevelOffsetPolyQ corners delta,
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        WithinDistOfPolyQ P delta (lerpQ q1 q2 t) ∧
        InMinkowskiDiskQ edges delta (lerpQ q1 q2 t)) ∧
    (∀ q ∈ roundArcOffsetVertsQ roundSpecs delta,
      WithinDistOfPolyQ P delta q ∧ InMinkowskiDiskQ edges delta q) ∧
    (∀ q1 ∈ roundArcOffsetVertsQ roundSpecs delta,
      ∀ q2 ∈ roundArcOffsetVertsQ roundSpecs delta,
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        WithinDistOfPolyQ P delta (lerpQ q1 q2 t) ∧
        InMinkowskiDiskQ edges delta (lerpQ q1 q2 t)) := by
  have hBevVert : ∀ q ∈ bevelOffsetPolyQ corners delta,
      ∃ v ∈ P, (q.sub v).normSq ≤ delta * delta := by
    intro q hq; unfold bevelOffsetPolyQ at hq
    rcases List.mem_flatMap.mp hq with ⟨c, hc, hmem⟩
    rcases hBevel c hc with ⟨hvP, hnk, hnj⟩
    unfold doBevelQ at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨c.v, hvP, ?_⟩
      rw [og_vec_sub_add_cancel, og_vec_normSq_scale, hnk, Rat.mul_one]; exact Rat.le_refl
    · refine ⟨c.v, hvP, ?_⟩
      rw [og_vec_sub_add_cancel, og_vec_normSq_scale, hnj, Rat.mul_one]; exact Rat.le_refl
  have hRndVert : ∀ q ∈ roundArcOffsetVertsQ roundSpecs delta,
      ∃ v ∈ P, (q.sub v).normSq ≤ delta * delta := by
    intro q hq; unfold roundArcOffsetVertsQ at hq
    rcases List.mem_flatMap.mp hq with ⟨s, hs, hmem⟩
    rcases hRound s hs with ⟨hvP, hnk, hunit⟩
    unfold roundArcCornerVertsQ at hmem; rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
    refine ⟨s.corner.v, hvP, ?_⟩
    rw [og_vec_sub_add_cancel, og_rotExactIter_normSq s.cStep s.sStep hunit i,
      og_vec_normSq_scale, hnk, Rat.mul_one]
    exact Rat.le_refl
  refine ⟨fun q hq => ?_, fun q1 h1 q2 h2 t ht0 ht1 => ?_,
          fun q hq => ?_, fun q1 h1 q2 h2 t ht0 ht1 => ?_⟩
  · rcases hBevVert q hq with ⟨v, hv, hd⟩
    have hw : WithinDistOfPolyQ P delta q := og_withinDistSq_of_vertex P (delta * delta) v q hv hd
    exact ⟨hw, og_withinDist_imp_inMinkowskiDisk P edges delta q hP hw⟩
  · have hw : WithinDistOfPolyQ P delta (lerpQ q1 q2 t) :=
      og_withinDistSq_chord P (delta * delta) q1 q2 t (hBevVert q1 h1) (hBevVert q2 h2) ht0 ht1
    exact ⟨hw, og_withinDist_imp_inMinkowskiDisk P edges delta _ hP hw⟩
  · rcases hRndVert q hq with ⟨v, hv, hd⟩
    have hw : WithinDistOfPolyQ P delta q := og_withinDistSq_of_vertex P (delta * delta) v q hv hd
    exact ⟨hw, og_withinDist_imp_inMinkowskiDisk P edges delta q hP hw⟩
  · have hw : WithinDistOfPolyQ P delta (lerpQ q1 q2 t) :=
      og_withinDistSq_chord P (delta * delta) q1 q2 t (hRndVert q1 h1) (hRndVert q2 h2) ht0 ht1
    exact ⟨hw, og_withinDist_imp_inMinkowskiDisk P edges delta _ hP hw⟩

/--
  **Headline Theorem 2 (`convexOffset_round_inner_sandwich`)**:
  Two-sided global `JoinType::Round` sandwich (`P ⊕ B_{delta - effTol} ⊆ Offset_Round(P, delta)
  ⊆ P ⊕ B_delta`), per-chord sagitta lower bound and exact supporting hyperplanes, plus the
  integer-grid `Offset_Round64` `±√2/2` band (`∀ sGrid ≥ √2/2`).
-/
theorem convexOffset_round_inner_sandwich
    (P : List VecQ) (edges : List (VecQ × VecQ)) (delta effTol : Rat)
    (specs : List (RoundCornerSpecQ × Rat × Rat))
    (hdelta : 0 < delta) (heff0 : 0 ≤ effTol) (heffLt : effTol < delta)
    (hEdges : ∀ e ∈ edges, e.2.normSq = 1)
    (hP : ∀ v ∈ P, InConvexHalfPlanes edges v)
    (hSpecs : ∀ sc ∈ specs,
      let s := sc.1; let cH := sc.2.1; let sH := sc.2.2
      s.corner.v ∈ P ∧ (s.corner.v, s.corner.nk) ∈ edges ∧ (s.corner.v, s.corner.nj) ∈ edges ∧
      0 < cH ∧ cH * cH + sH * sH = 1 ∧ 1 - effTol / delta ≤ cH ∧
      s.cStep = cH * cH - sH * sH ∧ s.sStep = 2 * cH * sH ∧
      ∀ i ≤ s.steps,
        InNormalConeQ s.corner.nk s.corner.nj (rotExactIter s.cStep s.sStep i s.corner.nk)) :
    let roundSpecs := specs.map Prod.fst
    let hpSpecs := specs.map fun sc => (sc.1, sc.2.1)
    (∀ sc ∈ specs, ∀ i < sc.1.steps,
      let s := sc.1; let cH := sc.2.1
      let qi := s.corner.v.add (rotExactIter s.cStep s.sStep i (s.corner.nk.scale delta))
      let qi1 := s.corner.v.add (rotExactIter s.cStep s.sStep (i + 1) (s.corner.nk.scale delta))
      let u := roundChordUnitNormal s.corner.nk s.cStep s.sStep cH i
      u.normSq = 1 ∧ delta - effTol ≤ delta * cH ∧
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        ((lerpQ qi qi1 t).sub s.corner.v).dot u = delta * cH ∧
        (delta - effTol) * (delta - effTol) ≤ ((lerpQ qi qi1 t).sub s.corner.v).normSq ∧
        ((lerpQ qi qi1 t).sub s.corner.v).normSq ≤ delta * delta) ∧
    (∀ q : VecQ, InMinkowskiDiskQ edges (delta - effTol) q →
      InRoundOffsetHalfPlanes edges hpSpecs delta q) ∧
    (∀ q1 ∈ roundArcOffsetVertsQ roundSpecs delta,
      ∀ q2 ∈ roundArcOffsetVertsQ roundSpecs delta,
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        WithinDistOfPolyQ P delta (lerpQ q1 q2 t) ∧
        InMinkowskiDiskQ edges delta (lerpQ q1 q2 t)) ∧
    (∀ sGrid : Rat, 0 ≤ sGrid → (1 : Rat) / 2 ≤ sGrid * sGrid →
      (∀ p1 ∈ roundArcOffsetVerts64 roundSpecs delta,
        ∀ p2 ∈ roundArcOffsetVerts64 roundSpecs delta,
        ∀ t : Rat, 0 ≤ t → t ≤ 1 →
          WithinDistOfPolyQ P (delta + sGrid) (lerpQ p1.toVecQ p2.toVecQ t) ∧
          InMinkowskiDiskQ edges (delta + sGrid) (lerpQ p1.toVecQ p2.toVecQ t)) ∧
      (effTol + sGrid ≤ delta →
        ∀ q : VecQ, InMinkowskiDiskQ edges (delta - effTol - sGrid) q →
          InExpandedHalfPlanes edges (delta - sGrid) q ∧
          ∀ sc ∈ specs, ∀ i < sc.1.steps,
            let s := sc.1; let cH := sc.2.1
            let u := roundChordUnitNormal s.corner.nk s.cStep s.sStep cH i
            let qi := s.corner.v.add (rotExactIter s.cStep s.sStep i (s.corner.nk.scale delta))
            let qi1 := s.corner.v.add
              (rotExactIter s.cStep s.sStep (i + 1) (s.corner.nk.scale delta))
            let p64i := (roundPtToPoint64 qi.x qi.y 0).toVecQ
            let p64i1 := (roundPtToPoint64 qi1.x qi1.y 0).toVecQ
            ∀ t : Rat, 0 ≤ t → t ≤ 1 →
              (q.sub s.corner.v).dot u ≤ ((lerpQ p64i p64i1 t).sub s.corner.v).dot u)) := by
  have hd_nn : 0 ≤ delta := Rat.le_of_lt hdelta
  have hd_ne : delta ≠ 0 := rat_ne_zero_of_pos hdelta
  have hde_nn : 0 ≤ delta - effTol := (Rat.le_iff_sub_nonneg effTol delta).mp (Rat.le_of_lt heffLt)
  have hde_le : delta - effTol ≤ delta := by
    have h := rat_add_le_add (Rat.le_refl (a := delta)) (rat_neg_nonpos_of_nonneg heff0)
    rwa [Rat.add_zero, ← Rat.sub_eq_add_neg] at h
  have hDcH : ∀ cH : Rat, 1 - effTol / delta ≤ cH → delta - effTol ≤ delta * cH := fun cH hs => by
    have h := rat_mul_le_mul_of_nonneg_left hs hd_nn
    rwa [rat_mul_sub, Rat.mul_one, rat_mul_div_cancel_left hd_ne] at h
  have hRoundOuter : ∀ s ∈ specs.map Prod.fst,
      s.corner.v ∈ P ∧ s.corner.nk.normSq = 1 ∧ s.cStep * s.cStep + s.sStep * s.sStep = 1 := by
    intro s hs; rcases List.mem_map.mp hs with ⟨sc, hsc, rfl⟩
    rcases hSpecs sc hsc with ⟨hvP, hke, _, _, hcs, _, hcEq, hsEq, _⟩
    exact ⟨hvP, hEdges (sc.1.corner.v, sc.1.corner.nk) hke,
      by rw [hcEq, hsEq]; exact (og_doubleAngle_identities sc.2.1 sc.2.2 hcs).1⟩
  have hOuter := (convexOffset_outer_disk_containment P edges delta [] (specs.map Prod.fst) hP
    (fun _ h => nomatch h) hRoundOuter).2.2.2
  have hChordCore : ∀ sc ∈ specs, ∀ i < sc.1.steps,
      let s := sc.1; let cH := sc.2.1
      let qi := s.corner.v.add (rotExactIter s.cStep s.sStep i (s.corner.nk.scale delta))
      let qi1 := s.corner.v.add (rotExactIter s.cStep s.sStep (i + 1) (s.corner.nk.scale delta))
      let u := roundChordUnitNormal s.corner.nk s.cStep s.sStep cH i
      u.normSq = 1 ∧ InNormalConeQ s.corner.nk s.corner.nj u ∧
      delta - effTol ≤ delta * cH ∧
      (qi.sub s.corner.v).dot u = delta * cH ∧ (qi1.sub s.corner.v).dot u = delta * cH ∧
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        ((lerpQ qi qi1 t).sub s.corner.v).dot u = delta * cH ∧
        (delta - effTol) * (delta - effTol) ≤ ((lerpQ qi qi1 t).sub s.corner.v).normSq ∧
        ((lerpQ qi qi1 t).sub s.corner.v).normSq ≤ delta * delta := by
    intro sc hsc i hi
    rcases hSpecs sc hsc with ⟨_, hke, _, hcH, hcs, hstep, hcEq, hsEq, hcone⟩
    have hsp := og_roundChordUnitNormal_spec sc.1.corner.v sc.1.corner.nk delta sc.2.1 sc.2.2 i
      (hEdges (sc.1.corner.v, sc.1.corner.nk) hke) hcH hcs
    have hdc := hDcH sc.2.1 hstep
    have huCone : InNormalConeQ sc.1.corner.nk sc.1.corner.nj
        (roundChordUnitNormal sc.1.corner.nk sc.1.cStep sc.1.sStep sc.2.1 i) := by
      unfold roundChordUnitNormal
      exact og_normalCone_scale _ _ _ ((1 : Rat) / (2 * sc.2.1))
        (rat_div_nonneg_rat (by decide) (Rat.mul_pos (by decide) hcH))
        (og_normalCone_add _ _ _ _ (hcone i (Nat.le_of_lt hi))
          (hcone (i + 1) (Nat.succ_le_of_lt hi)))
    dsimp only at hsp ⊢; rw [hcEq, hsEq]
    refine ⟨hsp.1, hcEq ▸ hsEq ▸ huCone, hdc, hsp.2.1, hsp.2.2.1, fun t ht0 ht1 => ?_⟩
    have ht := hsp.2.2.2 t ht0 ht1
    exact ⟨ht.1, Rat.le_trans (rat_sq_le_sq hde_nn hdc) ht.2.1, ht.2.2⟩
  refine ⟨fun sc hsc i hi => ?_, fun q hq => ?_, hOuter, fun sGrid hs0 hsSq => ?_⟩
  · have hc := hChordCore sc hsc i hi; exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2.2⟩
  · constructor
    · intro e he
      exact Rat.le_trans
        (og_inMinkowskiDisk_imp_expandedHalfPlanes edges (delta - effTol) q hde_nn hEdges hq e he)
        hde_le
    · intro hp hhp; rcases List.mem_map.mp hhp with ⟨sc, hsc, rfl⟩
      intro e he; unfold roundCornerChordHalfPlanes at he
      rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rcases hSpecs sc hsc with ⟨_, hke, hje, _, _, _, _, _, _⟩
      have hc := hChordCore sc hsc i (List.mem_range.mp hi)
      exact Rat.le_trans (og_normalCone_minkowski_dot_le edges sc.1.corner.v sc.1.corner.nk
        sc.1.corner.nj (roundChordUnitNormal sc.1.corner.nk sc.1.cStep sc.1.sStep sc.2.1 i)
        q (delta - effTol) hde_nn hke hje hc.2.1 hc.1 hq) hc.2.2.1
  have hgrid_norm : ∀ q0 : VecQ,
      ((roundPtToPoint64 q0.x q0.y 0).toVecQ.sub q0).normSq ≤ sGrid * sGrid := fun q0 =>
    Rat.le_trans (roundPtToPoint64_bounds q0.x q0.y 0).2.2 hsSq
  constructor
  · have h64Vert : ∀ pt ∈ roundArcOffsetVerts64 (specs.map Prod.fst) delta,
        ∃ v ∈ P, (pt.toVecQ.sub v).normSq ≤ (delta + sGrid) * (delta + sGrid) := by
      intro pt hpt; unfold roundArcOffsetVerts64 at hpt
      rcases List.mem_map.mp hpt with ⟨q, hq, rfl⟩
      unfold roundArcOffsetVertsQ at hq; rcases List.mem_flatMap.mp hq with ⟨s, hs, hmem⟩
      rcases hRoundOuter s hs with ⟨hvP, hnk, hunit⟩
      unfold roundArcCornerVertsQ at hmem; rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
      let q0 := s.corner.v.add (rotExactIter s.cStep s.sStep i (s.corner.nk.scale delta))
      have hq0_sq : (q0.sub s.corner.v).normSq ≤ delta * delta := by
        dsimp only [q0]
        rw [og_vec_sub_add_cancel, og_rotExactIter_normSq s.cStep s.sStep hunit i,
          og_vec_normSq_scale, hnk, Rat.mul_one]; exact Rat.le_refl
      refine ⟨s.corner.v, hvP, ?_⟩
      rw [og_vec_sub_decomp (roundPtToPoint64 q0.x q0.y 0).toVecQ q0 s.corner.v]
      exact og_vec_add_normSq_le hd_nn hs0 hq0_sq (hgrid_norm q0)
    intro p1 hp1 p2 hp2 t ht0 ht1
    have hw : WithinDistOfPolyQ P (delta + sGrid) (lerpQ p1.toVecQ p2.toVecQ t) :=
      og_withinDistSq_chord P ((delta + sGrid) * (delta + sGrid)) p1.toVecQ p2.toVecQ t
        (h64Vert p1 hp1) (h64Vert p2 hp2) ht0 ht1
    exact ⟨hw, og_withinDist_imp_inMinkowskiDisk P edges (delta + sGrid) _ hP hw⟩
  · intro hle_d q hq
    have hRnn : 0 ≤ delta - effTol - sGrid := by
      have h1 : delta - (effTol + sGrid) = delta - effTol - sGrid := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
      rw [← h1]; exact (Rat.le_iff_sub_nonneg _ _).mp hle_d
    have hRle : delta - effTol - sGrid ≤ delta - sGrid := by
      rw [Rat.sub_eq_add_neg (delta - effTol) sGrid, Rat.sub_eq_add_neg delta sGrid]
      exact rat_add_le_add hde_le Rat.le_refl
    refine ⟨fun e he => Rat.le_trans
        (og_inMinkowskiDisk_imp_expandedHalfPlanes edges (delta - effTol - sGrid) q
          hRnn hEdges hq e he) hRle, ?_⟩
    intro sc hsc i hi; dsimp only; intro t ht0 ht1
    rcases hSpecs sc hsc with ⟨_, hke, hje, _, _, _, _, _, _⟩
    have hc := hChordCore sc hsc i hi
    let s := sc.1; let cH := sc.2.1
    let u := roundChordUnitNormal s.corner.nk s.cStep s.sStep cH i
    let qi := s.corner.v.add (rotExactIter s.cStep s.sStep i (s.corner.nk.scale delta))
    let qi1 := s.corner.v.add (rotExactIter s.cStep s.sStep (i + 1) (s.corner.nk.scale delta))
    have hq_dot : (q.sub s.corner.v).dot u ≤ delta - effTol - sGrid :=
      og_normalCone_minkowski_dot_le edges s.corner.v s.corner.nk s.corner.nj u q
        (delta - effTol - sGrid) hRnn hke hje hc.2.1 hc.1 hq
    have hgrid_dot : ∀ q0 : VecQ, (q0.sub s.corner.v).dot u = delta * cH →
        delta * cH - sGrid ≤ ((roundPtToPoint64 q0.x q0.y 0).toVecQ.sub s.corner.v).dot u := by
      intro q0 hdot0
      rw [og_vec_sub_decomp (roundPtToPoint64 q0.x q0.y 0).toVecQ q0 s.corner.v,
        og_vec_dot_add_l, hdot0, Rat.sub_eq_add_neg]
      have hge := og_vec_dot_ge_neg_of_normSq hs0 (by decide : (0 : Rat) ≤ 1) (hgrid_norm q0)
        (by rw [hc.1, Rat.one_mul]; exact Rat.le_refl)
      rw [Rat.mul_one] at hge; exact rat_add_le_add Rat.le_refl hge
    have hlerp_ge : delta * cH - sGrid ≤
        ((lerpQ (roundPtToPoint64 qi.x qi.y 0).toVecQ
          (roundPtToPoint64 qi1.x qi1.y 0).toVecQ t).sub s.corner.v).dot u := by
      rw [og_lerp_sub_dot]
      have hs := rat_add_le_add
        (rat_mul_le_mul_of_nonneg_left (hgrid_dot qi hc.2.2.2.1)
          ((Rat.le_iff_sub_nonneg t 1).mp ht1))
        (rat_mul_le_mul_of_nonneg_left (hgrid_dot qi1 hc.2.2.2.2.1) ht0)
      rwa [← Rat.add_mul, rat_sub_add_cancel, Rat.one_mul] at hs
    have hmono : delta - effTol - sGrid ≤ delta * cH - sGrid := by
      rw [Rat.sub_eq_add_neg (delta - effTol) sGrid, Rat.sub_eq_add_neg (delta * cH) sGrid]
      exact rat_add_le_add hc.2.2.1 Rat.le_refl
    exact Rat.le_trans hq_dot (Rat.le_trans hmono hlerp_ge)

/--
  **Headline Theorem 3 (`convexOffset_square_and_miter_sandwiches`)**:
  Global two-sided sandwiches for `Square` (`P ⊕ B_delta ⊆ Offset_Square ⊆ P ⊕ B_{√2·delta}`,
  squared distance `≤ 2 * delta²`) and `Miter` (`P ⊕ B_delta ⊆ Offset_Miter ⊆ P ⊕ B_{ML·delta}`).
-/
theorem convexOffset_square_and_miter_sandwiches
    (P : List VecQ) (edges : List (VecQ × VecQ)) (delta miterLimit : Rat)
    (sqCorners : List (ConvexCornerQ × VecQ)) (miterCorners : List ConvexCornerQ)
    (hdelta : 0 < delta) (hML : 0 < miterLimit)
    (hEdges : ∀ e ∈ edges, e.2.normSq = 1)
    (hP : ∀ v ∈ P, InConvexHalfPlanes edges v)
    (hSq : ∀ cu ∈ sqCorners,
      cu.1.v ∈ P ∧ (cu.1.v, cu.1.nk) ∈ edges ∧ (cu.1.v, cu.1.nj) ∈ edges ∧
      cu.2.normSq = 1 ∧ InNormalConeQ cu.1.nk cu.1.nj cu.2)
    (hMit : ∀ c ∈ miterCorners,
      c.v ∈ P ∧ c.nk.normSq = 1 ∧ c.nj.normSq = 1 ∧
      2 / (miterLimit * miterLimit) ≤ 1 + c.nk.dot c.nj) :
    (∀ q : VecQ, InMinkowskiDiskQ edges delta q →
      InSquareOffsetHalfPlanes edges sqCorners delta q) ∧
    (∀ q1 ∈ squareOffsetPolyQ sqCorners delta, ∀ q2 ∈ squareOffsetPolyQ sqCorners delta,
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        WithinDistSqOfPolyQ P (2 * delta * delta) (lerpQ q1 q2 t) ∧
        InMinkowskiDiskSqQ edges (2 * delta * delta) (lerpQ q1 q2 t)) ∧
    (∀ q : VecQ, InMinkowskiDiskQ edges delta q → InExpandedHalfPlanes edges delta q) ∧
    (∀ c ∈ miterCorners,
      let M := doMiterQ c.v c.nk c.nj delta
      (M.sub c.v).dot c.nk = delta ∧ (M.sub c.v).dot c.nj = delta ∧
      delta * delta ≤ (M.sub c.v).normSq ∧
      (M.sub c.v).normSq ≤ (miterLimit * delta) * (miterLimit * delta)) ∧
    (∀ q1 ∈ miterOffsetPolyQ miterCorners delta, ∀ q2 ∈ miterOffsetPolyQ miterCorners delta,
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        WithinDistOfPolyQ P (miterLimit * delta) (lerpQ q1 q2 t) ∧
        InMinkowskiDiskQ edges (miterLimit * delta) (lerpQ q1 q2 t)) := by
  have hd_nn : 0 ≤ delta := Rat.le_of_lt hdelta
  have hSqVert : ∀ q ∈ squareOffsetPolyQ sqCorners delta,
      ∃ v ∈ P, (q.sub v).normSq ≤ 2 * delta * delta := by
    intro q hq; unfold squareOffsetPolyQ at hq
    rcases List.mem_flatMap.mp hq with ⟨cu, hcu, hmem⟩
    rcases hSq cu hcu with ⟨hvP, _, _, huUnit, _⟩
    have hsq := og_doSquareQ_both_bounds cu.1.v cu.1.pk cu.1.nk cu.2 delta huUnit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨cu.1.v, hvP, hsq.2.2.1⟩
    · exact ⟨cu.1.v, hvP, hsq.2.2.2.2.2⟩
  have hMitVert : ∀ q ∈ miterOffsetPolyQ miterCorners delta,
      ∃ v ∈ P, (q.sub v).normSq ≤ (miterLimit * delta) * (miterLimit * delta) := by
    intro q hq; unfold miterOffsetPolyQ at hq
    rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
    rcases hMit c hc with ⟨hvP, hnk, hnj, hgate⟩
    exact ⟨c.v, hvP,
      (og_doMiterQ_exact_bounds c.v c.nk c.nj delta miterLimit hML hnk hnj hgate).2.2.2⟩
  refine ⟨fun q hq => ?_, fun q1 h1 q2 h2 t ht0 ht1 => ?_,
          fun q hq => og_inMinkowskiDisk_imp_expandedHalfPlanes edges delta q hd_nn hEdges hq,
          fun c hc => ?_, fun q1 h1 q2 h2 t ht0 ht1 => ?_⟩
  · refine ⟨og_inMinkowskiDisk_imp_expandedHalfPlanes edges delta q hd_nn hEdges hq, ?_⟩
    intro e he; unfold squareCapHalfPlanes at he
    rcases List.mem_map.mp he with ⟨cu, hcu, rfl⟩
    rcases hSq cu hcu with ⟨_, hke, hje, huUnit, huCone⟩
    rw [ratAbs_of_nonneg hd_nn]
    exact og_normalCone_minkowski_dot_le edges cu.1.v cu.1.nk cu.1.nj cu.2 q delta hd_nn
      hke hje huCone huUnit hq
  · have hw := og_withinDistSq_chord P (2 * delta * delta) q1 q2 t
      (hSqVert q1 h1) (hSqVert q2 h2) ht0 ht1
    exact ⟨hw, og_withinDistSq_imp_inMinkowskiDiskSq P edges (2 * delta * delta) _ hP hw⟩
  · rcases hMit c hc with ⟨_, hnk, hnj, hgate⟩
    exact og_doMiterQ_exact_bounds c.v c.nk c.nj delta miterLimit hML hnk hnj hgate
  · have hw : WithinDistOfPolyQ P (miterLimit * delta) (lerpQ q1 q2 t) :=
      og_withinDistSq_chord P ((miterLimit * delta) * (miterLimit * delta)) q1 q2 t
        (hMitVert q1 h1) (hMitVert q2 h2) ht0 ht1
    exact ⟨hw, og_withinDist_imp_inMinkowskiDisk P edges (miterLimit * delta) _ hP hw⟩

/--
  **Headline Theorem 4 (`openPath_endCaps_exact_envelopes`)**:
  Exact envelopes for all 3 open-path end caps: `EndType.butt` (`0` axial protrusion, `≤ |delta|`),
  `EndType.square` (axial extension `|delta|`, `[|delta|, √2|delta|]`), and `EndType.round`
  (exact radius `|delta|` in forward half-plane `(p - endPt) · dir ≥ 0`, chords in
  `[|delta| - effTol, |delta|]`).
-/
theorem openPath_endCaps_exact_envelopes
    (endPt norm : VecQ) (delta cH sH effTol : Rat) (steps : Nat)
    (hnorm : norm.normSq = 1)
    (hcH : 0 < cH) (hsH : 0 ≤ sH) (hcs : cH * cH + sH * sH = 1)
    (hc_nn : 0 ≤ cH * cH - sH * sH)
    (heffLe : effTol ≤ ratAbs delta)
    (hstep : ratAbs delta - effTol ≤ ratAbs delta * cH)
    (hendX : (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) steps ⟨1, 0⟩).x ≤ 0)
    (hendY : 0 ≤ (rotExactIter (cH * cH - sH * sH) (2 * cH * sH) steps ⟨1, 0⟩).y)
    (hlen : steps ≤ 4 ∨ (steps : Rat) * sH ≤ 2 * (cH * cH - sH * sH)) :
    let dir := norm.perpCCW
    let c := cH * cH - sH * sH
    let s := 2 * cH * sH
    let butt := buttCapSeg endPt norm delta
    let sq := squareCapPts endPt dir norm delta
    let arc := roundCapArcPts endPt norm delta c s steps
    ((butt.1.sub endPt).normSq = delta * delta ∧
     (butt.2.sub endPt).normSq = delta * delta ∧
     lerpQ butt.1 butt.2 ((1 : Rat) / 2) = endPt ∧
     ∀ t : Rat, 0 ≤ t → t ≤ 1 →
       ((lerpQ butt.1 butt.2 t).sub endPt).dot dir = 0 ∧
       ((lerpQ butt.1 butt.2 t).sub endPt).normSq ≤ delta * delta) ∧
    ((sq.1.sub endPt).normSq = 2 * delta * delta ∧
     (sq.2.sub endPt).normSq = 2 * delta * delta ∧
     ((lerpQ sq.1 sq.2 ((1 : Rat) / 2)).sub endPt).normSq = delta * delta ∧
     ∀ t : Rat, 0 ≤ t → t ≤ 1 →
       ((lerpQ sq.1 sq.2 t).sub endPt).dot dir = ratAbs delta ∧
       delta * delta ≤ ((lerpQ sq.1 sq.2 t).sub endPt).normSq ∧
       ((lerpQ sq.1 sq.2 t).sub endPt).normSq ≤ 2 * delta * delta) ∧
    (arc.length = steps + 1 ∧
     (∀ p ∈ arc, (p.sub endPt).normSq = delta * delta ∧ 0 ≤ (p.sub endPt).dot dir) ∧
     ∀ i < steps,
       let pi := endPt.add (rotExactIter c s i (norm.scale (ratAbs delta)))
       let pi1 := endPt.add (rotExactIter c s (i + 1) (norm.scale (ratAbs delta)))
       ∀ t : Rat, 0 ≤ t → t ≤ 1 →
         0 ≤ ((lerpQ pi pi1 t).sub endPt).dot dir ∧
         (ratAbs delta - effTol) * (ratAbs delta - effTol) ≤
           ((lerpQ pi pi1 t).sub endPt).normSq ∧
         ((lerpQ pi pi1 t).sub endPt).normSq ≤ delta * delta) := by
  let dir := norm.perpCCW; let c := cH * cH - sH * sH; let s := 2 * cH * sH
  have hdir_sq : dir.normSq = 1 := by dsimp only [dir]; rw [og_vec_perpCCW_normSq, hnorm]
  have hdir_dot_norm : dir.dot norm = 0 := by
    dsimp only [dir]; rw [og_vec_dot_symm, og_vec_dot_perpCCW]
  have hunit := (og_doubleAngle_identities cH sH hcs).1
  have habs_nn : 0 ≤ ratAbs delta := ratAbs_nonneg delta
  have hrm_nn : 0 ≤ ratAbs delta - effTol := (Rat.le_iff_sub_nonneg effTol (ratAbs delta)).mp heffLe
  have hy_all := og_semicircle_y_nonneg cH sH steps hcH hsH hcs hc_nn hendX hendY hlen
  have hbutt_seg : ∀ t : Rat,
      (lerpQ (buttCapSeg endPt norm delta).1 (buttCapSeg endPt norm delta).2 t).sub endPt =
        norm.scale ((1 - 2 * t) * delta) := fun t => by
    unfold buttCapSeg; rw [og_lerp_symm_zero_add_sub, og_vec_scale_scale]
  have hsq_seg : ∀ t : Rat,
      (lerpQ (squareCapPts endPt dir norm delta).1 (squareCapPts endPt dir norm delta).2 t).sub
        endPt =
        (dir.scale (ratAbs delta)).add (norm.scale ((1 - 2 * t) * delta)) := fun t => by
    unfold squareCapPts; rw [og_lerp_symm_add_sub, og_vec_scale_scale]
  have hsq_norm : ∀ t : Rat,
      ((lerpQ (squareCapPts endPt dir norm delta).1
        (squareCapPts endPt dir norm delta).2 t).sub endPt).normSq =
        delta * delta + (1 - 2 * t) * (1 - 2 * t) * (delta * delta) := fun t => by
    rw [hsq_seg t, og_vec_normSq_add, og_vec_normSq_scale, og_vec_normSq_scale,
      og_vec_dot_scale_l, og_vec_dot_scale_r, hdir_dot_norm, hdir_sq, hnorm,
      Rat.mul_one, Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero,
      ratAbs_sq, rat_mul4 (1 - 2 * t) delta (1 - 2 * t) delta]
  have h1m2h : (1 : Rat) - 2 * ((1 : Rat) / 2) = 0 := by rw [og_two_mul_half, Rat.sub_self]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold buttCapSeg; dsimp only
    rw [og_vec_sub_add_cancel, og_vec_normSq_scale, hnorm, Rat.mul_one]
  · have h := hbutt_seg 1; rw [og_lerp_one] at h
    rw [h, og_vec_normSq_scale, hnorm, Rat.mul_one, og_one_sub_two, Rat.neg_mul, Rat.one_mul,
      Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · have h := hbutt_seg ((1 : Rat) / 2); rw [h1m2h, Rat.zero_mul] at h
    cases endPt; unfold VecQ.sub VecQ.scale at h; dsimp only at h
    rw [Rat.zero_mul, Rat.zero_mul] at h; injection h with hx hy
    cases hL : lerpQ (buttCapSeg ⟨_, _⟩ norm delta).1 (buttCapSeg ⟨_, _⟩ norm delta).2
      ((1 : Rat) / 2) with
    | mk lx ly =>
      rw [hL] at hx hy; dsimp only at hx hy
      congr 1; exact rat_eq_of_sub_zero hx; exact rat_eq_of_sub_zero hy
  · intro t ht0 ht1
    rw [hbutt_seg t, og_vec_dot_scale_l, og_vec_dot_symm norm dir, hdir_dot_norm, Rat.mul_zero,
      og_vec_normSq_scale, hnorm, Rat.mul_one, rat_mul4 (1 - 2 * t) delta (1 - 2 * t) delta]
    refine ⟨rfl, ?_⟩
    have hm := rat_mul_le_mul_of_nonneg_right (og_one_sub_two_sq_le ht0 ht1) (rat_sq_nonneg delta)
    rwa [Rat.one_mul] at hm
  · have h := hsq_norm 0
    rwa [og_lerp_zero, Rat.mul_zero, rat_sub_zero, Rat.one_mul, Rat.one_mul, ← rat_two_mul,
      ← Rat.mul_assoc 2 delta delta] at h
  · have h := hsq_norm 1
    rwa [og_lerp_one, og_one_sub_two, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul,
      Rat.one_mul, ← rat_two_mul, ← Rat.mul_assoc 2 delta delta] at h
  · have h := hsq_norm ((1 : Rat) / 2)
    rwa [h1m2h, Rat.zero_mul, Rat.zero_mul, Rat.add_zero] at h
  · intro t ht0 ht1
    refine ⟨?_, ?_, ?_⟩
    · rw [hsq_seg t, og_vec_dot_add_l, og_vec_dot_scale_l, og_vec_dot_scale_l, og_vec_dot_self,
        hdir_sq, og_vec_dot_symm norm dir, hdir_dot_norm, Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    · rw [hsq_norm t]
      exact rat_le_add_of_nonneg_right
        (Rat.mul_nonneg (rat_sq_nonneg (1 - 2 * t)) (rat_sq_nonneg delta))
    · rw [hsq_norm t]
      have hm := rat_mul_le_mul_of_nonneg_right (og_one_sub_two_sq_le ht0 ht1) (rat_sq_nonneg delta)
      rw [Rat.one_mul] at hm
      have hs := rat_add_le_add (Rat.le_refl (a := delta * delta)) hm
      rwa [← rat_two_mul, ← Rat.mul_assoc 2 delta delta] at hs
  · unfold roundCapArcPts; rw [List.length_map, List.length_range]
  · intro p hp; unfold roundCapArcPts at hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    have hi_le : i ≤ steps := Nat.le_of_lt_succ (List.mem_range.mp hi)
    refine ⟨?_, ?_⟩
    · rw [og_vec_sub_add_cancel, og_rotExactIter_normSq c s hunit i, og_vec_normSq_scale,
        hnorm, Rat.mul_one, ratAbs_sq]
    · rw [og_vec_sub_add_cancel, og_rotExactIter_dot_perpCCW c s (ratAbs delta) i norm hnorm]
      exact Rat.mul_nonneg habs_nn (hy_all i hi_le)
  · intro i hi; dsimp only; intro t ht0 ht1
    have hsp := og_roundChordUnitNormal_spec endPt norm (ratAbs delta) cH sH i hnorm hcH hcs
    have ht := hsp.2.2.2 t ht0 ht1
    have hdot : ∀ m ≤ steps,
        0 ≤ ((endPt.add (rotExactIter c s m (norm.scale (ratAbs delta)))).sub endPt).dot dir := by
      intro m hm
      rw [og_vec_sub_add_cancel, og_rotExactIter_dot_perpCCW c s (ratAbs delta) m norm hnorm]
      exact Rat.mul_nonneg habs_nn (hy_all m hm)
    have hhi := ht.2.2
    refine ⟨?_, Rat.le_trans (rat_sq_le_sq hrm_nn hstep) ht.2.1, ?_⟩
    · rw [og_lerp_sub_dot]
      exact Rat.add_nonneg
        (Rat.mul_nonneg ((Rat.le_iff_sub_nonneg t 1).mp ht1) (hdot i (Nat.le_of_lt hi)))
        (Rat.mul_nonneg ht0 (hdot (i + 1) (Nat.succ_le_of_lt hi)))
    · rwa [ratAbs_sq] at hhi

/-- Concrete rational non-vacuity witness inhabiting all 4 global headline theorems. -/
theorem offsetGlobal_nonvacuous_witnesses :
    let cH : Rat := (4 : Rat) / 5; let sH : Rat := (3 : Rat) / 5
    let c : Rat := cH * cH - sH * sH; let s : Rat := 2 * cH * sH
    let nk : VecQ := ⟨0, -1⟩; let nj : VecQ := ⟨1, 0⟩
    cH * cH + sH * sH = 1 ∧ 0 ≤ c ∧ 1 - (1 : Rat) / 5 ≤ cH ∧
    (rotExactIter c s 2 ⟨1, 0⟩).x ≤ 0 ∧ 0 ≤ (rotExactIter c s 2 ⟨1, 0⟩).y ∧
    InNormalConeQ nk nj (rotExactIter c s 1 nk) ∧
    (2 : Rat) / (2 * 2) ≤ 1 + nk.dot nj ∧
    (1 : Rat) / 2 ≤ ((71 : Rat) / 100) * ((71 : Rat) / 100) := by
  have hc2 : (4 : Rat) / 5 * ((4 : Rat) / 5) = (16 : Rat) / 25 :=
    og_frac_mul (Rat.intCast_mul 4 4).symm (Rat.intCast_mul 5 5).symm
  have hs2 : (3 : Rat) / 5 * ((3 : Rat) / 5) = (9 : Rat) / 25 :=
    og_frac_mul (Rat.intCast_mul 3 3).symm (Rat.intCast_mul 5 5).symm
  have hcVal :
      (4 : Rat) / 5 * ((4 : Rat) / 5) - (3 : Rat) / 5 * ((3 : Rat) / 5) = (7 : Rat) / 25 := by
    rw [hc2, hs2]; exact og_frac_sub (Rat.intCast_sub 16 9).symm
  have hsVal : 2 * ((4 : Rat) / 5) * ((3 : Rat) / 5) = (24 : Rat) / 25 := by
    rw [rat_mul_div_assoc 2 4 5, show (2 : Rat) * 4 = 8 from (Rat.intCast_mul 2 4).symm]
    exact og_frac_mul (Rat.intCast_mul 8 3).symm (Rat.intCast_mul 5 5).symm
  have hunit : (4 : Rat) / 5 * ((4 : Rat) / 5) + (3 : Rat) / 5 * ((3 : Rat) / 5) = 1 := by
    rw [hc2, hs2, ← rat_add_div, show (16 : Rat) + 9 = 25 from (Rat.intCast_add 16 9).symm]
    exact rat_div_self (by decide)
  have hu2 : rotExactIter ((7 : Rat) / 25) ((24 : Rat) / 25) 2 ⟨1, 0⟩ =
      ⟨-((527 : Rat) / 625), (336 : Rat) / 625⟩ := by
    simp only [rotExactIter, rotExactVec]
    rw [Rat.one_mul, Rat.zero_mul, rat_sub_zero, Rat.one_mul, Rat.zero_mul, Rat.add_zero]
    congr 1
    · rw [rat_div_mul_div_eq, rat_div_mul_div_eq, ← rat_sub_div,
        show (7 : Rat) * 7 = 49 from (Rat.intCast_mul 7 7).symm,
        show (24 : Rat) * 24 = 576 from (Rat.intCast_mul 24 24).symm,
        show (25 : Rat) * 25 = 625 from (Rat.intCast_mul 25 25).symm,
        show (49 : Rat) - 576 = -527 from (Rat.intCast_sub 49 576).symm,
        Rat.div_def, Rat.neg_mul, ← Rat.div_def]
    · rw [rat_div_mul_div_eq, rat_div_mul_div_eq, ← rat_add_div,
        show (7 : Rat) * 24 = 168 from (Rat.intCast_mul 7 24).symm,
        show (24 : Rat) * 7 = 168 from (Rat.intCast_mul 24 7).symm,
        show (25 : Rat) * 25 = 625 from (Rat.intCast_mul 25 25).symm,
        show (168 : Rat) + 168 = 336 from (Rat.intCast_add 168 168).symm]
  refine ⟨hunit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcVal]; exact rat_div_nonneg (by decide) (by decide)
  · rw [show (1 : Rat) - (1 : Rat) / 5 = (4 : Rat) / 5 by
      conv => lhs; arg 1; rw [← rat_div_self (by decide : (5 : Rat) ≠ 0)]
      exact og_frac_sub (Rat.intCast_sub 5 1).symm]; exact Rat.le_refl
  · rw [hcVal, hsVal, hu2]; exact rat_neg_nonpos_of_nonneg (rat_div_nonneg (by decide) (by decide))
  · rw [hcVal, hsVal, hu2]; exact rat_div_nonneg (by decide) (by decide)
  · refine ⟨(7 : Rat) / 25, (24 : Rat) / 25, rat_div_nonneg (by decide) (by decide),
      rat_div_nonneg (by decide) (by decide), ?_⟩
    rw [hcVal, hsVal]; simp only [rotExactIter, rotExactVec, VecQ.add, VecQ.scale]; congr 1
    · rw [Rat.zero_mul, Rat.neg_mul, Rat.one_mul, rat_zero_sub, Rat.neg_neg, Rat.mul_zero,
        Rat.zero_add, Rat.mul_one]
    · rw [Rat.zero_mul, Rat.zero_add, Rat.mul_zero, Rat.add_zero, Rat.mul_comm]
  · unfold VecQ.dot; dsimp only
    rw [Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.add_zero,
      show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm]
    exact rat_div_le_int (a := 2) (b := 4) (c := 1) (by decide) (by decide)
  · rw [rat_div_mul_div_eq,
      show (71 : Rat) * 71 = 5041 from (Rat.intCast_mul 71 71).symm,
      show (100 : Rat) * 100 = 10000 from (Rat.intCast_mul 100 100).symm]
    exact rat_div_le_div (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Clipper2.Proofs
