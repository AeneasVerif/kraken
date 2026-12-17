/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.RectClipPoly
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.EngineSweepBaseMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipPolyMath: Machine-checked closed-polygon rectangle
  clipping correctness proofs for `LeanQbe.T.Examples.Clipper2.Ref.RectClipPoly` (closing the
  `RectClip64` polygon gap alongside open-line `RectClipLinesMath`).

  Proves:
  1. `rectClipPolyQ_all_inside`: every output vertex of `rectClipPolyQ r ring` lies inside the
     closed rectangle `r`.
  2. `clipRingHalfPlaneQ_winding_eq`: exact single-half-plane winding preservation inside `hp`
     and exact zero winding strictly outside `hp` (for ALL closed rational rings, with zero
     general-position assumptions).
  3. `rectClipPolyQ_winding_inside_eq`: exact closed-polygon rectangle-clipping correctness —
     `ringWindingQ (rectClipPolyQ r ring) q = ringWindingQ ring q` strictly inside `r` and
     `ringWindingQ (rectClipPolyQ r ring) q = 0` strictly outside `r`.
  4. `rectClipPolyQ_inside_fixed`, `rectClipPolyQ_idempotent`, and
     `rectClipPolyQ_idempotent_winding`: exact fixed-point and idempotence laws.
  5. `addCornerLoc_on_rect_boundary_and_winding`: C++ `RectClip64::AddCorner` (`addCornerLoc`),
     `walkCorners`, `walkPerimeterLocs`, and `rectClipCornerProj` emit exact corners on `∂r`
     satisfying `r.containsPtClosed`, match `rectClipPolyQ` across all 8 adjacent corner
     transitions (`left↔top`, `top↔right`, `right↔bottom`, `bottom↔left`), and preserve winding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local Elementary `Rat` & `Int` Helpers -/

private theorem rcp_add_sub_cancel_l (a b : Rat) : a + (b - a) = b :=
  (Rat.add_comm a _).trans Rat.sub_add_cancel

private theorem rcp_sub_sub_cancel (a b c : Rat) : (a - c) - (b - c) = a - b := by
  rw [Rat.sub_eq_add_neg (a - c), r_neg_sub c b, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_assoc a (-c), ← Rat.add_assoc (-c) c (-b), Rat.neg_add_cancel, Rat.zero_add,
    ← Rat.sub_eq_add_neg]

private theorem rcp_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rcp_sub_div (a b d : Rat) : (a - b) / d = a / d - b / d := by
  rw [Rat.div_def, rcp_sub_mul, ← Rat.div_def, ← Rat.div_def]

private theorem rcp_div_self {d : Rat} (hd : d ≠ 0) : d / d = 1 :=
  (Rat.div_def d d).trans (Rat.mul_inv_cancel d hd)

private theorem rcp_one_sub_div {a d : Rat} (hd : d ≠ 0) : 1 - a / d = (d - a) / d := by
  rw [rcp_sub_div, rcp_div_self hd]

private theorem rcp_div_neg_neg (a : Rat) {b : Rat} (hb : b ≠ 0) : (-a) / (-b) = a / b := by
  have hnb : -b ≠ 0 := fun h => hb (by rw [← Rat.neg_neg b, h]; rfl)
  have h1 : (a / b) * (-b) = -a := by
    rw [Rat.mul_neg, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]
  rw [← h1, r_mul_div_cancel hnb]

private theorem rcp_div_cancel_left {a b c : Rat} (hc : c ≠ 0) :
    (c * a) / (c * b) = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [Rat.mul_zero, Rat.div_def, Rat.inv_zero]
  · rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc c a,
      Rat.mul_comm a (b⁻¹ * c⁻¹), ← Rat.mul_assoc c, Rat.mul_comm b⁻¹ c⁻¹,
      ← Rat.mul_assoc c c⁻¹, Rat.mul_inv_cancel c hc, Rat.one_mul, Rat.mul_comm]

private theorem rcp_min_eq_l {a b : Rat} (h : a ≤ b) : min a b = a :=
  ite_eq_left (c := a ≤ b) h

private theorem rcp_max_eq_r {a b : Rat} (h : a ≤ b) : max a b = b :=
  ite_eq_left (c := a ≤ b) h

private theorem rcp_min_eq_r {a b : Rat} (h : b ≤ a) : min a b = b :=
  if h' : a ≤ b then (ite_eq_left (c := a ≤ b) h').trans (Rat.le_antisymm h' h)
  else ite_eq_right (c := a ≤ b) h'

private theorem rcp_max_eq_l {a b : Rat} (h : b ≤ a) : max a b = a :=
  if h' : a ≤ b then (ite_eq_left (c := a ≤ b) h').trans (Rat.le_antisymm h h')
  else ite_eq_right (c := a ≤ b) h'

private theorem rcp_le_min {x a b : Rat} (h1 : x ≤ a) (h2 : x ≤ b) : x ≤ min a b :=
  if h : a ≤ b then (rcp_min_eq_l h).symm ▸ h1
  else (rcp_min_eq_r (Rat.le_of_lt (Rat.not_le.mp h))).symm ▸ h2

private theorem rcp_max_le {a b x : Rat} (h1 : a ≤ x) (h2 : b ≤ x) : max a b ≤ x :=
  if h : a ≤ b then (rcp_max_eq_r h).symm ▸ h2
  else (rcp_max_eq_l (Rat.le_of_lt (Rat.not_le.mp h))).symm ▸ h1

private theorem rcp_param_01 (u v w : Rat) (huv : u ≠ v)
    (hlo : min u v ≤ w) (hhi : w ≤ max u v) :
    0 ≤ (w - u) / (v - u) ∧ (w - u) / (v - u) ≤ 1 := by
  have hne := r_sub_ne_zero huv.symm
  rw [Rat.le_iff_sub_nonneg ((w - u) / (v - u)) 1, rcp_one_sub_div hne, rcp_sub_sub_cancel v w u]
  by_cases hlt : u < v
  · have hinv := Rat.le_of_lt (Rat.inv_pos.mpr ((Rat.lt_iff_sub_pos _ _).mp hlt))
    rw [rcp_min_eq_l (Rat.le_of_lt hlt)] at hlo
    rw [rcp_max_eq_r (Rat.le_of_lt hlt)] at hhi
    rw [Rat.div_def, Rat.div_def]
    exact ⟨Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hlo) hinv,
      Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hhi) hinv⟩
  · have hgt : v < u :=
      if h : v < u then h else absurd (Rat.le_antisymm (Rat.not_lt.mp h) (Rat.not_lt.mp hlt)) huv
    have hinv := Rat.le_of_lt (Rat.inv_pos.mpr ((Rat.lt_iff_sub_pos _ _).mp hgt))
    have hne' := r_sub_ne_zero huv
    rw [rcp_min_eq_r (Rat.le_of_lt hgt)] at hlo
    rw [rcp_max_eq_l (Rat.le_of_lt hgt)] at hhi
    rw [← r_neg_sub w u, ← r_neg_sub v w, ← r_neg_sub v u,
      rcp_div_neg_neg _ hne', rcp_div_neg_neg _ hne', Rat.div_def, Rat.div_def]
    exact ⟨Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hhi) hinv,
      Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hlo) hinv⟩

private theorem rcp_lerp_xAtYQ (a b m : PtQ) (t : Rat)
    (hmx : m.x = a.x + t * (b.x - a.x)) (hmy : m.y = a.y + t * (b.y - a.y)) (y : Rat) :
    (a.y ≠ m.y → xAtYQ a m y = xAtYQ a b y) ∧
    (m.y ≠ b.y → xAtYQ m b y = xAtYQ a b y) := by
  have hdx : m.x - a.x = t * (b.x - a.x) := by rw [hmx, Rat.add_comm a.x, r_add_sub_cancel]
  have hdy : m.y - a.y = t * (b.y - a.y) := by rw [hmy, Rat.add_comm a.y, r_add_sub_cancel]
  constructor
  · intro hne
    have ht : t ≠ 0 := fun hz => hne (by rw [hmy, hz, Rat.zero_mul, Rat.add_zero])
    unfold xAtYQ; rw [hdx, hdy, Rat.mul_comm (y - a.y), Rat.mul_assoc t,
      rcp_div_cancel_left ht, Rat.mul_comm (b.x - a.x)]
  · intro hne
    have hne_ab : a.y ≠ b.y := fun heq => by
      have hm : m.y = b.y := by rw [hmy, ← heq, Rat.sub_self, Rat.mul_zero, Rat.add_zero]
      exact hne hm
    have hdy_ab := r_sub_ne_zero hne_ab.symm
    have hmx_at : m.x = xAtYQ a b m.y := by
      unfold xAtYQ; rw [hdy, Rat.mul_assoc t, Rat.mul_comm (b.y - a.y), ← Rat.mul_assoc t,
        r_mul_div_cancel hdy_ab, hmx]
    have hbx_at : b.x = xAtYQ a b b.y := (xAtYQ_right hne_ab).symm
    have hclip := xAtYQ_clip a b m.y b.y y hne_ab hne
    have hm_eq : (⟨xAtYQ a b m.y, m.y⟩ : PtQ) = m := by
      cases m; dsimp only at hmx_at ⊢; rw [← hmx_at]
    have hb_eq : (⟨xAtYQ a b b.y, b.y⟩ : PtQ) = b := by
      cases b; dsimp only at hbx_at ⊢; rw [← hbx_at]
    rwa [hm_eq, hb_eq] at hclip

private theorem rcp_xAtYQ_between (a b : PtQ) (y : Rat) (hnh : a.y ≠ b.y)
    (hlo : min a.y b.y ≤ y) (hhi : y ≤ max a.y b.y) :
    min a.x b.x ≤ xAtYQ a b y ∧ xAtYQ a b y ≤ max a.x b.x := by
  have ht := rcp_param_01 a.y b.y y hnh hlo hhi
  have hx : xAtYQ a b y = a.x + ((y - a.y) / (b.y - a.y)) * (b.x - a.x) := by
    unfold xAtYQ
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (y - a.y), Rat.mul_comm (b.x - a.x),
      ← Rat.mul_assoc (y - a.y)]
  rw [hx]; exact rat_lerp_bounds a.x b.x _ ht.1 ht.2

private theorem rcp_edgeWindQ_xAt (a b q : PtQ) :
    (a.y ≤ q.y → q.y < b.y → edgeWindQ a b q = if xAtYQ a b q.y < q.x then 1 else 0) ∧
    (b.y ≤ q.y → q.y < a.y → edgeWindQ a b q = if xAtYQ a b q.y < q.x then -1 else 0) ∧
    ((a.y ≤ q.y ∧ b.y ≤ q.y) ∨ (q.y < a.y ∧ q.y < b.y) → edgeWindQ a b q = 0) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · have hlt := rat_lt_of_le_of_lt h1 h2
    have hdp := (Rat.lt_iff_sub_pos _ _).mp hlt
    have hnh : a.y ≠ b.y := fun he => Rat.lt_irrefl (he ▸ hlt)
    have hiff : crossPtQ a b q < 0 ↔ xAtYQ a b q.y < q.x := by
      rw [crossPtQ_eq_xAtYQ hnh q]
      refine ⟨fun hc => if hx : xAtYQ a b q.y < q.x then hx else absurd hc (Rat.not_lt.mpr
        (Rat.mul_nonneg (Rat.le_of_lt hdp) ((Rat.le_iff_sub_nonneg _ _).mp (Rat.not_lt.mp hx)))),
        fun hx => ?_⟩
      have hm := Rat.mul_pos hdp ((Rat.lt_iff_sub_pos _ _).mp hx)
      rw [Rat.lt_iff_sub_pos, Rat.sub_eq_add_neg 0, Rat.zero_add, ← Rat.mul_neg, r_neg_sub]
      exact hm
    unfold edgeWindQ; dsimp only; simp only [h1, h2, true_and, hiff, ↓reduceIte]
  · have hlt := rat_lt_of_le_of_lt h1 h2
    have hdp := (Rat.lt_iff_sub_pos _ _).mp hlt
    have hnh : a.y ≠ b.y := fun he => Rat.lt_irrefl (he ▸ hlt)
    have hid : crossPtQ a b q = (a.y - b.y) * (q.x - xAtYQ a b q.y) := by
      rw [crossPtQ_eq_xAtYQ hnh q, ← r_neg_sub a.y b.y, ← r_neg_sub q.x (xAtYQ a b q.y),
        Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    have hiff : crossPtQ a b q > 0 ↔ xAtYQ a b q.y < q.x := by
      rw [hid]
      refine ⟨fun hc => if hx : xAtYQ a b q.y < q.x then hx else ?_,
        fun hx => Rat.mul_pos hdp ((Rat.lt_iff_sub_pos _ _).mp hx)⟩
      have hm := Rat.mul_nonneg (Rat.le_of_lt hdp)
        ((Rat.le_iff_sub_nonneg _ _).mp (Rat.not_lt.mp hx))
      rw [← r_neg_sub (xAtYQ a b q.y) q.x, Rat.mul_neg] at hm
      exact absurd hc (Rat.not_lt.mpr ((Rat.le_iff_sub_nonneg _ _).mpr
        (by rw [Rat.sub_eq_add_neg 0, Rat.zero_add]; exact hm)))
    unfold edgeWindQ; dsimp only; simp only [Rat.not_le.mpr h2, h1, true_and, hiff, ↓reduceIte]
  · unfold edgeWindQ; dsimp only
    exact h.elim (fun p => by simp [p.1, Rat.not_lt.mpr p.2])
      fun p => by simp [Rat.not_le.mpr p.1, Rat.not_le.mpr p.2]

private theorem rcp_edgeWindQ_split (a b m q : PtQ) (t : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmx : m.x = a.x + t * (b.x - a.x)) (hmy : m.y = a.y + t * (b.y - a.y)) :
    edgeWindQ a b q = edgeWindQ a m q + edgeWindQ m b q := by
  have hm_bds := rat_lerp_bounds a.y b.y t ht0 ht1
  rw [← hmy] at hm_bds
  have hx := rcp_lerp_xAtYQ a b m t hmx hmy q.y
  by_cases ha : a.y ≤ q.y <;> by_cases hb : b.y ≤ q.y <;> by_cases hm : m.y ≤ q.y
  · rw [(rcp_edgeWindQ_xAt a b q).2.2 (Or.inl ⟨ha, hb⟩),
      (rcp_edgeWindQ_xAt a m q).2.2 (Or.inl ⟨ha, hm⟩),
      (rcp_edgeWindQ_xAt m b q).2.2 (Or.inl ⟨hm, hb⟩)]; rfl
  · exfalso
    have hlt := Rat.not_le.mp hm
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hlt (Rat.le_trans hm_bds.2 (rcp_max_le ha hb)))
  · have hqltb := Rat.not_le.mp hb
    have hne_mb : m.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hm (h ▸ hqltb))
    rw [(rcp_edgeWindQ_xAt a b q).1 ha hqltb,
      (rcp_edgeWindQ_xAt a m q).2.2 (Or.inl ⟨ha, hm⟩),
      (rcp_edgeWindQ_xAt m b q).1 hm hqltb, hx.2 hne_mb, Int.zero_add]
  · have hqltb := Rat.not_le.mp hb; have hqltm := Rat.not_le.mp hm
    have hne_am : a.y ≠ m.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt ha (h ▸ hqltm))
    rw [(rcp_edgeWindQ_xAt a b q).1 ha hqltb,
      (rcp_edgeWindQ_xAt a m q).1 ha hqltm,
      (rcp_edgeWindQ_xAt m b q).2.2 (Or.inr ⟨hqltm, hqltb⟩), hx.1 hne_am, Int.add_zero]
  · have hqlta := Rat.not_le.mp ha
    have hne_am : a.y ≠ m.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hm (h ▸ hqlta))
    rw [(rcp_edgeWindQ_xAt a b q).2.1 hb hqlta,
      (rcp_edgeWindQ_xAt a m q).2.1 hm hqlta,
      (rcp_edgeWindQ_xAt m b q).2.2 (Or.inl ⟨hm, hb⟩), hx.1 hne_am, Int.add_zero]
  · have hqlta := Rat.not_le.mp ha; have hqltm := Rat.not_le.mp hm
    have hne_mb : m.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hb (h ▸ hqltm))
    rw [(rcp_edgeWindQ_xAt a b q).2.1 hb hqlta,
      (rcp_edgeWindQ_xAt a m q).2.2 (Or.inr ⟨hqlta, hqltm⟩),
      (rcp_edgeWindQ_xAt m b q).2.1 hb hqltm, hx.2 hne_mb, Int.zero_add]
  · exfalso
    have hqlta := Rat.not_le.mp ha; have hqltb := Rat.not_le.mp hb
    have hmin_lt : q.y < min a.y b.y :=
      if h : a.y ≤ b.y then (rcp_min_eq_l h).symm ▸ hqlta
      else (rcp_min_eq_r (Rat.le_of_lt (Rat.not_le.mp h))).symm ▸ hqltb
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hmin_lt (Rat.le_trans hm_bds.1 hm))
  · have hqlta := Rat.not_le.mp ha; have hqltb := Rat.not_le.mp hb; have hqltm := Rat.not_le.mp hm
    rw [(rcp_edgeWindQ_xAt a b q).2.2 (Or.inr ⟨hqlta, hqltb⟩),
      (rcp_edgeWindQ_xAt a m q).2.2 (Or.inr ⟨hqlta, hqltm⟩),
      (rcp_edgeWindQ_xAt m b q).2.2 (Or.inr ⟨hqltm, hqltb⟩)]; rfl

/-! ## 1. Half-Plane Geometry, Containment & Fixed-Point Lemmas -/

private def extHalfPlaneQ (hp : HalfPlaneQ) (p : PtQ) : Prop :=
  match hp with
  | .geX v => p.x ≤ v
  | .leX v => v ≤ p.x
  | .geY v => p.y ≤ v
  | .leY v => v ≤ p.y

private def flipHalfPlaneQ : HalfPlaneQ → HalfPlaneQ
  | .geX v => .leX v
  | .leX v => .geX v
  | .geY v => .leY v
  | .leY v => .geY v

private def halfPlanePot (hp : HalfPlaneQ) (q p : PtQ) : Int :=
  match hp with
  | .geX _ => if q.y < p.y then 1 else 0
  | .leX _ => 0
  | .geY _ => 0
  | .leY _ => 0

private theorem inHalfPlaneQ_true_iff (hp : HalfPlaneQ) (p : PtQ) :
    inHalfPlaneQ hp p = true ↔ extHalfPlaneQ (flipHalfPlaneQ hp) p := by
  cases hp <;> simp [inHalfPlaneQ, extHalfPlaneQ, flipHalfPlaneQ]

private theorem strictOut_iff_strictIn_flip (hp : HalfPlaneQ) (p : PtQ) :
    strictOutHalfPlaneQ hp p ↔ strictInHalfPlaneQ (flipHalfPlaneQ hp) p := by
  cases hp <;> simp [strictOutHalfPlaneQ, strictInHalfPlaneQ, flipHalfPlaneQ]

private theorem extHalfPlaneQ_of_in_false {hp : HalfPlaneQ} {p : PtQ}
    (h : inHalfPlaneQ hp p = false) : extHalfPlaneQ hp p := by
  cases hp with
  | geX v => exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false h))
  | leX v => exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false h))
  | geY v => exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false h))
  | leY v => exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false h))

private theorem rcp_between_of_straddle {u w v : Rat}
    (h : (v ≤ u ∧ w < v) ∨ (u < v ∧ v ≤ w) ∨ (u ≤ v ∧ v < w) ∨ (v < u ∧ w ≤ v)) :
    u ≠ w ∧ min u w ≤ v ∧ v ≤ max u w := by
  have h1 : ∀ {x y : Rat}, x ≤ v → v < y → x ≠ y ∧ min x y ≤ v ∧ v ≤ max x y := by
    intro x y hxv hvy
    have hlt := rat_lt_of_le_of_lt hxv hvy
    exact ⟨fun h => Rat.lt_irrefl (h ▸ hlt),
      by rw [rcp_min_eq_l (Rat.le_of_lt hlt)]; exact hxv,
      by rw [rcp_max_eq_r (Rat.le_of_lt hlt)]; exact Rat.le_of_lt hvy⟩
  have h2 : ∀ {x y : Rat}, x < v → v ≤ y → x ≠ y ∧ min x y ≤ v ∧ v ≤ max x y := by
    intro x y hxv hvy
    have hlt := rat_lt_of_lt_of_le hxv hvy
    exact ⟨fun h => Rat.lt_irrefl (h ▸ hlt),
      by rw [rcp_min_eq_l (Rat.le_of_lt hlt)]; exact Rat.le_of_lt hxv,
      by rw [rcp_max_eq_r (Rat.le_of_lt hlt)]; exact hvy⟩
  have h3 : ∀ {x y : Rat}, v ≤ x → y < v → x ≠ y ∧ min x y ≤ v ∧ v ≤ max x y := by
    intro x y hvx hyv
    have hlt := rat_lt_of_lt_of_le hyv hvx
    exact ⟨fun h => Rat.lt_irrefl (h ▸ hlt),
      by rw [rcp_min_eq_r (Rat.le_of_lt hlt)]; exact Rat.le_of_lt hyv,
      by rw [rcp_max_eq_l (Rat.le_of_lt hlt)]; exact hvx⟩
  have h4 : ∀ {x y : Rat}, v < x → y ≤ v → x ≠ y ∧ min x y ≤ v ∧ v ≤ max x y := by
    intro x y hvx hyv
    have hlt := rat_lt_of_le_of_lt hyv hvx
    exact ⟨fun h => Rat.lt_irrefl (h ▸ hlt),
      by rw [rcp_min_eq_r (Rat.le_of_lt hlt)]; exact hyv,
      by rw [rcp_max_eq_l (Rat.le_of_lt hlt)]; exact Rat.le_of_lt hvx⟩
  rcases h with ⟨hvu, hwv⟩ | ⟨huv, hvw⟩ | ⟨huv, hvw⟩ | ⟨hvu, hwv⟩
  · exact h3 hvu hwv
  · exact h2 huv hvw
  · exact h1 huv hvw
  · exact h4 hvu hwv

private theorem intersectHalfPlaneQ_on_seg (hp : HalfPlaneQ) (a b : PtQ)
    (hne : inHalfPlaneQ hp a ≠ inHalfPlaneQ hp b) :
    inHalfPlaneQ hp (intersectHalfPlaneQ hp a b) = true ∧
    extHalfPlaneQ hp (intersectHalfPlaneQ hp a b) ∧
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
      (intersectHalfPlaneQ hp a b).x = a.x + t * (b.x - a.x) ∧
      (intersectHalfPlaneQ hp a b).y = a.y + t * (b.y - a.y) := by
  have hxCase : ∀ (v : Rat), a.x ≠ b.x ∧ min a.x b.x ≤ v ∧ v ≤ max a.x b.x →
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
        v = a.x + t * (b.x - a.x) ∧ yAtXQ a b v = a.y + t * (b.y - a.y) := by
    intro v ⟨hneX, hlo, hhi⟩
    have ht := rcp_param_01 a.x b.x v hneX hlo hhi
    have hdx := r_sub_ne_zero hneX.symm
    refine ⟨(v - a.x) / (b.x - a.x), ht.1, ht.2, ?_, ?_⟩
    · rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdx, Rat.mul_one, rcp_add_sub_cancel_l]
    · unfold yAtXQ
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (v - a.x), Rat.mul_comm (b.y - a.y),
        ← Rat.mul_assoc (v - a.x)]
  have hyCase : ∀ (v : Rat), a.y ≠ b.y ∧ min a.y b.y ≤ v ∧ v ≤ max a.y b.y →
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
        xAtYQ a b v = a.x + t * (b.x - a.x) ∧ v = a.y + t * (b.y - a.y) := by
    intro v ⟨hneY, hlo, hhi⟩
    have ht := rcp_param_01 a.y b.y v hneY hlo hhi
    have hdy := r_sub_ne_zero hneY.symm
    refine ⟨(v - a.y) / (b.y - a.y), ht.1, ht.2, ?_, ?_⟩
    · unfold xAtYQ
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (v - a.y), Rat.mul_comm (b.x - a.x),
        ← Rat.mul_assoc (v - a.y)]
    · rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdy, Rat.mul_one, rcp_add_sub_cancel_l]
  cases hp with
  | geX v =>
    refine ⟨by simp [inHalfPlaneQ, intersectHalfPlaneQ], Rat.le_refl,
      hxCase v (rcp_between_of_straddle ?_)⟩
    by_cases ha : v ≤ a.x
    · have hb : ¬(v ≤ b.x) := fun hb => hne (by simp [inHalfPlaneQ, ha, hb])
      exact Or.inl ⟨ha, Rat.not_le.mp hb⟩
    · have hb : v ≤ b.x := by
        by_cases hb' : v ≤ b.x
        · exact hb'
        · exact absurd (by simp [inHalfPlaneQ, ha, hb']) hne
      exact Or.inr (Or.inl ⟨Rat.not_le.mp ha, hb⟩)
  | leX v =>
    refine ⟨by simp [inHalfPlaneQ, intersectHalfPlaneQ], Rat.le_refl,
      hxCase v (rcp_between_of_straddle ?_)⟩
    by_cases ha : a.x ≤ v
    · have hb : ¬(b.x ≤ v) := fun hb => hne (by simp [inHalfPlaneQ, ha, hb])
      exact Or.inr (Or.inr (Or.inl ⟨ha, Rat.not_le.mp hb⟩))
    · have hb : b.x ≤ v := by
        by_cases hb' : b.x ≤ v
        · exact hb'
        · exact absurd (by simp [inHalfPlaneQ, ha, hb']) hne
      exact Or.inr (Or.inr (Or.inr ⟨Rat.not_le.mp ha, hb⟩))
  | geY v =>
    refine ⟨by simp [inHalfPlaneQ, intersectHalfPlaneQ], Rat.le_refl,
      hyCase v (rcp_between_of_straddle ?_)⟩
    by_cases ha : v ≤ a.y
    · have hb : ¬(v ≤ b.y) := fun hb => hne (by simp [inHalfPlaneQ, ha, hb])
      exact Or.inl ⟨ha, Rat.not_le.mp hb⟩
    · have hb : v ≤ b.y := by
        by_cases hb' : v ≤ b.y
        · exact hb'
        · exact absurd (by simp [inHalfPlaneQ, ha, hb']) hne
      exact Or.inr (Or.inl ⟨Rat.not_le.mp ha, hb⟩)
  | leY v =>
    refine ⟨by simp [inHalfPlaneQ, intersectHalfPlaneQ], Rat.le_refl,
      hyCase v (rcp_between_of_straddle ?_)⟩
    by_cases ha : a.y ≤ v
    · have hb : ¬(b.y ≤ v) := fun hb => hne (by simp [inHalfPlaneQ, ha, hb])
      exact Or.inr (Or.inr (Or.inl ⟨ha, Rat.not_le.mp hb⟩))
    · have hb : b.y ≤ v := by
        by_cases hb' : b.y ≤ v
        · exact hb'
        · exact absurd (by simp [inHalfPlaneQ, ha, hb']) hne
      exact Or.inr (Or.inr (Or.inr ⟨Rat.not_le.mp ha, hb⟩))

private theorem rcp_inHP_convex (hp0 : HalfPlaneQ) (a b m : PtQ) (t : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmx : m.x = a.x + t * (b.x - a.x)) (hmy : m.y = a.y + t * (b.y - a.y))
    (ha : inHalfPlaneQ hp0 a = true) (hb : inHalfPlaneQ hp0 b = true) :
    inHalfPlaneQ hp0 m = true := by
  have hx := rat_lerp_bounds a.x b.x t ht0 ht1
  have hy := rat_lerp_bounds a.y b.y t ht0 ht1
  rw [← hmx] at hx; rw [← hmy] at hy
  cases hp0 with
  | geX v =>
    simp only [inHalfPlaneQ, decide_eq_true_eq] at ha hb ⊢
    exact Rat.le_trans (rcp_le_min ha hb) hx.1
  | leX v =>
    simp only [inHalfPlaneQ, decide_eq_true_eq] at ha hb ⊢
    exact Rat.le_trans hx.2 (rcp_max_le ha hb)
  | geY v =>
    simp only [inHalfPlaneQ, decide_eq_true_eq] at ha hb ⊢
    exact Rat.le_trans (rcp_le_min ha hb) hy.1
  | leY v =>
    simp only [inHalfPlaneQ, decide_eq_true_eq] at ha hb ⊢
    exact Rat.le_trans hy.2 (rcp_max_le ha hb)

private theorem ringEdgesAux_mem_endpoints (first : PtQ) (vs : List PtQ) :
    ∀ e ∈ ringEdgesAux first vs, e.a ∈ vs ∧ (e.b ∈ vs ∨ e.b = first) := by
  induction vs with
  | nil => exact fun _ h => nomatch h
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro e he
      have eeq := List.mem_singleton.mp he; subst eeq
      exact ⟨List.mem_cons_self .., Or.inr rfl⟩
    | cons b bs =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨List.mem_cons_self .., Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
      · have hr := ih e htl
        exact ⟨List.mem_cons_of_mem _ hr.1, hr.2.elim (Or.inl ∘ List.mem_cons_of_mem _) Or.inr⟩

private theorem ringEdgesQ_mem_endpoints (ring : List PtQ) :
    ∀ e ∈ ringEdgesQ ring, e.a ∈ ring ∧ e.b ∈ ring := by
  cases ring with
  | nil => exact fun _ h => nomatch h
  | cons p rest =>
    intro e he
    have hr := ringEdgesAux_mem_endpoints p (p :: rest) e he
    exact ⟨hr.1, hr.2.elim id (fun h => h ▸ List.mem_cons_self ..)⟩

private theorem clipEdgeHalfPlaneQ_all_in (hp : HalfPlaneQ) (a b : PtQ) :
    ∀ p ∈ clipEdgeHalfPlaneQ hp a b, inHalfPlaneQ hp p = true := by
  unfold clipEdgeHalfPlaneQ
  cases ha : inHalfPlaneQ hp a <;> cases hb : inHalfPlaneQ hp b <;> dsimp only
  · intro _ h; cases h
  · intro p hp'; rw [List.mem_singleton.mp hp']
    exact (intersectHalfPlaneQ_on_seg hp a b (by rw [ha, hb]; decide)).1
  · intro p hp'
    rcases List.mem_cons.mp hp' with rfl | htl
    · exact ha
    · rw [List.mem_singleton.mp htl]
      exact (intersectHalfPlaneQ_on_seg hp a b (by rw [ha, hb]; decide)).1
  · intro p hp'; rw [List.mem_singleton.mp hp']; exact ha

private theorem clipEdgeHalfPlaneQ_preserves (hp hp0 : HalfPlaneQ) (a b : PtQ)
    (ha0 : inHalfPlaneQ hp0 a = true) (hb0 : inHalfPlaneQ hp0 b = true) :
    ∀ p ∈ clipEdgeHalfPlaneQ hp a b, inHalfPlaneQ hp0 p = true := by
  unfold clipEdgeHalfPlaneQ
  cases ha : inHalfPlaneQ hp a <;> cases hb : inHalfPlaneQ hp b <;> dsimp only
  · intro _ h; cases h
  · intro p hp'; rw [List.mem_singleton.mp hp']
    rcases (intersectHalfPlaneQ_on_seg hp a b (by rw [ha, hb]; decide)).2.2 with
      ⟨t, ht0, ht1, hmx, hmy⟩
    exact rcp_inHP_convex hp0 a b _ t ht0 ht1 hmx hmy ha0 hb0
  · intro p hp'
    rcases List.mem_cons.mp hp' with rfl | htl
    · exact ha0
    · rw [List.mem_singleton.mp htl]
      rcases (intersectHalfPlaneQ_on_seg hp a b (by rw [ha, hb]; decide)).2.2 with
        ⟨t, ht0, ht1, hmx, hmy⟩
      exact rcp_inHP_convex hp0 a b _ t ht0 ht1 hmx hmy ha0 hb0
  · intro p hp'; rw [List.mem_singleton.mp hp']; exact ha0

private theorem clipRingHalfPlaneQ_all_in (hp : HalfPlaneQ) (ring : List PtQ) :
    ∀ p ∈ clipRingHalfPlaneQ hp ring, inHalfPlaneQ hp p = true := by
  intro p hp'
  rcases List.mem_flatMap.mp hp' with ⟨e, _, hpe⟩
  exact clipEdgeHalfPlaneQ_all_in hp e.a e.b p hpe

private theorem clipRingHalfPlaneQ_preserves (hp hp0 : HalfPlaneQ) (ring : List PtQ)
    (h0 : ∀ p ∈ ring, inHalfPlaneQ hp0 p = true) :
    ∀ p ∈ clipRingHalfPlaneQ hp ring, inHalfPlaneQ hp0 p = true := by
  intro p hp'
  rcases List.mem_flatMap.mp hp' with ⟨e, he, hpe⟩
  have hend := ringEdgesQ_mem_endpoints ring e he
  exact clipEdgeHalfPlaneQ_preserves hp hp0 e.a e.b (h0 e.a hend.1) (h0 e.b hend.2) p hpe

/--
  **Headline Theorem 1 (`rectClipPolyQ_all_inside`)**:
  For ANY rectangle `r` and ANY closed rational polygon `ring : List PtQ`, every vertex of
  `rectClipPolyQ r ring` lies inside the closed rectangle `[r.left, r.right] × [r.top, r.bottom]`.
-/
public theorem rectClipPolyQ_all_inside (r : Rect64) (ring : List PtQ) :
    ∀ p ∈ rectClipPolyQ r ring, rectContainsPtClosedQ r p := by
  unfold rectClipPolyQ
  let r1 := clipRingHalfPlaneQ (.geX (r.left : Rat)) ring
  let r2 := clipRingHalfPlaneQ (.leX (r.right : Rat)) r1
  let r3 := clipRingHalfPlaneQ (.geY (r.top : Rat)) r2
  have h1L : ∀ p ∈ r1, inHalfPlaneQ (.geX (r.left : Rat)) p = true :=
    clipRingHalfPlaneQ_all_in _ ring
  have h2L : ∀ p ∈ r2, inHalfPlaneQ (.geX (r.left : Rat)) p = true :=
    clipRingHalfPlaneQ_preserves _ _ r1 h1L
  have h2R : ∀ p ∈ r2, inHalfPlaneQ (.leX (r.right : Rat)) p = true :=
    clipRingHalfPlaneQ_all_in _ r1
  have h3L : ∀ p ∈ r3, inHalfPlaneQ (.geX (r.left : Rat)) p = true :=
    clipRingHalfPlaneQ_preserves _ _ r2 h2L
  have h3R : ∀ p ∈ r3, inHalfPlaneQ (.leX (r.right : Rat)) p = true :=
    clipRingHalfPlaneQ_preserves _ _ r2 h2R
  have h3T : ∀ p ∈ r3, inHalfPlaneQ (.geY (r.top : Rat)) p = true :=
    clipRingHalfPlaneQ_all_in _ r2
  have h4L := clipRingHalfPlaneQ_preserves (.leY (r.bottom : Rat)) _ r3 h3L
  have h4R := clipRingHalfPlaneQ_preserves (.leY (r.bottom : Rat)) _ r3 h3R
  have h4T := clipRingHalfPlaneQ_preserves (.leY (r.bottom : Rat)) _ r3 h3T
  have h4B := clipRingHalfPlaneQ_all_in (.leY (r.bottom : Rat)) r3
  intro p hp
  exact ⟨of_decide_eq_true (h4L p hp), of_decide_eq_true (h4R p hp),
    of_decide_eq_true (h4T p hp), of_decide_eq_true (h4B p hp)⟩

private theorem ringEdgesAux_map_a (first : PtQ) (vs : List PtQ) :
    (ringEdgesAux first vs).map (·.a) = vs := by
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs => simp [ringEdgesAux, ih]

private theorem clipRingHalfPlaneQ_fixed_of_all_in (hp : HalfPlaneQ) (ring : List PtQ)
    (hall : ∀ p ∈ ring, inHalfPlaneQ hp p = true) :
    clipRingHalfPlaneQ hp ring = ring := by
  have haux : ∀ (es : List DirectedEdgeQ),
      (∀ e ∈ es, inHalfPlaneQ hp e.a = true ∧ inHalfPlaneQ hp e.b = true) →
      es.flatMap (fun e => clipEdgeHalfPlaneQ hp e.a e.b) = es.map (·.a) := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro h
      have he := h e (List.mem_cons_self ..)
      have hce : clipEdgeHalfPlaneQ hp e.a e.b = [e.a] := by
        unfold clipEdgeHalfPlaneQ; simp [he.1, he.2]
      simp only [List.flatMap_cons, hce, List.singleton_append, List.map_cons]
      exact congrArg (e.a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  unfold clipRingHalfPlaneQ
  rw [haux (ringEdgesQ ring) (fun e he =>
    let hend := ringEdgesQ_mem_endpoints ring e he
    ⟨hall e.a hend.1, hall e.b hend.2⟩)]
  cases ring with
  | nil => rfl
  | cons p rest => exact ringEdgesAux_map_a p (p :: rest)

/--
  **Fixed-Point Theorem (`rectClipPolyQ_inside_fixed`)**:
  Clipping any closed polygon `ring` whose vertices already lie inside `r` returns `ring` verbatim.
-/
public theorem rectClipPolyQ_inside_fixed (r : Rect64) (ring : List PtQ)
    (hin : ∀ p ∈ ring, rectContainsPtClosedQ r p) :
    rectClipPolyQ r ring = ring := by
  have hL : ∀ p ∈ ring, inHalfPlaneQ (.geX (r.left : Rat)) p = true :=
    fun p hp => decide_eq_true (hin p hp).1
  have hR : ∀ p ∈ ring, inHalfPlaneQ (.leX (r.right : Rat)) p = true :=
    fun p hp => decide_eq_true (hin p hp).2.1
  have hT : ∀ p ∈ ring, inHalfPlaneQ (.geY (r.top : Rat)) p = true :=
    fun p hp => decide_eq_true (hin p hp).2.2.1
  have hB : ∀ p ∈ ring, inHalfPlaneQ (.leY (r.bottom : Rat)) p = true :=
    fun p hp => decide_eq_true (hin p hp).2.2.2
  unfold rectClipPolyQ; dsimp only
  rw [clipRingHalfPlaneQ_fixed_of_all_in _ ring hL,
    clipRingHalfPlaneQ_fixed_of_all_in _ ring hR,
    clipRingHalfPlaneQ_fixed_of_all_in _ ring hT,
    clipRingHalfPlaneQ_fixed_of_all_in _ ring hB]

/--
  **Exact Structural Idempotence (`rectClipPolyQ_idempotent`)**:
  Clipping twice against `r` returns the exact same vertex list as clipping once.
-/
public theorem rectClipPolyQ_idempotent (r : Rect64) (ring : List PtQ) :
    rectClipPolyQ r (rectClipPolyQ r ring) = rectClipPolyQ r ring :=
  rectClipPolyQ_inside_fixed r (rectClipPolyQ r ring) (rectClipPolyQ_all_inside r ring)

/--
  **Headline Theorem 3 (`rectClipPolyQ_idempotent_winding`)**:
  Clipping twice against `r` yields identical winding at every test point `q ∈ ℚ²`.
-/
public theorem rectClipPolyQ_idempotent_winding (r : Rect64) (ring : List PtQ) (q : PtQ) :
    ringWindingQ (rectClipPolyQ r (rectClipPolyQ r ring)) q =
    ringWindingQ (rectClipPolyQ r ring) q :=
  congrArg (ringWindingQ · q) (rectClipPolyQ_idempotent r ring)

/-! ## 2. Exact Half-Plane & Rectangle Winding Theorems -/

private theorem ext_edgeWindQ_eq_pot_diff (hp : HalfPlaneQ) (q a b : PtQ)
    (hq : strictInHalfPlaneQ hp q) (ha : extHalfPlaneQ hp a) (hb : extHalfPlaneQ hp b) :
    edgeWindQ a b q = halfPlanePot hp q b - halfPlanePot hp q a := by
  cases hp with
  | geX v =>
    dsimp only [strictInHalfPlaneQ, extHalfPlaneQ, halfPlanePot] at hq ha hb ⊢
    by_cases hay : a.y ≤ q.y <;> by_cases hby : b.y ≤ q.y
    · rw [(rcp_edgeWindQ_xAt a b q).2.2 (Or.inl ⟨hay, hby⟩),
        ite_eq_right (Rat.not_lt.mpr hay), ite_eq_right (Rat.not_lt.mpr hby)]; rfl
    · have hqltb := Rat.not_le.mp hby
      have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hay (h ▸ hqltb))
      have hlo : min a.y b.y ≤ q.y := by
        rw [rcp_min_eq_l (Rat.le_of_lt (rat_lt_of_le_of_lt hay hqltb))]; exact hay
      have hhi : q.y ≤ max a.y b.y := by
        rw [rcp_max_eq_r (Rat.le_of_lt (rat_lt_of_le_of_lt hay hqltb))]; exact Rat.le_of_lt hqltb
      have hxb := rcp_xAtYQ_between a b q.y hnh hlo hhi
      have hxlt : xAtYQ a b q.y < q.x :=
        rat_lt_of_le_of_lt (Rat.le_trans hxb.2 (rcp_max_le ha hb)) hq
      rw [(rcp_edgeWindQ_xAt a b q).1 hay hqltb, ite_eq_left hxlt,
        ite_eq_left hqltb, ite_eq_right (Rat.not_lt.mpr hay)]; rfl
    · have hqlta := Rat.not_le.mp hay
      have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hby (h ▸ hqlta))
      have hlo : min a.y b.y ≤ q.y := by
        rw [rcp_min_eq_r (Rat.le_of_lt (rat_lt_of_le_of_lt hby hqlta))]; exact hby
      have hhi : q.y ≤ max a.y b.y := by
        rw [rcp_max_eq_l (Rat.le_of_lt (rat_lt_of_le_of_lt hby hqlta))]; exact Rat.le_of_lt hqlta
      have hxb := rcp_xAtYQ_between a b q.y hnh hlo hhi
      have hxlt : xAtYQ a b q.y < q.x :=
        rat_lt_of_le_of_lt (Rat.le_trans hxb.2 (rcp_max_le ha hb)) hq
      rw [(rcp_edgeWindQ_xAt a b q).2.1 hby hqlta, ite_eq_left hxlt,
        ite_eq_right (Rat.not_lt.mpr hby), ite_eq_left hqlta]; rfl
    · have hqlta := Rat.not_le.mp hay; have hqltb := Rat.not_le.mp hby
      rw [(rcp_edgeWindQ_xAt a b q).2.2 (Or.inr ⟨hqlta, hqltb⟩),
        ite_eq_left hqlta, ite_eq_left hqltb]; rfl
  | leX v =>
    dsimp only [strictInHalfPlaneQ, extHalfPlaneQ, halfPlanePot] at hq ha hb ⊢
    rw [Int.sub_self]
    by_cases hay : a.y ≤ q.y <;> by_cases hby : b.y ≤ q.y
    · exact (rcp_edgeWindQ_xAt a b q).2.2 (Or.inl ⟨hay, hby⟩)
    · have hqltb := Rat.not_le.mp hby
      have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hay (h ▸ hqltb))
      have hlo : min a.y b.y ≤ q.y := by
        rw [rcp_min_eq_l (Rat.le_of_lt (rat_lt_of_le_of_lt hay hqltb))]; exact hay
      have hhi : q.y ≤ max a.y b.y := by
        rw [rcp_max_eq_r (Rat.le_of_lt (rat_lt_of_le_of_lt hay hqltb))]; exact Rat.le_of_lt hqltb
      have hxb := rcp_xAtYQ_between a b q.y hnh hlo hhi
      have hnotlt : ¬(xAtYQ a b q.y < q.x) :=
        Rat.not_lt.mpr (Rat.le_of_lt
          (rat_lt_of_lt_of_le hq (Rat.le_trans (rcp_le_min ha hb) hxb.1)))
      rw [(rcp_edgeWindQ_xAt a b q).1 hay hqltb, ite_eq_right hnotlt]
    · have hqlta := Rat.not_le.mp hay
      have hnh : a.y ≠ b.y := fun h => Rat.lt_irrefl (rat_lt_of_le_of_lt hby (h ▸ hqlta))
      have hlo : min a.y b.y ≤ q.y := by
        rw [rcp_min_eq_r (Rat.le_of_lt (rat_lt_of_le_of_lt hby hqlta))]; exact hby
      have hhi : q.y ≤ max a.y b.y := by
        rw [rcp_max_eq_l (Rat.le_of_lt (rat_lt_of_le_of_lt hby hqlta))]; exact Rat.le_of_lt hqlta
      have hxb := rcp_xAtYQ_between a b q.y hnh hlo hhi
      have hnotlt : ¬(xAtYQ a b q.y < q.x) :=
        Rat.not_lt.mpr (Rat.le_of_lt
          (rat_lt_of_lt_of_le hq (Rat.le_trans (rcp_le_min ha hb) hxb.1)))
      rw [(rcp_edgeWindQ_xAt a b q).2.1 hby hqlta, ite_eq_right hnotlt]
    · exact (rcp_edgeWindQ_xAt a b q).2.2 (Or.inr ⟨Rat.not_le.mp hay, Rat.not_le.mp hby⟩)
  | geY v =>
    dsimp only [strictInHalfPlaneQ, extHalfPlaneQ, halfPlanePot] at hq ha hb ⊢
    rw [Int.sub_self]
    exact (rcp_edgeWindQ_xAt a b q).2.2
      (Or.inl ⟨Rat.le_of_lt (rat_lt_of_le_of_lt ha hq), Rat.le_of_lt (rat_lt_of_le_of_lt hb hq)⟩)
  | leY v =>
    dsimp only [strictInHalfPlaneQ, extHalfPlaneQ, halfPlanePot] at hq ha hb ⊢
    rw [Int.sub_self]
    exact (rcp_edgeWindQ_xAt a b q).2.2
      (Or.inr ⟨rat_lt_of_lt_of_le hq ha, rat_lt_of_lt_of_le hq hb⟩)

private theorem ringWindingQ_zero_of_all_ext (hp : HalfPlaneQ) (ring : List PtQ) (q : PtQ)
    (hq : strictInHalfPlaneQ hp q) (hext : ∀ p ∈ ring, extHalfPlaneQ hp p) :
    ringWindingQ ring q = 0 := by
  have htele : ∀ (first : PtQ) (vs : List PtQ),
      extHalfPlaneQ hp first → (∀ p ∈ vs, extHalfPlaneQ hp p) →
      match vs with
      | [] => True
      | a :: _ =>
        totalWindingEdgesQ (ringEdgesAux first vs) q =
          halfPlanePot hp q first - halfPlanePot hp q a := by
    intro first vs hf
    induction vs with
    | nil => intro _; trivial
    | cons a rest ih =>
      intro hall
      have ha := hall a (List.mem_cons_self ..)
      cases rest with
      | nil =>
        dsimp only [ringEdgesAux]
        rw [totalWindingEdgesQ_cons, ext_edgeWindQ_eq_pot_diff hp q a first hq ha hf]
        exact Int.add_zero _
      | cons b bs =>
        dsimp only [ringEdgesAux]
        rw [totalWindingEdgesQ_cons,
          ext_edgeWindQ_eq_pot_diff hp q a b hq ha
            (hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          ih fun p hp' => hall p (List.mem_cons_of_mem _ hp'), Int.add_comm, i_sub_add_sub]
  cases ring with
  | nil => rfl
  | cons p rest =>
    unfold ringWindingQ ringEdgesQ
    rw [htele p (p :: rest) (hext p (List.mem_cons_self ..)) hext, Int.sub_self]

private theorem ringEdgesAux_append_singleton (first a : PtQ) (l : List PtQ) (hne : l ≠ []) :
    ringEdgesAux first (l ++ [a]) = ringEdgesAux a l ++ [⟨a, first⟩] := by
  induction l with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs =>
      simp only [List.cons_append, ringEdgesAux]
      rw [← List.cons_append, ih (by simp)]

private theorem ringWindingQ_rotate_one (a : PtQ) (rest : List PtQ) (q : PtQ) :
    ringWindingQ (a :: rest) q = ringWindingQ (rest ++ [a]) q := by
  cases rest with
  | nil => rfl
  | cons b bs =>
    unfold ringWindingQ
    have hL : ringEdgesQ (a :: b :: bs) = ⟨a, b⟩ :: ringEdgesAux a (b :: bs) := rfl
    have hR : ringEdgesQ ((b :: bs) ++ [a]) = ringEdgesAux a (b :: bs) ++ [⟨a, b⟩] := by
      change ringEdgesAux b ((b :: bs) ++ [a]) = _
      exact ringEdgesAux_append_singleton b a (b :: bs) (by simp)
    rw [hL, hR, totalWindingEdgesQ_cons, totalWindingEdgesQ_append, totalWindingEdgesQ_cons,
      show totalWindingEdgesQ [] q = 0 from rfl, Int.add_zero, Int.add_comm]

private theorem ringWindingQ_rotate (l1 l2 : List PtQ) (q : PtQ) :
    ringWindingQ (l1 ++ l2) q = ringWindingQ (l2 ++ l1) q := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a rest ih =>
    rw [List.cons_append, ringWindingQ_rotate_one a (rest ++ l2) q,
      List.append_assoc, ih (l2 ++ [a]), List.append_assoc]; rfl

private theorem clipRingHalfPlaneQ_rotate_one (hp : HalfPlaneQ) (a : PtQ) (rest : List PtQ)
    (q : PtQ) :
    ringWindingQ (clipRingHalfPlaneQ hp (a :: rest)) q =
    ringWindingQ (clipRingHalfPlaneQ hp (rest ++ [a])) q := by
  cases rest with
  | nil => rfl
  | cons b bs =>
    unfold clipRingHalfPlaneQ
    have hL : ringEdgesQ (a :: b :: bs) = ⟨a, b⟩ :: ringEdgesAux a (b :: bs) := rfl
    have hR : ringEdgesQ ((b :: bs) ++ [a]) = ringEdgesAux a (b :: bs) ++ [⟨a, b⟩] := by
      change ringEdgesAux b ((b :: bs) ++ [a]) = _
      exact ringEdgesAux_append_singleton b a (b :: bs) (by simp)
    rw [hL, hR, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton]
    exact ringWindingQ_rotate _ _ q

private theorem clipRingHalfPlaneQ_rotate (hp : HalfPlaneQ) (l1 l2 : List PtQ) (q : PtQ) :
    ringWindingQ (clipRingHalfPlaneQ hp (l1 ++ l2)) q =
    ringWindingQ (clipRingHalfPlaneQ hp (l2 ++ l1)) q := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a rest ih =>
    rw [List.cons_append, clipRingHalfPlaneQ_rotate_one hp a (rest ++ l2) q,
      List.append_assoc, ih (l2 ++ [a]), List.append_assoc]; rfl

private theorem clip_openEmit_winding (hp : HalfPlaneQ) (target q : PtQ)
    (htgt : inHalfPlaneQ hp target = true) (hq : strictInHalfPlaneQ hp q) :
    ∀ (rest : List PtQ) (a : PtQ),
      let ws := (ringEdgesAux target (a :: rest)).flatMap fun e => clipEdgeHalfPlaneQ hp e.a e.b
      (inHalfPlaneQ hp a = true →
        (∃ tl, ws = a :: tl) ∧
        totalWindingEdgesQ (ringEdgesAux target (a :: rest)) q =
          totalWindingEdgesQ (ringEdgesAux target ws) q) ∧
      (inHalfPlaneQ hp a = false →
        ∃ m0 tl, ws = m0 :: tl ∧ extHalfPlaneQ hp m0 ∧
          totalWindingEdgesQ (ringEdgesAux target (a :: rest)) q =
            (halfPlanePot hp q m0 - halfPlanePot hp q a) +
              totalWindingEdgesQ (ringEdgesAux target (m0 :: tl)) q) := by
  intro rest
  induction rest with
  | nil =>
    intro a; dsimp only
    simp only [ringEdgesAux, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · have hce : clipEdgeHalfPlaneQ hp a target = [a] := by
        unfold clipEdgeHalfPlaneQ; simp [ha, htgt]
      rw [hce]; exact ⟨⟨[], rfl⟩, rfl⟩
    · have hce : clipEdgeHalfPlaneQ hp a target = [intersectHalfPlaneQ hp a target] := by
        unfold clipEdgeHalfPlaneQ; simp [ha, htgt]
      have hseg := intersectHalfPlaneQ_on_seg hp a target (by rw [ha, htgt]; decide)
      rcases hseg.2.2 with ⟨t, ht0, ht1, hmx, hmy⟩
      let m := intersectHalfPlaneQ hp a target
      rw [hce]
      refine ⟨m, [], rfl, hseg.2.1, ?_⟩
      dsimp only [ringEdgesAux]
      rw [totalWindingEdgesQ_cons, totalWindingEdgesQ_cons,
        show totalWindingEdgesQ [] q = 0 from rfl, Int.add_zero, Int.add_zero,
        rcp_edgeWindQ_split a target m q t ht0 ht1 hmx hmy,
        ext_edgeWindQ_eq_pot_diff hp q a m hq (extHalfPlaneQ_of_in_false ha) hseg.2.1]
  | cons b bs ih =>
    intro a; dsimp only
    simp only [ringEdgesAux, List.flatMap_cons]
    have hrec := ih b; dsimp only at hrec
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · cases hb : inHalfPlaneQ hp b
      · have hce : clipEdgeHalfPlaneQ hp a b = [a, intersectHalfPlaneQ hp a b] := by
          unfold clipEdgeHalfPlaneQ; simp [ha, hb]
        have hseg := intersectHalfPlaneQ_on_seg hp a b (by rw [ha, hb]; decide)
        rcases hseg.2.2 with ⟨t, ht0, ht1, hmx, hmy⟩
        rcases hrec.2 hb with ⟨m0, tl, hwsB, hm0, hwB⟩
        let m := intersectHalfPlaneQ hp a b
        rw [hce, hwsB]; dsimp only [List.cons_append, List.nil_append]
        refine ⟨⟨m :: m0 :: tl, rfl⟩, ?_⟩
        dsimp only [ringEdgesAux]
        rw [totalWindingEdgesQ_cons, totalWindingEdgesQ_cons, totalWindingEdgesQ_cons,
          hwB, rcp_edgeWindQ_split a b m q t ht0 ht1 hmx hmy,
          ext_edgeWindQ_eq_pot_diff hp q m b hq hseg.2.1 (extHalfPlaneQ_of_in_false hb),
          ext_edgeWindQ_eq_pot_diff hp q m m0 hq hseg.2.1 hm0,
          Int.add_assoc, ← Int.add_assoc (halfPlanePot hp q b - halfPlanePot hp q m),
          Int.add_comm (halfPlanePot hp q b - halfPlanePot hp q m), i_sub_add_sub]
      · have hce : clipEdgeHalfPlaneQ hp a b = [a] := by
          unfold clipEdgeHalfPlaneQ; simp [ha, hb]
        rcases hrec.1 hb with ⟨⟨tl, hwsB⟩, hwB⟩
        rw [hce, hwsB]; dsimp only [List.singleton_append]
        refine ⟨⟨b :: tl, rfl⟩, ?_⟩
        dsimp only [ringEdgesAux]
        rw [totalWindingEdgesQ_cons, totalWindingEdgesQ_cons, hwB, hwsB]
    · cases hb : inHalfPlaneQ hp b
      · have hce : clipEdgeHalfPlaneQ hp a b = [] := by
          unfold clipEdgeHalfPlaneQ; simp [ha, hb]
        rcases hrec.2 hb with ⟨m0, tl, hwsB, hm0, hwB⟩
        rw [hce, hwsB, List.nil_append]
        refine ⟨m0, tl, rfl, hm0, ?_⟩
        rw [totalWindingEdgesQ_cons, hwB,
          ext_edgeWindQ_eq_pot_diff hp q a b hq
            (extHalfPlaneQ_of_in_false ha) (extHalfPlaneQ_of_in_false hb),
          ← Int.add_assoc, Int.add_comm (halfPlanePot hp q b - halfPlanePot hp q a), i_sub_add_sub]
      · have hce : clipEdgeHalfPlaneQ hp a b = [intersectHalfPlaneQ hp a b] := by
          unfold clipEdgeHalfPlaneQ; simp [ha, hb]
        have hseg := intersectHalfPlaneQ_on_seg hp a b (by rw [ha, hb]; decide)
        rcases hseg.2.2 with ⟨t, ht0, ht1, hmx, hmy⟩
        rcases hrec.1 hb with ⟨⟨tl, hwsB⟩, hwB⟩
        let m := intersectHalfPlaneQ hp a b
        rw [hce, hwsB]; dsimp only [List.singleton_append]
        refine ⟨m, b :: tl, rfl, hseg.2.1, ?_⟩
        dsimp only [ringEdgesAux]
        rw [totalWindingEdgesQ_cons, totalWindingEdgesQ_cons, hwB, hwsB,
          rcp_edgeWindQ_split a b m q t ht0 ht1 hmx hmy,
          ext_edgeWindQ_eq_pot_diff hp q a m hq (extHalfPlaneQ_of_in_false ha) hseg.2.1,
          Int.add_assoc]

private theorem exists_in_or_all_out (hp : HalfPlaneQ) (ring : List PtQ) :
    (∀ p ∈ ring, inHalfPlaneQ hp p = false) ∨
    ∃ pre v post, ring = pre ++ v :: post ∧ inHalfPlaneQ hp v = true := by
  induction ring with
  | nil => exact Or.inl fun _ h => nomatch h
  | cons a rest ih =>
    cases ha : inHalfPlaneQ hp a
    · rcases ih with hall | ⟨pre, v, post, hEq, hv⟩
      · exact Or.inl fun p hp' =>
          (List.mem_cons.mp hp').elim (fun h => h ▸ ha) (hall p)
      · exact Or.inr ⟨a :: pre, v, post, by rw [hEq]; rfl, hv⟩
    · exact Or.inr ⟨[], a, rest, rfl, ha⟩

/--
  **General Half-Plane Winding Theorem (`clipRingHalfPlaneQ_winding_eq`)**:
  For ANY axis-aligned half-plane `hp`, ANY closed rational polygon `ring`, and ANY `q ∈ ℚ²`:
  1. If `q` lies strictly inside `hp`, clipping preserves the exact winding number:
     `ringWindingQ (clipRingHalfPlaneQ hp ring) q = ringWindingQ ring q`.
  2. If `q` lies strictly outside `hp`, the clipped polygon has exact winding `0`:
     `ringWindingQ (clipRingHalfPlaneQ hp ring) q = 0`.
-/
public theorem clipRingHalfPlaneQ_winding_eq (hp : HalfPlaneQ) (ring : List PtQ) (q : PtQ) :
    (strictInHalfPlaneQ hp q →
      ringWindingQ (clipRingHalfPlaneQ hp ring) q = ringWindingQ ring q) ∧
    (strictOutHalfPlaneQ hp q →
      ringWindingQ (clipRingHalfPlaneQ hp ring) q = 0) := by
  constructor
  · intro hq
    rcases exists_in_or_all_out hp ring with hallOut | ⟨pre, v, post, hEq, hv⟩
    · have hnil : clipRingHalfPlaneQ hp ring = [] := by
        unfold clipRingHalfPlaneQ
        apply List.flatMap_eq_nil_iff.mpr
        intro e he
        have hend := ringEdgesQ_mem_endpoints ring e he
        unfold clipEdgeHalfPlaneQ
        simp [hallOut e.a hend.1, hallOut e.b hend.2]
      rw [hnil, ringWindingQ_zero_of_all_ext hp ring q hq
        (fun p hp' => extHalfPlaneQ_of_in_false (hallOut p hp'))]; rfl
    · subst hEq
      rw [clipRingHalfPlaneQ_rotate hp pre (v :: post) q, ringWindingQ_rotate pre (v :: post) q]
      change ringWindingQ (clipRingHalfPlaneQ hp (v :: (post ++ pre))) q =
        ringWindingQ (v :: (post ++ pre)) q
      have hopen := (clip_openEmit_winding hp v q hv hq (post ++ pre) v).1 hv
      rcases hopen with ⟨⟨tl, hws⟩, hwind⟩
      unfold ringWindingQ
      have hclip : clipRingHalfPlaneQ hp (v :: (post ++ pre)) = v :: tl := hws
      rw [hclip, ringEdgesQ, ringEdgesQ, ← hws, hwind]
  · intro hout
    exact ringWindingQ_zero_of_all_ext (flipHalfPlaneQ hp) (clipRingHalfPlaneQ hp ring) q
      ((strictOut_iff_strictIn_flip hp q).mp hout)
      (fun p hp' => (inHalfPlaneQ_true_iff hp p).mp (clipRingHalfPlaneQ_all_in hp ring p hp'))

/--
  **Headline Theorem 2 (`rectClipPolyQ_winding_inside_eq`)**:
  Exact closed-polygon rectangle clipping correctness for ANY rectangle `r`, ANY closed rational
  polygon `ring : List PtQ`, and ANY test point `q ∈ ℚ²`:
  1. Strictly inside `r`: `ringWindingQ (rectClipPolyQ r ring) q = ringWindingQ ring q`.
  2. Strictly outside `r`: `ringWindingQ (rectClipPolyQ r ring) q = 0`.
-/
public theorem rectClipPolyQ_winding_inside_eq (r : Rect64) (ring : List PtQ) (q : PtQ) :
    (rectContainsPtStrictQ r q →
      ringWindingQ (rectClipPolyQ r ring) q = ringWindingQ ring q) ∧
    (rectOutsideStrictQ r q →
      ringWindingQ (rectClipPolyQ r ring) q = 0) := by
  constructor
  · intro ⟨hL, hR, hT, hB⟩
    unfold rectClipPolyQ
    rw [(clipRingHalfPlaneQ_winding_eq (.leY (r.bottom : Rat)) _ q).1 hB,
      (clipRingHalfPlaneQ_winding_eq (.geY (r.top : Rat)) _ q).1 hT,
      (clipRingHalfPlaneQ_winding_eq (.leX (r.right : Rat)) _ q).1 hR,
      (clipRingHalfPlaneQ_winding_eq (.geX (r.left : Rat)) _ q).1 hL]
  · intro hout
    have hall := rectClipPolyQ_all_inside r ring
    rcases hout with hL | hR | hT | hB
    · exact ringWindingQ_zero_of_all_ext (.leX (r.left : Rat)) _ q hL (fun p hp => (hall p hp).1)
    · exact ringWindingQ_zero_of_all_ext (.geX (r.right : Rat)) _ q hR (fun p hp => (hall p hp).2.1)
    · exact ringWindingQ_zero_of_all_ext (.leY (r.top : Rat)) _ q hT (fun p hp => (hall p hp).2.2.1)
    · exact ringWindingQ_zero_of_all_ext (.geY (r.bottom : Rat)) _ q hB
        (fun p hp => (hall p hp).2.2.2)

/-! ## 3. Faithful `RectClip64` Corner-Walk, `AddCorner`, and Projection Theorems -/

private theorem cornerPt_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (loc : RectLocation) :
    rectOnBoundaryPt64 r (cornerPt r loc) ∧ r.containsPtClosed (cornerPt r loc) = true := by
  have hlr := Int.le_of_lt hvalid.1
  have htb := Int.le_of_lt hvalid.2
  have hcl : ∀ (p : Point64), r.left ≤ p.x → p.x ≤ r.right → r.top ≤ p.y → p.y ≤ r.bottom →
      r.containsPtClosed p = true := fun p h1 h2 h3 h4 => by
    unfold Rect64.containsPtClosed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  cases loc with
  | left =>
    have hc := hcl ⟨r.left, r.top, 0⟩ (Int.le_refl _) hlr (Int.le_refl _) htb
    exact ⟨⟨hc, Or.inl rfl⟩, hc⟩
  | top =>
    have hc := hcl ⟨r.right, r.top, 0⟩ hlr (Int.le_refl _) (Int.le_refl _) htb
    exact ⟨⟨hc, Or.inr (Or.inl rfl)⟩, hc⟩
  | right =>
    have hc := hcl ⟨r.right, r.bottom, 0⟩ hlr (Int.le_refl _) htb (Int.le_refl _)
    exact ⟨⟨hc, Or.inr (Or.inl rfl)⟩, hc⟩
  | bottom =>
    have hc := hcl ⟨r.left, r.bottom, 0⟩ (Int.le_refl _) hlr htb (Int.le_refl _)
    exact ⟨⟨hc, Or.inl rfl⟩, hc⟩
  | inside =>
    have hc := hcl ⟨r.left, r.top, 0⟩ (Int.le_refl _) hlr (Int.le_refl _) htb
    exact ⟨⟨hc, Or.inl rfl⟩, hc⟩

private theorem addCornerStep_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (loc : RectLocation) (cw : Bool) :
    rectOnBoundaryPt64 r (addCornerStep r loc cw).1 ∧
    r.containsPtClosed (addCornerStep r loc cw).1 = true := by
  unfold addCornerStep
  cases cw <;> dsimp only
  · exact cornerPt_on_boundary r hvalid (getAdjacentLoc loc false)
  · exact cornerPt_on_boundary r hvalid loc

private theorem walkCornersAux_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (target : RectLocation) (cw : Bool) :
    ∀ (fuel : Nat) (loc : RectLocation) (pt : Point64),
      pt ∈ walkCornersAux r target cw fuel loc →
      rectOnBoundaryPt64 r pt ∧ r.containsPtClosed pt = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro loc pt hmem
    unfold walkCornersAux at hmem
    by_cases hstop : (loc == target || loc == .inside) = true
    · rw [ite_eq_left hstop] at hmem; cases hmem
    · rw [ite_eq_right hstop] at hmem
      dsimp only at hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact addCornerStep_on_boundary r hvalid loc cw
      · exact ih (addCornerStep r loc cw).2 pt htl

private theorem walkPerimeterLocs_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (cw : Bool) (locs : List RectLocation) :
    ∀ pt ∈ walkPerimeterLocs r cw locs,
      rectOnBoundaryPt64 r pt ∧ r.containsPtClosed pt = true := by
  induction locs with
  | nil => exact fun _ h => nomatch h
  | cons a rest ih =>
    cases rest with
    | nil => exact fun _ h => nomatch h
    | cons b bs =>
      intro pt hmem
      unfold walkPerimeterLocs at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact walkCornersAux_on_boundary r hvalid b cw 4 a pt h1
      · exact ih pt h2

private theorem clampRat_spec (v lo hi : Rat) (hle : lo ≤ hi) :
    (lo ≤ clampRat v lo hi ∧ clampRat v lo hi ≤ hi) ∧
    (lo ≤ v → v ≤ hi → clampRat v lo hi = v) ∧
    (v < lo → clampRat v lo hi = lo) ∧
    (hi < v → clampRat v lo hi = hi) := by
  unfold clampRat
  refine ⟨?_, fun h1 h2 => ?_, fun h1 => ite_eq_left h1, fun h1 => ?_⟩
  · by_cases h1 : v < lo
    · rw [ite_eq_left h1]; exact ⟨Rat.le_refl, hle⟩
    · rw [ite_eq_right h1]
      by_cases h2 : hi < v
      · rw [ite_eq_left h2]; exact ⟨hle, Rat.le_refl⟩
      · rw [ite_eq_right h2]; exact ⟨Rat.not_lt.mp h1, Rat.not_lt.mp h2⟩
  · rw [ite_eq_right (Rat.not_lt.mpr h1), ite_eq_right (Rat.not_lt.mpr h2)]
  · rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt (rat_lt_of_le_of_lt hle h1))), ite_eq_left h1]

private theorem rectClipCornerProj_spec (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (p : PtQ) :
    rectContainsPtClosedQ r (rectClipCornerProj r p) ∧
    (rectContainsPtClosedQ r p → rectClipCornerProj r p = p) ∧
    (rectOutsideStrictQ r p → rectOnBoundaryQ r (rectClipCornerProj r p)) := by
  have hlr : (r.left : Rat) ≤ (r.right : Rat) := rat_intCast_le (Int.le_of_lt hvalid.1)
  have htb : (r.top : Rat) ≤ (r.bottom : Rat) := rat_intCast_le (Int.le_of_lt hvalid.2)
  have hx := clampRat_spec p.x (r.left : Rat) (r.right : Rat) hlr
  have hy := clampRat_spec p.y (r.top : Rat) (r.bottom : Rat) htb
  have hin : rectContainsPtClosedQ r (rectClipCornerProj r p) :=
    ⟨hx.1.1, hx.1.2, hy.1.1, hy.1.2⟩
  refine ⟨hin, fun hp => ?_, fun hout => ⟨hin, ?_⟩⟩
  · unfold rectClipCornerProj
    cases p; dsimp only at hp hx hy ⊢
    rw [hx.2.1 hp.1 hp.2.1, hy.2.1 hp.2.2.1 hp.2.2.2]
  · rcases hout with hL | hR | hT | hB
    · exact Or.inl (hx.2.2.1 hL)
    · exact Or.inr (Or.inl (hx.2.2.2 hR))
    · exact Or.inr (Or.inr (Or.inl (hy.2.2.1 hT)))
    · exact Or.inr (Or.inr (Or.inr (hy.2.2.2 hB)))

private theorem xAtYQ_vert_eq (x y1 y2 y : Rat) :
    xAtYQ ⟨x, y1⟩ ⟨x, y2⟩ y = x := by
  unfold xAtYQ; dsimp only
  rw [Rat.sub_self, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.add_zero]

private theorem clip_corner_x_then_y (hpX hpY : HalfPlaneQ) (xEdge yEdge : Rat)
    (a c b : PtQ)
    (hxEq : ∀ u v, intersectHalfPlaneQ hpX u v = ⟨xEdge, yAtXQ u v xEdge⟩)
    (hyEq : ∀ u v, intersectHalfPlaneQ hpY u v = ⟨xAtYQ u v yEdge, yEdge⟩)
    (hyDep : ∀ p1 p2 : PtQ, p1.y = p2.y → inHalfPlaneQ hpY p1 = inHalfPlaneQ hpY p2)
    (haX : inHalfPlaneQ hpX a = true) (hcX : inHalfPlaneQ hpX c = false)
    (hbX : inHalfPlaneQ hpX b = true)
    (haY : inHalfPlaneQ hpY a = true) (hbY : inHalfPlaneQ hpY b = true) :
    let m1 : PtQ := ⟨xEdge, yAtXQ a c xEdge⟩
    let m2 : PtQ := ⟨xEdge, yAtXQ c b xEdge⟩
    clipRingHalfPlaneQ hpX [a, c, b] = [a, m1, m2, b] ∧
    (inHalfPlaneQ hpY m1 = true → inHalfPlaneQ hpY m2 = false →
      clipRingHalfPlaneQ hpY [a, m1, m2, b] =
        [a, m1, ⟨xEdge, yEdge⟩, ⟨xAtYQ c b yEdge, yEdge⟩, b]) ∧
    (inHalfPlaneQ hpY m1 = false → inHalfPlaneQ hpY m2 = true →
      clipRingHalfPlaneQ hpY [a, m1, m2, b] =
        [a, ⟨xAtYQ a c yEdge, yEdge⟩, ⟨xEdge, yEdge⟩, m2, b]) := by
  dsimp only
  have hxStep : clipRingHalfPlaneQ hpX [a, c, b] =
      [a, ⟨xEdge, yAtXQ a c xEdge⟩, ⟨xEdge, yAtXQ c b xEdge⟩, b] := by
    have he : ringEdgesQ [a, c, b] = [⟨a, c⟩, ⟨c, b⟩, ⟨b, a⟩] := rfl
    unfold clipRingHalfPlaneQ; rw [he]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, clipEdgeHalfPlaneQ,
      haX, hcX, hbX, hxEq, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
  refine ⟨hxStep, fun hm1 hm2 => ?_, fun hm1 hm2 => ?_⟩
  · have hseg := (intersectHalfPlaneQ_on_seg hpX c b (by rw [hcX, hbX]; decide)).2.2
    rw [hxEq c b] at hseg
    rcases hseg with ⟨t, _, _, hmx, hmy⟩
    have hne : yAtXQ c b xEdge ≠ b.y := fun heq => by
      have h1 := hyDep ⟨xEdge, yAtXQ c b xEdge⟩ b heq
      rw [hm2, hbY] at h1; cases h1
    have hcb : xAtYQ ⟨xEdge, yAtXQ c b xEdge⟩ b yEdge = xAtYQ c b yEdge :=
      (rcp_lerp_xAtYQ c b ⟨xEdge, yAtXQ c b xEdge⟩ t hmx hmy yEdge).2 hne
    let m1 : PtQ := ⟨xEdge, yAtXQ a c xEdge⟩
    let m2 : PtQ := ⟨xEdge, yAtXQ c b xEdge⟩
    have he : ringEdgesQ [a, m1, m2, b] = [⟨a, m1⟩, ⟨m1, m2⟩, ⟨m2, b⟩, ⟨b, a⟩] := rfl
    unfold clipRingHalfPlaneQ; rw [he]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, clipEdgeHalfPlaneQ,
      haY, hm1, hm2, hbY, m1, m2, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, hyEq, xAtYQ_vert_eq, hcb, List.cons_append, List.nil_append]
  · have hseg := (intersectHalfPlaneQ_on_seg hpX a c (by rw [haX, hcX]; decide)).2.2
    rw [hxEq a c] at hseg
    rcases hseg with ⟨t, _, _, hmx, hmy⟩
    have hne : a.y ≠ yAtXQ a c xEdge := fun heq => by
      have h1 := hyDep a ⟨xEdge, yAtXQ a c xEdge⟩ heq
      rw [haY, hm1] at h1; cases h1
    have hac : xAtYQ a ⟨xEdge, yAtXQ a c xEdge⟩ yEdge = xAtYQ a c yEdge :=
      (rcp_lerp_xAtYQ a c ⟨xEdge, yAtXQ a c xEdge⟩ t hmx hmy yEdge).1 hne
    let m1 : PtQ := ⟨xEdge, yAtXQ a c xEdge⟩
    let m2 : PtQ := ⟨xEdge, yAtXQ c b xEdge⟩
    have he : ringEdgesQ [a, m1, m2, b] = [⟨a, m1⟩, ⟨m1, m2⟩, ⟨m2, b⟩, ⟨b, a⟩] := rfl
    unfold clipRingHalfPlaneQ; rw [he]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, clipEdgeHalfPlaneQ,
      haY, hm1, hm2, hbY, m1, m2, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, hyEq, xAtYQ_vert_eq, hac, List.cons_append, List.nil_append]

private theorem rcp_rectClipPolyQ_corner_aux (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (useLeft useTop : Bool) (a c b : PtQ)
    (ha : rectContainsPtClosedQ r a) (hb : rectContainsPtClosedQ r b)
    (hcX : if useLeft then c.x < (r.left : Rat) else (r.right : Rat) < c.x)
    (hcY : if useTop then c.y < (r.top : Rat) else (r.bottom : Rat) < c.y) :
    let hpY : HalfPlaneQ := if useTop then .geY (r.top : Rat) else .leY (r.bottom : Rat)
    let xEdge : Rat := if useLeft then (r.left : Rat) else (r.right : Rat)
    let yEdge : Rat := if useTop then (r.top : Rat) else (r.bottom : Rat)
    let m1 : PtQ := ⟨xEdge, yAtXQ a c xEdge⟩
    let m2 : PtQ := ⟨xEdge, yAtXQ c b xEdge⟩
    (inHalfPlaneQ hpY m1 = true → inHalfPlaneQ hpY m2 = false →
      rectClipPolyQ r [a, c, b] = [a, m1, ⟨xEdge, yEdge⟩, ⟨xAtYQ c b yEdge, yEdge⟩, b]) ∧
    (inHalfPlaneQ hpY m1 = false → inHalfPlaneQ hpY m2 = true →
      rectClipPolyQ r [a, c, b] = [a, ⟨xAtYQ a c yEdge, yEdge⟩, ⟨xEdge, yEdge⟩, m2, b]) := by
  have hlr : (r.left : Rat) < (r.right : Rat) := rat_intCast_lt hvalid.1
  have htb : (r.top : Rat) < (r.bottom : Rat) := rat_intCast_lt hvalid.2
  have hlrLe := Rat.le_of_lt hlr
  let hpX : HalfPlaneQ := if useLeft then .geX (r.left : Rat) else .leX (r.right : Rat)
  let hpY : HalfPlaneQ := if useTop then .geY (r.top : Rat) else .leY (r.bottom : Rat)
  let xEdge : Rat := if useLeft then (r.left : Rat) else (r.right : Rat)
  let yEdge : Rat := if useTop then (r.top : Rat) else (r.bottom : Rat)
  have hxEq : ∀ u v, intersectHalfPlaneQ hpX u v = ⟨xEdge, yAtXQ u v xEdge⟩ := by
    intro u v; cases useLeft <;> rfl
  have hyEq : ∀ u v, intersectHalfPlaneQ hpY u v = ⟨xAtYQ u v yEdge, yEdge⟩ := by
    intro u v; cases useTop <;> rfl
  have hyDep : ∀ p1 p2 : PtQ, p1.y = p2.y → inHalfPlaneQ hpY p1 = inHalfPlaneQ hpY p2 := by
    intro p1 p2 hy; cases useTop <;> simp [hpY, inHalfPlaneQ, hy]
  have haX : inHalfPlaneQ hpX a = true := by
    cases useLeft <;> dsimp only [hpX]
    · exact decide_eq_true ha.2.1
    · exact decide_eq_true ha.1
  have hcX_f : inHalfPlaneQ hpX c = false := by
    cases useLeft <;> dsimp only [hpX] at hcX ⊢
    · exact decide_eq_false (Rat.not_le.mpr hcX)
    · exact decide_eq_false (Rat.not_le.mpr hcX)
  have hbX : inHalfPlaneQ hpX b = true := by
    cases useLeft <;> dsimp only [hpX]
    · exact decide_eq_true hb.2.1
    · exact decide_eq_true hb.1
  have haY : inHalfPlaneQ hpY a = true := by
    cases useTop <;> dsimp only [hpY]
    · exact decide_eq_true ha.2.2.2
    · exact decide_eq_true ha.2.2.1
  have hbY : inHalfPlaneQ hpY b = true := by
    cases useTop <;> dsimp only [hpY]
    · exact decide_eq_true hb.2.2.2
    · exact decide_eq_true hb.2.2.1
  have hxy := clip_corner_x_then_y hpX hpY xEdge yEdge a c b hxEq hyEq hyDep
    haX hcX_f hbX haY hbY
  dsimp only at hxy
  have hXBoth : clipRingHalfPlaneQ (.leX (r.right : Rat))
      (clipRingHalfPlaneQ (.geX (r.left : Rat)) [a, c, b]) =
      [a, ⟨xEdge, yAtXQ a c xEdge⟩, ⟨xEdge, yAtXQ c b xEdge⟩, b] := by
    cases useLeft
    · simp only [hpX, xEdge, Bool.false_eq_true, ↓reduceIte] at hcX hxy ⊢
      have hallL : ∀ p ∈ ([a, c, b] : List PtQ), inHalfPlaneQ (.geX (r.left : Rat)) p = true := by
        intro p hp'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl
        · exact decide_eq_true ha.1
        · exact decide_eq_true (Rat.le_of_lt (rat_lt_trans hlr hcX))
        · exact decide_eq_true hb.1
      rw [clipRingHalfPlaneQ_fixed_of_all_in _ _ hallL, hxy.1]
    · simp only [hpX, xEdge, ↓reduceIte] at hcX hxy ⊢
      rw [hxy.1]
      apply clipRingHalfPlaneQ_fixed_of_all_in
      intro p hp'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact decide_eq_true ha.2.1
      · exact decide_eq_true hlrLe
      · exact decide_eq_true hlrLe
      · exact decide_eq_true hb.2.1
  have hYBoth : ∀ (w : List PtQ),
      clipRingHalfPlaneQ hpY [a, ⟨xEdge, yAtXQ a c xEdge⟩, ⟨xEdge, yAtXQ c b xEdge⟩, b] = w →
      clipRingHalfPlaneQ (.leY (r.bottom : Rat))
        (clipRingHalfPlaneQ (.geY (r.top : Rat))
          [a, ⟨xEdge, yAtXQ a c xEdge⟩, ⟨xEdge, yAtXQ c b xEdge⟩, b]) = w := by
    intro w hw
    cases useTop
    · simp only [hpY, Bool.false_eq_true, ↓reduceIte] at hcY hw ⊢
      have hallT3 : ∀ p ∈ ([a, c, b] : List PtQ), inHalfPlaneQ (.geY (r.top : Rat)) p = true := by
        intro p hp'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl
        · exact decide_eq_true ha.2.2.1
        · exact decide_eq_true (Rat.le_of_lt (rat_lt_trans htb hcY))
        · exact decide_eq_true hb.2.2.1
      have hallT4 := clipRingHalfPlaneQ_preserves hpX (.geY (r.top : Rat)) [a, c, b] hallT3
      rw [hxy.1] at hallT4
      rw [clipRingHalfPlaneQ_fixed_of_all_in _ _ hallT4, hw]
    · simp only [hpY, ↓reduceIte] at hcY hw ⊢
      have hallB3 : ∀ p ∈ ([a, c, b] : List PtQ),
          inHalfPlaneQ (.leY (r.bottom : Rat)) p = true := by
        intro p hp'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl
        · exact decide_eq_true ha.2.2.2
        · exact decide_eq_true (Rat.le_of_lt (rat_lt_trans hcY htb))
        · exact decide_eq_true hb.2.2.2
      have hallB4 := clipRingHalfPlaneQ_preserves hpX (.leY (r.bottom : Rat)) [a, c, b] hallB3
      rw [hxy.1] at hallB4
      have hallBw := clipRingHalfPlaneQ_preserves (.geY (r.top : Rat)) (.leY (r.bottom : Rat))
        _ hallB4
      rw [hw] at hallBw ⊢
      exact clipRingHalfPlaneQ_fixed_of_all_in _ _ hallBw
  refine ⟨fun hm1 hm2 => ?_, fun hm1 hm2 => ?_⟩
  · unfold rectClipPolyQ; dsimp only; rw [hXBoth]
    exact hYBoth _ (hxy.2.1 hm1 hm2)
  · unfold rectClipPolyQ; dsimp only; rw [hXBoth]
    exact hYBoth _ (hxy.2.2 hm1 hm2)

/--
  **Adjacent-Corner Exact Agreement Theorem (`rectClipPolyQ_adjacent_corner_eq`)**:
  Across ALL 8 adjacent outside-sector transitions (`left↔top`, `top↔right`, `right↔bottom`,
  `bottom↔left`), when an excursion `[a, c, b]` exits `r` across one side into the adjacent
  exterior corner quadrant and re-enters the neighboring side, `rectClipPolyQ r [a, c, b]`
  emits the EXACT corner vertex `pt64ToPtQ (addCornerLoc r prev curr) = rectClipCornerProj r c`
  between the exit and entry crossings.
-/
public theorem rectClipPolyQ_adjacent_corner_eq (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (a c b : PtQ)
    (ha : rectContainsPtClosedQ r a) (hb : rectContainsPtClosedQ r b) :
    (c.x < (r.left : Rat) → c.y < (r.top : Rat) →
      ((r.top : Rat) ≤ yAtXQ a c (r.left : Rat) → yAtXQ c b (r.left : Rat) < (r.top : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨(r.left : Rat), yAtXQ a c (r.left : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .left .top),
           ⟨xAtYQ c b (r.top : Rat), (r.top : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .left .top) = rectClipCornerProj r c) ∧
      (yAtXQ a c (r.left : Rat) < (r.top : Rat) → (r.top : Rat) ≤ yAtXQ c b (r.left : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨xAtYQ a c (r.top : Rat), (r.top : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .top .left),
           ⟨(r.left : Rat), yAtXQ c b (r.left : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .top .left) = rectClipCornerProj r c)) ∧
    ((r.right : Rat) < c.x → c.y < (r.top : Rat) →
      (yAtXQ a c (r.right : Rat) < (r.top : Rat) → (r.top : Rat) ≤ yAtXQ c b (r.right : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨xAtYQ a c (r.top : Rat), (r.top : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .top .right),
           ⟨(r.right : Rat), yAtXQ c b (r.right : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .top .right) = rectClipCornerProj r c) ∧
      ((r.top : Rat) ≤ yAtXQ a c (r.right : Rat) → yAtXQ c b (r.right : Rat) < (r.top : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨(r.right : Rat), yAtXQ a c (r.right : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .right .top),
           ⟨xAtYQ c b (r.top : Rat), (r.top : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .right .top) = rectClipCornerProj r c)) ∧
    ((r.right : Rat) < c.x → (r.bottom : Rat) < c.y →
      (yAtXQ a c (r.right : Rat) ≤ (r.bottom : Rat) →
       (r.bottom : Rat) < yAtXQ c b (r.right : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨(r.right : Rat), yAtXQ a c (r.right : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .right .bottom),
           ⟨xAtYQ c b (r.bottom : Rat), (r.bottom : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .right .bottom) = rectClipCornerProj r c) ∧
      ((r.bottom : Rat) < yAtXQ a c (r.right : Rat) →
       yAtXQ c b (r.right : Rat) ≤ (r.bottom : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨xAtYQ a c (r.bottom : Rat), (r.bottom : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .bottom .right),
           ⟨(r.right : Rat), yAtXQ c b (r.right : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .bottom .right) = rectClipCornerProj r c)) ∧
    (c.x < (r.left : Rat) → (r.bottom : Rat) < c.y →
      ((r.bottom : Rat) < yAtXQ a c (r.left : Rat) →
       yAtXQ c b (r.left : Rat) ≤ (r.bottom : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨xAtYQ a c (r.bottom : Rat), (r.bottom : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .bottom .left),
           ⟨(r.left : Rat), yAtXQ c b (r.left : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .bottom .left) = rectClipCornerProj r c) ∧
      (yAtXQ a c (r.left : Rat) ≤ (r.bottom : Rat) →
       (r.bottom : Rat) < yAtXQ c b (r.left : Rat) →
        rectClipPolyQ r [a, c, b] =
          [a, ⟨(r.left : Rat), yAtXQ a c (r.left : Rat)⟩,
           pt64ToPtQ (addCornerLoc r .left .bottom),
           ⟨xAtYQ c b (r.bottom : Rat), (r.bottom : Rat)⟩, b] ∧
        pt64ToPtQ (addCornerLoc r .left .bottom) = rectClipCornerProj r c)) := by
  have hlrLe := rat_intCast_le (Int.le_of_lt hvalid.1)
  have htbLe := rat_intCast_le (Int.le_of_lt hvalid.2)
  have hxSpec := clampRat_spec c.x (r.left : Rat) (r.right : Rat) hlrLe
  have hySpec := clampRat_spec c.y (r.top : Rat) (r.bottom : Rat) htbLe
  refine ⟨fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_⟩
  · have h := rcp_rectClipPolyQ_corner_aux r hvalid true true a c b ha hb hx hy
    have hp : rectClipCornerProj r c = ⟨(r.left : Rat), (r.top : Rat)⟩ := by
      unfold rectClipCornerProj; rw [hxSpec.2.2.1 hx, hySpec.2.2.1 hy]
    exact ⟨fun h1 h2 => ⟨h.1 (decide_eq_true h1) (decide_eq_false (Rat.not_le.mpr h2)), hp.symm⟩,
      fun h1 h2 => ⟨h.2 (decide_eq_false (Rat.not_le.mpr h1)) (decide_eq_true h2), hp.symm⟩⟩
  · have h := rcp_rectClipPolyQ_corner_aux r hvalid false true a c b ha hb hx hy
    have hp : rectClipCornerProj r c = ⟨(r.right : Rat), (r.top : Rat)⟩ := by
      unfold rectClipCornerProj; rw [hxSpec.2.2.2 hx, hySpec.2.2.1 hy]
    exact ⟨fun h1 h2 => ⟨h.2 (decide_eq_false (Rat.not_le.mpr h1)) (decide_eq_true h2), hp.symm⟩,
      fun h1 h2 => ⟨h.1 (decide_eq_true h1) (decide_eq_false (Rat.not_le.mpr h2)), hp.symm⟩⟩
  · have h := rcp_rectClipPolyQ_corner_aux r hvalid false false a c b ha hb hx hy
    have hp : rectClipCornerProj r c = ⟨(r.right : Rat), (r.bottom : Rat)⟩ := by
      unfold rectClipCornerProj; rw [hxSpec.2.2.2 hx, hySpec.2.2.2 hy]
    exact ⟨fun h1 h2 => ⟨h.1 (decide_eq_true h1) (decide_eq_false (Rat.not_le.mpr h2)), hp.symm⟩,
      fun h1 h2 => ⟨h.2 (decide_eq_false (Rat.not_le.mpr h1)) (decide_eq_true h2), hp.symm⟩⟩
  · have h := rcp_rectClipPolyQ_corner_aux r hvalid true false a c b ha hb hx hy
    have hp : rectClipCornerProj r c = ⟨(r.left : Rat), (r.bottom : Rat)⟩ := by
      unfold rectClipCornerProj; rw [hxSpec.2.2.1 hx, hySpec.2.2.2 hy]
    exact ⟨fun h1 h2 => ⟨h.2 (decide_eq_false (Rat.not_le.mpr h1)) (decide_eq_true h2), hp.symm⟩,
      fun h1 h2 => ⟨h.1 (decide_eq_true h1) (decide_eq_false (Rat.not_le.mpr h2)), hp.symm⟩⟩

/--
  **Headline Theorem 4 (`addCornerLoc_on_rect_boundary_and_winding`)**:
  Comprehensive correctness theorem for C++ `RectClip64::AddCorner` (`addCornerLoc`),
  `walkCorners`, `walkPerimeterLocs`, and `rectClipCornerProj` on any valid rectangle `r`:
  1. Across ALL `(prev, curr)` pairs (all 16 exterior pairs and `.inside`), `addCornerLoc r prev
     curr` is an exact corner of `r` lying on `∂r` and satisfying `r.containsPtClosed = true`.
  2. Every corner emitted by `walkCorners` and `walkPerimeterLocs` lies on `∂r` and inside `r`.
  3. `rectClipCornerProj r` projects all of `ℚ²` into closed `r`, fixes `r`, and maps strict
     exterior points onto `∂r`.
  4. Adjacent corner transitions match `rectClipPolyQ` verbatim (inserting the exact `addCornerLoc`
     vertex) and preserve exact winding inside `r` while zeroing winding outside `r`.
-/
public theorem addCornerLoc_on_rect_boundary_and_winding (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) :
    (∀ prev curr : RectLocation,
      rectOnBoundaryPt64 r (addCornerLoc r prev curr) ∧
      r.containsPtClosed (addCornerLoc r prev curr) = true) ∧
    (∀ prev curr : RectLocation, ∀ cw : Bool, ∀ pt ∈ walkCorners r prev curr cw,
      rectOnBoundaryPt64 r pt ∧ r.containsPtClosed pt = true) ∧
    (∀ cw : Bool, ∀ locs : List RectLocation, ∀ pt ∈ walkPerimeterLocs r cw locs,
      rectOnBoundaryPt64 r pt ∧ r.containsPtClosed pt = true) ∧
    (∀ p : PtQ,
      rectContainsPtClosedQ r (rectClipCornerProj r p) ∧
      (rectContainsPtClosedQ r p → rectClipCornerProj r p = p) ∧
      (rectOutsideStrictQ r p → rectOnBoundaryQ r (rectClipCornerProj r p))) ∧
    (∀ (a c b : PtQ), rectContainsPtClosedQ r a → rectContainsPtClosedQ r b →
      (c.x < (r.left : Rat) → c.y < (r.top : Rat) →
        (r.top : Rat) ≤ yAtXQ a c (r.left : Rat) → yAtXQ c b (r.left : Rat) < (r.top : Rat) →
        let out := [a, ⟨(r.left : Rat), yAtXQ a c (r.left : Rat)⟩,
          pt64ToPtQ (addCornerLoc r .left .top), ⟨xAtYQ c b (r.top : Rat), (r.top : Rat)⟩, b]
        rectClipPolyQ r [a, c, b] = out ∧
        (∀ q : PtQ, rectContainsPtStrictQ r q → ringWindingQ out q = ringWindingQ [a, c, b] q) ∧
        (∀ q : PtQ, rectOutsideStrictQ r q → ringWindingQ out q = 0))) := by
  refine ⟨fun prev curr => ?_,
    fun prev curr cw pt hpt => walkCornersAux_on_boundary r hvalid curr cw 4 prev pt hpt,
    fun cw locs => walkPerimeterLocs_on_boundary r hvalid cw locs,
    fun p => rectClipCornerProj_spec r hvalid p,
    fun a c b ha hb hx hy h1 h2 => ?_⟩
  · unfold addCornerLoc
    cases headingClockwise prev curr
    · exact cornerPt_on_boundary r hvalid curr
    · exact cornerPt_on_boundary r hvalid prev
  · have hEq := ((rectClipPolyQ_adjacent_corner_eq r hvalid a c b ha hb).1 hx hy).1 h1 h2
    refine ⟨hEq.1, fun q hq => ?_, fun q hq => ?_⟩
    · rw [← hEq.1]; exact (rectClipPolyQ_winding_inside_eq r [a, c, b] q).1 hq
    · rw [← hEq.1]; exact (rectClipPolyQ_winding_inside_eq r [a, c, b] q).2 hq

end LeanQbe.T.Examples.Clipper2.Proofs
