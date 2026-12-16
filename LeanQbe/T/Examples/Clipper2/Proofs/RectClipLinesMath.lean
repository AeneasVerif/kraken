/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.RectClipMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipLinesMath: Machine-checked Track A closest-crossing,
  end-to-end `RectClipLines64`, and legacy Fix R1 (Issues #1095 & #1084) proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.RectClip` (complementing `RectClipMath`).
  Proves:
  1. `getRectIntersectionExact_closest`: closest boundary crossing (`crossingParamQ` minimum
     across all 4 rectangle edges) with `0` normal error and `≤ 1/2` tangential error.
  2. `rectClipLines64_all_inside_and_bounded`: end-to-end `RectClipLines64::ExecuteInternal` +
     `GetPath` emits only polylines with `size ≥ 2` and every vertex inside the closed rectangle.
  3. `getSegmentIntersection_on_axis_edge` & `getSegmentIntersection_complete_axis_edge`:
     Fix R1 exact boundary clamping and strict-crossing completeness on axis edges.
  4. `getRectIntersection_on_boundary` & `issue1095_rectclip_exact_boundary`: global legacy
     rectangle containment and concrete Issue #1095 regression verification.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local `Int`/`Rat`/`Bool` Helpers -/

private theorem rl_i_sub_ne {a b : Int} (h : a ≠ b) : a - b ≠ 0 :=
  fun hz => h (Int.eq_of_sub_eq_zero hz)
private theorem rl_i_min_eq_l {a b : Int} (h : a ≤ b) : min a b = a := ite_eq_left h
private theorem rl_i_min_eq_r {a b : Int} (h : b ≤ a) : min a b = b := by
  change (if a ≤ b then a else b) = b
  exact if h1 : a ≤ b then ite_eq_left h1 ▸ Int.le_antisymm h1 h else ite_eq_right h1
private theorem rl_i_max_eq_r {a b : Int} (h : a ≤ b) : max a b = b := ite_eq_left h
private theorem rl_i_max_eq_l {a b : Int} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  exact if h1 : a ≤ b then ite_eq_left h1 ▸ Int.le_antisymm h h1 else ite_eq_right h1
private theorem rl_i_min_le_max (a b : Int) : min a b ≤ max a b :=
  Int.le_trans (i_min_le_l a b) (i_le_max_l a b)
private theorem rl_i_neg_sub_neg (a b : Int) : (-a) - (-b) = -(a - b) := by
  rw [Int.sub_eq_add_neg, Int.neg_neg, Int.add_comm, ← Int.sub_eq_add_neg, Int.neg_sub]
private theorem rl_rat_ne_zero {n : Int} (h : n ≠ 0) : (n : Rat) ≠ 0 :=
  fun heq => h (Rat.intCast_inj.mp (by rw [heq]; rfl))
private theorem rl_rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rl_rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
private theorem rl_rat_add_sub_cancel_l (a b : Rat) : a + (b - a) = b := by
  rw [Rat.add_comm, Rat.sub_add_cancel]
private theorem rl_rat_zero_div_one : (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) := by
  rw [Rat.div_def, Rat.intCast_zero, Rat.zero_mul]
private theorem rl_rat_one_div_one : (1 : Rat) = ((1 : Int) : Rat) / ((1 : Int) : Rat) := by
  rw [Rat.div_def, Rat.intCast_one, Rat.mul_inv_cancel _ (by decide)]

private theorem rl_rat_div_nonneg_of_bounds {a b : Int}
    (h : (0 ≤ a ∧ a ≤ b ∧ 0 < b) ∨ (b ≤ a ∧ a ≤ 0 ∧ b < 0)) :
    (0 : Rat) ≤ (a : Rat) / (b : Rat) ∧ (a : Rat) / (b : Rat) ≤ 1 := by
  rcases h with ⟨h1a, h2a, hb⟩ | ⟨h1a, h2a, hb⟩
  · rw [rl_rat_zero_div_one, rl_rat_one_div_one, rc_rat_le_iff_int (by decide) hb,
      rc_rat_le_iff_int hb (by decide), Int.zero_mul, Int.mul_one, Int.one_mul]
    exact ⟨h1a, h2a⟩
  · have hneg : (a : Rat) / (b : Rat) = ((-a : Int) : Rat) / ((-b : Int) : Rat) := by
      have h2 := rc_rat_div_cancel_mul_left (a := a) (b := b) (c := -1) (by decide)
      rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one] at h2; exact h2.symm
    have hbp : 0 < -b := Int.neg_pos_of_neg hb
    rw [hneg, rl_rat_zero_div_one, rl_rat_one_div_one, rc_rat_le_iff_int (by decide) hbp,
      rc_rat_le_iff_int hbp (by decide), Int.zero_mul, Int.mul_one, Int.one_mul]
    exact ⟨Int.neg_nonneg_of_nonpos h2a, Int.neg_le_neg h1a⟩

private theorem rl_sub_bounds_of_between {u1 u2 e : Int}
    (hne : u1 ≠ u2) (h1 : min u1 u2 ≤ e) (h2 : e ≤ max u1 u2) :
    (0 ≤ e - u1 ∧ e - u1 ≤ u2 - u1 ∧ 0 < u2 - u1) ∨
    (u2 - u1 ≤ e - u1 ∧ e - u1 ≤ 0 ∧ u2 - u1 < 0) := by
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · rw [rl_i_min_eq_l (Int.le_of_lt hlt)] at h1
    rw [rl_i_max_eq_r (Int.le_of_lt hlt)] at h2
    exact Or.inl ⟨Int.sub_nonneg.mpr h1, Int.sub_le_sub_right h2 u1, Int.sub_pos.mpr hlt⟩
  · rw [rl_i_min_eq_r (Int.le_of_lt hgt)] at h1
    rw [rl_i_max_eq_l (Int.le_of_lt hgt)] at h2
    refine Or.inr ⟨Int.sub_le_sub_right h1 u1, ?_, i_sub_neg hgt⟩
    rw [← Int.neg_sub u1 e]; exact Int.neg_nonpos_of_nonneg (Int.sub_nonneg.mpr h2)

/-! ## 1. Closest-Crossing Theorem (`getRectIntersectionExact_closest`) -/

private theorem rect_edge_crossing_point (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (s : RectLocation) (hs : s ≠ .inside)
    (hseg : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 true) :
    let t := crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2
    let qx := (p.x : Rat) + t * ((p2.x - p.x : Int) : Rat)
    let qy := (p.y : Rat) + t * ((p2.y - p.y : Int) : Rat)
    0 ≤ t ∧ t ≤ 1 ∧
    (r.left : Rat) ≤ qx ∧ qx ≤ (r.right : Rat) ∧
    (r.top : Rat) ≤ qy ∧ qy ≤ (r.bottom : Rat) ∧
    (s = .left → qx = (r.left : Rat)) ∧
    (s = .right → qx = (r.right : Rat)) ∧
    (s = .top → qy = (r.top : Rat)) ∧
    (s = .bottom → qy = (r.bottom : Rat)) := by
  have hVert : ∀ (ex : Int),
      SegsIntersectSpecQ p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ true →
      let t := crossingParamQ p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩
      let qx := (p.x : Rat) + t * ((p2.x - p.x : Int) : Rat)
      let qy := (p.y : Rat) + t * ((p2.y - p.y : Int) : Rat)
      0 ≤ t ∧ t ≤ 1 ∧ qx = (ex : Rat) ∧ (r.top : Rat) ≤ qy ∧ qy ≤ (r.bottom : Rat) := by
    intro ex hs'
    have hny : r.top ≠ r.bottom := Int.ne_of_lt hvalid.2
    have hv := (rc_segsIntersectSpecQ_vert_iff p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ rfl hny).mp hs'
    have ht := rc_crossingParamQ_vert p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ rfl hny hv.1
    have hcr := rc_exactCrossingQ_vert p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ rfl hny hv.1
    unfold exactCrossingQ at hcr; dsimp only at hcr hv
    have hb := rl_rat_div_nonneg_of_bounds (rl_sub_bounds_of_between hv.1 hv.2.1 hv.2.2.1)
    have hcrp := Prod.mk.inj hcr
    exact ⟨by rw [ht]; exact hb.1, by rw [ht]; exact hb.2, hcrp.1,
      by rw [hcrp.2, ← rl_i_min_eq_l (Int.le_of_lt hvalid.2)]; exact hv.2.2.2.1,
      by rw [hcrp.2, ← rl_i_max_eq_r (Int.le_of_lt hvalid.2)]; exact hv.2.2.2.2⟩
  have hHorz : ∀ (ey x1 x2 : Int), x1 ≠ x2 →
      min x1 x2 = r.left → max x1 x2 = r.right →
      SegsIntersectSpecQ p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ true →
      let t := crossingParamQ p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩
      let qx := (p.x : Rat) + t * ((p2.x - p.x : Int) : Rat)
      let qy := (p.y : Rat) + t * ((p2.y - p.y : Int) : Rat)
      0 ≤ t ∧ t ≤ 1 ∧ (r.left : Rat) ≤ qx ∧ qx ≤ (r.right : Rat) ∧ qy = (ey : Rat) := by
    intro ey x1 x2 hne hmn hmx hs'
    have hh := (rc_segsIntersectSpecQ_horz_iff p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ rfl hne).mp hs'
    have ht := rc_crossingParamQ_horz p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ rfl hne hh.1
    have hcr := rc_exactCrossingQ_horz p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ rfl hne hh.1
    unfold exactCrossingQ at hcr; dsimp only at hcr hh
    have hb := rl_rat_div_nonneg_of_bounds (rl_sub_bounds_of_between hh.1 hh.2.1 hh.2.2.1)
    have hcrp := Prod.mk.inj hcr
    exact ⟨by rw [ht]; exact hb.1, by rw [ht]; exact hb.2,
      by rw [hcrp.1, ← hmn]; exact hh.2.2.2.1, by rw [hcrp.1, ← hmx]; exact hh.2.2.2.2, hcrp.2⟩
  have hlr := Int.le_of_lt hvalid.1; have htb := Int.le_of_lt hvalid.2
  cases s with
  | inside => exact absurd rfl hs
  | left =>
    dsimp only [rectEdgeEndpoints] at hseg ⊢
    have hv := hVert r.left hseg
    exact ⟨hv.1, hv.2.1, by rw [hv.2.2.1]; exact Rat.le_refl,
      by rw [hv.2.2.1]; exact Rat.intCast_le_intCast.mpr hlr,
      hv.2.2.2.1, hv.2.2.2.2, fun _ => hv.2.2.1, fun h => RectLocation.noConfusion h,
      fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h⟩
  | right =>
    dsimp only [rectEdgeEndpoints] at hseg ⊢
    have hv := hVert r.right hseg
    exact ⟨hv.1, hv.2.1, by rw [hv.2.2.1]; exact Rat.intCast_le_intCast.mpr hlr,
      by rw [hv.2.2.1]; exact Rat.le_refl,
      hv.2.2.2.1, hv.2.2.2.2, fun h => RectLocation.noConfusion h, fun _ => hv.2.2.1,
      fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h⟩
  | top =>
    dsimp only [rectEdgeEndpoints] at hseg ⊢
    have hh := hHorz r.top r.left r.right (Int.ne_of_lt hvalid.1)
      (rl_i_min_eq_l hlr) (rl_i_max_eq_r hlr) hseg
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, by rw [hh.2.2.2.2]; exact Rat.le_refl,
      by rw [hh.2.2.2.2]; exact Rat.intCast_le_intCast.mpr htb,
      fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
      fun _ => hh.2.2.2.2, fun h => RectLocation.noConfusion h⟩
  | bottom =>
    dsimp only [rectEdgeEndpoints] at hseg ⊢
    have hh := hHorz r.bottom r.right r.left (Int.ne_of_gt hvalid.1)
      (rl_i_min_eq_r hlr) (rl_i_max_eq_l hlr) hseg
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1,
      by rw [hh.2.2.2.2]; exact Rat.intCast_le_intCast.mpr htb,
      by rw [hh.2.2.2.2]; exact Rat.le_refl,
      fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
      fun h => RectLocation.noConfusion h, fun _ => hh.2.2.2.2⟩

private theorem linear_step_ge {p1 p2 ex : Int} {ts : Rat} (hlt : p1 < ex)
    (ht0 : 0 ≤ ts) (ht1 : ts ≤ 1) (hge : (ex : Rat) ≤ (p1 : Rat) + ts * ((p2 - p1 : Int) : Rat)) :
    p1 < p2 ∧
    let tE : Rat := ((ex - p1 : Int) : Rat) / ((p2 - p1 : Int) : Rat)
    0 < tE ∧ tE ≤ ts ∧ tE ≤ 1 ∧ min p1 p2 ≤ ex ∧ ex ≤ max p1 p2 := by
  have hpos_diff_i : 0 < ex - p1 := Int.sub_pos.mpr hlt
  have hpos_diff : (0 : Rat) < ((ex - p1 : Int) : Rat) := Rat.intCast_pos.mpr hpos_diff_i
  have hge_sub : ((ex - p1 : Int) : Rat) ≤ ts * ((p2 - p1 : Int) : Rat) := by
    rw [Rat.intCast_sub]
    exact Rat.sub_right_le_iff_le_add.mpr (Rat.add_comm (p1 : Rat) _ ▸ hge)
  have hprod_pos : (0 : Rat) < ts * ((p2 - p1 : Int) : Rat) := rat_lt_of_lt_of_le hpos_diff hge_sub
  have hdx_pos : p1 < p2 := by
    by_cases h : p1 < p2
    · exact h
    · exfalso
      have h0n : (0 : Rat) ≤ ((-(p2 - p1) : Int) : Rat) :=
        Rat.intCast_le_intCast.mpr (by rw [Int.neg_sub]; exact Int.sub_nonneg.mpr (Int.not_lt.mp h))
      have hnn : 0 ≤ ts * ((-(p2 - p1) : Int) : Rat) := Rat.mul_nonneg ht0 h0n
      rw [Rat.intCast_neg, Rat.mul_neg] at hnn
      have hle : ts * ((p2 - p1 : Int) : Rat) ≤ 0 := by
        have h1 := Rat.neg_le_neg hnn; rwa [Rat.neg_neg] at h1
      exact Rat.not_lt.mpr hle hprod_pos
  have hdx_pos_i : 0 < p2 - p1 := Int.sub_pos.mpr hdx_pos
  have hdxQ : (0 : Rat) < ((p2 - p1 : Int) : Rat) := Rat.intCast_pos.mpr hdx_pos_i
  have hdxNe : ((p2 - p1 : Int) : Rat) ≠ 0 := rl_rat_ne_zero (Int.ne_of_gt hdx_pos_i)
  let tE : Rat := ((ex - p1 : Int) : Rat) / ((p2 - p1 : Int) : Rat)
  have htE_pos : 0 < tE := rat_div_pos hpos_diff_i hdx_pos_i
  have htE_le_ts : tE ≤ ts := by
    apply Rat.le_of_mul_le_mul_right _ hdxQ
    have hL : tE * ((p2 - p1 : Int) : Rat) = ((ex - p1 : Int) : Rat) := by
      dsimp only [tE]; rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdxNe, Rat.mul_one]
    rw [hL]; exact hge_sub
  have htE_le1 : tE ≤ 1 := Rat.le_trans htE_le_ts ht1
  have hex_le : ex ≤ p2 := by
    rw [rl_rat_one_div_one] at htE_le1
    have hle := (rc_rat_le_iff_int hdx_pos_i (by decide)).mp htE_le1
    rw [Int.mul_one, Int.one_mul] at hle
    exact Int.le_of_sub_le_sub_right hle
  exact ⟨hdx_pos, htE_pos, htE_le_ts, htE_le1,
    by rw [rl_i_min_eq_l (Int.le_of_lt hdx_pos)]; exact Int.le_of_lt hlt,
    by rw [rl_i_max_eq_r (Int.le_of_lt hdx_pos)]; exact hex_le⟩

private theorem linear_step_le {p1 p2 ex : Int} {ts : Rat} (hgt : ex < p1)
    (ht0 : 0 ≤ ts) (ht1 : ts ≤ 1) (hle : (p1 : Rat) + ts * ((p2 - p1 : Int) : Rat) ≤ (ex : Rat)) :
    p2 < p1 ∧
    let tE : Rat := ((ex - p1 : Int) : Rat) / ((p2 - p1 : Int) : Rat)
    0 < tE ∧ tE ≤ ts ∧ tE ≤ 1 ∧ min p1 p2 ≤ ex ∧ ex ≤ max p1 p2 := by
  have hge' : ((-ex : Int) : Rat) ≤ ((-p1 : Int) : Rat) + ts * (((-p2) - (-p1) : Int) : Rat) := by
    have hneg := Rat.neg_le_neg hle
    rw [Rat.neg_add, ← Rat.mul_neg] at hneg
    have hd : -((p2 - p1 : Int) : Rat) = (((-p2) - (-p1) : Int) : Rat) := by
      rw [← Rat.intCast_neg, ← rl_i_neg_sub_neg]
    rwa [hd, ← Rat.intCast_neg, ← Rat.intCast_neg] at hneg
  have hge := linear_step_ge (p1 := -p1) (p2 := -p2) (ex := -ex) (Int.neg_lt_neg hgt) ht0 ht1 hge'
  have hteq : (((-ex) - (-p1) : Int) : Rat) / (((-p2) - (-p1) : Int) : Rat) =
      ((ex - p1 : Int) : Rat) / ((p2 - p1 : Int) : Rat) := by
    have h0 := rc_rat_div_cancel_mul_left (a := ex - p1) (b := p2 - p1) (c := -1) (by decide)
    rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, ← rl_i_neg_sub_neg,
      ← rl_i_neg_sub_neg] at h0
    exact h0
  have hp21 : p2 < p1 := by
    have h' := Int.neg_lt_neg hge.1; rwa [Int.neg_neg, Int.neg_neg] at h'
  have hex_ge : p2 ≤ ex := by
    have hpos : 0 < p1 - p2 := Int.sub_pos.mpr hp21
    have h4 : ((ex - p1 : Int) : Rat) / ((p2 - p1 : Int) : Rat) ≤ 1 := hteq ▸ hge.2.2.2.1
    have hneg : ((ex - p1 : Int) : Rat) / ((p2 - p1 : Int) : Rat) =
        ((p1 - ex : Int) : Rat) / ((p1 - p2 : Int) : Rat) := by
      have h0 := rc_rat_div_cancel_mul_left (a := ex - p1) (b := p2 - p1) (c := -1) (by decide)
      rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_sub, Int.neg_sub] at h0
      exact h0.symm
    rw [hneg, rl_rat_one_div_one, rc_rat_le_iff_int hpos (by decide), Int.mul_one, Int.one_mul]
      at h4
    have hsub3 : p1 + p2 ≤ p1 + ex := by
      have h5 := Int.sub_le_sub_left h4 p1
      have hc : ∀ x : Int, p1 - (p1 - x) = x := fun x => by
        rw [Int.sub_eq_add_neg, Int.neg_sub, Int.add_comm, Int.sub_add_cancel]
      rw [hc, hc] at h5
      exact Int.add_le_add_left h5 p1
    exact Int.le_of_add_le_add_left hsub3
  exact ⟨hp21, hteq ▸ hge.2.1, hteq ▸ hge.2.2.1, hteq ▸ hge.2.2.2.1,
    by rw [rl_i_min_eq_r (Int.le_of_lt hp21)]; exact hex_ge,
    by rw [rl_i_max_eq_l (Int.le_of_lt hp21)]; exact Int.le_of_lt hgt⟩

private theorem linear_convex_between {p1 p2 lo hi : Int} {t1 t2 : Rat}
    (ht1_nn : 0 ≤ t1) (ht12 : t1 ≤ t2) (ht2_pos : 0 < t2)
    (hp_lo : (lo : Rat) ≤ (p1 : Rat)) (hp_hi : (p1 : Rat) ≤ (hi : Rat))
    (hq_lo : (lo : Rat) ≤ (p1 : Rat) + t2 * ((p2 - p1 : Int) : Rat))
    (hq_hi : (p1 : Rat) + t2 * ((p2 - p1 : Int) : Rat) ≤ (hi : Rat)) :
    (lo : Rat) ≤ (p1 : Rat) + t1 * ((p2 - p1 : Int) : Rat) ∧
    (p1 : Rat) + t1 * ((p2 - p1 : Int) : Rat) ≤ (hi : Rat) := by
  have hlam0 : 0 ≤ t1 / t2 := by
    rw [Rat.div_def]; exact Rat.mul_nonneg ht1_nn (Rat.le_of_lt (Rat.inv_pos.mpr ht2_pos))
  have hne : t2 ≠ 0 := Rat.ne_of_gt ht2_pos
  have hlam1 : t1 / t2 ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ ht2_pos
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one, Rat.one_mul]; exact ht12
  have h1m : 0 ≤ (1 : Rat) - t1 / t2 := (Rat.le_iff_sub_nonneg _ _).mp hlam1
  have hpart : ∀ c : Rat, ((1 : Rat) - t1 / t2) * c + t1 / t2 * c = c := fun c => by
    rw [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul]
  have hid : (p1 : Rat) + t1 * ((p2 - p1 : Int) : Rat) =
      ((1 : Rat) - t1 / t2) * (p1 : Rat) +
      (t1 / t2) * ((p1 : Rat) + t2 * ((p2 - p1 : Int) : Rat)) := by
    rw [Rat.mul_add, ← Rat.add_assoc, hpart (p1 : Rat), Rat.div_def, ← Rat.mul_assoc (t1 * t2⁻¹),
      Rat.mul_assoc t1 t2⁻¹ t2, Rat.inv_mul_cancel _ hne, Rat.mul_one]
  rw [hid]; constructor
  · have h1 := rat_add_le_add (Rat.mul_le_mul_of_nonneg_left hp_lo h1m)
      (Rat.mul_le_mul_of_nonneg_left hq_lo hlam0)
    rwa [hpart (lo : Rat)] at h1
  · have h1 := rat_add_le_add (Rat.mul_le_mul_of_nonneg_left hp_hi h1m)
      (Rat.mul_le_mul_of_nonneg_left hq_hi hlam0)
    rwa [hpart (hi : Rat)] at h1

private theorem rl_ite_false_pair {b : Bool} {s1 s2 : RectLocation} {e : Bool × RectLocation}
    (h : (if b then (false, s1) else e) = (true, s2)) : e = (true, s2) := by
  cases b
  · exact h
  · cases h

private theorem getLocation_true_cases (r : Rect64) (p : Point64) (loc : RectLocation)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) (hloc : getLocation r p = (true, loc)) :
    (loc = .left → p.x < r.left) ∧
    (loc = .right → r.right < p.x) ∧
    (loc = .top → p.y < r.top ∧ r.left ≤ p.x ∧ p.x ≤ r.right) ∧
    (loc = .bottom → r.bottom < p.y ∧ r.left ≤ p.x ∧ p.x ≤ r.right) ∧
    (loc = .inside → r.left < p.x ∧ p.x < r.right ∧ r.top < p.y ∧ p.y < r.bottom) := by
  have hsound := getLocation_sound r hvalid p; rw [hloc] at hsound
  unfold getLocation at hloc
  have h4 := rl_ite_false_pair (rl_ite_false_pair (rl_ite_false_pair (rl_ite_false_pair hloc)))
  by_cases hxL : p.x < r.left
  · rw [ite_eq_left hxL] at h4; injection h4 with _ h2; subst h2
    exact ⟨fun _ => hxL, fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
      fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h⟩
  · rw [ite_eq_right hxL] at h4
    by_cases hxR : p.x > r.right
    · rw [ite_eq_left hxR] at h4; injection h4 with _ h2; subst h2
      exact ⟨fun h => RectLocation.noConfusion h, fun _ => hxR, fun h => RectLocation.noConfusion h,
        fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h⟩
    · rw [ite_eq_right hxR] at h4
      by_cases hyT : p.y < r.top
      · rw [ite_eq_left hyT] at h4; injection h4 with _ h2; subst h2
        exact ⟨fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
          fun _ => ⟨hyT, Int.not_lt.mp hxL, Int.not_lt.mp hxR⟩,
          fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h⟩
      · rw [ite_eq_right hyT] at h4
        by_cases hyB : p.y > r.bottom
        · rw [ite_eq_left hyB] at h4; injection h4 with _ h2; subst h2
          exact ⟨fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
            fun h => RectLocation.noConfusion h,
            fun _ => ⟨hyB, Int.not_lt.mp hxL, Int.not_lt.mp hxR⟩,
            fun h => RectLocation.noConfusion h⟩
        · rw [ite_eq_right hyB] at h4; injection h4 with _ h2; subst h2
          have hin := hsound.2.1 ⟨rfl, rfl⟩
          unfold Rect64.containsPt at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
          exact ⟨fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
            fun h => RectLocation.noConfusion h, fun h => RectLocation.noConfusion h,
            fun _ => ⟨hin.1.1.1, hin.1.1.2, hin.1.2, hin.2⟩⟩

private theorem rect_side_x_closest (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (ex : Int)
    (hex : (ex = r.left ∧ p.x < r.left) ∨ (ex = r.right ∧ r.right < p.x))
    (s : RectLocation) (hs : s ≠ .inside)
    (hseg : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 true) :
    (SegsIntersectSpecQ p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ true ∧
      crossingParamQ p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ ≤
        crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2) ∨
    (p.y < r.top ∧ SegsIntersectSpecQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ true ∧
      crossingParamQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ ≤
        crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2) ∨
    (r.bottom < p.y ∧ SegsIntersectSpecQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ true ∧
      crossingParamQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ ≤
        crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2) := by
  have hpt := rect_edge_crossing_point r hvalid p p2 s hs hseg
  dsimp only at hpt
  have ht0 := hpt.1; have ht1 := hpt.2.1
  have hqxL := hpt.2.2.1; have hqxR := hpt.2.2.2.1
  have hqyT := hpt.2.2.2.2.1; have hqyB := hpt.2.2.2.2.2.1
  let ts := crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2
  have hstep : p.x ≠ p2.x ∧ 0 < ((ex - p.x : Int) : Rat) / ((p2.x - p.x : Int) : Rat) ∧
      ((ex - p.x : Int) : Rat) / ((p2.x - p.x : Int) : Rat) ≤ ts ∧
      min p.x p2.x ≤ ex ∧ ex ≤ max p.x p2.x := by
    rcases hex with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · have hl := linear_step_ge hlt ht0 ht1 hqxL
      exact ⟨Int.ne_of_lt hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2⟩
    · have hl := linear_step_le hgt ht0 ht1 hqxR
      exact ⟨Int.ne_of_gt hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2⟩
  have hpx_ne := hstep.1; have htE_pos := hstep.2.1; have htE_le_ts := hstep.2.2.1
  have hx1 := hstep.2.2.2.1; have hx2 := hstep.2.2.2.2
  let tE := ((ex - p.x : Int) : Rat) / ((p2.x - p.x : Int) : Rat)
  let yE := (p.y : Rat) + tE * ((p2.y - p.y : Int) : Rat)
  have hxE_eq : (p.x : Rat) + tE * ((p2.x - p.x : Int) : Rat) = (ex : Rat) := by
    have hdxNe : ((p2.x - p.x : Int) : Rat) ≠ 0 :=
      rl_rat_ne_zero (fun h => hpx_ne (Int.eq_of_sub_eq_zero h).symm)
    dsimp only [tE]; rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdxNe, Rat.mul_one,
      Rat.intCast_sub, rl_rat_add_sub_cancel_l]
  have hqx_in : ∀ tY : Rat, tE < tY → tY ≤ ts →
      (r.left : Rat) ≤ (p.x : Rat) + tY * ((p2.x - p.x : Int) : Rat) ∧
      (p.x : Rat) + tY * ((p2.x - p.x : Int) : Rat) ≤ (r.right : Rat) := by
    intro tY hlt_t hle_t
    rcases hex with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · have hdxp : (0 : Rat) < ((p2.x - p.x : Int) : Rat) :=
        Rat.intCast_pos.mpr (Int.sub_pos.mpr (linear_step_ge hlt ht0 ht1 hqxL).1)
      exact ⟨(by
          rw [← hxE_eq]
          exact rat_add_le_add Rat.le_refl
            (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt_t) (Rat.le_of_lt hdxp))),
        Rat.le_trans (rat_add_le_add Rat.le_refl
          (Rat.mul_le_mul_of_nonneg_right hle_t (Rat.le_of_lt hdxp))) hqxR⟩
    · have hdxn : (0 : Rat) < ((-(p2.x - p.x) : Int) : Rat) :=
        Rat.intCast_pos.mpr (by
          rw [Int.neg_sub]; exact Int.sub_pos.mpr (linear_step_le hgt ht0 ht1 hqxR).1)
      have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt_t) (Rat.le_of_lt hdxn)
      have h2 := Rat.mul_le_mul_of_nonneg_right hle_t (Rat.le_of_lt hdxn)
      rw [Rat.intCast_neg, Rat.mul_neg, Rat.mul_neg, Rat.neg_le_neg_iff] at h1 h2
      exact ⟨Rat.le_trans hqxL (Rat.add_le_add_left.mpr h2),
        by rw [← hxE_eq]; exact Rat.add_le_add_left.mpr h1⟩
  have hdy_step : ∀ (a b bound : Int),
      (a : Rat) + tE * ((b - a : Int) : Rat) < (bound : Rat) →
      (bound : Rat) ≤ (a : Rat) + ts * ((b - a : Int) : Rat) →
      a < b ∧ a < bound ∧
      let tY := ((bound - a : Int) : Rat) / ((b - a : Int) : Rat)
      tE < tY ∧ tY ≤ ts ∧ min a b ≤ bound ∧ bound ≤ max a b := by
    intro a b bound hlt_b hge_b
    have hlt_y := rat_lt_of_lt_of_le hlt_b hge_b
    have hsub : 0 < (ts - tE) * ((b - a : Int) : Rat) := by
      have h1 := Rat.add_lt_add_left.mp hlt_y
      rw [rl_rat_sub_mul]; exact (Rat.lt_iff_sub_pos _ _).mp h1
    have hab : a < b := by
      by_cases h : a < b
      · exact h
      · exfalso
        have hnn := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp htE_le_ts)
          (Rat.intCast_nonneg (a := -(b - a)).mpr
            (by rw [Int.neg_sub]; exact Int.sub_nonneg.mpr (Int.not_lt.mp h)))
        rw [Rat.intCast_neg, Rat.mul_neg] at hnn
        have hle : (ts - tE) * ((b - a : Int) : Rat) ≤ 0 := by
          have h1 := Rat.neg_le_neg hnn; rwa [Rat.neg_neg] at h1
        exact Rat.not_lt.mpr hle hsub
    have hba_pos : 0 < b - a := Int.sub_pos.mpr hab
    have ha_lt : a < bound := by
      have hpos := Rat.mul_pos htE_pos (Rat.intCast_pos.mpr hba_pos)
      have ha_lt_y : (a : Rat) < (a : Rat) + tE * ((b - a : Int) : Rat) := by
        have := Rat.add_lt_add_left (c := (a : Rat)).mpr hpos
        rwa [Rat.add_zero] at this
      exact Rat.intCast_lt_intCast.mp (rat_lt_of_lt_of_le ha_lt_y (Rat.le_of_lt hlt_b))
    have hls := linear_step_ge ha_lt ht0 ht1 hge_b
    have htE_lt : tE < ((bound - a : Int) : Rat) / ((b - a : Int) : Rat) := by
      have hdQ : (0 : Rat) < ((b - a : Int) : Rat) := Rat.intCast_pos.mpr hba_pos
      have hdNe : ((b - a : Int) : Rat) ≠ 0 := rl_rat_ne_zero (Int.ne_of_gt hba_pos)
      have hm : tE * ((b - a : Int) : Rat) <
          ((bound - a : Int) : Rat) / ((b - a : Int) : Rat) * ((b - a : Int) : Rat) := by
        have hR : ((bound - a : Int) : Rat) / ((b - a : Int) : Rat) * ((b - a : Int) : Rat) =
            (bound : Rat) - (a : Rat) := by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one, Rat.intCast_sub]
        rw [hR]
        exact Rat.lt_sub_right_iff_add_lt.mpr (Rat.add_comm (a : Rat) _ ▸ hlt_b)
      have h2' := Rat.mul_lt_mul_of_pos_right hm (Rat.inv_pos.mpr hdQ)
      rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hdNe, Rat.mul_one, Rat.mul_one] at h2'
      exact h2'
    exact ⟨hab, ha_lt, htE_lt, hls.2.2.1, hls.2.2.2.2.1, hls.2.2.2.2.2⟩
  have hlr := Int.le_of_lt hvalid.1; have htb := Int.le_of_lt hvalid.2
  by_cases hT : yE < (r.top : Rat)
  · right; left
    have hdy := hdy_step p.y p2.y r.top hT hqyT
    let tT := ((r.top - p.y : Int) : Rat) / ((p2.y - p.y : Int) : Rat)
    have hre : (p.x : Rat) + ((r.top - p.y : Int) : Rat) * ((p2.x - p.x : Int) : Rat) /
        ((p2.y - p.y : Int) : Rat) = (p.x : Rat) + tT * ((p2.x - p.x : Int) : Rat) := by
      dsimp only [tT]; rw [Rat.div_def, Rat.div_def, rl_rat_mul_right_comm]
    have hsegT := (rc_segsIntersectSpecQ_horz_iff p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ rfl
      (Int.ne_of_lt hvalid.1)).mpr ⟨Int.ne_of_lt hdy.1, hdy.2.2.2.2.1, hdy.2.2.2.2.2, by
        dsimp only; rw [rl_i_min_eq_l hlr, rl_i_max_eq_r hlr, hre]
        exact hqx_in tT hdy.2.2.1 hdy.2.2.2.1⟩
    have htT_eq := rc_crossingParamQ_horz p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ rfl
      (Int.ne_of_lt hvalid.1) (Int.ne_of_lt hdy.1)
    exact ⟨hdy.2.1, hsegT, by rw [htT_eq]; exact hdy.2.2.2.1⟩
  · by_cases hB : (r.bottom : Rat) < yE
    · right; right
      have hneg_lin : ∀ u : Rat, ((-p.y : Int) : Rat) + u * (((-p2.y) - (-p.y) : Int) : Rat) =
          -((p.y : Rat) + u * ((p2.y - p.y : Int) : Rat)) := fun u => by
        rw [rl_i_neg_sub_neg, Rat.intCast_neg, Rat.intCast_neg, Rat.mul_neg, Rat.neg_add]
      have hB' : ((-p.y : Int) : Rat) + tE * (((-p2.y) - (-p.y) : Int) : Rat) <
          ((-r.bottom : Int) : Rat) := by
        rw [hneg_lin, Rat.intCast_neg]; exact Rat.neg_lt_neg hB
      have hqyB' : ((-r.bottom : Int) : Rat) ≤
          ((-p.y : Int) : Rat) + ts * (((-p2.y) - (-p.y) : Int) : Rat) := by
        rw [hneg_lin, Rat.intCast_neg]; exact Rat.neg_le_neg hqyB
      have hdy := hdy_step (-p.y) (-p2.y) (-r.bottom) hB' hqyB'
      have htB_eq' : (((-r.bottom) - (-p.y) : Int) : Rat) / (((-p2.y) - (-p.y) : Int) : Rat) =
          ((r.bottom - p.y : Int) : Rat) / ((p2.y - p.y : Int) : Rat) := by
        have h0 := rc_rat_div_cancel_mul_left (a := r.bottom - p.y) (b := p2.y - p.y) (c := -1)
          (by decide)
        rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, ← rl_i_neg_sub_neg,
          ← rl_i_neg_sub_neg] at h0
        exact h0
      have hp2y_lt : p2.y < p.y := by
        have h := Int.neg_lt_neg hdy.1; rwa [Int.neg_neg, Int.neg_neg] at h
      have hbot_lt : r.bottom < p.y := by
        have h := Int.neg_lt_neg hdy.2.1; rwa [Int.neg_neg, Int.neg_neg] at h
      have hy1' : p2.y ≤ r.bottom := by
        have hy2 := hdy.2.2.2.2.2
        rw [rl_i_max_eq_r (Int.le_of_lt hdy.1)] at hy2
        have h := Int.neg_le_neg hy2; rwa [Int.neg_neg, Int.neg_neg] at h
      let tB := ((r.bottom - p.y : Int) : Rat) / ((p2.y - p.y : Int) : Rat)
      have hre : (p.x : Rat) + ((r.bottom - p.y : Int) : Rat) * ((p2.x - p.x : Int) : Rat) /
          ((p2.y - p.y : Int) : Rat) = (p.x : Rat) + tB * ((p2.x - p.x : Int) : Rat) := by
        dsimp only [tB]; rw [Rat.div_def, Rat.div_def, rl_rat_mul_right_comm]
      have hsegB :=
        (rc_segsIntersectSpecQ_horz_iff p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩
        rfl (Int.ne_of_gt hvalid.1)).mpr ⟨Int.ne_of_gt hp2y_lt,
          by dsimp only; rw [rl_i_min_eq_r (Int.le_of_lt hp2y_lt)]; exact hy1',
          by dsimp only; rw [rl_i_max_eq_l (Int.le_of_lt hp2y_lt)]; exact Int.le_of_lt hbot_lt, by
          dsimp only; rw [rl_i_min_eq_r hlr, rl_i_max_eq_l hlr, hre]
          exact hqx_in tB (by dsimp only [tB]; rw [← htB_eq']; exact hdy.2.2.1)
            (by dsimp only [tB]; rw [← htB_eq']; exact hdy.2.2.2.1)⟩
      have htB_eq := rc_crossingParamQ_horz p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ rfl
        (Int.ne_of_gt hvalid.1) (Int.ne_of_gt hp2y_lt)
      exact ⟨hbot_lt, hsegB, by rw [htB_eq]; exact htB_eq' ▸ hdy.2.2.2.1⟩
    · left
      have hre : ((ex - p.x : Int) : Rat) * ((p2.y - p.y : Int) : Rat) /
          ((p2.x - p.x : Int) : Rat) = tE * ((p2.y - p.y : Int) : Rat) := by
        dsimp only [tE]; rw [Rat.div_def, Rat.div_def, rl_rat_mul_right_comm]
      have hsegE := (rc_segsIntersectSpecQ_vert_iff p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ rfl
        (Int.ne_of_lt hvalid.2)).mpr ⟨hpx_ne, hx1, hx2,
          by dsimp only; rw [rl_i_min_eq_l htb, hre]; exact Rat.not_lt.mp hT,
          by dsimp only; rw [rl_i_max_eq_r htb, hre]; exact Rat.not_lt.mp hB⟩
      have htE_eq := rc_crossingParamQ_vert p p2 ⟨ex, r.top, 0⟩ ⟨ex, r.bottom, 0⟩ rfl
        (Int.ne_of_lt hvalid.2) hpx_ne
      exact ⟨hsegE, by rw [htE_eq]; exact htE_le_ts⟩

private theorem rect_side_y_closest (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (ey x1 x2 : Int) (hne : x1 ≠ x2)
    (hmn : min x1 x2 = r.left) (hmx : max x1 x2 = r.right)
    (hpx_lo : r.left ≤ p.x) (hpx_hi : p.x ≤ r.right)
    (hey : (ey = r.top ∧ p.y < r.top) ∨ (ey = r.bottom ∧ r.bottom < p.y))
    (s : RectLocation) (hs : s ≠ .inside)
    (hseg : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 true) :
    SegsIntersectSpecQ p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ true ∧
    crossingParamQ p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ ≤
      crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 := by
  have hpt := rect_edge_crossing_point r hvalid p p2 s hs hseg; dsimp only at hpt
  let ts := crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2
  have hstep : p.y ≠ p2.y ∧ 0 < ((ey - p.y : Int) : Rat) / ((p2.y - p.y : Int) : Rat) ∧
      ((ey - p.y : Int) : Rat) / ((p2.y - p.y : Int) : Rat) ≤ ts ∧
      min p.y p2.y ≤ ey ∧ ey ≤ max p.y p2.y := by
    rcases hey with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · have hl := linear_step_ge hlt hpt.1 hpt.2.1 hpt.2.2.2.2.1
      exact ⟨Int.ne_of_lt hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2⟩
    · have hl := linear_step_le hgt hpt.1 hpt.2.1 hpt.2.2.2.2.2.1
      exact ⟨Int.ne_of_gt hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2⟩
  have hcx := linear_convex_between (Rat.le_of_lt hstep.2.1) hstep.2.2.1
    (rat_lt_of_lt_of_le hstep.2.1 hstep.2.2.1)
    (Rat.intCast_le_intCast.mpr hpx_lo) (Rat.intCast_le_intCast.mpr hpx_hi)
    hpt.2.2.1 hpt.2.2.2.1
  have hre : ((ey - p.y : Int) : Rat) * ((p2.x - p.x : Int) : Rat) / ((p2.y - p.y : Int) : Rat) =
      ((ey - p.y : Int) : Rat) / ((p2.y - p.y : Int) : Rat) * ((p2.x - p.x : Int) : Rat) := by
    rw [Rat.div_def, Rat.div_def, rl_rat_mul_right_comm]
  have hsegE := (rc_segsIntersectSpecQ_horz_iff p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ rfl hne).mpr
    ⟨hstep.1, hstep.2.2.2.1, hstep.2.2.2.2,
      by dsimp only; rw [hmn, hre]; exact hcx.1, by dsimp only; rw [hmx, hre]; exact hcx.2⟩
  have htE_eq := rc_crossingParamQ_horz p p2 ⟨x1, ey, 0⟩ ⟨x2, ey, 0⟩ rfl hne hstep.1
  exact ⟨hsegE, by rw [htE_eq]; exact hstep.2.2.1⟩

private theorem rl_closest_inside (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (outLoc s : RectLocation) (hout : outLoc ≠ .inside) (hs : s ≠ .inside)
    (hin : r.left < p.x ∧ p.x < r.right ∧ r.top < p.y ∧ p.y < r.bottom)
    (hseg1 : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r outLoc).1
      (rectEdgeEndpoints r outLoc).2 true)
    (hseg2 : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 true) :
    crossingParamQ p p2 (rectEdgeEndpoints r outLoc).1 (rectEdgeEndpoints r outLoc).2 ≤
      crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 := by
  have hpt1 := rect_edge_crossing_point r hvalid p p2 outLoc hout hseg1
  have hpt2 := rect_edge_crossing_point r hvalid p p2 s hs hseg2
  dsimp only at hpt1 hpt2
  let t1 := crossingParamQ p p2 (rectEdgeEndpoints r outLoc).1 (rectEdgeEndpoints r outLoc).2
  let t2 := crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2
  change t1 ≤ t2
  by_cases hle : t1 ≤ t2
  · exact hle
  · exfalso; have hlt : t2 < t1 := Rat.not_le.mp hle
    have hbadLo : ∀ (u1 u2 bnd : Int), bnd < u1 →
        (u1 : Rat) + t2 * ((u2 - u1 : Int) : Rat) = (bnd : Rat) →
        (bnd : Rat) ≤ (u1 : Rat) + t1 * ((u2 - u1 : Int) : Rat) → False := by
      intro u1 u2 bnd hb hq hge
      have hn := (linear_step_le (p2 := u2) (ex := bnd) hb hpt2.1 hpt2.2.1
        (by rw [hq]; exact Rat.le_refl)).1
      have hpos : (0 : Rat) < ((-(u2 - u1) : Int) : Rat) :=
        Rat.intCast_pos.mpr (by rw [Int.neg_sub]; exact Int.sub_pos.mpr hn)
      have hm := Rat.mul_lt_mul_of_pos_right hlt hpos
      rw [Rat.intCast_neg, Rat.mul_neg, Rat.mul_neg, Rat.neg_lt_neg_iff] at hm
      have hlt2 := Rat.add_lt_add_left (c := (u1 : Rat)).mpr hm
      rw [hq] at hlt2
      exact Rat.not_lt.mpr hge hlt2
    have hbadHi : ∀ (u1 u2 bnd : Int), u1 < bnd →
        (u1 : Rat) + t2 * ((u2 - u1 : Int) : Rat) = (bnd : Rat) →
        (u1 : Rat) + t1 * ((u2 - u1 : Int) : Rat) ≤ (bnd : Rat) → False := by
      intro u1 u2 bnd hb hq hle'
      have hp := (linear_step_ge (p2 := u2) (ex := bnd) hb hpt2.1 hpt2.2.1
        (by rw [hq]; exact Rat.le_refl)).1
      have hm := Rat.mul_lt_mul_of_pos_right hlt (Rat.intCast_pos.mpr (Int.sub_pos.mpr hp))
      have hlt2 := Rat.add_lt_add_left (c := (u1 : Rat)).mpr hm
      rw [hq] at hlt2
      exact Rat.not_lt.mpr hle' hlt2
    cases s with
    | inside => exact absurd rfl hs
    | left => exact hbadLo p.x p2.x r.left hin.1 (hpt2.2.2.2.2.2.2.1 rfl) hpt1.2.2.1
    | right => exact hbadHi p.x p2.x r.right hin.2.1 (hpt2.2.2.2.2.2.2.2.1 rfl) hpt1.2.2.2.1
    | top => exact hbadLo p.y p2.y r.top hin.2.2.1 (hpt2.2.2.2.2.2.2.2.2.1 rfl) hpt1.2.2.2.2.1
    | bottom =>
      exact hbadHi p.y p2.y r.bottom hin.2.2.2 (hpt2.2.2.2.2.2.2.2.2.2 rfl) hpt1.2.2.2.2.2.1

private theorem rl_none_not_seg {p1 p2 p3 p4 : Point64}
    (hax : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x))
    (h : getSegmentIntersectionExact p1 p2 p3 p4 = none) :
    ¬ SegsIntersectSpecQ p1 p2 p3 p4 true := by
  have hsp := getSegmentIntersectionExact_spec p1 p2 p3 p4 hax
  rwa [h] at hsp

private theorem rl_tb_some {r : Rect64} (htb : r.top < r.bottom) {p p2 ip : Point64}
    {outLoc s : RectLocation} {uT uB : Option Point64}
    (h1 : (if p.y < r.top then
        match uT with
        | some q => some (RectLocation.top, q)
        | none => match uB with | some q => some (RectLocation.bottom, q) | none => none
       else match uB with | some q => some (RectLocation.bottom, q) | none => none) =
        some (outLoc, ip))
    (huT : uT = none → ¬ SegsIntersectSpecQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ true)
    (huB : uB = none → ¬ SegsIntersectSpecQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ true)
    (hdisj : (p.y < r.top ∧ SegsIntersectSpecQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ true ∧
        crossingParamQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ ≤
          crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2) ∨
      (r.bottom < p.y ∧ SegsIntersectSpecQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ true ∧
        crossingParamQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ ≤
          crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2)) :
    crossingParamQ p p2 (rectEdgeEndpoints r outLoc).1 (rectEdgeEndpoints r outLoc).2 ≤
      crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 := by
  rcases hdisj with ⟨hpy, hsegT, hle⟩ | ⟨hpy, hsegB, hle⟩
  · rw [ite_eq_left hpy] at h1
    cases uT with
    | none => exact absurd hsegT (huT rfl)
    | some _ => injection h1 with h1; injection h1 with h2 _; subst h2; exact hle
  · rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt (Int.lt_trans htb hpy)))] at h1
    cases uB with
    | none => exact absurd hsegB (huB rfl)
    | some _ => injection h1 with h1; injection h1 with h2 _; subst h2; exact hle

private theorem rl_tb_none {r : Rect64} (htb : r.top < r.bottom) {p p2 : Point64}
    {uT uB : Option Point64}
    (h1 : (if p.y < r.top then
        match uT with
        | some q => some (RectLocation.top, q)
        | none => match uB with | some q => some (RectLocation.bottom, q) | none => none
       else match uB with | some q => some (RectLocation.bottom, q) | none => none) = none)
    (huT : uT = none → ¬ SegsIntersectSpecQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ true)
    (huB : uB = none → ¬ SegsIntersectSpecQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ true)
    (hdisj : (p.y < r.top ∧ SegsIntersectSpecQ p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ true) ∨
      (r.bottom < p.y ∧
        SegsIntersectSpecQ p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ true)) :
    False := by
  rcases hdisj with ⟨hpy, hsegT⟩ | ⟨hpy, hsegB⟩
  · rw [ite_eq_left hpy] at h1
    cases uT with | some _ => cases h1 | none => exact huT rfl hsegT
  · rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt (Int.lt_trans htb hpy)))] at h1
    cases uB with | some _ => cases h1 | none => exact huB rfl hsegB

private theorem rl_closest_some (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 ip : Point64) (loc outLoc s : RectLocation) (hout : outLoc ≠ .inside) (hs : s ≠ .inside)
    (hloc : getLocation r p = (true, loc))
    (hseg_out : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r outLoc).1
      (rectEdgeEndpoints r outLoc).2 true)
    (hseg_s : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 true)
    (hres : getRectIntersectionExact r p p2 loc = some (outLoc, ip)) :
    crossingParamQ p p2 (rectEdgeEndpoints r outLoc).1 (rectEdgeEndpoints r outLoc).2 ≤
      crossingParamQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 := by
  have hlr := Int.le_of_lt hvalid.1
  have hL_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.left, r.top, 0⟩)
    (p4 := ⟨r.left, r.bottom, 0⟩) (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
  have hR_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.right, r.top, 0⟩)
    (p4 := ⟨r.right, r.bottom, 0⟩) (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
  have hT_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.left, r.top, 0⟩)
    (p4 := ⟨r.right, r.top, 0⟩) (Or.inr ⟨rfl, Int.ne_of_lt hvalid.1⟩)
  have hB_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.right, r.bottom, 0⟩)
    (p4 := ⟨r.left, r.bottom, 0⟩) (Or.inr ⟨rfl, Int.ne_of_gt hvalid.1⟩)
  have hlocC := getLocation_true_cases r p loc hvalid hloc
  unfold getRectIntersectionExact at hres; dsimp only at hres
  generalize getSegmentIntersectionExact p p2 ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ =
    oL at hL_n hres
  generalize getSegmentIntersectionExact p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ =
    oT at hT_n hres
  generalize getSegmentIntersectionExact p p2 ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ =
    oR at hR_n hres
  generalize getSegmentIntersectionExact p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ =
    oB at hB_n hres
  cases loc <;> dsimp only at hres
  · have hsideX := rect_side_x_closest r hvalid p p2 r.left (Or.inl ⟨rfl, hlocC.1 rfl⟩) s hs hseg_s
    cases oL with
    | some _ =>
      injection hres with h1; injection h1 with h2 _; subst h2
      dsimp only [rectEdgeEndpoints]
      have hpt := rect_edge_crossing_point r hvalid p p2 s hs hseg_s
      have hl := linear_step_ge (hlocC.1 rfl) hpt.1 hpt.2.1 hpt.2.2.1
      rw [rc_crossingParamQ_vert p p2 ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ rfl
        (Int.ne_of_lt hvalid.2) (Int.ne_of_lt hl.1)]; exact hl.2.2.1
    | none =>
      rcases hsideX with hE | hrest
      · exact absurd hE.1 (hL_n rfl)
      · exact rl_tb_some hvalid.2 hres hT_n hB_n hrest
  · have ht := hlocC.2.2.1 rfl
    have hsy := rect_side_y_closest r hvalid p p2 r.top r.left r.right
      (Int.ne_of_lt hvalid.1) (rl_i_min_eq_l hlr) (rl_i_max_eq_r hlr) ht.2.1 ht.2.2
      (Or.inl ⟨rfl, ht.1⟩) s hs hseg_s
    cases oT with
    | none => exact absurd hsy.1 (hT_n rfl)
    | some _ => injection hres with h1; injection h1 with h2 _; subst h2; exact hsy.2
  · have hsideX :=
      rect_side_x_closest r hvalid p p2 r.right (Or.inr ⟨rfl, hlocC.2.1 rfl⟩) s hs hseg_s
    cases oR with
    | some _ =>
      injection hres with h1; injection h1 with h2 _; subst h2
      dsimp only [rectEdgeEndpoints]
      have hpt := rect_edge_crossing_point r hvalid p p2 s hs hseg_s
      have hl := linear_step_le (hlocC.2.1 rfl) hpt.1 hpt.2.1 hpt.2.2.2.1
      rw [rc_crossingParamQ_vert p p2 ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ rfl
        (Int.ne_of_lt hvalid.2) (Int.ne_of_gt hl.1)]; exact hl.2.2.1
    | none =>
      rcases hsideX with hE | hrest
      · exact absurd hE.1 (hR_n rfl)
      · exact rl_tb_some hvalid.2 hres hT_n hB_n hrest
  · have hb := hlocC.2.2.2.1 rfl
    have hsy := rect_side_y_closest r hvalid p p2 r.bottom r.right r.left
      (Int.ne_of_gt hvalid.1) (rl_i_min_eq_r hlr) (rl_i_max_eq_l hlr) hb.2.1 hb.2.2
      (Or.inr ⟨rfl, hb.1⟩) s hs hseg_s
    cases oB with
    | none => exact absurd hsy.1 (hB_n rfl)
    | some _ => injection hres with h1; injection h1 with h2 _; subst h2; exact hsy.2
  · exact rl_closest_inside r hvalid p p2 outLoc s hout hs (hlocC.2.2.2.2 rfl) hseg_out hseg_s

private theorem rl_closest_none (r : Rect64) (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (loc s : RectLocation) (hs : s ≠ .inside)
    (hloc : getLocation r p = (true, loc))
    (hseg_s : SegsIntersectSpecQ p p2 (rectEdgeEndpoints r s).1 (rectEdgeEndpoints r s).2 true)
    (hres : getRectIntersectionExact r p p2 loc = none) : False := by
  have hlr := Int.le_of_lt hvalid.1
  have hL_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.left, r.top, 0⟩)
    (p4 := ⟨r.left, r.bottom, 0⟩) (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
  have hR_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.right, r.top, 0⟩)
    (p4 := ⟨r.right, r.bottom, 0⟩) (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
  have hT_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.left, r.top, 0⟩)
    (p4 := ⟨r.right, r.top, 0⟩) (Or.inr ⟨rfl, Int.ne_of_lt hvalid.1⟩)
  have hB_n := rl_none_not_seg (p1 := p) (p2 := p2) (p3 := ⟨r.right, r.bottom, 0⟩)
    (p4 := ⟨r.left, r.bottom, 0⟩) (Or.inr ⟨rfl, Int.ne_of_gt hvalid.1⟩)
  have hlocC := getLocation_true_cases r p loc hvalid hloc
  unfold getRectIntersectionExact at hres; dsimp only at hres
  generalize getSegmentIntersectionExact p p2 ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩ =
    oL at hL_n hres
  generalize getSegmentIntersectionExact p p2 ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩ =
    oT at hT_n hres
  generalize getSegmentIntersectionExact p p2 ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩ =
    oR at hR_n hres
  generalize getSegmentIntersectionExact p p2 ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩ =
    oB at hB_n hres
  cases loc <;> dsimp only at hres
  · cases oL with
    | some _ => cases hres
    | none =>
      rcases rect_side_x_closest r hvalid p p2 r.left (Or.inl ⟨rfl, hlocC.1 rfl⟩) s hs hseg_s with
        hE | hT | hB
      · exact hL_n rfl hE.1
      · exact rl_tb_none hvalid.2 hres hT_n hB_n (Or.inl ⟨hT.1, hT.2.1⟩)
      · exact rl_tb_none hvalid.2 hres hT_n hB_n (Or.inr ⟨hB.1, hB.2.1⟩)
  · have ht := hlocC.2.2.1 rfl
    have hsy := rect_side_y_closest r hvalid p p2 r.top r.left r.right
      (Int.ne_of_lt hvalid.1) (rl_i_min_eq_l hlr) (rl_i_max_eq_r hlr) ht.2.1 ht.2.2
      (Or.inl ⟨rfl, ht.1⟩) s hs hseg_s
    cases oT with | some _ => cases hres | none => exact hT_n rfl hsy.1
  · cases oR with
    | some _ => cases hres
    | none =>
      rcases rect_side_x_closest r hvalid p p2 r.right (Or.inr ⟨rfl, hlocC.2.1 rfl⟩)
        s hs hseg_s with hE | hT | hB
      · exact hR_n rfl hE.1
      · exact rl_tb_none hvalid.2 hres hT_n hB_n (Or.inl ⟨hT.1, hT.2.1⟩)
      · exact rl_tb_none hvalid.2 hres hT_n hB_n (Or.inr ⟨hB.1, hB.2.1⟩)
  · have hb := hlocC.2.2.2.1 rfl
    have hsy := rect_side_y_closest r hvalid p p2 r.bottom r.right r.left
      (Int.ne_of_gt hvalid.1) (rl_i_min_eq_r hlr) (rl_i_max_eq_l hlr) hb.2.1 hb.2.2
      (Or.inr ⟨rfl, hb.1⟩) s hs hseg_s
    cases oB with | some _ => cases hres | none => exact hB_n rfl hsy.1
  · cases oL <;> try cases hres
    cases oT <;> try cases hres
    cases oR <;> try cases hres
    cases oB <;> try cases hres
    cases s with
    | inside => exact absurd rfl hs
    | left => exact hL_n rfl hseg_s
    | top => exact hT_n rfl hseg_s
    | right => exact hR_n rfl hseg_s
    | bottom => exact hB_n rfl hseg_s

/--
  **TRACK A HEADLINE THEOREM (`getRectIntersectionExact_closest`)**:
  For ANY non-empty rectangle `r` and ANY point `p` strictly inside or strictly outside `r`
  (`getLocation r p = (true, loc)`), C++ `GetIntersection` (`clipper.rectclip.cpp:150-236`)
  returns:
  - `none` iff NO rectangle edge satisfies `SegsIntersectSpecQ p p2 eA eB true`;
  - `some (outLoc, ip)` where `ip` lies on the closed boundary edge `outLoc` (`containsPtClosed`),
    `outLoc` **minimizes `crossingParamQ`** across all 4 rectangle edges intersecting `[p, p2]`,
    AND `ip` has `≤ 1/2` error in both `x` and `y` (`0` normal error)!
-/
public theorem getRectIntersectionExact_closest (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (loc : RectLocation) (hloc : getLocation r p = (true, loc)) :
    match getRectIntersectionExact r p p2 loc with
    | none => ∀ s : RectLocation, s ≠ .inside →
        let (eA, eB) := rectEdgeEndpoints r s
        ¬ SegsIntersectSpecQ p p2 eA eB true
    | some (outLoc, ip) =>
      let (eA, eB) := rectEdgeEndpoints r outLoc
      onAxisAlignedEdge ip eA eB ∧ r.containsPtClosed ip = true ∧
      (∀ s : RectLocation, s ≠ .inside →
        let (sA, sB) := rectEdgeEndpoints r s
        SegsIntersectSpecQ p p2 sA sB true →
        crossingParamQ p p2 eA eB ≤ crossingParamQ p p2 sA sB) ∧
      ratAbs ((ip.x : Rat) - (exactCrossingQ p p2 eA eB).1) ≤ (1 : Rat) / 2 ∧
      ratAbs ((ip.y : Rat) - (exactCrossingQ p p2 eA eB).2) ≤ (1 : Rat) / 2 := by
  cases hres : getRectIntersectionExact r p p2 loc with
  | none =>
    intro s hs hseg_s
    exact rl_closest_none r hvalid p p2 loc s hs hloc hseg_s hres
  | some pair =>
    rcases pair with ⟨outLoc, ip⟩
    rcases getRectIntersectionExact_on_boundary r hvalid p p2 loc outLoc ip hres
      with ⟨hout, hseg_out, hon, hcont, herrx, herry⟩
    exact ⟨hon, hcont, fun s hs hseg_s =>
      rl_closest_some r hvalid p p2 ip loc outLoc s hout hs hloc hseg_out hseg_s hres,
      herrx, herry⟩

/-! ## 2. End-to-End `RectClipLines64` Containment & Boundedness -/

private def AllPtsInside (r : Rect64) (results : List Path64) : Prop :=
  ∀ seg ∈ results, ∀ pt ∈ seg, r.containsPtClosed pt = true

private theorem addClipPt_preserves_inside (r : Rect64) (results : List Path64)
    (pt : Point64) (startNew : Bool)
    (hall : AllPtsInside r results) (hpt : r.containsPtClosed pt = true) :
    AllPtsInside r (addClipPt results pt startNew) := by
  have hcons : ∀ rest, AllPtsInside r rest → AllPtsInside r (#[pt] :: rest) := by
    intro rest hr seg hseg q hq
    rcases List.mem_cons.mp hseg with rfl | hrest
    · have hq' : q ∈ [pt] := Array.mem_def.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'; subst hq'; exact hpt
    · exact hr seg hrest q hq
  unfold addClipPt; cases startNew
  · rw [ite_eq_right (by decide)]
    cases results with
    | nil => exact hcons [] (fun _ h => by cases h)
    | cons cur rest =>
      have hrest_in : AllPtsInside r rest := fun s hs => hall s (List.mem_cons_of_mem cur hs)
      dsimp only; split
      · split
        · exact hall
        · intro seg hseg q hq
          rcases List.mem_cons.mp hseg with rfl | hrest
          · rw [Array.mem_push] at hq
            exact hq.elim (hall cur (List.mem_cons_self ..) q) (fun e => e ▸ hpt)
          · exact hrest_in seg hrest q hq
      · exact hcons rest hrest_in
  · rw [ite_eq_left rfl]; exact hcons results hall

private theorem advanceInsideScanLoop_preserves_inside (r : Rect64) (path : Path64) :
    ∀ (rem i : Nat) (results : List Path64),
      AllPtsInside r results →
      AllPtsInside r (advanceInsideScanLoop r path rem i results).2.2 := by
  intro rem; induction rem with
  | zero => intro _ _ hall; exact hall
  | succ rem ih =>
    intro i results hall
    change AllPtsInside r (if _ : i < path.size then
      if path[i].x < r.left then (.left, i, results)
      else if path[i].x > r.right then (.right, i, results)
      else if path[i].y > r.bottom then (.bottom, i, results)
      else if path[i].y < r.top then (.top, i, results)
      else advanceInsideScanLoop r path rem (i + 1) (addClipPt results path[i] false)
      else (.inside, i, results)).2.2
    by_cases hi : i < path.size
    · rw [dite_eq_left hi]
      by_cases h1 : path[i].x < r.left
      · rw [ite_eq_left h1]; exact hall
      · rw [ite_eq_right h1]
        by_cases h2 : path[i].x > r.right
        · rw [ite_eq_left h2]; exact hall
        · rw [ite_eq_right h2]
          by_cases h3 : path[i].y > r.bottom
          · rw [ite_eq_left h3]; exact hall
          · rw [ite_eq_right h3]
            by_cases h4 : path[i].y < r.top
            · rw [ite_eq_left h4]; exact hall
            · rw [ite_eq_right h4]
              have hpt : r.containsPtClosed path[i] = true := by
                unfold Rect64.containsPtClosed; simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨⟨Int.not_lt.mp h1, Int.not_lt.mp h2⟩, Int.not_lt.mp h4⟩, Int.not_lt.mp h3⟩
              exact ih (i + 1) (addClipPt results path[i] false)
                (addClipPt_preserves_inside r results path[i] false hall hpt)
    · rw [dite_eq_right hi]; exact hall

private theorem getNextLocationScan_preserves_inside (r : Rect64) (path : Path64)
    (loc : RectLocation) (i : Nat) (results : List Path64) (hall : AllPtsInside r results) :
    AllPtsInside r (getNextLocationScan r path loc i results).2.2 := by
  cases loc <;> unfold getNextLocationScan <;>
    first | (dsimp only; split <;> exact hall)
          | exact advanceInsideScanLoop_preserves_inside r path (path.size - i) i results hall

private theorem rectClipLinesLoop_preserves_inside (r : Rect64) (path : Path64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) :
    ∀ (fuel : Nat) (loc : RectLocation) (i : Nat) (results : List Path64),
      AllPtsInside r results →
      AllPtsInside r (rectClipLinesLoop r path fuel loc i results) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ hall; exact hall
  | succ fuel ih =>
    intro loc i results hall
    change AllPtsInside r (if i ≥ path.size then results else
      let (loc', i', results') := getNextLocationScan r path loc i results
      if _ : i' < path.size then
        match getRectIntersectionExact r path[i'] path[i' - 1]! loc' with
        | none => rectClipLinesLoop r path fuel loc' (i' + 1) results'
        | some (_, ip) =>
          if loc' == .inside then
            rectClipLinesLoop r path fuel loc' i' (addClipPt results' ip true)
          else if loc != .inside then
            match getRectIntersectionExact r path[i' - 1]! path[i'] loc with
            | some (_, ip2) =>
              rectClipLinesLoop r path fuel loc' i'
                (addClipPt (addClipPt results' ip2 true) ip false)
            | none => rectClipLinesLoop r path fuel loc' (i' + 1) results'
          else rectClipLinesLoop r path fuel loc' i' (addClipPt results' ip false)
      else results')
    by_cases hge : i ≥ path.size
    · rw [ite_eq_left hge]; exact hall
    · rw [ite_eq_right hge]
      have hnext := getNextLocationScan_preserves_inside r path loc i results hall
      generalize getNextLocationScan r path loc i results = next at hnext ⊢
      rcases next with ⟨loc', i', results'⟩; dsimp only at hnext ⊢
      by_cases hi' : i' < path.size
      · rw [dite_eq_left hi']
        cases hgi : getRectIntersectionExact r path[i'] path[i' - 1]! loc' with
        | none => dsimp only; exact ih loc' (i' + 1) results' hnext
        | some pair1 =>
          dsimp only; rcases pair1 with ⟨out1, ip1⟩
          have hip1 := (getRectIntersectionExact_on_boundary r hvalid _ _ _ _ _ hgi).2.2.2.1
          cases (loc' == .inside)
          · rw [ite_eq_right (by decide)]
            cases (loc != .inside)
            · rw [ite_eq_right (by decide)]
              exact ih loc' i' _ (addClipPt_preserves_inside r results' ip1 false hnext hip1)
            · rw [ite_eq_left rfl]
              cases hgi2 : getRectIntersectionExact r path[i' - 1]! path[i'] loc with
              | none => dsimp only; exact ih loc' (i' + 1) results' hnext
              | some pair2 =>
                dsimp only; rcases pair2 with ⟨out2, ip2⟩
                have hip2 := (getRectIntersectionExact_on_boundary r hvalid _ _ _ _ _ hgi2).2.2.2.1
                exact ih loc' i' _
                  (addClipPt_preserves_inside r _ ip1 false
                    (addClipPt_preserves_inside r results' ip2 true hnext hip2) hip1)
          · rw [ite_eq_left rfl]
            exact ih loc' i' _ (addClipPt_preserves_inside r results' ip1 true hnext hip1)
      · rw [dite_eq_right hi']; exact hnext

private theorem findFirstOffBoundaryLoop_all_on (r : Rect64) (path : Path64) :
    ∀ (rem i : Nat) (prev : RectLocation), path.size - i = rem →
      (findFirstOffBoundaryLoop r path rem i prev).1 ≥ path.size →
      ∀ (j : Nat) (hj : j < path.size), i ≤ j → (getLocation r path[j]).1 = false := by
  intro rem; induction rem with
  | zero =>
    intro i _ hrem _ j hj hij
    exact absurd (Nat.lt_of_lt_of_le hj (Nat.le_trans (Nat.sub_eq_zero_iff_le.mp hrem) hij))
      (Nat.lt_irrefl _)
  | succ rem ih =>
    intro i prev hrem hge j hj hij
    change (if _ : i < path.size then
      let (notOn, loc') := getLocation r path[i]
      if !notOn then findFirstOffBoundaryLoop r path rem (i + 1) loc'
      else (i, loc')
      else (i, prev)).1 ≥ path.size at hge
    by_cases hi : i < path.size
    · rw [dite_eq_left hi] at hge; dsimp only at hge
      generalize hgl : getLocation r path[i] = gl at hge
      rcases gl with ⟨notOn, loc'⟩; dsimp only at hge
      cases notOn with
      | true =>
        rw [Bool.not_true, ite_eq_right (by decide)] at hge
        exact absurd hi (Nat.not_lt.mpr hge)
      | false =>
        rw [Bool.not_false, ite_eq_left rfl] at hge
        by_cases hji : j = i
        · subst hji; rw [hgl]
        · have hsub : path.size - (i + 1) = rem := by rw [Nat.sub_add_eq, hrem]; rfl
          exact ih (i + 1) loc' hsub hge j hj
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hij (Ne.symm hji)))
    · exact absurd (Nat.lt_of_le_of_lt hij hj) hi

/--
  **TRACK A HEADLINE THEOREM (`rectClipLines64_all_inside_and_bounded`)**:
  End-to-end invariant for `RectClipLines64::ExecuteInternal` + `GetPath`
  (`clipper.rectclip.cpp:974-1057`): for ANY valid clip rectangle `r` and ANY input polyline `line`,
  EVERY emitted clipped polyline `seg ∈ rectClipLines64Exact r line` has `seg.size ≥ 2` AND EVERY
  emitted vertex satisfies `r.containsPtClosed pt = true`!
-/
public theorem rectClipLines64_all_inside_and_bounded (r : Rect64) (line : Path64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom) :
    ∀ seg ∈ rectClipLines64Exact r line,
      seg.size ≥ 2 ∧ (∀ pt ∈ seg, r.containsPtClosed pt = true) := by
  intro seg hseg; unfold rectClipLines64Exact at hseg
  have hnot_empty : (decide (r.left ≥ r.right) || decide (r.top ≥ r.bottom)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Int.not_le.mpr hvalid.1, Int.not_le.mpr hvalid.2⟩
  by_cases hlen : line.size < 2
  · simp [hlen] at hseg
  · have hlenF : decide (line.size < 2) = false := decide_eq_false hlen
    simp only [Bool.or_eq_false_iff.mp hnot_empty |>.1,
      Bool.or_eq_false_iff.mp hnot_empty |>.2, hlenF, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_reverse,
      decide_eq_true_eq] at hseg
    rcases hseg with ⟨hmem, hsz2⟩; refine ⟨hsz2, ?_⟩
    have h0_lt : 0 < line.size := Nat.lt_of_lt_of_le (by decide) (Nat.not_lt.mp hlen)
    have hall : AllPtsInside r
        (let (notOn0, loc0) := getLocation r line[0]!
         if !notOn0 then
           let (k, prevLoc) := findFirstOffBoundary r line 1 .inside
           if k ≥ line.size then
             line.foldl (fun acc pt => addClipPt acc pt false) []
           else
             let initLoc := if prevLoc == .inside then .inside else loc0
             let initRes := if initLoc == .inside then addClipPt [] line[0]! false else []
             rectClipLinesLoop r line (2 * line.size + 2) initLoc 1 initRes
         else
           let initRes := if loc0 == .inside then addClipPt [] line[0]! false else []
           rectClipLinesLoop r line (2 * line.size + 2) loc0 1 initRes) := by
      have hinit_ok : ∀ (b : Bool), (b = true → r.containsPtClosed line[0]! = true) →
          AllPtsInside r (if b then addClipPt [] line[0]! false else []) := by
        intro b hb; cases b with
        | true =>
          exact addClipPt_preserves_inside r [] line[0]! false (fun _ h => by cases h) (hb rfl)
        | false => exact fun _ h => by cases h
      have hsound0 := getLocation_sound r hvalid line[0]!
      generalize getLocation r line[0]! = gl0 at hsound0 ⊢
      rcases gl0 with ⟨notOn0, loc0⟩; dsimp only at hsound0 ⊢
      cases notOn0 with
      | false =>
        have h0_in : r.containsPtClosed line[0]! = true := (hsound0.1 rfl).1
        rw [Bool.not_false, ite_eq_left rfl]
        generalize hf : findFirstOffBoundary r line 1 .inside = ff
        rcases ff with ⟨k, prevLoc⟩; dsimp only
        by_cases hk : k ≥ line.size
        · rw [ite_eq_left hk]
          have hfold_in : ∀ (xs : List Point64) (acc : List Path64),
              (∀ pt ∈ xs, r.containsPtClosed pt = true) → AllPtsInside r acc →
              AllPtsInside r (xs.foldl (fun a pt => addClipPt a pt false) acc) := by
            intro xs; induction xs with
            | nil => intro acc _ hall; exact hall
            | cons x tl ih =>
              intro acc hxs hall; simp only [List.foldl_cons]
              exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem x hq))
                (addClipPt_preserves_inside r acc x false hall (hxs x (List.mem_cons_self ..)))
          rw [← Array.foldl_toList]
          apply hfold_in line.toList [] _ (fun _ h => by cases h)
          intro pt hpt
          rcases Array.mem_iff_getElem.mp (Array.mem_def.mpr hpt) with ⟨j, hj, hjeq⟩; subst hjeq
          by_cases hj0 : j = 0
          · subst hj0; rw [← getElem!_pos line 0 h0_lt]; exact h0_in
          · have hon := findFirstOffBoundaryLoop_all_on r line (line.size - 1) 1 .inside
              rfl (by rw [← findFirstOffBoundary, hf]; exact hk) j hj (Nat.pos_of_ne_zero hj0)
            exact ((getLocation_sound r hvalid line[j]).1 hon).1
        · rw [ite_eq_right hk]
          exact rectClipLinesLoop_preserves_inside r line hvalid _ _ _ _
            (hinit_ok _ (fun _ => h0_in))
      | true =>
        rw [Bool.not_true, ite_eq_right (by decide)]
        apply rectClipLinesLoop_preserves_inside r line hvalid
        apply hinit_ok; intro hloc_in
        have hin := hsound0.2.1 ⟨rfl, beq_iff_eq.mp hloc_in⟩
        unfold Rect64.containsPt at hin; unfold Rect64.containsPtClosed
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
        exact ⟨⟨⟨Int.le_of_lt hin.1.1.1, Int.le_of_lt hin.1.1.2⟩,
          Int.le_of_lt hin.1.2⟩, Int.le_of_lt hin.2⟩
    exact hall seg hmem

/-! ## 3. Legacy Fix R1 (Issues #1095 & #1084) Containment & Completeness -/

private theorem rlg_i_between_of_iff {a b c : Int} (h : a > b ↔ a < c) :
    min b c ≤ a ∧ a ≤ max b c := by
  by_cases h1 : a > b
  · exact ⟨i_min_le_of_le (Or.inl (Int.le_of_lt h1)),
      i_le_max_of_le (Or.inr (Int.le_of_lt (h.mp h1)))⟩
  · exact ⟨i_min_le_of_le (Or.inr (Int.not_lt.mp fun hc => h1 (h.mpr hc))),
      i_le_max_of_le (Or.inl (Int.not_lt.mp h1))⟩

private theorem rlg_mul_neg_opp {a b : Int} (h : a * b < 0) :
    (a > 0 ∧ b < 0) ∨ (a < 0 ∧ b > 0) := by
  by_cases ha : a > 0
  · left; refine ⟨ha, ?_⟩
    by_cases hb : b < 0
    · exact hb
    · exfalso; exact Int.not_le.mpr h (Int.mul_nonneg (Int.le_of_lt ha) (Int.not_lt.mp hb))
  · by_cases ha0 : a = 0
    · subst ha0; rw [Int.zero_mul] at h; exact absurd h (Int.lt_irrefl 0)
    · have han : a < 0 := i_lt_of_le_ne (Int.not_lt.mp ha) ha0
      right; refine ⟨han, ?_⟩
      by_cases hb : b > 0
      · exact hb
      · exfalso
        have hnn := Int.mul_nonneg (Int.neg_nonneg_of_nonpos (Int.le_of_lt han))
          (Int.neg_nonneg_of_nonpos (Int.not_lt.mp hb))
        rw [Int.neg_mul_neg] at hnn; exact Int.not_le.mpr h hnn

private theorem rlg_ite6_some_elim {α : Type} {P : Prop} {c1 c2 c3 c4 c5 c6 : Bool}
    {e1 e2 e3 e4 e5 e6 f : Option α} {x : α}
    (h : (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
          else if c6 then e6 else f) = some x)
    (h1 : c1 = true → e1 = some x → P) (h2 : c2 = true → e2 = some x → P)
    (h3 : c3 = true → e3 = some x → P) (h4 : c4 = true → e4 = some x → P)
    (h5 : c5 = true → e5 = some x → P) (h6 : c6 = true → e6 = some x → P)
    (hf : f = some x → P) : P := by
  cases c1
  · cases c2
    · cases c3
      · cases c4
        · cases c5
          · cases c6
            · exact hf h
            · exact h6 rfl h
          · exact h5 rfl h
        · exact h4 rfl h
      · exact h3 rfl h
    · exact h2 rfl h
  · exact h1 rfl h

private theorem rlg_ite6_else {α : Type} {c1 c2 c3 c4 c5 c6 : Bool}
    {e1 e2 e3 e4 e5 e6 f : α}
    (h1 : c1 = false) (h2 : c2 = false) (h3 : c3 = false)
    (h4 : c4 = false) (h5 : c5 = false) (h6 : c6 = false) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else f) = f := by
  rw [h1, h2, h3, h4, h5, h6]; rfl

private theorem rlg_col_some_eq {p a b ip : Point64}
    (h : (if p.eq2D a || p.eq2D b then some p
          else if a.y == b.y then if decide (p.x > a.x) == decide (p.x < b.x) then some p else none
          else if decide (p.y > a.y) == decide (p.y < b.y) then some p else none) = some ip) :
    ip = p := by
  cases h1 : (p.eq2D a || p.eq2D b) <;> rw [h1] at h
  · cases h2 : (a.y == b.y) <;> rw [h2] at h
    · cases h3 : (decide (p.y > a.y) == decide (p.y < b.y)) <;> rw [h3] at h
      · cases h
      · injection h with h; exact h.symm
    · cases h3 : (decide (p.x > a.x) == decide (p.x < b.x)) <;> rw [h3] at h
      · cases h
      · injection h with h; exact h.symm
  · injection h with h; exact h.symm

/--
  MAIN THEOREM FOR FIX R1 (Issues #1095 & #1084):
  Whenever `p3, p4` is a non-degenerate axis-aligned segment (`(p3.x = p4.x ∧ p3.y ≠ p4.y)` or
  `(p3.y = p4.y ∧ p3.x ≠ p4.x)`) and `getSegmentIntersection p1 p2 p3 p4 = some ip`,
  `ip` lies **EXACTLY** on the closed axis-aligned segment `[p3, p4]`.
-/
public theorem getSegmentIntersection_on_axis_edge (p1 p2 p3 p4 ip : Point64)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x))
    (hres : getSegmentIntersection p1 p2 p3 p4 = some ip) :
    onAxisAlignedEdge ip p3 p4 := by
  have hcol_pt : ∀ (p : Point64),
      crossProductSign64 p p3 p4 = 0 →
      (if p3.y = p4.y then (p.x > p3.x ↔ p.x < p4.x)
       else (p.y > p3.y ↔ p.y < p4.y)) →
      onAxisAlignedEdge p p3 p4 := by
    intro p hc hbet
    rw [crossProductSign64_exact] at hc
    have hc0 := triSign_eq_zero hc
    unfold cross2 at hc0; unfold onAxisAlignedEdge
    rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · left
      have hpx : p.x = p3.x := by
        rw [← hx, Int.sub_self, Int.mul_zero, Int.sub_zero] at hc0
        exact (Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hc0).resolve_right
          (rl_i_sub_ne (Ne.symm hny)))).symm
      rw [ite_eq_right hny] at hbet
      exact ⟨hx, hpx, rlg_i_between_of_iff hbet⟩
    · right
      have hpy : p.y = p3.y := by
        rw [← hy, Int.sub_self, Int.mul_zero, Int.zero_sub, Int.neg_eq_zero] at hc0
        exact (Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hc0).resolve_right
          (rl_i_sub_ne (Ne.symm hnx)))).symm
      rw [ite_eq_left hy] at hbet
      exact ⟨hy, hpy, rlg_i_between_of_iff hbet⟩
  have hend_on : ∀ q : Point64,
      (q.x = p3.x ∧ q.y = p3.y) ∨ (q.x = p4.x ∧ q.y = p4.y) →
      onAxisAlignedEdge q p3 p4 := by
    intro q hq; unfold onAxisAlignedEdge
    rcases haxis with ⟨hx, _⟩ | ⟨hy, _⟩
    · left
      rcases hq with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩
      · exact ⟨hx, hqx, hqy ▸ i_min_le_l _ _, hqy ▸ i_le_max_l _ _⟩
      · exact ⟨hx, hqx.trans hx.symm, hqy ▸ i_min_le_r _ _, hqy ▸ i_le_max_r _ _⟩
    · right
      rcases hq with ⟨hqx, hqy⟩ | ⟨hqx, hqy⟩
      · exact ⟨hy, hqy, hqx ▸ i_min_le_l _ _, hqx ▸ i_le_max_l _ _⟩
      · exact ⟨hy, hqy.trans hy.symm, hqx ▸ i_min_le_r _ _, hqx ▸ i_le_max_r _ _⟩
  have hdec_iff : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (decide P == decide Q) = true → (P ↔ Q) := by
    intro P Q _ _ h
    exact ⟨fun hp => of_decide_eq_true ((beq_iff_eq.mp h).symm.trans (decide_eq_true hp)),
      fun hq => of_decide_eq_true ((beq_iff_eq.mp h).trans (decide_eq_true hq))⟩
  have hpt_on : ∀ p : Point64, crossProductSign64 p p3 p4 = 0 →
      (if p.eq2D p3 || p.eq2D p4 then some p
       else if p3.y == p4.y then
         if decide (p.x > p3.x) == decide (p.x < p4.x) then some p else none
       else if decide (p.y > p3.y) == decide (p.y < p4.y) then some p else none) = some ip →
      onAxisAlignedEdge ip p3 p4 := by
    intro p hc h
    cases he : (p.eq2D p3 || p.eq2D p4) <;> rw [he] at h
    · by_cases hh : p3.y = p4.y
      · rw [beq_iff_eq.mpr hh] at h
        cases hb : (decide (p.x > p3.x) == decide (p.x < p4.x)) <;> rw [hb] at h
        · cases h
        · injection h with h; subst h; exact hcol_pt p hc (ite_eq_left hh ▸ hdec_iff _ _ hb)
      · rw [beq_false_of_ne hh] at h
        cases hb : (decide (p.y > p3.y) == decide (p.y < p4.y)) <;> rw [hb] at h
        · cases h
        · injection h with h; subst h; exact hcol_pt p hc (ite_eq_right hh ▸ hdec_iff _ _ hb)
    · injection h with h; subst h
      simp only [Point64.eq2D, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      exact hend_on p he
  unfold getSegmentIntersection at hres
  apply rlg_ite6_some_elim hres
  · intro hc h
    cases h2 : (crossProductSign64 p2 p3 p4 == 0) <;> rw [h2] at h
    · exact hpt_on p1 (beq_iff_eq.mp hc) h
    · cases h
  · intro hc h; exact hpt_on p2 (beq_iff_eq.mp hc) h
  · intro _ h; cases h
  · intro _ h; rw [rlg_col_some_eq h]; exact hend_on p3 (Or.inl ⟨rfl, rfl⟩)
  · intro _ h; rw [rlg_col_some_eq h]; exact hend_on p4 (Or.inr ⟨rfl, rfl⟩)
  · intro _ h; cases h
  · intro h
    cases hli : getLineIntersectPt64 p1 p2 p3 p4 with
    | none => rw [hli] at h; cases h
    | some rawIp =>
      rw [hli] at h; dsimp only at h; unfold onAxisAlignedEdge
      rcases haxis with ⟨hx, _⟩ | ⟨hy, hnx⟩
      · rw [beq_iff_eq.mpr hx] at h; injection h with h; subst h
        have hb := rc_clampInt_bounds rawIp.y (min p3.y p4.y) (max p3.y p4.y)
          (rl_i_min_le_max _ _)
        exact Or.inl ⟨hx, rfl, hb.1, hb.2⟩
      · rw [beq_false_of_ne hnx, beq_iff_eq.mpr hy] at h; injection h with h; subst h
        have hb := rc_clampInt_bounds rawIp.x (min p3.x p4.x) (max p3.x p4.x)
          (rl_i_min_le_max _ _)
        exact Or.inr ⟨hy, rfl, hb.1, hb.2⟩

private theorem rlg_cross2_diff_eq_det (p1 p2 p3 p4 : Point64) :
    (p2.y - p1.y) * (p4.x - p3.x) - (p4.y - p3.y) * (p2.x - p1.x) =
    cross2 p2 p3 p4 - cross2 p1 p3 p4 := by
  unfold cross2
  have h1 : (p3.x - p2.x) - (p3.x - p1.x) = -(p2.x - p1.x) := by
    rw [Int.sub_eq_add_neg, Int.neg_sub, Int.add_comm, i_sub_add_sub, ← Int.neg_sub p2.x p1.x]
  have h2 : (p3.y - p2.y) - (p3.y - p1.y) = -(p2.y - p1.y) := by
    rw [Int.sub_eq_add_neg, Int.neg_sub, Int.add_comm, i_sub_add_sub, ← Int.neg_sub p2.y p1.y]
  have hre : ∀ a b c d : Int, (a - b) - (c - d) = (a - c) - (b - d) := fun a b c d => by
    rw [Int.sub_eq_add_neg, Int.neg_sub, @Int.sub_eq_add_neg a b, @Int.sub_eq_add_neg d c,
      Int.add_assoc a (-b), Int.add_left_comm (-b) d (-c), Int.add_comm (-b) (-c),
      Int.add_left_comm d (-c) (-b), ← Int.add_assoc a (-c), ← @Int.sub_eq_add_neg a c,
      ← @Int.sub_eq_add_neg d b, ← Int.neg_sub b d, ← Int.sub_eq_add_neg]
  rw [hre, ← Int.sub_mul, ← Int.sub_mul, h1, h2, Int.neg_mul, Int.neg_mul, Int.sub_neg,
    Int.add_comm, ← Int.sub_eq_add_neg, Int.mul_comm (p2.x - p1.x)]

/--
  NON-VACUOUS COMPLETENESS FOR FIX R1:
  Whenever segment `[p1, p2]` strictly crosses a non-degenerate axis-aligned segment `[p3, p4]`,
  `getSegmentIntersection p1 p2 p3 p4` ALWAYS returns `some ip` lying on `[p3, p4]`.
-/
public theorem getSegmentIntersection_complete_axis_edge (p1 p2 p3 p4 : Point64)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x))
    (hcross : cross2 p1 p3 p4 * cross2 p2 p3 p4 < 0 ∧
      cross2 p3 p1 p2 * cross2 p4 p1 p2 < 0) :
    ∃ ip, getSegmentIntersection p1 p2 p3 p4 = some ip ∧
      onAxisAlignedEdge ip p3 p4 := by
  have hc12 := rlg_mul_neg_opp hcross.1
  have hc34 := rlg_mul_neg_opp hcross.2
  have hsgn : ∀ p q r : Point64,
      (cross2 p q r > 0 → crossProductSign64 p q r = 1) ∧
      (cross2 p q r < 0 → crossProductSign64 p q r = -1) := by
    intro p q r; rw [crossProductSign64_exact]; unfold triSign
    exact ⟨fun h => ite_eq_left h,
      fun h => by rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h)), ite_eq_left h]⟩
  have hdet : (p2.y - p1.y) * (p4.x - p3.x) - (p4.y - p3.y) * (p2.x - p1.x) ≠ 0 := by
    rw [rlg_cross2_diff_eq_det]
    rcases hc12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact rl_i_sub_ne (Int.ne_of_lt (Int.lt_trans h2 h1))
    · exact rl_i_sub_ne (Int.ne_of_gt (Int.lt_trans h1 h2))
  have hpair : ∀ a b c d : Point64,
      (cross2 a c d > 0 ∧ cross2 b c d < 0) ∨ (cross2 a c d < 0 ∧ cross2 b c d > 0) →
      (crossProductSign64 a c d == 0) = false ∧ (crossProductSign64 b c d == 0) = false ∧
      (decide (crossProductSign64 a c d > 0) == decide (crossProductSign64 b c d > 0)) = false := by
    intro a b c d h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(hsgn a c d).1 h1, (hsgn b c d).2 h2]; decide
    · rw [(hsgn a c d).2 h1, (hsgn b c d).1 h2]; decide
  rcases hpair p1 p2 p3 p4 hc12 with ⟨h1z, h2z, h12opp⟩
  rcases hpair p3 p4 p1 p2 hc34 with ⟨h3z, h4z, h34opp⟩
  have hli_some : ∃ rawIp, getLineIntersectPt64 p1 p2 p3 p4 = some rawIp := by
    cases hli : getLineIntersectPt64 p1 p2 p3 p4 with
    | some rawIp => exact ⟨rawIp, rfl⟩
    | none =>
      exfalso; unfold getLineIntersectPt64 at hli; dsimp only at hli
      rw [beq_false_of_ne hdet, ite_eq_right (by decide)] at hli
      split at hli; · cases hli
      · split at hli <;> cases hli
  rcases hli_some with ⟨rawIp, hli⟩
  have hseg : getSegmentIntersection p1 p2 p3 p4 =
      if p3.x == p4.x then
        some { rawIp with x := p3.x, y := clampInt rawIp.y (min p3.y p4.y) (max p3.y p4.y) }
      else if p3.y == p4.y then
        some { rawIp with y := p3.y, x := clampInt rawIp.x (min p3.x p4.x) (max p3.x p4.x) }
      else some rawIp := by
    unfold getSegmentIntersection
    rw [rlg_ite6_else h1z h2z h12opp h3z h4z h34opp, hli]
  rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
  · have hres : getSegmentIntersection p1 p2 p3 p4 =
        some { rawIp with x := p3.x, y := clampInt rawIp.y (min p3.y p4.y) (max p3.y p4.y) } := by
      rw [hseg, beq_iff_eq.mpr hx]; rfl
    exact ⟨_, hres, getSegmentIntersection_on_axis_edge p1 p2 p3 p4 _ (Or.inl ⟨hx, hny⟩) hres⟩
  · have hres : getSegmentIntersection p1 p2 p3 p4 =
        some { rawIp with y := p3.y, x := clampInt rawIp.x (min p3.x p4.x) (max p3.x p4.x) } := by
      rw [hseg, beq_false_of_ne hnx, beq_iff_eq.mpr hy]; rfl
    exact ⟨_, hres, getSegmentIntersection_on_axis_edge p1 p2 p3 p4 _ (Or.inr ⟨hy, hnx⟩) hres⟩

/--
  **GLOBAL RECTANGLE CONTAINMENT & EXACT BOUNDARY THEOREM (Fix R1 / #1095, #1084)**:
  For ANY non-empty rectangle `r` (`left < right ∧ top < bottom`), whenever
  `getRectIntersection r p p2 loc = some (outLoc, ip)`:
  1. `ip` lies **EXACTLY** on the closed rectangle edge corresponding to `outLoc`.
  2. `r.containsPtClosed ip = true` (NEVER outside `r`, NEVER 1 unit off the boundary).
-/
public theorem getRectIntersection_on_boundary (r : Rect64)
    (hvalid : r.left < r.right ∧ r.top < r.bottom)
    (p p2 : Point64) (loc outLoc : RectLocation) (ip : Point64)
    (hres : getRectIntersection r p p2 loc = some (outLoc, ip)) :
    let (eA, eB) := rectEdgeEndpoints r outLoc
    onAxisAlignedEdge ip eA eB ∧ r.containsPtClosed ip = true := by
  have hside : ∀ (eA eB : Point64),
      ((eA.x = eB.x ∧ eA.y ≠ eB.y) ∨ (eA.y = eB.y ∧ eA.x ≠ eB.x)) →
      (r.left ≤ eA.x ∧ eA.x ≤ r.right ∧ r.left ≤ eB.x ∧ eB.x ≤ r.right ∧
       r.top ≤ eA.y ∧ eA.y ≤ r.bottom ∧ r.top ≤ eB.y ∧ eB.y ≤ r.bottom) →
      ∀ q, getSegmentIntersection p p2 eA eB = some q →
      onAxisAlignedEdge q eA eB ∧ r.containsPtClosed q = true := by
    intro eA eB hax hb q hq
    have hon := getSegmentIntersection_on_axis_edge p p2 eA eB q hax hq
    exact ⟨hon, rc_onAxis_containsPtClosed r hb hon⟩
  have hlr := Int.le_of_lt hvalid.1; have htb := Int.le_of_lt hvalid.2
  unfold getRectIntersection at hres; dsimp only at hres
  rcases rc_rect_dispatch_mem hres with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact hside ⟨r.left, r.top, 0⟩ ⟨r.left, r.bottom, 0⟩
      (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
      ⟨Int.le_refl _, hlr, Int.le_refl _, hlr, Int.le_refl _, htb, htb, Int.le_refl _⟩ ip h
  · exact hside ⟨r.right, r.top, 0⟩ ⟨r.right, r.bottom, 0⟩
      (Or.inl ⟨rfl, Int.ne_of_lt hvalid.2⟩)
      ⟨hlr, Int.le_refl _, hlr, Int.le_refl _, Int.le_refl _, htb, htb, Int.le_refl _⟩ ip h
  · exact hside ⟨r.left, r.top, 0⟩ ⟨r.right, r.top, 0⟩
      (Or.inr ⟨rfl, Int.ne_of_lt hvalid.1⟩)
      ⟨Int.le_refl _, hlr, hlr, Int.le_refl _, Int.le_refl _, htb, Int.le_refl _, htb⟩ ip h
  · exact hside ⟨r.right, r.bottom, 0⟩ ⟨r.left, r.bottom, 0⟩
      (Or.inr ⟨rfl, Int.ne_of_gt hvalid.1⟩)
      ⟨hlr, Int.le_refl _, Int.le_refl _, hlr, htb, Int.le_refl _, htb, Int.le_refl _⟩ ip h

/-- Concrete verification on Issue #1095: exact intersection on `x = 24669914` (zero sliver). -/
public theorem issue1095_rectclip_exact_boundary :
    let r : Rect64 := ⟨19669914, -390330085, 24669914, -385330085⟩
    let p1 : Point64 := ⟨8821540, -379573701, 0⟩
    let p2 : Point64 := ⟨54494616, -398026821, 0⟩
    getRectIntersection r p2 p1 .right = some (.right, ⟨24669914, -385976860, 0⟩) := by
  dsimp only
  let p1 : Point64 := ⟨8821540, -379573701, 0⟩
  let p2 : Point64 := ⟨54494616, -398026821, 0⟩
  let r1 : Point64 := ⟨24669914, -390330085, 0⟩
  let r2 : Point64 := ⟨24669914, -385330085, 0⟩
  have hseg : getSegmentIntersection p2 p1 r1 r2 = some ⟨24669914, -385976860, 0⟩ := by
    unfold getSegmentIntersection
    have hc1 : crossProductSign64 p2 r1 r2 = -1 := by rw [crossProductSign64_exact]; decide
    have hc2 : crossProductSign64 p1 r1 r2 = 1 := by rw [crossProductSign64_exact]; decide
    have hc3 : crossProductSign64 r1 p2 p1 = 1 := by rw [crossProductSign64_exact]; decide
    have hc4 : crossProductSign64 r2 p2 p1 = -1 := by rw [crossProductSign64_exact]; decide
    rw [rlg_ite6_else (by rw [hc1]; decide) (by rw [hc2]; decide) (by rw [hc1, hc2]; decide)
      (by rw [hc3]; decide) (by rw [hc4]; decide) (by rw [hc3, hc4]; decide)]
    have hli : getLineIntersectPt64 p2 p1 r1 r2 = some ⟨24669914, -385976860, 0⟩ := by
      unfold getLineIntersectPt64; dsimp only [p1, p2, r1, r2]
      have hdet_pos : (0 : Int) < 228365380000000 := by decide
      have hnot0 : ¬ (((149123510000000 : Int) : Rat) / ((228365380000000 : Int) : Rat) ≤ 0) := by
        rw [rl_rat_zero_div_one, rc_rat_le_iff_int hdet_pos (by decide)]; decide
      have hnot1 : ¬ (((149123510000000 : Int) : Rat) / ((228365380000000 : Int) : Rat) ≥ 1) := by
        change ¬ ((1 : Rat) ≤ ((149123510000000 : Int) : Rat) / ((228365380000000 : Int) : Rat))
        rw [rl_rat_one_div_one, rc_rat_le_iff_int (by decide) hdet_pos]; decide
      have hdet : ((-379573701 - -398026821) * (24669914 - 24669914) -
          (-385330085 - -390330085) * (8821540 - 54494616) : Int) = 228365380000000 := rfl
      have hnum : ((54494616 - 24669914) * (-385330085 - -390330085) -
          (-398026821 - -390330085) * (24669914 - 24669914) : Int) = 149123510000000 := rfl
      have hdy : (-379573701 - -398026821 : Int) = 18453120 := rfl
      rw [hdet, hnum, hdy, ite_eq_right (by decide), ite_eq_right hnot0, ite_eq_right hnot1]
      rw [ite_eq_left (by decide : ((24669914 : Int) == 24669914) = true),
        ite_eq_right (by decide : ¬ (((-390330085 : Int) == -385330085) = true))]
      have hq : ((149123510000000 : Int) : Rat) / ((228365380000000 : Int) : Rat) *
          ((18453120 : Int) : Rat) =
          ((2751794024851200000000 : Int) : Rat) / ((228365380000000 : Int) : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm _ ((18453120 : Int) : Rat),
          ← Rat.mul_assoc, ← Rat.intCast_mul]; rfl
      have hr : roundRat (((2751794024851200000000 : Int) : Rat) /
          ((228365380000000 : Int) : Rat)) = 12049961 := by
        rcases roundRat_error_le_half
          (((2751794024851200000000 : Int) : Rat) / ((228365380000000 : Int) : Rat))
          with ⟨hlo, hhi⟩
        let k := roundRat (((2751794024851200000000 : Int) : Rat) /
          ((228365380000000 : Int) : Rat))
        have hdiff :
            (k : Rat) - ((2751794024851200000000 : Int) : Rat) / ((228365380000000 : Int) : Rat) =
            ((k * 228365380000000 - 2751794024851200000000 : Int) : Rat) /
              ((228365380000000 : Int) : Rat) := by
          have hdne : ((228365380000000 : Int) : Rat) ≠ 0 := by decide
          rw [Rat.div_def, Rat.div_def, Rat.intCast_sub, Rat.intCast_mul, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg ((k : Rat) * _), Rat.add_mul, Rat.neg_mul, Rat.mul_assoc (k : Rat),
            Rat.mul_inv_cancel _ hdne, Rat.mul_one]
        have hnh : -((1 : Rat) / 2) = ((-1 : Int) : Rat) / ((2 : Int) : Rat) := by
          rw [Rat.div_def, Rat.div_def, Rat.intCast_neg, Rat.intCast_one, Rat.neg_mul]; rfl
        have hph : (1 : Rat) / 2 = ((1 : Int) : Rat) / ((2 : Int) : Rat) := rfl
        change -((1 : Rat) / 2) ≤ (k : Rat) - _ at hlo
        change (k : Rat) - _ ≤ (1 : Rat) / 2 at hhi
        rw [hdiff, hnh, rc_rat_le_iff_int (by decide) hdet_pos] at hlo
        rw [hdiff, hph, rc_rat_le_iff_int hdet_pos (by decide)] at hhi
        rw [Int.sub_mul, Int.mul_assoc k] at hlo hhi
        have hlo' : (12049960 : Int) * (228365380000000 * 2) < k * (228365380000000 * 2) := by
          have h1 := Int.add_le_add_right hlo (2751794024851200000000 * 2)
          rw [Int.sub_add_cancel] at h1
          exact Int.lt_of_lt_of_le (by decide) h1
        have hhi' : k * (228365380000000 * 2) < (12049962 : Int) * (228365380000000 * 2) := by
          have h1 := Int.add_le_add_right hhi (2751794024851200000000 * 2)
          rw [Int.sub_add_cancel] at h1
          exact Int.lt_of_le_of_lt h1 (by decide)
        exact Int.le_antisymm
          (Int.le_sub_one_of_lt (Int.lt_of_mul_lt_mul_right hhi' (by decide)))
          (Int.add_one_le_iff.mpr (Int.lt_of_mul_lt_mul_right hlo' (by decide)))
      rw [hq, hr]; rfl
    rw [hli]; rfl
  unfold getRectIntersection; dsimp only
  change (match getSegmentIntersection p2 p1 r1 r2 with
    | some ip => some (RectLocation.right, ip) | none => _) = _
  rw [hseg]

end LeanQbe.T.Examples.Clipper2.Proofs
