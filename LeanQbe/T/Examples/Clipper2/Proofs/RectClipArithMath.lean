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
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.RectClipMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipArithMath: Track B (Part 1) machine-checked
  fixed-width `Int64` (128/64-bit `RoundDivExact128By64`) correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.RectClip` (IEEE-754 binary64 `Float64` proofs live in
  `LeanQbe.T.Examples.Clipper2.Proofs.RectClipFloatMath`).
  Proves:
  1. `rectClip_crossProductSignI64_exact`: exact 128-bit `CrossProductSign` with zero `Int64`
     subtraction overflow across all `ValidI64`.
  2. `getSegmentIntersectionI64_128_exact`: across ALL `ValidI64` (`±MAX_COORD`), our commit
     `096fe98` fixed-width `getSegmentIntersectionI64_128` has ZERO `Int64` overflow, produces
     `ValidI64 ip`, exact `0` normal error, AND `≤ 1/2` tangential error!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local `Nat`/`Int`/`Rat` Helpers -/

private theorem rc_i_add_sub_cancel_l (a b : Int) : a + (b - a) = b := by
  rw [Int.add_comm, Int.sub_add_cancel]
private theorem rc_i_add_sub_cancel_l' (a b : Int) : a + b - a = b := by
  rw [Int.add_comm, Int.add_sub_cancel]
private theorem rc_i_min_comm (a b : Int) : min a b = min b a := by
  change (if a ≤ b then a else b) = (if b ≤ a then b else a)
  by_cases h1 : a ≤ b
  · rw [ite_eq_left h1]
    exact if h2 : b ≤ a then (ite_eq_left h2).symm ▸ Int.le_antisymm h1 h2
      else (ite_eq_right h2).symm
  · rw [ite_eq_right h1, ite_eq_left (Int.le_of_lt (Int.not_le.mp h1))]
private theorem rc_i_max_comm (a b : Int) : max a b = max b a := by
  change (if a ≤ b then b else a) = (if b ≤ a then a else b)
  by_cases h1 : a ≤ b
  · rw [ite_eq_left h1]
    exact if h2 : b ≤ a then (ite_eq_left h2).symm ▸ Int.le_antisymm h2 h1
      else (ite_eq_right h2).symm
  · rw [ite_eq_right h1, ite_eq_left (Int.le_of_lt (Int.not_le.mp h1))]
private theorem rc_i_sub_le_sub {a b c d : Int} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact Int.add_le_add h1 (Int.neg_le_neg h2)
private theorem rc_valid_diff_bounds {a b : Int} (ha : ValidCoord a) (hb : ValidCoord b) :
    -(2^63 : Int) ≤ a - b ∧ a - b < (2^63 : Int) := by
  have ha' := validCoord_bounds ha; have hb' := validCoord_bounds hb
  refine ⟨Int.le_trans (by decide) (rc_i_sub_le_sub ha'.1 hb'.2),
    Int.lt_of_le_of_lt (rc_i_sub_le_sub ha'.2 hb'.1) (by decide)⟩
private theorem rc_valid_i64_bounds {a : Int} (ha : ValidCoord a) :
    -(2^63 : Int) ≤ a ∧ a < (2^63 : Int) := by
  have ha' := validCoord_bounds ha
  exact ⟨Int.le_trans (by decide) ha'.1, Int.lt_of_le_of_lt ha'.2 (by decide)⟩

/-! ## Track B (Part 1): Fixed-Width `Int64` 128/64-Bit Axis Intersection (`commit 096fe98`) -/

private theorem rc_int64_add_exact {a b : Int64} (h : noInt64AddOverflow a b) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact bmod_pow64_eq h.1 h.2

private theorem rc_crossProductSignI64_exact (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.y p2.y ∧
    noInt64SubOverflow p2.y p1.y ∧ noInt64SubOverflow p3.x p2.x ∧
    crossProductSignI64 p1 p2 p3 = crossProductSign64 p1.toPoint64 p2.toPoint64 p3.toPoint64 := by
  have hs1 : noInt64SubOverflow p2.x p1.x := rc_valid_diff_bounds h2.1 h1.1
  have hs2 : noInt64SubOverflow p3.y p2.y := rc_valid_diff_bounds h3.2 h2.2
  have hs3 : noInt64SubOverflow p2.y p1.y := rc_valid_diff_bounds h2.2 h1.2
  have hs4 : noInt64SubOverflow p3.x p2.x := rc_valid_diff_bounds h3.1 h2.1
  refine ⟨hs1, hs2, hs3, hs4, ?_⟩
  unfold crossProductSignI64
  rw [compareProductsI64_exact, i64_sub_exact_of_noOvf hs1, i64_sub_exact_of_noOvf hs2,
      i64_sub_exact_of_noOvf hs3, i64_sub_exact_of_noOvf hs4, crossProductSign64_exact]
  rfl

private theorem rc_canonicalizeSegI64_eq (p1 p2 : PointI64) :
    let (a, b) := canonicalizeSegI64 p1 p2
    (a.toPoint64, b.toPoint64) = canonicalizeSeg p1.toPoint64 p2.toPoint64 := by
  unfold canonicalizeSegI64 canonicalizeSeg PointI64.toPoint64
  dsimp only
  have hgt : decide (p2.y > p1.y) = decide (p2.y.toInt > p1.y.toInt) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt
  have heq : (p2.y == p1.y) = (p2.y.toInt == p1.y.toInt) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact Int64.toInt_inj.symm
  have hlt : decide (p2.x < p1.x) = decide (p2.x.toInt < p1.x.toInt) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt
  rw [hgt, heq, hlt]
  cases (decide (p2.y.toInt > p1.y.toInt) ||
    (p2.y.toInt == p1.y.toInt && decide (p2.x.toInt < p1.x.toInt))) <;> rfl

private theorem rc_clampI64_toInt (v lo hi : Int64) :
    (clampI64 v lo hi).toInt = clampInt v.toInt lo.toInt hi.toInt := by
  unfold clampI64 clampInt
  by_cases h1 : v < lo
  · rw [ite_eq_left h1, ite_eq_left (Int64.lt_iff_toInt_lt.mp h1)]
  · have h1' : ¬ (v.toInt < lo.toInt) := fun h => h1 (Int64.lt_iff_toInt_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : v > hi
    · rw [ite_eq_left h2, ite_eq_left (Int64.lt_iff_toInt_lt.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (Int64.lt_iff_toInt_lt.mpr h))]

private theorem rc_lerp_between_endpoints {u1 u2 uE v1 v2 : Int}
    (hne : u1 ≠ u2) (h1 : min u1 u2 ≤ uE) (h2 : uE ≤ max u1 u2) :
    let vExact : Rat := (v1 : Rat) + (((uE - u1) * (v2 - v1) : Int) : Rat) / ((u2 - u1 : Int) : Rat)
    ((min v1 v2 : Int) : Rat) ≤ vExact ∧ vExact ≤ ((max v1 v2 : Int) : Rat) := by
  dsimp only
  let t : Rat := ((uE - u1 : Int) : Rat) / ((u2 - u1 : Int) : Rat)
  have hre : (v1 : Rat) + (((uE - u1) * (v2 - v1) : Int) : Rat) / ((u2 - u1 : Int) : Rat) =
      ((1 : Rat) - t) * (v1 : Rat) + t * (v2 : Rat) := by
    dsimp only [t]
    rw [Rat.intCast_mul, Rat.intCast_sub v2 v1, Rat.div_def, Rat.div_def, rat_sub_mul,
      Rat.one_mul, rat_mul_right_comm ((uE - u1 : Int) : Rat), rat_mul_sub,
      Rat.add_comm ((v1 : Rat) - _), @Rat.sub_eq_add_neg (v1 : Rat), ← Rat.add_assoc,
      Rat.add_comm _ (v1 : Rat), Rat.add_assoc (v1 : Rat), ← Rat.sub_eq_add_neg]
  have ht_bnds : 0 ≤ t ∧ t ≤ 1 := by
    dsimp only [t]
    change (if u1 ≤ u2 then u1 else u2) ≤ uE at h1
    change uE ≤ (if u1 ≤ u2 then u2 else u1) at h2
    by_cases hp : 0 < u2 - u1
    · have hle12 : u1 ≤ u2 := Int.le_of_lt (Int.sub_pos.mp hp)
      rw [ite_eq_left hle12] at h1 h2
      exact ⟨rat_div_nonneg (Int.sub_nonneg.mpr h1) hp,
        rat_div_le_int (c := 1) hp (by rw [Int.one_mul]; exact rc_i_sub_le_sub h2 (Int.le_refl _))⟩
    · have hlt21 : u2 < u1 :=
        i_lt_of_le_ne (Int.not_lt.mp fun h => hp (Int.sub_pos.mpr h)) hne.symm
      have hn : 0 < u1 - u2 := Int.sub_pos.mpr hlt21
      rw [ite_eq_right (Int.not_le.mpr hlt21)] at h1 h2
      have hneg : ((uE - u1 : Int) : Rat) / ((u2 - u1 : Int) : Rat) =
          ((u1 - uE : Int) : Rat) / ((u1 - u2 : Int) : Rat) := by
        have h0 := rc_rat_div_cancel_mul_left (a := uE - u1) (b := u2 - u1) (c := -1) (by decide)
        rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_sub, Int.neg_sub] at h0
        exact h0.symm
      rw [hneg]
      exact ⟨rat_div_nonneg (Int.sub_nonneg.mpr h2) hn,
        rat_div_le_int (c := 1) hn (by rw [Int.one_mul]; exact rc_i_sub_le_sub (Int.le_refl _) h1)⟩
  rw [hre]
  have h1mt : 0 ≤ (1 : Rat) - t := (Rat.le_iff_sub_nonneg _ _).mp ht_bnds.2
  have hlo1 : ((min v1 v2 : Int) : Rat) ≤ (v1 : Rat) := rat_intCast_le (i_min_le_l _ _)
  have hlo2 : ((min v1 v2 : Int) : Rat) ≤ (v2 : Rat) := rat_intCast_le (i_min_le_r _ _)
  have hhi1 : (v1 : Rat) ≤ ((max v1 v2 : Int) : Rat) := rat_intCast_le (i_le_max_l _ _)
  have hhi2 : (v2 : Rat) ≤ ((max v1 v2 : Int) : Rat) := rat_intCast_le (i_le_max_r _ _)
  have hpart : ∀ c : Rat, ((1 : Rat) - t) * c + t * c = c := fun c => by
    rw [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul]
  exact ⟨by have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left hlo1 h1mt)
              (rat_mul_le_mul_of_nonneg_left hlo2 ht_bnds.1)
            rwa [hpart] at h,
    by have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left hhi1 h1mt)
         (rat_mul_le_mul_of_nonneg_left hhi2 ht_bnds.1)
       rwa [hpart] at h⟩

private theorem rc_triSign_same_pos {x y d : Int} (hd : d ≠ 0)
    (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :
    (decide (triSign (x * d) > 0) == decide (triSign (y * d) > 0)) = true := by
  have hmul : ∀ u v : Int, (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) →
      (decide (triSign u > 0) == decide (triSign v > 0)) = true := by
    intro u v huv; unfold triSign
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [hu, hv, ↓reduceIte]; rfl
    · simp only [hu, hv, Int.not_lt.mpr (Int.le_of_lt hu), Int.not_lt.mpr (Int.le_of_lt hv),
        ↓reduceIte]; rfl
  by_cases hdp : 0 < d
  · apply hmul
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨Int.mul_pos hx hdp, Int.mul_pos hy hdp⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := Int.mul_pos (Int.neg_pos_of_neg hx) hdp; rw [Int.neg_mul] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
      · have := Int.mul_pos (Int.neg_pos_of_neg hy) hdp; rw [Int.neg_mul] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
  · have hdn : d < 0 := i_lt_of_le_ne (Int.not_lt.mp hdp) hd
    apply hmul
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := Int.mul_pos hx (Int.neg_pos_of_neg hdn); rw [Int.mul_neg] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
      · have := Int.mul_pos hy (Int.neg_pos_of_neg hdn); rw [Int.mul_neg] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
    · refine Or.inl ⟨?_, ?_⟩
      · have := Int.mul_pos (Int.neg_pos_of_neg hx) (Int.neg_pos_of_neg hdn)
        rwa [Int.neg_mul_neg] at this
      · have := Int.mul_pos (Int.neg_pos_of_neg hy) (Int.neg_pos_of_neg hdn)
        rwa [Int.neg_mul_neg] at this

private theorem rc_straddle_of_opp_sign {u1 u2 uE d : Int} (hd : d ≠ 0)
    (hs : ¬((decide (triSign ((uE - u1) * d) > 0) ==
             decide (triSign ((uE - u2) * d) > 0)) = true)) :
    min u1 u2 ≤ uE ∧ uE ≤ max u1 u2 := by
  have hnl : ¬(u1 < uE ∧ u2 < uE) := fun ⟨h1, h2⟩ =>
    hs (rc_triSign_same_pos hd (Or.inl ⟨Int.sub_pos.mpr h1, Int.sub_pos.mpr h2⟩))
  have hng : ¬(uE < u1 ∧ uE < u2) := fun ⟨h1, h2⟩ =>
    hs (rc_triSign_same_pos hd (Or.inr ⟨i_sub_neg h1, i_sub_neg h2⟩))
  constructor
  · by_cases h : u1 ≤ uE
    · exact i_min_le_of_le (Or.inl h)
    · have h2 : u2 ≤ uE := Int.not_lt.mp fun h2 => hng ⟨Int.not_le.mp h, h2⟩
      exact i_min_le_of_le (Or.inr h2)
  · by_cases h : uE ≤ u1
    · exact i_le_max_of_le (Or.inl h)
    · have h2 : uE ≤ u2 := Int.not_lt.mp fun h2 => hnl ⟨Int.not_le.mp h, h2⟩
      exact i_le_max_of_le (Or.inr h2)

private theorem rc_i64_minmax_toInt (a b : Int64) :
    (if a ≤ b then a else b).toInt = min a.toInt b.toInt ∧
    (if a ≤ b then b else a).toInt = max a.toInt b.toInt := by
  constructor
  · change (if a ≤ b then a else b).toInt = (if a.toInt ≤ b.toInt then a.toInt else b.toInt)
    by_cases h : a ≤ b
    · rw [ite_eq_left h, ite_eq_left (Int64.le_iff_toInt_le.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hl => h (Int64.le_iff_toInt_le.mpr hl))]
  · change (if a ≤ b then b else a).toInt = (if a.toInt ≤ b.toInt then b.toInt else a.toInt)
    by_cases h : a ≤ b
    · rw [ite_eq_left h, ite_eq_left (Int64.le_iff_toInt_le.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hl => h (Int64.le_iff_toInt_le.mpr hl))]

private theorem rc_ite6_map_eq {α β : Type} (f : α → β)
    {c1 c2 c3 c4 c5 c6 c1' c2' c3' c4' c5' c6' : Bool}
    {e1 e2 e3 e4 e5 e6 fl : Option α} {e1' e2' e3' e4' e5' e6' fr : Option β}
    (hc1 : c1 = c1') (hc2 : c2 = c2') (hc3 : c3 = c3')
    (hc4 : c4 = c4') (hc5 : c5 = c5') (hc6 : c6 = c6')
    (h1 : c1' = true → e1.map f = e1') (h2 : c2' = true → e2.map f = e2')
    (h3 : c3' = true → e3.map f = e3') (h4 : c4' = true → e4.map f = e4')
    (h5 : c5' = true → e5.map f = e5') (h6 : c6' = true → e6.map f = e6')
    (hf : c1' = false → c2' = false → c3' = false → c4' = false → c5' = false → c6' = false →
      fl.map f = fr) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else fl).map f =
    (if c1' then e1' else if c2' then e2' else if c3' then e3' else if c4' then e4'
     else if c5' then e5' else if c6' then e6' else fr) := by
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  cases c1'
  · cases c2'
    · cases c3'
      · cases c4'
        · cases c5'
          · cases c6'
            · exact hf rfl rfl rfl rfl rfl rfl
            · exact h6 rfl
          · exact h5 rfl
        · exact h4 rfl
      · exact h3 rfl
    · exact h2 rfl
  · exact h1 rfl

private theorem rc_ite2_vert_map {α β : Type} (f : α → β) {bx bx' bp bp' : Bool}
    {ep fl f2 : Option α} {ep' fr f2' : Option β}
    (hbx : bx = true) (hbx' : bx' = true) (hbp : bp = false) (hbp' : bp' = false)
    (h : fl.map f = fr) :
    (if bx then (if bp then ep else fl) else f2).map f =
    (if bx' then (if bp' then ep' else fr) else f2') := by
  rw [hbx, hbx', hbp, hbp']; exact h

private theorem rc_ite2_horz_map {α β : Type} (f : α → β) {bx bx' by_ by_' bp bp' : Bool}
    {ex ep fl f2 : Option α} {ex' ep' fr f2' : Option β}
    (hbx : bx = false) (hbx' : bx' = false) (hby : by_ = true) (hby' : by_' = true)
    (hbp : bp = false) (hbp' : bp' = false) (h : fl.map f = fr) :
    (if bx then ex else if by_ then (if bp then ep else fl) else f2).map f =
    (if bx' then ex' else if by_' then (if bp' then ep' else fr) else f2') := by
  rw [hbx, hbx', hby, hby', hbp, hbp']; exact h

private theorem rc_axis_clamp_toInt (au bu av bv uE v3 v4 : Int64)
    (hau : ValidCoord au.toInt) (hbu : ValidCoord bu.toInt)
    (hav : ValidCoord av.toInt) (hbv : ValidCoord bv.toInt) (huE : ValidCoord uE.toInt)
    (hne : au.toInt ≠ bu.toInt)
    (hstrad : min au.toInt bu.toInt ≤ uE.toInt ∧ uE.toInt ≤ max au.toInt bu.toInt) :
    let vExact : Rat := (av.toInt : Rat) +
      (((uE.toInt - au.toInt) * (bv.toInt - av.toInt) : Int) : Rat) /
        ((bu.toInt - au.toInt : Int) : Rat)
    (clampI64 (av + roundDivExact128By64 av (uE - au) (bv - av) (bu - au))
      (if v3 ≤ v4 then v3 else v4) (if v3 ≤ v4 then v4 else v3)).toInt =
    clampInt (roundEvenRat vExact) (min v3.toInt v4.toInt) (max v3.toInt v4.toInt) := by
  dsimp only
  have hsub1 : noInt64SubOverflow uE au := rc_valid_diff_bounds huE hau
  have hsub2 : noInt64SubOverflow bv av := rc_valid_diff_bounds hbv hav
  have hsub3 : noInt64SubOverflow bu au := rc_valid_diff_bounds hbu hau
  let vExact : Rat := (av.toInt : Rat) +
    (((uE.toInt - au.toInt) * (bv.toInt - av.toInt) : Int) : Rat) /
      ((bu.toInt - au.toInt : Int) : Rat)
  have hv_in : ((min av.toInt bv.toInt : Int) : Rat) ≤ vExact ∧
      vExact ≤ ((max av.toInt bv.toInt : Int) : Rat) :=
    rc_lerp_between_endpoints hne hstrad.1 hstrad.2
  have hr := roundEvenRat_mono_bounds hv_in.1 hv_in.2
  have hrv : ValidCoord (roundEvenRat vExact) :=
    ⟨Int.le_trans (i_le_min hav.1 hbv.1) hr.1, Int.le_trans hr.2 (i_max_le hav.2 hbv.2)⟩
  have hdv_eq : (roundDivExact128By64 av (uE - au) (bv - av) (bu - au)).toInt =
      roundEvenRat vExact - av.toInt := by
    have hdu_ne : (bu - au).toInt ≠ 0 := by
      rw [i64_sub_exact_of_noOvf hsub3]
      exact fun h => hne (Int.eq_of_sub_eq_zero h).symm
    have hdu_pos : 0 < (bu - au).toInt.natAbs := Int.natAbs_pos.mpr hdu_ne
    have hu_le : (uE - au).toInt.natAbs ≤ (bu - au).toInt.natAbs := by
      rw [i64_sub_exact_of_noOvf hsub1, i64_sub_exact_of_noOvf hsub3]
      by_cases hle : au.toInt ≤ bu.toInt
      · have h1 : au.toInt ≤ uE.toInt := by
          have h1' := hstrad.1
          change (if au.toInt ≤ bu.toInt then au.toInt else bu.toInt) ≤ uE.toInt at h1'
          rwa [ite_eq_left hle] at h1'
        have h2 : uE.toInt ≤ bu.toInt := by
          have h2' := hstrad.2
          change uE.toInt ≤ (if au.toInt ≤ bu.toInt then bu.toInt else au.toInt) at h2'
          rwa [ite_eq_left hle] at h2'
        have hnn1 : 0 ≤ uE.toInt - au.toInt := Int.sub_nonneg.mpr h1
        have hnn2 : 0 ≤ bu.toInt - au.toInt := Int.sub_nonneg.mpr hle
        exact Int.ofNat_le.mp (by
          rw [Int.natAbs_of_nonneg hnn1, Int.natAbs_of_nonneg hnn2]
          exact Int.sub_le_sub_right h2 au.toInt)
      · have hgt : bu.toInt ≤ au.toInt := Int.le_of_lt (Int.not_le.mp hle)
        have h1 : bu.toInt ≤ uE.toInt := by
          have h1' := hstrad.1
          change (if au.toInt ≤ bu.toInt then au.toInt else bu.toInt) ≤ uE.toInt at h1'
          rwa [ite_eq_right hle] at h1'
        have h2 : uE.toInt ≤ au.toInt := by
          have h2' := hstrad.2
          change uE.toInt ≤ (if au.toInt ≤ bu.toInt then bu.toInt else au.toInt) at h2'
          rwa [ite_eq_right hle] at h2'
        have hnp1 : uE.toInt - au.toInt ≤ 0 := i_sub_nonpos h2
        have hnp2 : bu.toInt - au.toInt ≤ 0 := i_sub_nonpos hgt
        exact Int.ofNat_le.mp (by
          rw [i_natAbs_of_nonpos hnp1, i_natAbs_of_nonpos hnp2]
          exact Int.neg_le_neg (Int.sub_le_sub_right h1 au.toInt))
    have hbv_lt : (bv - av).toInt.natAbs < 2^62 := validCoord_sub_natAbs_lt hbv hav
    have hquot : ((uE - au).toInt * (bv - av).toInt).natAbs <
        2^62 * (bu - au).toInt.natAbs := by
      rw [Int.natAbs_mul, Nat.mul_comm (2^62)]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hu_le)
        (Nat.mul_lt_mul_of_pos_left hbv_lt hdu_pos)
    have hmain := (roundDivExact128By64_exact av (uE - au) (bv - av) (bu - au) hdu_pos hquot).2.2
    rw [i64_sub_exact_of_noOvf hsub1, i64_sub_exact_of_noOvf hsub2,
      i64_sub_exact_of_noOvf hsub3] at hmain
    have := congrArg (· - av.toInt) hmain
    rwa [rc_i_add_sub_cancel_l'] at this
  have hadd_ok : noInt64AddOverflow av (roundDivExact128By64 av (uE - au) (bv - av) (bu - au)) := by
    unfold noInt64AddOverflow; rw [hdv_eq, rc_i_add_sub_cancel_l]
    exact rc_valid_i64_bounds hrv
  have hmm := rc_i64_minmax_toInt v3 v4
  rw [rc_clampI64_toInt, rc_int64_add_exact hadd_ok, hdv_eq, rc_i_add_sub_cancel_l, hmm.1, hmm.2]

private theorem rc_col_map_eq (p a b : PointI64) :
    (if pointI64Eq2D p a || pointI64Eq2D p b then some p
     else if a.y == b.y then
       if decide (p.x > a.x) == decide (p.x < b.x) then some p else none
     else if decide (p.y > a.y) == decide (p.y < b.y) then some p else none).map
      PointI64.toPoint64 =
    (if p.toPoint64.eq2D a.toPoint64 || p.toPoint64.eq2D b.toPoint64 then some p.toPoint64
     else if a.toPoint64.y == b.toPoint64.y then
       if decide (p.toPoint64.x > a.toPoint64.x) == decide (p.toPoint64.x < b.toPoint64.x) then
         some p.toPoint64
       else none
     else if decide (p.toPoint64.y > a.toPoint64.y) == decide (p.toPoint64.y < b.toPoint64.y) then
       some p.toPoint64
     else none) := by
  have heqI : ∀ x y : Int64, (x == y) = (x.toInt == y.toInt) :=
    fun x y => Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact Int64.toInt_inj.symm)
  have hltI : ∀ x y : Int64, decide (x < y) = decide (x.toInt < y.toInt) :=
    fun x y => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt)
  have heq2d : ∀ x y : PointI64, pointI64Eq2D x y = x.toPoint64.eq2D y.toPoint64 := by
    intro x y; unfold pointI64Eq2D Point64.eq2D PointI64.toPoint64; rw [heqI, heqI]
  rw [heq2d, heq2d]
  cases (p.toPoint64.eq2D a.toPoint64 || p.toPoint64.eq2D b.toPoint64)
  · unfold PointI64.toPoint64; dsimp only
    rw [heqI, hltI, hltI, hltI, hltI]
    cases (a.y.toInt == b.y.toInt)
    · cases (decide (p.y.toInt > a.y.toInt) == decide (p.y.toInt < b.y.toInt)) <;> rfl
    · cases (decide (p.x.toInt > a.x.toInt) == decide (p.x.toInt < b.x.toInt)) <;> rfl
  · rfl

private theorem rc_strad_axis_vert {p1 p2 p3 p4 : PointI64}
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y)
    (hs1 : (decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = false) :
    min p1.x.toInt p2.x.toInt ≤ p3.x.toInt ∧ p3.x.toInt ≤ max p1.x.toInt p2.x.toInt := by
  have hxe : p3.x.toInt = p4.x.toInt := by rw [hx]
  have hs1n : ¬((decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = true) := by
    rw [hs1]; decide
  have hc1' : cross2 p1.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.x.toInt - p1.x.toInt) * (p4.y.toInt - p3.y.toInt) := by
    unfold cross2 PointI64.toPoint64; dsimp only; rw [hxe, Int.sub_self, Int.mul_zero, Int.sub_zero]
  have hc2' : cross2 p2.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.x.toInt - p2.x.toInt) * (p4.y.toInt - p3.y.toInt) := by
    unfold cross2 PointI64.toPoint64; dsimp only; rw [hxe, Int.sub_self, Int.mul_zero, Int.sub_zero]
  have hdy_ne : p4.y.toInt - p3.y.toInt ≠ 0 := fun h =>
    hny (Int64.toInt_inj.mp (Int.eq_of_sub_eq_zero h).symm)
  rw [crossProductSign64_exact, crossProductSign64_exact, hc1', hc2'] at hs1n
  exact rc_straddle_of_opp_sign hdy_ne hs1n

private theorem rc_strad_axis_horz {p1 p2 p3 p4 : PointI64}
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x)
    (hs1 : (decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = false) :
    min p1.y.toInt p2.y.toInt ≤ p3.y.toInt ∧ p3.y.toInt ≤ max p1.y.toInt p2.y.toInt := by
  have hye : p3.y.toInt = p4.y.toInt := by rw [hy]
  have hs1n : ¬((decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = true) := by
    rw [hs1]; decide
  have hc1' : cross2 p1.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.y.toInt - p1.y.toInt) * (-(p4.x.toInt - p3.x.toInt)) := by
    unfold cross2 PointI64.toPoint64; dsimp only
    rw [hye, Int.sub_self, Int.mul_zero, Int.zero_sub, Int.mul_neg]
  have hc2' : cross2 p2.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.y.toInt - p2.y.toInt) * (-(p4.x.toInt - p3.x.toInt)) := by
    unfold cross2 PointI64.toPoint64; dsimp only
    rw [hye, Int.sub_self, Int.mul_zero, Int.zero_sub, Int.mul_neg]
  have hdx_ne : -(p4.x.toInt - p3.x.toInt) ≠ 0 := fun h =>
    hnx (Int64.toInt_inj.mp (Int.eq_of_sub_eq_zero (Int.neg_eq_zero.mp h)).symm)
  rw [crossProductSign64_exact, crossProductSign64_exact, hc1', hc2'] at hs1n
  exact rc_straddle_of_opp_sign hdx_ne hs1n

private theorem getSegmentIntersectionI64_128_eq_exact (p1 p2 p3 p4 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    (getSegmentIntersectionI64_128 p1 p2 p3 p4).map PointI64.toPoint64 =
      getSegmentIntersectionExact p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 := by
  have hc1 := (rc_crossProductSignI64_exact p1 p3 p4 h1 h3 h4).2.2.2.2
  have hc2 := (rc_crossProductSignI64_exact p2 p3 p4 h2 h3 h4).2.2.2.2
  have hc3 := (rc_crossProductSignI64_exact p3 p1 p2 h3 h1 h2).2.2.2.2
  have hc4 := (rc_crossProductSignI64_exact p4 p1 p2 h4 h1 h2).2.2.2.2
  unfold getSegmentIntersectionI64_128 getSegmentIntersectionExact
  dsimp only
  apply rc_ite6_map_eq PointI64.toPoint64 (by rw [hc1]) (by rw [hc2]) (by rw [hc1, hc2])
    (by rw [hc3]) (by rw [hc4]) (by rw [hc3, hc4])
  · intro _; rw [hc2]; cases (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 == 0)
    · exact rc_col_map_eq p1 p3 p4
    · rfl
  · intro _; exact rc_col_map_eq p2 p3 p4
  · intro _; rfl
  · intro _; exact rc_col_map_eq p3 p1 p2
  · intro _; exact rc_col_map_eq p4 p1 p2
  · intro _; rfl
  · intro _ _ hs1 _ _ _
    have hcan := rc_canonicalizeSegI64_eq p1 p2
    rcases hcab : canonicalizeSegI64 p1 p2 with ⟨a, b⟩
    rw [hcab] at hcan; dsimp only at hcan
    have hpair : (a = p1 ∧ b = p2) ∨ (a = p2 ∧ b = p1) := by
      unfold canonicalizeSegI64 at hcab
      by_cases hc : (decide (p2.y > p1.y) || (p2.y == p1.y && decide (p2.x < p1.x))) = true
      · rw [ite_eq_left hc] at hcab; injection hcab with ha hb; exact Or.inr ⟨ha.symm, hb.symm⟩
      · rw [ite_eq_right hc] at hcab; injection hcab with ha hb; exact Or.inl ⟨ha.symm, hb.symm⟩
    rcases (hpair.elim (fun ⟨ha, hb⟩ => And.intro (ha ▸ h1) (hb ▸ h2))
      (fun ⟨ha, hb⟩ => And.intro (ha ▸ h2) (hb ▸ h1))) with ⟨hav, hbv⟩
    rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · have hxe : p3.x.toInt = p4.x.toInt := by rw [hx]
      by_cases hpx : p1.x.toInt = p2.x.toInt
      · rw [beq_iff_eq.mpr hx, ite_eq_left rfl, beq_iff_eq.mpr (Int64.toInt_inj.mp hpx),
          ite_eq_left rfl]
        unfold PointI64.toPoint64; dsimp only
        rw [beq_iff_eq.mpr hxe, ite_eq_left rfl, beq_iff_eq.mpr hpx, ite_eq_left rfl]; rfl
      · have hax_ne : a.x.toInt ≠ b.x.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hpx) (fun ⟨ha, hb⟩ => ha ▸ hb ▸ Ne.symm hpx)
        have hstrad12 := rc_strad_axis_vert hx hny hs1
        have hstrad_x : min a.x.toInt b.x.toInt ≤ p3.x.toInt ∧
            p3.x.toInt ≤ max a.x.toInt b.x.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hstrad12)
            (fun ⟨ha, hb⟩ => by rw [ha, hb, rc_i_min_comm, rc_i_max_comm]; exact hstrad12)
        have hpxi : p1.x ≠ p2.x := fun h => hpx (by rw [h])
        apply rc_ite2_vert_map PointI64.toPoint64 (beq_iff_eq.mpr hx) (beq_iff_eq.mpr hxe)
          (beq_false_of_ne hpxi) (beq_false_of_ne hpx)
        rw [← hcan]; dsimp only [PointI64.toPoint64, Option.map_some]
        have hy_fin := rc_axis_clamp_toInt a.x b.x a.y b.y p3.x p3.y p4.y
          hav.1 hbv.1 hav.2 hbv.2 h3.1 hax_ne hstrad_x
        exact congrArg some (by rw [hy_fin]; rfl)
    · have hye : p3.y.toInt = p4.y.toInt := by rw [hy]
      have hnxI : p3.x.toInt ≠ p4.x.toInt := fun h => hnx (Int64.toInt_inj.mp h)
      by_cases hpy : p1.y.toInt = p2.y.toInt
      · have hneF : ¬(false = true) := by decide
        rw [beq_false_of_ne hnx, ite_eq_right hneF, beq_iff_eq.mpr hy, ite_eq_left rfl,
          beq_iff_eq.mpr (Int64.toInt_inj.mp hpy), ite_eq_left rfl]
        unfold PointI64.toPoint64; dsimp only
        rw [beq_false_of_ne hnxI, ite_eq_right hneF, beq_iff_eq.mpr hye, ite_eq_left rfl,
          beq_iff_eq.mpr hpy, ite_eq_left rfl]; rfl
      · have hay_ne : a.y.toInt ≠ b.y.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hpy) (fun ⟨ha, hb⟩ => ha ▸ hb ▸ Ne.symm hpy)
        have hstrad12 := rc_strad_axis_horz hy hnx hs1
        have hstrad_y : min a.y.toInt b.y.toInt ≤ p3.y.toInt ∧
            p3.y.toInt ≤ max a.y.toInt b.y.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hstrad12)
            (fun ⟨ha, hb⟩ => by rw [ha, hb, rc_i_min_comm, rc_i_max_comm]; exact hstrad12)
        have hpyi : p1.y ≠ p2.y := fun h => hpy (by rw [h])
        apply rc_ite2_horz_map PointI64.toPoint64 (beq_false_of_ne hnx) (beq_false_of_ne hnxI)
          (beq_iff_eq.mpr hy) (beq_iff_eq.mpr hye) (beq_false_of_ne hpyi) (beq_false_of_ne hpy)
        rw [← hcan]; dsimp only [PointI64.toPoint64, Option.map_some]
        have hx_fin := rc_axis_clamp_toInt a.y b.y a.x b.x p3.y p3.x p4.x
          hav.2 hbv.2 hav.1 hbv.1 h3.2 hay_ne hstrad_y
        exact congrArg some (by rw [hx_fin]; rfl)

public section

/--
  **TRACK B HEADLINE THEOREM (`getSegmentIntersectionI64_128_exact`)**:
  Across ALL `ValidI64` (`±MAX_COORD`) inputs and any non-degenerate axis-aligned edge `[p3, p4]`:
  1. ZERO `Int64` subtraction or addition overflow;
  2. Returns `none` iff `¬ SegsIntersectSpecQ ... true`;
  3. Returns `some ip` with `ValidI64 ip`, `SegsIntersectSpecQ ... true`, `onAxisAlignedEdge`,
     EXACT `0` normal error, AND `≤ 1/2` tangential error relative to `exactCrossingQ`!
-/
theorem getSegmentIntersectionI64_128_exact (p1 p2 p3 p4 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    match getSegmentIntersectionI64_128 p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true
    | some ip =>
      ValidI64 ip ∧
      SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true ∧
      onAxisAlignedEdge ip.toPoint64 p3.toPoint64 p4.toPoint64 ∧
      let (qx, qy) := exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
      (p3.x = p4.x → ip.x = p3.x ∧ ratAbs ((ip.y.toInt : Rat) - qy) ≤ (1 : Rat) / 2) ∧
      (p3.y = p4.y → ip.y = p3.y ∧ ratAbs ((ip.x.toInt : Rat) - qx) ≤ (1 : Rat) / 2) := by
  have haxis64 : (p3.toPoint64.x = p4.toPoint64.x ∧ p3.toPoint64.y ≠ p4.toPoint64.y) ∨
      (p3.toPoint64.y = p4.toPoint64.y ∧ p3.toPoint64.x ≠ p4.toPoint64.x) := by
    unfold PointI64.toPoint64
    rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · left; exact ⟨by rw [hx], fun h => hny (Int64.toInt_inj.mp h)⟩
    · right; exact ⟨by rw [hy], fun h => hnx (Int64.toInt_inj.mp h)⟩
  have hsp := getSegmentIntersectionExact_spec
    p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 haxis64
  have heq := getSegmentIntersectionI64_128_eq_exact p1 p2 p3 p4 h1 h2 h3 h4 haxis
  cases hres : getSegmentIntersectionI64_128 p1 p2 p3 p4 with
  | none =>
    rw [hres] at heq; dsimp only [Option.map_none] at heq; rw [← heq] at hsp; exact hsp
  | some ip =>
    rw [hres] at heq; dsimp only [Option.map_some] at heq; rw [← heq] at hsp
    have hip_valid : ValidI64 ip := by
      unfold ValidI64 at h3 h4 ⊢
      have hon := hsp.2.1
      unfold onAxisAlignedEdge PointI64.toPoint64 at hon; dsimp only at hon
      rcases hon with hv | hh
      · exact ⟨hv.2.1 ▸ h3.1, Int.le_trans (i_le_min h3.2.1 h4.2.1) hv.2.2.1,
          Int.le_trans hv.2.2.2 (i_max_le h3.2.2 h4.2.2)⟩
      · exact ⟨⟨Int.le_trans (i_le_min h3.1.1 h4.1.1) hh.2.2.1,
          Int.le_trans hh.2.2.2 (i_max_le h3.1.2 h4.1.2)⟩, hh.2.1 ▸ h3.2⟩
    refine ⟨hip_valid, hsp.1, hsp.2.1, ?_, ?_⟩
    · intro hx
      have hv := hsp.2.2.1 (by unfold PointI64.toPoint64; rw [hx])
      exact ⟨Int64.toInt_inj.mp hv.1, hv.2⟩
    · intro hy
      have hh := hsp.2.2.2 (by unfold PointI64.toPoint64; rw [hy])
      exact ⟨Int64.toInt_inj.mp hh.1, hh.2⟩

theorem rectClip_crossProductSignI64_exact (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.y p2.y ∧
    noInt64SubOverflow p2.y p1.y ∧ noInt64SubOverflow p3.x p2.x ∧
    crossProductSignI64 p1 p2 p3 = crossProductSign64 p1.toPoint64 p2.toPoint64 p3.toPoint64 :=
  rc_crossProductSignI64_exact p1 p2 p3 h1 h2 h3

end

end LeanQbe.T.Examples.Clipper2.Proofs
