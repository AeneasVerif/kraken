/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.ProfilesCert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Pure Mathematical Soundness & Edge-TNP Theorems for Phase-2 `ProfilesCert`
  (`BRep/Proofs/ProfilesCertMath.lean`)

100% `<= std3`, `0 sorry`, zero Mathlib pure theorems backing `BRep/Src/ProfilesCert.lean`:
* `arc2d_exact_circle_sound`: exact positive-radius equal-distance circle incidence &
  perpendicular-bisector identity for `EntityArc2D`.
* `revolve_profile_bounds_sound`: closed half-plane confinement (`r >= 0`), positive radial
  extent, and strictly positive squared length on every profile edge (including closing edge).
* `mirror_det_flip_sound`, `householder_det_neg`, `householder_eq_implies_det_neg`,
  `basis3_neg_v_det_neg`, `basis3_neg_w_det_neg`, `basis3_swap_uv_det_neg`,
  `basis3_restored_det_neg`, and `householder_restored_preserves_det`: exact `det = -1` Householder
  reflection across `m.normal`, signed-permutation right-handed restoration, and `i64` no-overflow
  bounds.
* `edgeKeyCmp_values`, `edgeKeyCmp_eq_one_iff`, `edgeKeyCmp_gt_iff_lt`, `edgeKeyLt_irrefl`,
  `edgeKeyLt_trans`, `edgeKeyLt_asymm`, `edgeKey_face_pair_sym`, `edgeKey_orient_inv`,
  `edgeTableSorted_of_adj`, `edgeTableSorted_unique_keys`, and `edge_lineage_tnp_immune`:
  Dune 3D `R02` edge-level TNP total order, unordered face-pair symmetry, orientation-flip
  invariance, and global collision-free provenance immunity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Elementary `Int` Square & Non-Zero Helpers -/

private theorem int_mul_self_nonneg_prof (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have : x * x = (-x) * (-x) := by
      rw [Int.neg_mul_neg]
    rw [this]
    exact Int.mul_nonneg hnx hnx

private theorem int_mul_self_pos_of_ne_zero_prof {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hpos : 0 < x
  · exact Int.mul_pos hpos hpos
  · have hneg : 0 < -x := by omega
    have : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [this]
    exact Int.mul_pos hneg hneg

private theorem int_sq_le_prof {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B) :
    x * x ≤ B * B := by
  have h1 : 0 ≤ B - x := by omega
  have h2 : 0 ≤ B + x := by omega
  have h3 : 0 ≤ (B - x) * (B + x) := Int.mul_nonneg h1 h2
  have h4 : (B - x) * (B + x) = B * B - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x B]
    omega
  omega

private theorem int_abs_mul_le_prof {a b A B : Int} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hAB : 0 ≤ A * B := Int.mul_nonneg hA hB
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hle : a * b ≤ A * B :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right ha2 hb)
          (Int.mul_le_mul_of_nonneg_left hb2 hA)
      exact ⟨by have := Int.mul_nonneg ha hb; omega, hle⟩
    · have hnb : 0 ≤ -b := by omega
      have hle : a * (-b) ≤ A * B :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right ha2 hnb)
          (Int.mul_le_mul_of_nonneg_left (by omega) hA)
      have h0 : 0 ≤ a * (-b) := Int.mul_nonneg ha hnb
      rw [Int.mul_neg] at hle h0
      omega
  · have hna : 0 ≤ -a := by omega
    by_cases hb : 0 ≤ b
    · have hle : (-a) * b ≤ A * B :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) hb)
          (Int.mul_le_mul_of_nonneg_left hb2 hA)
      have h0 : 0 ≤ (-a) * b := Int.mul_nonneg hna hb
      rw [Int.neg_mul] at hle h0
      omega
    · have hnb : 0 ≤ -b := by omega
      have hle : (-a) * (-b) ≤ A * B :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) hnb)
          (Int.mul_le_mul_of_nonneg_left (by omega) hA)
      have h0 : 0 ≤ (-a) * (-b) := Int.mul_nonneg hna hnb
      rw [Int.neg_mul_neg] at hle h0
      omega

/-! ## 2. Exact 2D Circular Arc Soundness (`EntityArc2D`) -/

/-- Exact equal-radius squared distance bound (`<= 2^43 << 2^63`) under `arcCoordBounded`. -/
public theorem arc2d_sqDist_bounds {px py cx cy : Int}
    (hpx : arcCoordBounded px) (hpy : arcCoordBounded py)
    (hcx : arcCoordBounded cx) (hcy : arcCoordBounded cy) :
    0 ≤ arcSqDist px py cx cy ∧ arcSqDist px py cx cy ≤ 2 * (2097152 * 2097152) := by
  unfold arcCoordBounded profArcCoordBound at hpx hpy hcx hcy
  unfold arcSqDist
  have hx0 : 0 ≤ (px - cx) * (px - cx) := int_mul_self_nonneg_prof _
  have hy0 : 0 ≤ (py - cy) * (py - cy) := int_mul_self_nonneg_prof _
  have hx1 : (px - cx) * (px - cx) ≤ 2097152 * 2097152 :=
    int_sq_le_prof (by omega) (by omega)
  have hy1 : (py - cy) * (py - cy) ≤ 2097152 * 2097152 :=
    int_sq_le_prof (by omega) (by omega)
  omega

/-- **Ref Soundness Theorem (`arc2d_exact_circle_sound`):**
Every certified `BrepArc2DCert` defines a positive-radius circle centered at `(cx, cy)` passing
exactly through both `(sx, sy)` and `(ex, ey)`, with `(cx, cy)` lying on the exact rational
perpendicular bisector of start and end and valid orientation bit `ccw in {0, 1}`. -/
public theorem arc2d_exact_circle_sound {a : Arc2DCertModel} (h : Arc2DCertOk a) :
    (∃ r2 : Int, 0 < r2 ∧
      (a.sx - a.cx) * (a.sx - a.cx) + (a.sy - a.cy) * (a.sy - a.cy) = r2 ∧
      (a.ex - a.cx) * (a.ex - a.cx) + (a.ey - a.cy) * (a.ey - a.cy) = r2) ∧
    (a.sx ≠ a.cx ∨ a.sy ≠ a.cy) ∧
    (a.ex ≠ a.cx ∨ a.ey ≠ a.cy) ∧
    (a.ccw = 0 ∨ a.ccw = 1) ∧
    2 * (a.cx * (a.ex - a.sx) + a.cy * (a.ey - a.sy)) =
      (a.ex * a.ex + a.ey * a.ey) - (a.sx * a.sx + a.sy * a.sy) := by
  rcases h with ⟨_, _, _, _, _, _, hccw0, hccw1, hpos, heq⟩
  unfold arcSqDist at hpos heq
  refine ⟨⟨(a.sx - a.cx) * (a.sx - a.cx) + (a.sy - a.cy) * (a.sy - a.cy),
      hpos, rfl, heq.symm⟩, ?_, ?_, by omega, ?_⟩
  · by_cases hx : a.sx = a.cx
    · right; intro hy; rw [hx, hy] at hpos; simp at hpos
    · exact Or.inl hx
  · by_cases hx : a.ex = a.cx
    · right; intro hy; rw [hx, hy] at heq; simp at heq; omega
    · exact Or.inl hx
  · grind

#assert_std3 arc2d_sqDist_bounds
#assert_std3 arc2d_exact_circle_sound

/-! ## 3. Exact Lathe / Revolve Profile Soundness (`GroupLathe` / `GroupRevolve`) -/

/-- **Ref Soundness Theorem (`revolve_profile_bounds_sound`):**
Every certified `GroupLathe` / `GroupRevolve` profile has `>= 3` vertices, stays strictly in the
closed half-plane `0 <= r <= 2^20`, `|z| <= 2^20` (never crossing the revolve axis), attains
strictly positive radius `r > 0`, and has strictly positive squared length on every edge
(including the closing edge `pts[n - 1] -> pts[0]`). -/
public theorem revolve_profile_bounds_sound {pts : List RevolveProfilePtModel} {sweepFlag : Int}
    (h : RevolveProfileOk pts sweepFlag) :
    3 ≤ pts.length ∧
    (sweepFlag = 0 ∨ sweepFlag = 1) ∧
    (∀ (i : Nat) (hi : i < pts.length),
      0 ≤ (pts[i]'hi).r ∧ (pts[i]'hi).r ≤ profRevCoordBound ∧
      -profRevCoordBound ≤ (pts[i]'hi).z ∧ (pts[i]'hi).z ≤ profRevCoordBound) ∧
    (∃ (i : Nat) (hi : i < pts.length), 0 < (pts[i]'hi).r) ∧
    (∀ (i : Nat) (hi : i < pts.length),
      let j := (i + 1) % pts.length
      ∀ (hj : j < pts.length),
        0 < ((pts[j]'hj).r - (pts[i]'hi).r) * ((pts[j]'hj).r - (pts[i]'hi).r) +
            ((pts[j]'hj).z - (pts[i]'hi).z) * ((pts[j]'hj).z - (pts[i]'hi).z)) := by
  rcases h with ⟨hLen, hSw0, hSw1, hBnd, hPos, hAdj, hClose⟩
  refine ⟨hLen, by omega, hBnd, hPos, fun i hi hj => ?_⟩
  have hNe : (pts[(i + 1) % pts.length]'hj).r ≠ (pts[i]'hi).r ∨
      (pts[(i + 1) % pts.length]'hj).z ≠ (pts[i]'hi).z := by
    by_cases hlast : i + 1 < pts.length
    · have hmod : (i + 1) % pts.length = i + 1 := Nat.mod_eq_of_lt hlast
      rcases hAdj i hlast with hr | hz
      · exact Or.inl (by simp only [hmod]; exact hr.symm)
      · exact Or.inr (by simp only [hmod]; exact hz.symm)
    · have hiEq : i = pts.length - 1 := by omega
      have hmod : (i + 1) % pts.length = 0 := by
        rw [show i + 1 = pts.length by omega, Nat.mod_self]
      rcases hClose (by omega) (by omega) with hr | hz
      · left; simp only [hmod]; subst hiEq; exact hr.symm
      · right; simp only [hmod]; subst hiEq; exact hz.symm
  have hr0 := int_mul_self_nonneg_prof ((pts[(i + 1) % pts.length]'hj).r - (pts[i]'hi).r)
  have hz0 := int_mul_self_nonneg_prof ((pts[(i + 1) % pts.length]'hj).z - (pts[i]'hi).z)
  rcases hNe with hr | hz
  · have hpos := int_mul_self_pos_of_ne_zero_prof (x := (pts[(i + 1) % pts.length]'hj).r -
      (pts[i]'hi).r) (by omega)
    omega
  · have hpos := int_mul_self_pos_of_ne_zero_prof (x := (pts[(i + 1) % pts.length]'hj).z -
      (pts[i]'hi).z) (by omega)
    omega

#assert_std3 revolve_profile_bounds_sound

/-! ## 4. Exact `GroupMirror` (`det = -1`) Householder Reflection Soundness -/

/-- Exact component-wise no-overflow bounds for every intermediate product and minor in
`profBasis3Det b` when `profBasis3Bounded b` (`|c[i]| <= 4096`). -/
public theorem profBasis3Det_bounds {b : ProfBasis3} (hb : profBasis3Bounded b) :
    let m0 := b.v.y * b.w.z - b.v.z * b.w.y
    let m1 := b.v.x * b.w.z - b.v.z * b.w.x
    let m2 := b.v.x * b.w.y - b.v.y * b.w.x
    (-(2 * 16777216) ≤ m0 ∧ m0 ≤ 2 * 16777216) ∧
    (-(2 * 16777216) ≤ m1 ∧ m1 ≤ 2 * 16777216) ∧
    (-(2 * 16777216) ≤ m2 ∧ m2 ≤ 2 * 16777216) ∧
    (-(4096 * (2 * 16777216)) ≤ b.u.x * m0 ∧ b.u.x * m0 ≤ 4096 * (2 * 16777216)) ∧
    (-(4096 * (2 * 16777216)) ≤ b.u.y * m1 ∧ b.u.y * m1 ≤ 4096 * (2 * 16777216)) ∧
    (-(4096 * (2 * 16777216)) ≤ b.u.z * m2 ∧ b.u.z * m2 ≤ 4096 * (2 * 16777216)) ∧
    (-(3 * (4096 * (2 * 16777216))) ≤ profBasis3Det b ∧
      profBasis3Det b ≤ 3 * (4096 * (2 * 16777216))) := by
  rcases hb with ⟨⟨hux1, hux2, huy1, huy2, huz1, huz2⟩,
    ⟨hvx1, hvx2, hvy1, hvy2, hvz1, hvz2⟩,
    ⟨hwx1, hwx2, hwy1, hwy2, hwz1, hwz2⟩⟩
  unfold profMirrorCoordBound at *
  have hp0 := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega) hvy1 hvy2 hwz1 hwz2
  have hp1 := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega) hvz1 hvz2 hwy1 hwy2
  have hp2 := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega) hvx1 hvx2 hwz1 hwz2
  have hp3 := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega) hvz1 hvz2 hwx1 hwx2
  have hp4 := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega) hvx1 hvx2 hwy1 hwy2
  have hp5 := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega) hvy1 hvy2 hwx1 hwx2
  have hm0 : -(2 * 16777216) ≤ b.v.y * b.w.z - b.v.z * b.w.y ∧
      b.v.y * b.w.z - b.v.z * b.w.y ≤ 2 * 16777216 := by omega
  have hm1 : -(2 * 16777216) ≤ b.v.x * b.w.z - b.v.z * b.w.x ∧
      b.v.x * b.w.z - b.v.z * b.w.x ≤ 2 * 16777216 := by omega
  have hm2 : -(2 * 16777216) ≤ b.v.x * b.w.y - b.v.y * b.w.x ∧
      b.v.x * b.w.y - b.v.y * b.w.x ≤ 2 * 16777216 := by omega
  have ht0 := int_abs_mul_le_prof (A := 4096) (B := 2 * 16777216) (by omega) (by omega)
    hux1 hux2 hm0.1 hm0.2
  have ht1 := int_abs_mul_le_prof (A := 4096) (B := 2 * 16777216) (by omega) (by omega)
    huy1 huy2 hm1.1 hm1.2
  have ht2 := int_abs_mul_le_prof (A := 4096) (B := 2 * 16777216) (by omega) (by omega)
    huz1 huz2 hm2.1 hm2.2
  refine ⟨hm0, hm1, hm2, ht0, ht1, ht2, ?_⟩
  unfold profBasis3Det
  omega

/-- Exact no-overflow bounds for cleared-denominator Householder reflection terms
`||n||^2 * r` and `H_n(v) = ||n||^2 * v - 2 * (n · v) * n` when `|n_i|, |v_i|, |r_i| <= 4096`. -/
public theorem profHouseholder_terms_bounds {n v r : ProfVec3}
    (hn : profVec3Bounded n) (hv : profVec3Bounded v) (hr : profVec3Bounded r) :
    let n2 := profVec3NormSq n
    let hs := profHouseholderScaled n v
    let sr := profVec3Scale n2 r
    (0 ≤ n2 ∧ n2 ≤ 3 * 16777216) ∧
    (-(3 * 16777216 * 4096) ≤ sr.x ∧ sr.x ≤ 3 * 16777216 * 4096) ∧
    (-(3 * 16777216 * 4096) ≤ sr.y ∧ sr.y ≤ 3 * 16777216 * 4096) ∧
    (-(3 * 16777216 * 4096) ≤ sr.z ∧ sr.z ≤ 3 * 16777216 * 4096) ∧
    (-(9 * 16777216 * 4096) ≤ hs.x ∧ hs.x ≤ 9 * 16777216 * 4096) ∧
    (-(9 * 16777216 * 4096) ≤ hs.y ∧ hs.y ≤ 9 * 16777216 * 4096) ∧
    (-(9 * 16777216 * 4096) ≤ hs.z ∧ hs.z ≤ 9 * 16777216 * 4096) := by
  rcases hn with ⟨hnx1, hnx2, hny1, hny2, hnz1, hnz2⟩
  rcases hv with ⟨hvx1, hvx2, hvy1, hvy2, hvz1, hvz2⟩
  rcases hr with ⟨hrx1, hrx2, hry1, hry2, hrz1, hrz2⟩
  unfold profMirrorCoordBound at *
  have hnx2' := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega)
    hnx1 hnx2 hnx1 hnx2
  have hny2' := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega)
    hny1 hny2 hny1 hny2
  have hnz2' := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega)
    hnz1 hnz2 hnz1 hnz2
  have hn2_0 : 0 ≤ profVec3NormSq n := by
    unfold profVec3NormSq profVec3Dot
    have := int_mul_self_nonneg_prof n.x
    have := int_mul_self_nonneg_prof n.y
    have := int_mul_self_nonneg_prof n.z
    omega
  have hn2_u : profVec3NormSq n ≤ 3 * 16777216 := by
    unfold profVec3NormSq profVec3Dot; omega
  have hnvx := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega)
    hnx1 hnx2 hvx1 hvx2
  have hnvy := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega)
    hny1 hny2 hvy1 hvy2
  have hnvz := int_abs_mul_le_prof (A := 4096) (B := 4096) (by omega) (by omega)
    hnz1 hnz2 hvz1 hvz2
  have hnv : -(3 * 16777216) ≤ profVec3Dot n v ∧ profVec3Dot n v ≤ 3 * 16777216 := by
    unfold profVec3Dot; omega
  have hsrx := int_abs_mul_le_prof (A := 3 * 16777216) (B := 4096) (by omega) (by omega)
    (by omega) hn2_u hrx1 hrx2
  have hsry := int_abs_mul_le_prof (A := 3 * 16777216) (B := 4096) (by omega) (by omega)
    (by omega) hn2_u hry1 hry2
  have hsrz := int_abs_mul_le_prof (A := 3 * 16777216) (B := 4096) (by omega) (by omega)
    (by omega) hn2_u hrz1 hrz2
  have hsvx := int_abs_mul_le_prof (A := 3 * 16777216) (B := 4096) (by omega) (by omega)
    (by omega) hn2_u hvx1 hvx2
  have hsvy := int_abs_mul_le_prof (A := 3 * 16777216) (B := 4096) (by omega) (by omega)
    (by omega) hn2_u hvy1 hvy2
  have hsvz := int_abs_mul_le_prof (A := 3 * 16777216) (B := 4096) (by omega) (by omega)
    (by omega) hn2_u hvz1 hvz2
  have hpx := int_abs_mul_le_prof (a := 2 * profVec3Dot n v) (A := 6 * 16777216) (B := 4096)
    (by omega) (by omega) (by omega) (by omega) hnx1 hnx2
  have hpy := int_abs_mul_le_prof (a := 2 * profVec3Dot n v) (A := 6 * 16777216) (B := 4096)
    (by omega) (by omega) (by omega) (by omega) hny1 hny2
  have hpz := int_abs_mul_le_prof (a := 2 * profVec3Dot n v) (A := 6 * 16777216) (B := 4096)
    (by omega) (by omega) (by omega) (by omega) hnz1 hnz2
  refine ⟨⟨hn2_0, hn2_u⟩, hsrx, hsry, hsrz, ?_, ?_, ?_⟩ <;>
    (unfold profHouseholderScaled; dsimp only; omega)

/-- Pure algebraic identity: scaling all three basis vectors by `s` scales `det` by `s^3`. -/
public theorem basis3_scale_det (s : Int) (b : ProfBasis3) :
    profBasis3Det ⟨profVec3Scale s b.u, profVec3Scale s b.v, profVec3Scale s b.w⟩ =
      s * s * s * profBasis3Det b := by
  unfold profBasis3Det profVec3Scale
  grind

/-- Pure algebraic identity: negating `v` negates `det` (`det(u, -v, w) = -det(u, v, w)`). -/
public theorem basis3_neg_v_det_neg (b : ProfBasis3) :
    profBasis3Det (profBasis3NegV b) = -profBasis3Det b := by
  unfold profBasis3NegV profVec3Neg profBasis3Det
  grind

/-- Pure algebraic identity: negating `w` negates `det` (`det(u, v, -w) = -det(u, v, w)`). -/
public theorem basis3_neg_w_det_neg (b : ProfBasis3) :
    profBasis3Det (profBasis3NegW b) = -profBasis3Det b := by
  unfold profBasis3NegW profVec3Neg profBasis3Det
  grind

/-- Pure algebraic identity: swapping tangent basis vectors `(u, v, w) ↦ (v, u, w)` negates the
3x3 determinant (`det(v, u, w) = -det(u, v, w)`). -/
public theorem basis3_swap_uv_det_neg (b : ProfBasis3) :
    profBasis3Det (profBasis3SwapUV b) = -profBasis3Det b := by
  unfold profBasis3SwapUV profBasis3Det
  grind

/-- Any of the 3 exact right-handed signed-permutation restorations negates `det(raw)`. -/
public theorem basis3_restored_det_neg {raw out : ProfBasis3}
    (h : profBasis3RestoredFrom raw out) :
    profBasis3Det out = -profBasis3Det raw := by
  rcases h with rfl | rfl | rfl
  · exact basis3_neg_v_det_neg raw
  · exact basis3_neg_w_det_neg raw
  · exact basis3_swap_uv_det_neg raw

/-- Pure algebraic Householder reflection determinant theorem over `Int`:
for ANY normal `n` and basis `(u, v, w)`, the cleared-denominator Householder reflection
`H_n(x) = ||n||^2 x - 2(n·x)n` satisfies
`det(H_n(u), H_n(v), H_n(w)) = -||n||^6 * det(u, v, w)`
(`det = -1` after normalizing by `||n||^2`). -/
public theorem householder_det_neg (n u v w : ProfVec3) :
    profBasis3Det
      ⟨profHouseholderScaled n u, profHouseholderScaled n v, profHouseholderScaled n w⟩ =
      -(profVec3NormSq n * profVec3NormSq n * profVec3NormSq n) * profBasis3Det ⟨u, v, w⟩ := by
  unfold profBasis3Det profHouseholderScaled profVec3NormSq profVec3Dot
  grind

/-- Direct link from cleared-denominator Householder equality `||n||^2 * raw = H_n(in)` (with
`||n||^2 > 0`) to exact orientation reversal `det(raw) = -det(in)` via `householder_det_neg`. -/
public theorem householder_eq_implies_det_neg {n : ProfVec3} {inB rawB : ProfBasis3}
    (hnPos : 0 < profVec3NormSq n) (hEq : profBasis3HouseholderEq n inB rawB) :
    profBasis3Det rawB = -profBasis3Det inB := by
  rcases hEq with ⟨hu, hv, hw⟩
  have hSc := basis3_scale_det (profVec3NormSq n) rawB
  rw [hu, hv, hw, householder_det_neg] at hSc
  have hn3 : 0 < profVec3NormSq n * profVec3NormSq n * profVec3NormSq n :=
    Int.mul_pos (Int.mul_pos hnPos hnPos) hnPos
  have hSc' : (profVec3NormSq n * profVec3NormSq n * profVec3NormSq n) * profBasis3Det rawB =
      (profVec3NormSq n * profVec3NormSq n * profVec3NormSq n) * (-profBasis3Det inB) := by
    rw [Int.mul_neg, ← Int.neg_mul]; exact hSc.symm
  exact Int.eq_of_mul_eq_mul_left (by omega) hSc'

/-- Composing cleared-denominator Householder reflection with any of the 3 signed-permutation
restorations preserves exact signed volume (`det(out) = +det(in)`). -/
public theorem householder_restored_preserves_det {n : ProfVec3} {inB rawB outB : ProfBasis3}
    (hnPos : 0 < profVec3NormSq n) (hEq : profBasis3HouseholderEq n inB rawB)
    (hRest : profBasis3RestoredFrom rawB outB) :
    profBasis3Det outB = profBasis3Det inB := by
  rw [basis3_restored_det_neg hRest, householder_eq_implies_det_neg hnPos hEq, Int.neg_neg]

/-- Composing Householder reflection with tangent basis swap `(u, v) ↦ (v, u)` restores exact
positive orientation (`det = +||n||^6 * det(u, v, w)`). -/
public theorem householder_swap_restores_det (n : ProfVec3) (b : ProfBasis3) :
    profBasis3Det (profBasis3SwapUV
      ⟨profHouseholderScaled n b.u, profHouseholderScaled n b.v, profHouseholderScaled n b.w⟩) =
      (profVec3NormSq n * profVec3NormSq n * profVec3NormSq n) * profBasis3Det b := by
  rw [basis3_swap_uv_det_neg, householder_det_neg]
  simp only [Int.neg_mul, Int.neg_neg]

/-- **Ref Soundness Theorem (`mirror_det_flip_sound`):**
Every certified `BrepMirrorFrameCert` guarantees:
1. A non-zero reflection plane normal `m.normal` (`||N||^2 > 0`);
2. `m.rawBasis` is the exact Householder reflection of `m.inBasis` across `m.normal`
   (`||N||^2 * raw = H_N(in)`), forcing `det(raw) = -det(in) < 0` via `householder_det_neg`;
3. `m.outBasis` is one of the 3 exact right-handed signed-permutation restorations of `m.rawBasis`,
   restoring `det(out) = +det(in) > 0`;
4. Half-edge/loop winding reversal (`loopReversed = 1`). -/
public theorem mirror_det_flip_sound {m : MirrorFrameCertModel} (h : MirrorFrameCertOk m) :
    (m.normal.x ≠ 0 ∨ m.normal.y ≠ 0 ∨ m.normal.z ≠ 0) ∧
    0 < profVec3NormSq m.normal ∧
    profBasis3HouseholderEq m.normal m.inBasis m.rawBasis ∧
    profBasis3RestoredFrom m.rawBasis m.outBasis ∧
    0 < profBasis3Det m.inBasis ∧
    profBasis3Det m.rawBasis < 0 ∧
    profBasis3Det m.rawBasis = -profBasis3Det m.inBasis ∧
    profBasis3Det m.rawBasis + profBasis3Det m.inBasis = 0 ∧
    0 < profBasis3Det m.outBasis ∧
    profBasis3Det m.outBasis = profBasis3Det m.inBasis ∧
    m.loopReversed = 1 := by
  rcases h with ⟨_, hnPos, hLoop, _, _, _, hHouse, hRest, hInPos, _, _⟩
  have hRawEq : profBasis3Det m.rawBasis = -profBasis3Det m.inBasis :=
    householder_eq_implies_det_neg hnPos hHouse
  have hOutEq : profBasis3Det m.outBasis = profBasis3Det m.inBasis :=
    householder_restored_preserves_det hnPos hHouse hRest
  refine ⟨?_, hnPos, hHouse, hRest, hInPos, by omega, hRawEq, by omega, by omega, hOutEq, hLoop⟩
  by_cases hx : m.normal.x = 0
  · by_cases hy : m.normal.y = 0
    · right; right; intro hz
      unfold profVec3NormSq profVec3Dot at hnPos
      rw [hx, hy, hz] at hnPos; simp at hnPos
    · exact Or.inr (Or.inl hy)
  · exact Or.inl hx

#assert_std3 profBasis3Det_bounds
#assert_std3 profHouseholder_terms_bounds
#assert_std3 basis3_scale_det
#assert_std3 basis3_neg_v_det_neg
#assert_std3 basis3_neg_w_det_neg
#assert_std3 basis3_swap_uv_det_neg
#assert_std3 basis3_restored_det_neg
#assert_std3 householder_det_neg
#assert_std3 householder_eq_implies_det_neg
#assert_std3 householder_restored_preserves_det
#assert_std3 householder_swap_restores_det
#assert_std3 mirror_det_flip_sound

/-! ## 5. Edge-Level TNP Strict Total Order, Face-Pair Symmetry & TNP Immunity -/

private def profLexStep (a b tail : Nat) : Nat :=
  let c := profNatCmp3 a b
  if c != 1 then c else tail

private theorem edgeKeyCmp_eq_lex (a b : EdgeLineageKey) :
    edgeKeyCmp a b =
      profLexStep a.entityKind b.entityKind
        (profLexStep a.creatorFeature b.creatorFeature
          (profLexStep (edgeFaceLo a) (edgeFaceLo b)
            (profLexStep (edgeFaceHi a) (edgeFaceHi b)
              (profNatCmp3 a.edgeRank b.edgeRank)))) := rfl

private theorem profNatCmp3_values (a b : Nat) :
    profNatCmp3 a b = 0 ∨ profNatCmp3 a b = 1 ∨ profNatCmp3 a b = 2 := by
  unfold profNatCmp3
  by_cases h1 : a < b
  · exact Or.inl (by simp [h1])
  · by_cases h2 : a > b
    · exact Or.inr (Or.inr (by simp [h1, h2]))
    · exact Or.inr (Or.inl (by simp [h1, h2]))

private theorem profLexStep_values {a b t : Nat} (ht : t = 0 ∨ t = 1 ∨ t = 2) :
    profLexStep a b t = 0 ∨ profLexStep a b t = 1 ∨ profLexStep a b t = 2 := by
  unfold profLexStep
  rcases profNatCmp3_values a b with h | h | h <;> simp [h, ht]

private theorem profNatCmp3_eq_one_iff (a b : Nat) : profNatCmp3 a b = 1 ↔ a = b := by
  unfold profNatCmp3
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : a > b
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem profLexStep_eq_one_iff (a b t : Nat) :
    profLexStep a b t = 1 ↔ a = b ∧ t = 1 := by
  unfold profLexStep
  rcases profNatCmp3_values a b with h | h | h
  · have hne : a ≠ b := by intro he; subst he; simp [profNatCmp3] at h
    simp [h, hne]
  · have heq : a = b := (profNatCmp3_eq_one_iff a b).mp h
    subst heq; simp [profNatCmp3]
  · have hne : a ≠ b := by intro he; subst he; simp [profNatCmp3] at h
    simp [h, hne]

private theorem profNatCmp3_gt_iff_lt (a b : Nat) :
    profNatCmp3 a b = 2 ↔ profNatCmp3 b a = 0 := by
  unfold profNatCmp3
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2]
  · by_cases h2 : a > b
    · simp [h1, h2]
    · simp [h1, h2]

private theorem profLexStep_gt_iff_lt {a b t1 t2 : Nat} (ht : t1 = 2 ↔ t2 = 0) :
    profLexStep a b t1 = 2 ↔ profLexStep b a t2 = 0 := by
  unfold profLexStep
  rcases profNatCmp3_values a b with h | h | h
  · have hba : profNatCmp3 b a = 2 := (profNatCmp3_gt_iff_lt b a).mpr h
    simp [h, hba]
  · have heq : a = b := (profNatCmp3_eq_one_iff a b).mp h
    subst heq; simp [h, ht]
  · have hba : profNatCmp3 b a = 0 := (profNatCmp3_gt_iff_lt a b).mp h
    simp [h, hba]

private theorem profLexStep_zero_iff (a b t : Nat) :
    profLexStep a b t = 0 ↔ a < b ∨ (a = b ∧ t = 0) := by
  unfold profLexStep profNatCmp3
  by_cases hlt : a < b
  · simp [hlt]
  · by_cases hgt : a > b
    · have hne : a ≠ b := by omega
      simp [hlt, hgt, hne]
    · have heq : a = b := by omega
      simp [heq]

private theorem profLexStep_trans {a b c t1 t2 t3 : Nat}
    (ht : t1 = 0 → t2 = 0 → t3 = 0)
    (h1 : profLexStep a b t1 = 0) (h2 : profLexStep b c t2 = 0) :
    profLexStep a c t3 = 0 := by
  rw [profLexStep_zero_iff] at h1 h2 ⊢
  rcases h1 with hlt1 | ⟨rfl, ht1⟩ <;> rcases h2 with hlt2 | ⟨rfl, ht2⟩
  · exact Or.inl (by omega)
  · exact Or.inl hlt1
  · exact Or.inl hlt2
  · exact Or.inr ⟨rfl, ht ht1 ht2⟩

public theorem edgeKeyCmp_values (a b : EdgeLineageKey) :
    edgeKeyCmp a b = 0 ∨ edgeKeyCmp a b = 1 ∨ edgeKeyCmp a b = 2 := by
  rw [edgeKeyCmp_eq_lex]
  exact profLexStep_values (profLexStep_values (profLexStep_values
    (profLexStep_values (profNatCmp3_values _ _))))

public theorem edgeKeyCmp_eq_one_iff (a b : EdgeLineageKey) :
    edgeKeyCmp a b = 1 ↔ edgeKeyCanonEq a b := by
  rw [edgeKeyCmp_eq_lex]
  unfold edgeKeyCanonEq
  simp only [profLexStep_eq_one_iff, profNatCmp3_eq_one_iff]

public theorem edgeKeyCmp_gt_iff_lt (a b : EdgeLineageKey) :
    edgeKeyCmp a b = 2 ↔ edgeKeyCmp b a = 0 := by
  rw [edgeKeyCmp_eq_lex, edgeKeyCmp_eq_lex]
  exact profLexStep_gt_iff_lt (profLexStep_gt_iff_lt (profLexStep_gt_iff_lt
    (profLexStep_gt_iff_lt (profNatCmp3_gt_iff_lt _ _))))

public theorem edgeKeyLt_irrefl (a : EdgeLineageKey) : ¬ edgeKeyLt a a := by
  unfold edgeKeyLt
  have h1 : edgeKeyCmp a a = 1 :=
    (edgeKeyCmp_eq_one_iff a a).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [h1]; decide

public theorem edgeKeyLt_trans {a b c : EdgeLineageKey}
    (hab : edgeKeyLt a b) (hbc : edgeKeyLt b c) : edgeKeyLt a c := by
  unfold edgeKeyLt at hab hbc ⊢
  rw [edgeKeyCmp_eq_lex] at hab hbc ⊢
  refine profLexStep_trans ?_ hab hbc; intro h1 h2
  refine profLexStep_trans ?_ h1 h2; intro h1 h2
  refine profLexStep_trans ?_ h1 h2; intro h1 h2
  refine profLexStep_trans ?_ h1 h2; intro h1 h2
  unfold profNatCmp3 at h1 h2 ⊢
  by_cases hlt1 : a.edgeRank < b.edgeRank
  · by_cases hlt2 : b.edgeRank < c.edgeRank
    · simp [show a.edgeRank < c.edgeRank by omega]
    · simp [hlt2] at h2; split at h2 <;> omega
  · simp [hlt1] at h1; split at h1 <;> omega

public theorem edgeKeyLt_asymm {a b : EdgeLineageKey}
    (h : edgeKeyLt a b) : ¬ edgeKeyLt b a :=
  fun hba => edgeKeyLt_irrefl a (edgeKeyLt_trans h hba)

public theorem edgeKeyLt_not_canonEq {a b : EdgeLineageKey}
    (h : edgeKeyLt a b) : ¬ edgeKeyCanonEq a b := by
  intro heq
  have h1 : edgeKeyCmp a b = 1 := (edgeKeyCmp_eq_one_iff a b).mpr heq
  unfold edgeKeyLt at h
  omega

/-- Canonical `{faceA, faceB}` unordered face-pair symmetry of `edgeKeyCmp`. -/
public theorem edgeKey_face_pair_sym (a b : EdgeLineageKey) :
    edgeKeyCmp (edgeKeySwapFaces a) b = edgeKeyCmp a b ∧
    edgeKeyCmp a (edgeKeySwapFaces b) = edgeKeyCmp a b := by
  have hLo : ∀ k : EdgeLineageKey, edgeFaceLo (edgeKeySwapFaces k) = edgeFaceLo k := by
    intro k; unfold edgeFaceLo edgeKeySwapFaces; exact Nat.min_comm k.faceB k.faceA
  have hHi : ∀ k : EdgeLineageKey, edgeFaceHi (edgeKeySwapFaces k) = edgeFaceHi k := by
    intro k; unfold edgeFaceHi edgeKeySwapFaces; exact Nat.max_comm k.faceB k.faceA
  constructor
  · unfold edgeKeyCmp
    rw [hLo a, hHi a]; rfl
  · unfold edgeKeyCmp
    rw [hLo b, hHi b]; rfl

public theorem edgeKey_canonEq_swap (a : EdgeLineageKey) :
    edgeKeyCanonEq (edgeKeySwapFaces a) a := by
  unfold edgeKeyCanonEq edgeFaceLo edgeFaceHi edgeKeySwapFaces
  exact ⟨rfl, rfl, Nat.min_comm a.faceB a.faceA, Nat.max_comm a.faceB a.faceA, rfl⟩

/-- Orientation-flip invariance of `edgeKeyCmp` (arbitrary `orientBit` changes leave edge
ordering and identity completely unchanged). -/
public theorem edgeKey_orient_inv (a b : EdgeLineageKey) (o : Nat) :
    edgeKeyCmp (edgeKeyWithOrient a o) b = edgeKeyCmp a b ∧
    edgeKeyCmp a (edgeKeyWithOrient b o) = edgeKeyCmp a b :=
  ⟨rfl, rfl⟩

public theorem edgeKey_canonEq_orient (a : EdgeLineageKey) (o : Nat) :
    edgeKeyCanonEq (edgeKeyWithOrient a o) a :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Strict adjacent order implies full `EdgeTableSorted`. -/
public theorem edgeTableSorted_of_adj (entries : List EdgeLineageEntryModel)
    (hadj : ∀ (k : Nat) (hk : k + 1 < entries.length),
      edgeKeyLt (entries[k]'(by omega)).key (entries[k + 1]'hk).key) :
    EdgeTableSorted entries := by
  intro i j hi hj hij
  have go : ∀ d, ∀ (hjd : i + d + 1 < entries.length),
      edgeKeyLt (entries[i]'hi).key (entries[i + d + 1]'hjd).key := by
    intro d
    induction d with
    | zero =>
      intro hjd; exact hadj i hjd
    | succ d ih =>
      intro hjd
      exact edgeKeyLt_trans (ih (by omega)) (hadj (i + d + 1) hjd)
  have hdj : i + (j - i - 1) + 1 = j := by omega
  simpa [hdj] using go (j - i - 1) (by omega)

/-- A strictly sorted edge table has ZERO canonical key collisions (even under face-pair swap and
orientation-bit flip!). -/
public theorem edgeTableSorted_unique_keys {entries : List EdgeLineageEntryModel}
    (hs : EdgeTableSorted entries) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length)
    (heq : edgeKeyCanonEq (entries[i]'hi).key (entries[j]'hj).key) : i = j :=
  Classical.byContradiction fun hne =>
    match Nat.lt_or_gt_of_ne hne with
    | Or.inl hlt => edgeKeyLt_not_canonEq (hs i j hi hj hlt) heq
    | Or.inr hgt =>
      have hsym : edgeKeyCanonEq (entries[j]'hj).key (entries[i]'hi).key :=
        ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.1.symm, heq.2.2.2.2.symm⟩
      edgeKeyLt_not_canonEq (hs j i hj hi hgt) hsym

private theorem filter_take_lt_of_kept_prof {entries : List EdgeLineageEntryModel}
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length)
    (hij : i < j) (hKi : (entries[i]'hi).kept = 1) :
    ((entries.take i).filter fun x => x.kept == 1).length <
      ((entries.take j).filter fun x => x.kept == 1).length := by
  have hstep : ∀ d, i + 1 + d ≤ entries.length →
      ((entries.take i).filter fun x => x.kept == 1).length <
        ((entries.take (i + 1 + d)).filter fun x => x.kept == 1).length := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
      simp [hKi]
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      have hlt : i + 1 + d < entries.length := by omega
      rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega,
        List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append]
      omega
  have hEq : i + 1 + (j - i - 1) = j := by omega
  simpa [hEq] using hstep (j - i - 1) (by omega)

/-- **Ref Edge-TNP Immunity Theorem (`edge_lineage_tnp_immune`):**
Every certified Dune 3D `R02` edge lineage table guarantees that every kept edge has:
1. Valid `EDGE` kind (`entityKind = 1`), distinct bounding faces (`faceA ≠ faceB`), valid
   `orientBit ≤ 1`, and exact sequential kept-edge index;
2. Globally unique, transient-`edgeIdx`-independent canonical provenance key;
3. Complete immunity to face-pair swap AND orientation-flip twin-edge duplicates
   (`{fa, fb, ori=0}` and `{fb, fa, ori=1}` cannot both appear as distinct entries);
4. Strictly injective kept-edge indexing (`edgeIdx` never collides across distinct kept edges). -/
public theorem edge_lineage_tnp_immune {entries : List EdgeLineageEntryModel} {feat : Nat}
    (h : EdgeLineageOk entries feat) :
    0 < entries.length ∧
    (∀ (i : Nat) (hi : i < entries.length),
      let e := entries[i]'hi
      e.key.entityKind = 1 ∧
      e.key.faceA ≠ e.key.faceB ∧
      e.key.orientBit ≤ 1 ∧
      (e.kept = 1 → e.edgeIdx = ((entries.take i).filter fun x => x.kept == 1).length)) ∧
    (∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length),
      edgeKeyCanonEq (entries[i]'hi).key (entries[j]'hj).key → i = j) ∧
    (∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length) (o : Nat),
      edgeKeyCanonEq (edgeKeyWithOrient (edgeKeySwapFaces (entries[i]'hi).key) o)
        (entries[j]'hj).key → i = j) ∧
    (∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length),
      (entries[i]'hi).kept = 1 → (entries[j]'hj).kept = 1 →
      (entries[i]'hi).edgeIdx = (entries[j]'hj).edgeIdx → i = j) := by
  rcases h with ⟨hPos, _, hEntries, hSorted⟩
  refine ⟨hPos, fun i hi => ?_,
    fun i j hi hj heq => edgeTableSorted_unique_keys hSorted hi hj heq,
    fun i j hi hj o heq => ?_,
    fun i j hi hj hki hkj hidx => ?_⟩
  · rcases hEntries i hi with ⟨hk, _, hne, hori, _, hseq⟩
    exact ⟨hk, hne, hori, hseq⟩
  · have hsw := edgeKey_canonEq_swap (entries[i]'hi).key
    have hor := edgeKey_canonEq_orient (edgeKeySwapFaces (entries[i]'hi).key) o
    have heq' : edgeKeyCanonEq (entries[i]'hi).key (entries[j]'hj).key :=
      ⟨hsw.1.symm.trans (hor.1.symm.trans heq.1),
       hsw.2.1.symm.trans (hor.2.1.symm.trans heq.2.1),
       hsw.2.2.1.symm.trans (hor.2.2.1.symm.trans heq.2.2.1),
       hsw.2.2.2.1.symm.trans (hor.2.2.2.1.symm.trans heq.2.2.2.1),
       hsw.2.2.2.2.symm.trans (hor.2.2.2.2.symm.trans heq.2.2.2.2)⟩
    exact edgeTableSorted_unique_keys hSorted hi hj heq'
  · have hsi := (hEntries i hi).2.2.2.2.2 hki
    have hsj := (hEntries j hj).2.2.2.2.2 hkj
    exact Classical.byContradiction fun hne =>
      match Nat.lt_or_gt_of_ne hne with
      | Or.inl hlt =>
        have := filter_take_lt_of_kept_prof hi hj hlt hki
        by omega
      | Or.inr hgt =>
        have := filter_take_lt_of_kept_prof hj hi hgt hkj
        by omega

#assert_std3 edgeKeyCmp_values
#assert_std3 edgeKeyCmp_eq_one_iff
#assert_std3 edgeKeyCmp_gt_iff_lt
#assert_std3 edgeKeyLt_irrefl
#assert_std3 edgeKeyLt_trans
#assert_std3 edgeKeyLt_asymm
#assert_std3 edgeKeyLt_not_canonEq
#assert_std3 edgeKey_face_pair_sym
#assert_std3 edgeKey_canonEq_swap
#assert_std3 edgeKey_orient_inv
#assert_std3 edgeKey_canonEq_orient
#assert_std3 edgeTableSorted_of_adj
#assert_std3 edgeTableSorted_unique_keys
#assert_std3 edge_lineage_tnp_immune

end LeanQbe.T.Examples.BRep.Proofs
