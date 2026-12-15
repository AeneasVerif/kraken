/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Spec.QqbarGeom
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact `CReal` Geometric Semantics & Knife-Edge Sector Order Proofs
  (`BRep/Proofs/QqbarGeomMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `100%` `#assert_std3`) algebraic and order-theoretic
foundations for `BRep/Src/QqbarGeom.lean` and `BRep/Spec/QqbarGeom.lean`:
1. **`cRealSgn`, `BitVec 64` Sign Encoding, & `ArbVal` Soundness Bridges**:
   exact trichotomy, positive-scaling invariance, negation/subtraction identities, point-zero
   `ArbVal` soundness, and real-embedding closure in `CComplex`.
2. **2D/3D Inner Products, Cross Products, & Orientation Predicates (`orient2d`, `orient3d`)**:
   explicit determinant/Sarrus expansions, antisymmetry, cyclic & translation invariance,
   positive-scaling invariance, Lagrange's identity, and degeneracy.
3. **Exact Cyclic Radial Ordering (`radialCmp`) on `CReal² \ {(0, 0)}`**:
   irreflexivity, antisymmetry, exact ray-equivalence characterization (`∃ λ > 0, r₂ = λ r₁`),
   positive-scaling invariance, Plücker/Grassmann transitivity (strict total weak order on
   `ℝ² \ {(0, 0)}` and strict total order on unit rays `𝕊¹`), and congruence — ZERO `atan2`!
4. **Exact Knife-Edge Curvature-Jet Sector Ordering (`sectorJetCmp`)**:
   strict total order on `(normal_ray, κ)` jets, positive normal-scaling invariance, exact
   curvature tie-breaking on tangential faces, and unit-normal strict totality.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. `cRealSgn`, `BitVec 64` Encoding, & `ArbVal` Soundness Bridges -/

private theorem creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := CReal.mul_lt_mul_of_pos_right ha hb
  grind

private theorem creal_mul_neg_of_pos_neg {a b : CReal} (ha : (0 : CReal) < a)
    (hb : b < (0 : CReal)) : a * b < (0 : CReal) := by
  have h := CReal.mul_lt_mul_of_pos_left hb ha
  grind

private theorem creal_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ :=
  (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := a)).mpr ha

private theorem creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  exact creal_mul_pos ha (creal_inv_pos hb)

private theorem creal_lt_of_mul_pos {a b : CReal} (ha : (0 : CReal) < a)
    (hab : (0 : CReal) < a * b) : (0 : CReal) < b := by
  have h1 := creal_mul_pos (creal_inv_pos ha) hab
  have hne : a ≠ 0 := ha.2.symm
  have hcan : a⁻¹ * (a * b) = b := by
    rw [← CReal.mul_assoc, CReal.mul_comm a⁻¹ a, CReal.mul_inv_cancel hne, CReal.one_mul]
  rwa [hcan] at h1

private theorem creal_eq_zero_of_sq_eq_zero {x : CReal} (h : x * x = 0) : x = 0 :=
  (CReal.mul_eq_zero_iff.mp h).elim id id

public theorem cRealSgn_pos {x : CReal} (h : (0 : CReal) < x) : cRealSgn x = 1 := by
  unfold cRealSgn; simp only [h, ↓reduceIte]

public theorem cRealSgn_neg {x : CReal} (h : x < (0 : CReal)) : cRealSgn x = -1 := by
  unfold cRealSgn
  have hnp : ¬ (0 : CReal) < x := by grind
  simp only [hnp, h, ↓reduceIte]

public theorem cRealSgn_zero : cRealSgn (0 : CReal) = 0 := by
  unfold cRealSgn
  have h1 : ¬ (0 : CReal) < (0 : CReal) := by grind
  simp only [h1, ↓reduceIte]

public theorem cRealSgn_trichotomy (x : CReal) :
    cRealSgn x = -1 ∨ cRealSgn x = 0 ∨ cRealSgn x = 1 := by
  unfold cRealSgn; split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

public theorem cRealSgn_pos_iff {x : CReal} : cRealSgn x = 1 ↔ (0 : CReal) < x := by
  unfold cRealSgn; split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; split
    · exact ⟨fun hc => absurd hc (by decide), fun hc => absurd hc h⟩
    · exact ⟨fun hc => absurd hc (by decide), fun hc => absurd hc h⟩

public theorem cRealSgn_neg_iff {x : CReal} : cRealSgn x = -1 ↔ x < (0 : CReal) := by
  unfold cRealSgn; split
  · rename_i hp; exact ⟨fun h => absurd h (by decide), fun hn => by grind⟩
  · rename_i hp; split
    · rename_i hn; exact ⟨fun _ => hn, fun _ => rfl⟩
    · rename_i hn; exact ⟨fun h => absurd h (by decide), fun h => absurd h hn⟩

public theorem cRealSgn_zero_iff {x : CReal} : cRealSgn x = 0 ↔ x = (0 : CReal) := by
  unfold cRealSgn; split
  · rename_i hp; exact ⟨fun h => absurd h (by decide), fun h0 => by grind⟩
  · rename_i hp; split
    · rename_i hn; exact ⟨fun h => absurd h (by decide), fun h0 => by grind⟩
    · rename_i hn; exact ⟨fun _ => by grind, fun _ => rfl⟩

public theorem cRealSgn_neg_val (x : CReal) : cRealSgn (-x) = -(cRealSgn x) := by
  rcases cRealSgn_trichotomy x with h | h | h
  · have hx := cRealSgn_neg_iff.mp h
    rw [h, cRealSgn_pos (by grind)]; rfl
  · have hx := cRealSgn_zero_iff.mp h
    rw [hx, CReal.neg_zero, cRealSgn_zero]; rfl
  · have hx := cRealSgn_pos_iff.mp h
    rw [h, cRealSgn_neg (by grind)]

public theorem cRealSgn_mul_pos {lam : CReal} (hlam : (0 : CReal) < lam) (x : CReal) :
    cRealSgn (lam * x) = cRealSgn x := by
  rcases cRealSgn_trichotomy x with h | h | h
  · have hx := cRealSgn_neg_iff.mp h
    rw [h, cRealSgn_neg (creal_mul_neg_of_pos_neg hlam hx)]
  · have hx := cRealSgn_zero_iff.mp h
    rw [hx, CReal.mul_zero]
  · have hx := cRealSgn_pos_iff.mp h
    rw [h, cRealSgn_pos (creal_mul_pos hlam hx)]

public theorem cRealSgn_sub_zero (x : CReal) : cRealSgn (x - (0 : CReal)) = cRealSgn x := by
  congr 1; grind

public theorem cRealSgn_sub_self (x : CReal) : cRealSgn (x - x) = 0 := by
  rw [CReal.sub_self, cRealSgn_zero]

public theorem cRealSgn_sub_antisymm (x y : CReal) :
    cRealSgn (x - y) = -(cRealSgn (y - x)) := by
  have h : x - y = -(y - x) := by grind
  rw [h, cRealSgn_neg_val]

public theorem cRealSgn_bv_neg (x : CReal) :
    -(BitVec.ofInt 64 (cRealSgn x)) = BitVec.ofInt 64 (-(cRealSgn x)) := by
  rcases cRealSgn_trichotomy x with h | h | h <;> rw [h] <;> decide

public theorem cRealSgn_bv_eq_zero_iff {x : CReal} :
    BitVec.ofInt 64 (cRealSgn x) = 0#64 ↔ x = (0 : CReal) := by
  rw [← cRealSgn_zero_iff]
  rcases cRealSgn_trichotomy x with h | h | h <;> rw [h] <;> decide

public theorem cRealSgn_bv_slt_zero_iff {x : CReal} :
    (BitVec.ofInt 64 (cRealSgn x)).slt 0#64 = true ↔ x < (0 : CReal) := by
  rw [← cRealSgn_neg_iff]
  rcases cRealSgn_trichotomy x with h | h | h <;> rw [h] <;> decide

public theorem cRealSgn_bv_sgt_zero_iff {x : CReal} :
    (0#64 : BitVec 64).slt (BitVec.ofInt 64 (cRealSgn x)) = true ↔ (0 : CReal) < x := by
  rw [← cRealSgn_pos_iff]
  rcases cRealSgn_trichotomy x with h | h | h <;> rw [h] <;> decide

public theorem arbVal_point_zero_eq {vx : ArbVal} {b : RatBall} {r : CReal}
    (hv : vx = .ball b) (hm : b.mid = 0) (hr : b.rad = 0) (hcon : vx.contains r) :
    r = (0 : CReal) := by
  subst hv
  rcases hcon with ⟨hlo, hhi⟩
  rw [hm, hr] at hlo hhi
  have h0 : CReal.ofRat ((0 : Rat) - 0) = (0 : CReal) := by
    rw [CReal.ofRat_sub, CReal.ofRat_zero, CReal.sub_self]
  have h1 : CReal.ofRat ((0 : Rat) + 0) = (0 : CReal) := by
    rw [CReal.ofRat_add, CReal.ofRat_zero, CReal.add_zero]
  rw [h0] at hlo; rw [h1] at hhi
  exact CReal.le_antisymm hhi hlo

public theorem cComplex_real_add (x y : CReal) :
    CComplex.cAdd (x, (0 : CReal)) (y, (0 : CReal)) = (x + y, (0 : CReal)) := by
  simp only [CComplex.cAdd, CReal.add_zero]

public theorem cComplex_real_sub (x y : CReal) :
    CComplex.cSub (x, (0 : CReal)) (y, (0 : CReal)) = (x - y, (0 : CReal)) := by
  simp only [CComplex.cSub, CReal.sub_self]

public theorem cComplex_real_mul (x y : CReal) :
    CComplex.cMul (x, (0 : CReal)) (y, (0 : CReal)) = (x * y, (0 : CReal)) := by
  simp only [CComplex.cMul, CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.sub_zero]

/-! ## 2. 2D/3D Inner Products, Cross Products, & `orient2d` / `orient3d` Semantics -/

public theorem dot2dVal_comm (a b : Pt2) : dot2dVal a b = dot2dVal b a := by
  unfold dot2dVal; grind

public theorem dot2dVal_self_nonneg (a : Pt2) : (0 : CReal) ≤ dot2dVal a a := by
  unfold dot2dVal
  have h1 := CReal.sq_nonneg a.1
  have h2 := CReal.sq_nonneg a.2
  grind

public theorem dot2dVal_self_eq_zero_iff (a : Pt2) :
    dot2dVal a a = (0 : CReal) ↔ a = ((0 : CReal), (0 : CReal)) := by
  constructor
  · intro h
    unfold dot2dVal at h
    have h1 := CReal.sq_nonneg a.1
    have h2 := CReal.sq_nonneg a.2
    have hx : a.1 = 0 := creal_eq_zero_of_sq_eq_zero (by grind)
    have hy : a.2 = 0 := creal_eq_zero_of_sq_eq_zero (by grind)
    rcases a with ⟨ax, ay⟩
    simp only at hx hy; rw [hx, hy]
  · intro h; rw [h]; unfold dot2dVal; grind

public theorem dot3dVal_comm (a b : Pt3) : dot3dVal a b = dot3dVal b a := by
  unfold dot3dVal; grind

public theorem dot3dVal_self_nonneg (a : Pt3) : (0 : CReal) ≤ dot3dVal a a := by
  unfold dot3dVal
  have h1 := CReal.sq_nonneg a.1
  have h2 := CReal.sq_nonneg a.2.1
  have h3 := CReal.sq_nonneg a.2.2
  grind

public theorem dot3dVal_self_eq_zero_iff (a : Pt3) :
    dot3dVal a a = (0 : CReal) ↔ a = ((0 : CReal), (0 : CReal), (0 : CReal)) := by
  constructor
  · intro h
    unfold dot3dVal at h
    have h1 := CReal.sq_nonneg a.1
    have h2 := CReal.sq_nonneg a.2.1
    have h3 := CReal.sq_nonneg a.2.2
    have hx : a.1 = 0 := creal_eq_zero_of_sq_eq_zero (by grind)
    have hy : a.2.1 = 0 := creal_eq_zero_of_sq_eq_zero (by grind)
    have hz : a.2.2 = 0 := creal_eq_zero_of_sq_eq_zero (by grind)
    rcases a with ⟨ax, ay, az⟩
    simp only at hx hy hz; rw [hx, hy, hz]
  · intro h; rw [h]; unfold dot3dVal; grind

public theorem cross2dVal_antisymm (u v : Pt2) : cross2dVal u v = -(cross2dVal v u) := by
  unfold cross2dVal; grind

public theorem cross2dVal_self (u : Pt2) : cross2dVal u u = (0 : CReal) := by
  unfold cross2dVal; grind

public theorem cross2dVal_scale (lam1 lam2 : CReal) (u v : Pt2) :
    cross2dVal (lam1 * u.1, lam1 * u.2) (lam2 * v.1, lam2 * v.2) =
      (lam1 * lam2) * cross2dVal u v := by
  unfold cross2dVal; grind

public theorem cross2dSgn_antisymm (u v : Pt2) : cross2dSgn u v = -(cross2dSgn v u) := by
  unfold cross2dSgn; rw [cross2dVal_antisymm, cRealSgn_neg_val]

public theorem cross2dSgn_self (u : Pt2) : cross2dSgn u u = 0 := by
  unfold cross2dSgn; rw [cross2dVal_self, cRealSgn_zero]

public theorem cross2dSgn_scale_pos {lam1 lam2 : CReal} (h1 : (0 : CReal) < lam1)
    (h2 : (0 : CReal) < lam2) (u v : Pt2) :
    cross2dSgn (lam1 * u.1, lam1 * u.2) (lam2 * v.1, lam2 * v.2) = cross2dSgn u v := by
  unfold cross2dSgn
  rw [cross2dVal_scale, cRealSgn_mul_pos (creal_mul_pos h1 h2)]

public theorem cross2d_dot2d_lagrange (u v : Pt2) :
    cross2dVal u v * cross2dVal u v + dot2dVal u v * dot2dVal u v =
      dot2dVal u u * dot2dVal v v := by
  unfold cross2dVal dot2dVal; grind

public theorem cross3dVal_antisymm (v w : Pt3) :
    cross3dVal v w = (-(cross3dVal w v).1, -(cross3dVal w v).2.1, -(cross3dVal w v).2.2) := by
  unfold cross3dVal; refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

public theorem cross3dVal_self (v : Pt3) :
    cross3dVal v v = ((0 : CReal), (0 : CReal), (0 : CReal)) := by
  unfold cross3dVal; refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

public theorem cross3dVal_orthog_left (v w : Pt3) : dot3dVal v (cross3dVal v w) = (0 : CReal) := by
  unfold dot3dVal cross3dVal; grind

public theorem cross3dVal_orthog_right (v w : Pt3) : dot3dVal w (cross3dVal v w) = (0 : CReal) := by
  unfold dot3dVal cross3dVal; grind

public theorem orient2dVal_eq_explicit (a b c : Pt2) :
    orient2dVal a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl

public theorem orient2dVal_swap_bc (a b c : Pt2) : orient2dVal a c b = -(orient2dVal a b c) := by
  unfold orient2dVal vec2Sub cross2dVal; grind

public theorem orient2dSgn_swap_bc (a b c : Pt2) : orient2dSgn a c b = -(orient2dSgn a b c) := by
  unfold orient2dSgn; rw [orient2dVal_swap_bc, cRealSgn_neg_val]

public theorem orient2dVal_cyclic (a b c : Pt2) : orient2dVal b c a = orient2dVal a b c := by
  unfold orient2dVal vec2Sub cross2dVal; grind

public theorem orient2dVal_translate (a b c t : Pt2) :
    orient2dVal (a.1 + t.1, a.2 + t.2) (b.1 + t.1, b.2 + t.2) (c.1 + t.1, c.2 + t.2) =
      orient2dVal a b c := by
  unfold orient2dVal vec2Sub cross2dVal; grind

public theorem orient2dSgn_scale_pos {lam : CReal} (hlam : (0 : CReal) < lam) (a b c : Pt2) :
    orient2dSgn (lam * a.1, lam * a.2) (lam * b.1, lam * b.2) (lam * c.1, lam * c.2) =
      orient2dSgn a b c := by
  unfold orient2dSgn
  have hval : orient2dVal (lam * a.1, lam * a.2) (lam * b.1, lam * b.2) (lam * c.1, lam * c.2) =
      (lam * lam) * orient2dVal a b c := by
    unfold orient2dVal vec2Sub cross2dVal; grind
  rw [hval, cRealSgn_mul_pos (creal_mul_pos hlam hlam)]

public theorem orient2dVal_degen_ab (a c : Pt2) : orient2dVal a a c = (0 : CReal) := by
  unfold orient2dVal vec2Sub cross2dVal; grind

public theorem det3Val_eq_sarrus (u v w : Pt3) :
    det3Val u v w =
      u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
      u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
      u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1) := by
  unfold det3Val dot3dVal cross3dVal; grind

public theorem det3Val_swap_vw (u v w : Pt3) : det3Val u w v = -(det3Val u v w) := by
  unfold det3Val dot3dVal cross3dVal; grind

public theorem det3Val_swap_uv (u v w : Pt3) : det3Val v u w = -(det3Val u v w) := by
  unfold det3Val dot3dVal cross3dVal; grind

public theorem det3Val_cyclic (u v w : Pt3) : det3Val v w u = det3Val u v w := by
  unfold det3Val dot3dVal cross3dVal; grind

public theorem orient3dVal_swap_cd (a b c d : Pt3) :
    orient3dVal a b d c = -(orient3dVal a b c d) := by
  unfold orient3dVal; exact det3Val_swap_vw ..

public theorem orient3dSgn_swap_cd (a b c d : Pt3) :
    orient3dSgn a b d c = -(orient3dSgn a b c d) := by
  unfold orient3dSgn; rw [orient3dVal_swap_cd, cRealSgn_neg_val]

public theorem orient3dVal_swap_bc (a b c d : Pt3) :
    orient3dVal a c b d = -(orient3dVal a b c d) := by
  unfold orient3dVal; exact det3Val_swap_uv ..

public theorem orient3dVal_translate (a b c d t : Pt3) :
    orient3dVal (a.1 + t.1, a.2.1 + t.2.1, a.2.2 + t.2.2)
      (b.1 + t.1, b.2.1 + t.2.1, b.2.2 + t.2.2)
      (c.1 + t.1, c.2.1 + t.2.1, c.2.2 + t.2.2)
      (d.1 + t.1, d.2.1 + t.2.1, d.2.2 + t.2.2) =
      orient3dVal a b c d := by
  unfold orient3dVal det3Val dot3dVal cross3dVal vec3Sub; grind

public theorem orient3dSgn_scale_pos {lam : CReal} (hlam : (0 : CReal) < lam) (a b c d : Pt3) :
    orient3dSgn (lam * a.1, lam * a.2.1, lam * a.2.2)
      (lam * b.1, lam * b.2.1, lam * b.2.2)
      (lam * c.1, lam * c.2.1, lam * c.2.2)
      (lam * d.1, lam * d.2.1, lam * d.2.2) =
      orient3dSgn a b c d := by
  unfold orient3dSgn
  have hval :
      orient3dVal (lam * a.1, lam * a.2.1, lam * a.2.2)
        (lam * b.1, lam * b.2.1, lam * b.2.2)
        (lam * c.1, lam * c.2.1, lam * c.2.2)
        (lam * d.1, lam * d.2.1, lam * d.2.2) =
        (lam * (lam * lam)) * orient3dVal a b c d := by
    unfold orient3dVal det3Val dot3dVal cross3dVal vec3Sub; grind
  rw [hval, cRealSgn_mul_pos (creal_mul_pos hlam (creal_mul_pos hlam hlam))]

public theorem orient3dVal_degen_ab (a c d : Pt3) : orient3dVal a a c d = (0 : CReal) := by
  unfold orient3dVal det3Val dot3dVal cross3dVal vec3Sub; grind

/-! ## 3. Exact Cyclic Radial Ordering (`radialCmp`) on `CReal² \ {(0, 0)}` -/

public theorem halfPlane_lt_two (r : Pt2) : halfPlane r = 0 ∨ halfPlane r = 1 := by
  unfold halfPlane; split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl

public theorem halfPlane_upper_iff {r : Pt2} :
    halfPlane r = 0 ↔ (0 : CReal) < r.2 ∨ (r.2 = (0 : CReal) ∧ (0 : CReal) < r.1) := by
  unfold halfPlane; split
  · rename_i hy; exact ⟨fun _ => Or.inl hy, fun _ => rfl⟩
  · rename_i hy; split
    · rename_i hny
      exact ⟨fun h => absurd h (by decide), fun hc => by rcases hc with h | ⟨h0, _⟩ <;> grind⟩
    · rename_i hny
      have hy0 : r.2 = 0 := by grind
      split
      · rename_i hx; exact ⟨fun _ => Or.inr ⟨hy0, hx⟩, fun _ => rfl⟩
      · rename_i hx
        exact ⟨fun h => absurd h (by decide), fun hc => by rcases hc with h | ⟨_, h1⟩ <;> grind⟩

public theorem halfPlane_lower_iff {r : Pt2} (hne : r ≠ ((0 : CReal), (0 : CReal))) :
    halfPlane r = 1 ↔ r.2 < (0 : CReal) ∨ (r.2 = (0 : CReal) ∧ r.1 < (0 : CReal)) := by
  have hpair : r.1 ≠ 0 ∨ r.2 ≠ 0 := by
    rcases r with ⟨rx, ry⟩
    by_cases h1 : rx = 0 <;> by_cases h2 : ry = 0
    · subst h1; subst h2; exact absurd rfl hne
    · exact Or.inr h2
    · exact Or.inl h1
    · exact Or.inl h1
  unfold halfPlane; split
  · rename_i hy
    exact ⟨fun h => absurd h (by decide), fun hc => by rcases hc with h | ⟨h0, _⟩ <;> grind⟩
  · rename_i hy; split
    · rename_i hny; exact ⟨fun _ => Or.inl hny, fun _ => rfl⟩
    · rename_i hny
      have hy0 : r.2 = 0 := by grind
      split
      · rename_i hx
        exact ⟨fun h => absurd h (by decide), fun hc => by rcases hc with h | ⟨_, h1⟩ <;> grind⟩
      · rename_i hx
        have hnx : r.1 < 0 := by grind
        exact ⟨fun _ => Or.inr ⟨hy0, hnx⟩, fun _ => rfl⟩

public theorem halfPlane_scale_pos {lam : CReal} (hlam : (0 : CReal) < lam) (r : Pt2) :
    halfPlane (lam * r.1, lam * r.2) = halfPlane r := by
  rcases halfPlane_lt_two r with h | h
  · rw [h]; apply halfPlane_upper_iff.mpr
    rcases halfPlane_upper_iff.mp h with hy | ⟨hy0, hx⟩
    · exact Or.inl (creal_mul_pos hlam hy)
    · exact Or.inr ⟨by rw [hy0, CReal.mul_zero], creal_mul_pos hlam hx⟩
  · rw [h]
    by_cases h0 : r = ((0 : CReal), (0 : CReal))
    · subst h0; dsimp only; rw [CReal.mul_zero]; exact h
    · have hne : (lam * r.1, lam * r.2) ≠ ((0 : CReal), (0 : CReal)) := by
        intro heq
        have h1 : lam * r.1 = 0 := congrArg Prod.fst heq
        have h2 : lam * r.2 = 0 := congrArg Prod.snd heq
        have hlne : lam ≠ 0 := hlam.2.symm
        have hr1 : r.1 = 0 := (CReal.mul_eq_zero_iff.mp h1).elim (fun hc => absurd hc hlne) id
        have hr2 : r.2 = 0 := (CReal.mul_eq_zero_iff.mp h2).elim (fun hc => absurd hc hlne) id
        rcases r with ⟨rx, ry⟩; simp only at hr1 hr2; rw [hr1, hr2] at h0; exact h0 rfl
      apply (halfPlane_lower_iff hne).mpr
      rcases (halfPlane_lower_iff h0).mp h with hy | ⟨hy0, hx⟩
      · exact Or.inl (creal_mul_neg_of_pos_neg hlam hy)
      · exact Or.inr ⟨by rw [hy0, CReal.mul_zero], creal_mul_neg_of_pos_neg hlam hx⟩

public theorem halfPlane_neg_flip {r : Pt2} (hne : r ≠ ((0 : CReal), (0 : CReal))) :
    halfPlane (-r.1, -r.2) = 1 - halfPlane r := by
  have hneNeg : (-r.1, -r.2) ≠ ((0 : CReal), (0 : CReal)) := by
    intro h
    have h1 : -r.1 = 0 := congrArg Prod.fst h
    have h2 : -r.2 = 0 := congrArg Prod.snd h
    rcases r with ⟨rx, ry⟩; simp only at h1 h2
    have rx0 : rx = 0 := by grind
    have ry0 : ry = 0 := by grind
    rw [rx0, ry0] at hne; exact hne rfl
  rcases halfPlane_lt_two r with h | h
  · rw [h]; simp only [Nat.sub_zero]
    apply (halfPlane_lower_iff hneNeg).mpr
    rcases halfPlane_upper_iff.mp h with hy | ⟨hy0, hx⟩
    · exact Or.inl (by grind)
    · exact Or.inr ⟨by grind, by grind⟩
  · rw [h]; simp only [Nat.sub_self]
    apply halfPlane_upper_iff.mpr
    rcases (halfPlane_lower_iff hne).mp h with hy | ⟨hy0, hx⟩
    · exact Or.inl (by grind)
    · exact Or.inr ⟨by grind, by grind⟩

public theorem radialCmp_trichotomy (r1 r2 : Pt2) :
    radialCmp r1 r2 = -1 ∨ radialCmp r1 r2 = 0 ∨ radialCmp r1 r2 = 1 := by
  unfold radialCmp; dsimp only; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · rcases cRealSgn_trichotomy (cross2dVal r1 r2) with h | h | h <;>
        simp [cross2dSgn, h]

public theorem radialCmp_refl (r : Pt2) : radialCmp r r = 0 := by
  unfold radialCmp; dsimp only
  have h1 : ¬ halfPlane r < halfPlane r := Nat.lt_irrefl _
  simp only [h1, ↓reduceIte, cross2dSgn_self]; rfl

public theorem radialCmp_antisymm (r1 r2 : Pt2) : radialCmp r1 r2 = -(radialCmp r2 r1) := by
  unfold radialCmp; dsimp only
  rcases Nat.lt_trichotomy (halfPlane r1) (halfPlane r2) with h | h | h
  · have hge : ¬ halfPlane r2 < halfPlane r1 := by omega
    simp only [h, hge, ↓reduceIte]
  · have hnl : ¬ halfPlane r1 < halfPlane r2 := by omega
    have hnr : ¬ halfPlane r2 < halfPlane r1 := by omega
    simp only [hnl, hnr, ↓reduceIte]
    rw [cross2dSgn_antisymm]
  · have hnl : ¬ halfPlane r1 < halfPlane r2 := by omega
    simp only [h, hnl, ↓reduceIte]; rfl

public theorem radialCmp_scale_pos {lam1 lam2 : CReal} (h1 : (0 : CReal) < lam1)
    (h2 : (0 : CReal) < lam2) (r1 r2 : Pt2) :
    radialCmp (lam1 * r1.1, lam1 * r1.2) (lam2 * r2.1, lam2 * r2.2) = radialCmp r1 r2 := by
  unfold radialCmp
  rw [halfPlane_scale_pos h1, halfPlane_scale_pos h2, cross2dSgn_scale_pos h1 h2]

private theorem radial_upper_eq_zero_imp {r1 r2 : Pt2}
    (h1 : halfPlane r1 = 0) (h2 : halfPlane r2 = 0)
    (hc : cross2dVal r1 r2 = (0 : CReal)) :
    ∃ lam : CReal, (0 : CReal) < lam ∧ r2 = (lam * r1.1, lam * r1.2) := by
  have hu1 := halfPlane_upper_iff.mp h1
  have hu2 := halfPlane_upper_iff.mp h2
  unfold cross2dVal at hc
  rcases hu1 with hy1 | ⟨hy1, hx1⟩
  · rcases hu2 with hy2 | ⟨hy2, hx2⟩
    · refine ⟨r2.2 / r1.2, creal_div_pos hy2 hy1, ?_⟩
      have hne1 : r1.2 ≠ 0 := hy1.2.symm
      have hcan : r2.2 / r1.2 * r1.2 = r2.2 := by
        rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm r1.2⁻¹ r1.2,
          CReal.mul_inv_cancel hne1, CReal.mul_one]
      have hxEq : r2.2 / r1.2 * r1.1 = r2.1 := by
        have hm : r1.1 * r2.2 = r1.2 * r2.1 := by grind
        have h1' := congrArg (· * r1.2⁻¹) hm
        have hcan2 : r1.2 * r2.1 * r1.2⁻¹ = r2.1 := by
          rw [CReal.mul_comm r1.2 r2.1, CReal.mul_assoc, CReal.mul_inv_cancel hne1, CReal.mul_one]
        rw [hcan2] at h1'
        rw [CReal.div_eq_mul_inv]
        grind
      rcases r2 with ⟨x2, y2⟩; simp only at hcan hxEq; rw [hxEq, hcan]
    · have hprod : r1.2 * r2.1 = 0 := by rw [hy2, CReal.mul_zero] at hc; grind
      rcases CReal.mul_eq_zero_iff.mp hprod with h0 | h0
      · exact absurd h0 hy1.2.symm
      · exact absurd h0 hx2.2.symm
  · rcases hu2 with hy2 | ⟨hy2, hx2⟩
    · have hprod : r1.1 * r2.2 = 0 := by rw [hy1, CReal.zero_mul] at hc; grind
      rcases CReal.mul_eq_zero_iff.mp hprod with h0 | h0
      · exact absurd h0 hx1.2.symm
      · exact absurd h0 hy2.2.symm
    · refine ⟨r2.1 / r1.1, creal_div_pos hx2 hx1, ?_⟩
      have hne1 : r1.1 ≠ 0 := hx1.2.symm
      have hcan : r2.1 / r1.1 * r1.1 = r2.1 := by
        rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm r1.1⁻¹ r1.1,
          CReal.mul_inv_cancel hne1, CReal.mul_one]
      rcases r2 with ⟨x2, y2⟩; simp only at hcan hy2
      rw [hy1, CReal.mul_zero, hcan, hy2]

public theorem radialCmp_eq_zero_iff {r1 r2 : Pt2}
    (hne1 : r1 ≠ ((0 : CReal), (0 : CReal))) (hne2 : r2 ≠ ((0 : CReal), (0 : CReal))) :
    radialCmp r1 r2 = 0 ↔
      ∃ lam : CReal, (0 : CReal) < lam ∧ r2 = (lam * r1.1, lam * r1.2) := by
  constructor
  · intro h
    unfold radialCmp at h; dsimp only at h
    split at h
    · exact absurd h (by decide)
    · split at h
      · exact absurd h (by decide)
      · have hhp : halfPlane r1 = halfPlane r2 := by omega
        have hcs : cross2dSgn r1 r2 = 0 := by grind
        have hc : cross2dVal r1 r2 = 0 := cRealSgn_zero_iff.mp hcs
        rcases halfPlane_lt_two r1 with hu | hl
        · exact radial_upper_eq_zero_imp hu (hhp ▸ hu) hc
        · have hn1 : halfPlane (-r1.1, -r1.2) = 0 := by rw [halfPlane_neg_flip hne1, hl]
          have hn2 : halfPlane (-r2.1, -r2.2) = 0 := by rw [halfPlane_neg_flip hne2, ← hhp, hl]
          have hcn : cross2dVal (-r1.1, -r1.2) (-r2.1, -r2.2) = 0 := by
            unfold cross2dVal at hc ⊢; grind
          obtain ⟨lam, hlam, heq⟩ := radial_upper_eq_zero_imp hn1 hn2 hcn
          refine ⟨lam, hlam, ?_⟩
          have hx := congrArg Prod.fst heq
          have hy := congrArg Prod.snd heq
          rcases r2 with ⟨x2, y2⟩; simp only at hx hy
          exact Prod.ext (by grind) (by grind)
  · rintro ⟨lam, hlam, hr2⟩
    rw [hr2]
    have h1 : (1 : CReal) < (1 : CReal) + (1 : CReal) := by grind
    have hpos1 : (0 : CReal) < (1 : CReal) := CReal.zero_lt_one
    have hs := radialCmp_scale_pos hpos1 hlam r1 r1
    rw [CReal.one_mul, CReal.one_mul, radialCmp_refl] at hs
    exact hs

private theorem radial_upper_cross_trans {r1 r2 r3 : Pt2}
    (h1 : halfPlane r1 = 0) (h2 : halfPlane r2 = 0) (h3 : halfPlane r3 = 0)
    (h12 : (0 : CReal) < cross2dVal r1 r2) (h23 : (0 : CReal) < cross2dVal r2 r3) :
    (0 : CReal) < cross2dVal r1 r3 := by
  have hu1 := halfPlane_upper_iff.mp h1
  have hu2 := halfPlane_upper_iff.mp h2
  have hu3 := halfPlane_upper_iff.mp h3
  have hv1nn : (0 : CReal) ≤ r1.2 := by rcases hu1 with h | ⟨h, _⟩ <;> grind
  have hv2pos : (0 : CReal) < r2.2 := by
    rcases hu2 with h | ⟨hy2, hx2⟩
    · exact h
    · unfold cross2dVal at h12
      rw [hy2, CReal.mul_zero] at h12
      have hprod : (0 : CReal) < -(r1.2 * r2.1) := by grind
      have hnn : (0 : CReal) ≤ r1.2 * r2.1 := CReal.mul_nonneg hv1nn hx2.1
      grind
  have hv3pos : (0 : CReal) < r3.2 := by
    rcases hu3 with h | ⟨hy3, hx3⟩
    · exact h
    · unfold cross2dVal at h23
      rw [hy3, CReal.mul_zero] at h23
      have hprod : (0 : CReal) < -(r2.2 * r3.1) := by grind
      have hpos : (0 : CReal) < r2.2 * r3.1 := creal_mul_pos hv2pos hx3
      grind
  have hplucker : r2.2 * cross2dVal r1 r3 =
      r3.2 * cross2dVal r1 r2 + r1.2 * cross2dVal r2 r3 := by
    unfold cross2dVal; grind
  have ht1 : (0 : CReal) < r3.2 * cross2dVal r1 r2 := creal_mul_pos hv3pos h12
  have ht2 : (0 : CReal) ≤ r1.2 * cross2dVal r2 r3 := CReal.mul_nonneg hv1nn h23.1
  have hrhs : (0 : CReal) < r2.2 * cross2dVal r1 r3 := by rw [hplucker]; grind
  exact creal_lt_of_mul_pos hv2pos hrhs

public theorem radialCmp_trans {r1 r2 r3 : Pt2}
    (hne1 : r1 ≠ ((0 : CReal), (0 : CReal)))
    (hne2 : r2 ≠ ((0 : CReal), (0 : CReal)))
    (hne3 : r3 ≠ ((0 : CReal), (0 : CReal)))
    (h12 : radialCmp r1 r2 = -1) (h23 : radialCmp r2 r3 = -1) :
    radialCmp r1 r3 = -1 := by
  unfold radialCmp at h12 h23 ⊢; dsimp only at h12 h23 ⊢
  have h01 : (0 : Nat) < 1 := by decide
  have h10 : ¬ (1 : Nat) < 0 := by decide
  rcases halfPlane_lt_two r1 with hp1 | hp1 <;>
    rcases halfPlane_lt_two r2 with hp2 | hp2 <;>
    rcases halfPlane_lt_two r3 with hp3 | hp3
  · simp only [hp1, hp2, hp3, Nat.lt_irrefl, ↓reduceIte] at h12 h23 ⊢
    have hc12 : (0 : CReal) < cross2dVal r1 r2 :=
      cRealSgn_pos_iff.mp (by unfold cross2dSgn at h12; grind)
    have hc23 : (0 : CReal) < cross2dVal r2 r3 :=
      cRealSgn_pos_iff.mp (by unfold cross2dSgn at h23; grind)
    have hc13 := radial_upper_cross_trans hp1 hp2 hp3 hc12 hc23
    unfold cross2dSgn; rw [cRealSgn_pos hc13]
  · simp only [hp1, hp3, h01, ↓reduceIte]
  · simp only [hp2, hp3, h10, h01, ↓reduceIte] at h23; exact absurd h23 (by decide)
  · simp only [hp1, hp3, h01, ↓reduceIte]
  · simp only [hp1, hp2, h10, h01, ↓reduceIte] at h12; exact absurd h12 (by decide)
  · simp only [hp1, hp2, h10, h01, ↓reduceIte] at h12; exact absurd h12 (by decide)
  · simp only [hp2, hp3, h10, h01, ↓reduceIte] at h23; exact absurd h23 (by decide)
  · simp only [hp1, hp2, hp3, Nat.lt_irrefl, ↓reduceIte] at h12 h23 ⊢
    have hc12 : (0 : CReal) < cross2dVal (-r1.1, -r1.2) (-r2.1, -r2.2) := by
      have h0 : (0 : CReal) < cross2dVal r1 r2 :=
        cRealSgn_pos_iff.mp (by unfold cross2dSgn at h12; grind)
      unfold cross2dVal at h0 ⊢; grind
    have hc23 : (0 : CReal) < cross2dVal (-r2.1, -r2.2) (-r3.1, -r3.2) := by
      have h0 : (0 : CReal) < cross2dVal r2 r3 :=
        cRealSgn_pos_iff.mp (by unfold cross2dSgn at h23; grind)
      unfold cross2dVal at h0 ⊢; grind
    have hn1 : halfPlane (-r1.1, -r1.2) = 0 := by rw [halfPlane_neg_flip hne1, hp1]
    have hn2 : halfPlane (-r2.1, -r2.2) = 0 := by rw [halfPlane_neg_flip hne2, hp2]
    have hn3 : halfPlane (-r3.1, -r3.2) = 0 := by rw [halfPlane_neg_flip hne3, hp3]
    have hc13n := radial_upper_cross_trans hn1 hn2 hn3 hc12 hc23
    have hc13 : (0 : CReal) < cross2dVal r1 r3 := by unfold cross2dVal at hc13n ⊢; grind
    unfold cross2dSgn; rw [cRealSgn_pos hc13]

public theorem radialCmp_eq_trans {r1 r2 r3 : Pt2}
    (hne1 : r1 ≠ ((0 : CReal), (0 : CReal)))
    (hne2 : r2 ≠ ((0 : CReal), (0 : CReal)))
    (hne3 : r3 ≠ ((0 : CReal), (0 : CReal)))
    (h12 : radialCmp r1 r2 = 0) (h23 : radialCmp r2 r3 = 0) :
    radialCmp r1 r3 = 0 := by
  obtain ⟨l1, hl1, hr2⟩ := (radialCmp_eq_zero_iff hne1 hne2).mp h12
  obtain ⟨l2, hl2, hr3⟩ := (radialCmp_eq_zero_iff hne2 hne3).mp h23
  apply (radialCmp_eq_zero_iff hne1 hne3).mpr
  refine ⟨l2 * l1, creal_mul_pos hl2 hl1, ?_⟩
  rw [hr3, hr2]; exact Prod.ext (by grind) (by grind)

public theorem radialCmp_congr_left {r1 r1' r2 : Pt2}
    (hne1 : r1 ≠ ((0 : CReal), (0 : CReal)))
    (hne1' : r1' ≠ ((0 : CReal), (0 : CReal)))
    (heq : radialCmp r1 r1' = 0) : radialCmp r1 r2 = radialCmp r1' r2 := by
  obtain ⟨lam, hlam, hr1'⟩ := (radialCmp_eq_zero_iff hne1 hne1').mp heq
  rw [hr1']
  have hs := radialCmp_scale_pos hlam CReal.zero_lt_one r1 r2
  rw [CReal.one_mul, CReal.one_mul] at hs
  exact hs.symm

public theorem radialCmp_congr_right {r1 r2 r2' : Pt2}
    (hne2 : r2 ≠ ((0 : CReal), (0 : CReal)))
    (hne2' : r2' ≠ ((0 : CReal), (0 : CReal)))
    (heq : radialCmp r2 r2' = 0) : radialCmp r1 r2 = radialCmp r1 r2' := by
  rw [radialCmp_antisymm r1 r2, radialCmp_antisymm r1 r2',
    radialCmp_congr_left hne2 hne2' heq]

public theorem radialCmp_unit_eq_zero_iff {r1 r2 : Pt2}
    (hu1 : dot2dVal r1 r1 = (1 : CReal)) (hu2 : dot2dVal r2 r2 = (1 : CReal)) :
    radialCmp r1 r2 = 0 ↔ r1 = r2 := by
  have hne1 : r1 ≠ ((0 : CReal), (0 : CReal)) := fun h => by
    have := (dot2dVal_self_eq_zero_iff r1).mpr h; rw [hu1] at this; exact CReal.one_ne_zero this
  have hne2 : r2 ≠ ((0 : CReal), (0 : CReal)) := fun h => by
    have := (dot2dVal_self_eq_zero_iff r2).mpr h; rw [hu2] at this; exact CReal.one_ne_zero this
  constructor
  · intro h
    obtain ⟨lam, hlam, hr2⟩ := (radialCmp_eq_zero_iff hne1 hne2).mp h
    rw [hr2] at hu2
    have hsq : lam * lam * dot2dVal r1 r1 = 1 := by
      unfold dot2dVal at hu2 ⊢; grind
    rw [hu1, CReal.mul_one] at hsq
    have hfac : (lam - 1) * (lam + 1) = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hfac with hm | hp
    · have hl1 : lam = 1 := by grind
      rw [hr2, hl1, CReal.one_mul, CReal.one_mul]
    · grind
  · intro h; rw [h, radialCmp_refl]

public theorem radialCmp_neg_upper {r : Pt2} (hne : r ≠ ((0 : CReal), (0 : CReal)))
    (hu : halfPlane r = 0) : radialCmp r (-r.1, -r.2) = -1 := by
  unfold radialCmp; dsimp only
  have h01 : (0 : Nat) < 1 := by decide
  rw [halfPlane_neg_flip hne, hu]; simp only [Nat.sub_zero, h01, ↓reduceIte]

/-! ## 4. Exact Knife-Edge Curvature-Jet Sector Ordering (`sectorJetCmp`) -/

public theorem sectorJetCmp_trichotomy (j1 j2 : SectorJetReal) :
    sectorJetCmp j1 j2 = -1 ∨ sectorJetCmp j1 j2 = 0 ∨ sectorJetCmp j1 j2 = 1 := by
  unfold sectorJetCmp
  rcases radialCmp_trichotomy j1.normal j2.normal with h | h | h
  · simp [h]
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
    exact cRealSgn_trichotomy (j1.kappa - j2.kappa)
  · simp [h]

public theorem sectorJetCmp_refl (j : SectorJetReal) : sectorJetCmp j j = 0 := by
  unfold sectorJetCmp
  simp [radialCmp_refl, cRealSgn_sub_self]

public theorem sectorJetCmp_antisymm (j1 j2 : SectorJetReal) :
    sectorJetCmp j1 j2 = -(sectorJetCmp j2 j1) := by
  unfold sectorJetCmp
  rw [radialCmp_antisymm j1.normal j2.normal, cRealSgn_sub_antisymm j1.kappa j2.kappa]
  rcases radialCmp_trichotomy j2.normal j1.normal with h | h | h <;> simp [h]

public theorem sectorJetCmp_scale_pos {lam1 lam2 : CReal} (h1 : (0 : CReal) < lam1)
    (h2 : (0 : CReal) < lam2) (j1 j2 : SectorJetReal) :
    sectorJetCmp
      ⟨(lam1 * j1.normal.1, lam1 * j1.normal.2), j1.kappa⟩
      ⟨(lam2 * j2.normal.1, lam2 * j2.normal.2), j2.kappa⟩ =
      sectorJetCmp j1 j2 := by
  unfold sectorJetCmp
  dsimp only
  rw [radialCmp_scale_pos h1 h2]

public theorem sectorJetCmp_tangent_tiebreak {j1 j2 : SectorJetReal}
    (h : radialCmp j1.normal j2.normal = 0) :
    sectorJetCmp j1 j2 = cRealSgn (j1.kappa - j2.kappa) := by
  unfold sectorJetCmp; simp [h]

public theorem sectorJetCmp_eq_zero_iff {j1 j2 : SectorJetReal}
    (hne1 : j1.normal ≠ ((0 : CReal), (0 : CReal)))
    (hne2 : j2.normal ≠ ((0 : CReal), (0 : CReal))) :
    sectorJetCmp j1 j2 = 0 ↔
      (∃ lam : CReal, (0 : CReal) < lam ∧
        j2.normal = (lam * j1.normal.1, lam * j1.normal.2)) ∧ j1.kappa = j2.kappa := by
  rw [← radialCmp_eq_zero_iff hne1 hne2]
  unfold sectorJetCmp; dsimp only
  by_cases hr : radialCmp j1.normal j2.normal = 0
  · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    rw [cRealSgn_zero_iff]; exact ⟨fun h => by grind, fun h => by rw [h, CReal.sub_self]⟩
  · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte, false_and]

public theorem sectorJetCmp_trans {j1 j2 j3 : SectorJetReal}
    (hne1 : j1.normal ≠ ((0 : CReal), (0 : CReal)))
    (hne2 : j2.normal ≠ ((0 : CReal), (0 : CReal)))
    (hne3 : j3.normal ≠ ((0 : CReal), (0 : CReal)))
    (h12 : sectorJetCmp j1 j2 = -1) (h23 : sectorJetCmp j2 j3 = -1) :
    sectorJetCmp j1 j3 = -1 := by
  unfold sectorJetCmp at h12 h23 ⊢
  rcases radialCmp_trichotomy j1.normal j2.normal with r12 | r12 | r12 <;>
    rcases radialCmp_trichotomy j2.normal j3.normal with r23 | r23 | r23
  · have r13 := radialCmp_trans hne1 hne2 hne3 r12 r23
    simp [r13]
  · have r13 : radialCmp j1.normal j3.normal = -1 := by
      rw [← radialCmp_congr_right hne2 hne3 r23]; exact r12
    simp [r13]
  · simp [r23] at h23
  · have r13 : radialCmp j1.normal j3.normal = -1 := by
      rw [radialCmp_congr_left hne1 hne2 r12]; exact r23
    simp [r13]
  · have r13 := radialCmp_eq_trans hne1 hne2 hne3 r12 r23
    simp only [r12, ne_eq, not_true_eq_false, ↓reduceIte] at h12
    simp only [r23, ne_eq, not_true_eq_false, ↓reduceIte] at h23
    simp only [r13, ne_eq, not_true_eq_false, ↓reduceIte]
    have hk12 : j1.kappa - j2.kappa < 0 := cRealSgn_neg_iff.mp h12
    have hk23 : j2.kappa - j3.kappa < 0 := cRealSgn_neg_iff.mp h23
    exact cRealSgn_neg (by grind)
  · simp [r23] at h23
  · simp [r12] at h12
  · simp [r12] at h12
  · simp [r12] at h12

public theorem sectorJetCmp_unit_eq_zero_iff {j1 j2 : SectorJetReal}
    (hu1 : dot2dVal j1.normal j1.normal = (1 : CReal))
    (hu2 : dot2dVal j2.normal j2.normal = (1 : CReal)) :
    sectorJetCmp j1 j2 = 0 ↔ j1 = j2 := by
  have hne1 : j1.normal ≠ ((0 : CReal), (0 : CReal)) := fun h => by
    have := (dot2dVal_self_eq_zero_iff j1.normal).mpr h
    rw [hu1] at this; exact CReal.one_ne_zero this
  have hne2 : j2.normal ≠ ((0 : CReal), (0 : CReal)) := fun h => by
    have := (dot2dVal_self_eq_zero_iff j2.normal).mpr h
    rw [hu2] at this; exact CReal.one_ne_zero this
  rw [sectorJetCmp_eq_zero_iff hne1 hne2, ← radialCmp_eq_zero_iff hne1 hne2,
    radialCmp_unit_eq_zero_iff hu1 hu2]
  cases j1; cases j2; simp

/-! ## 5. `<= std3` Compile-Time Axiom Guards (`100%` of Public Theorems) -/

#assert_std3 cRealSgn_pos
#assert_std3 cRealSgn_neg
#assert_std3 cRealSgn_zero
#assert_std3 cRealSgn_trichotomy
#assert_std3 cRealSgn_pos_iff
#assert_std3 cRealSgn_neg_iff
#assert_std3 cRealSgn_zero_iff
#assert_std3 cRealSgn_neg_val
#assert_std3 cRealSgn_mul_pos
#assert_std3 cRealSgn_sub_zero
#assert_std3 cRealSgn_sub_self
#assert_std3 cRealSgn_sub_antisymm
#assert_std3 cRealSgn_bv_neg
#assert_std3 cRealSgn_bv_eq_zero_iff
#assert_std3 cRealSgn_bv_slt_zero_iff
#assert_std3 cRealSgn_bv_sgt_zero_iff
#assert_std3 arbVal_point_zero_eq
#assert_std3 cComplex_real_add
#assert_std3 cComplex_real_sub
#assert_std3 cComplex_real_mul
#assert_std3 dot2dVal_comm
#assert_std3 dot2dVal_self_nonneg
#assert_std3 dot2dVal_self_eq_zero_iff
#assert_std3 dot3dVal_comm
#assert_std3 dot3dVal_self_nonneg
#assert_std3 dot3dVal_self_eq_zero_iff
#assert_std3 cross2dVal_antisymm
#assert_std3 cross2dVal_self
#assert_std3 cross2dVal_scale
#assert_std3 cross2dSgn_antisymm
#assert_std3 cross2dSgn_self
#assert_std3 cross2dSgn_scale_pos
#assert_std3 cross2d_dot2d_lagrange
#assert_std3 cross3dVal_antisymm
#assert_std3 cross3dVal_self
#assert_std3 cross3dVal_orthog_left
#assert_std3 cross3dVal_orthog_right
#assert_std3 orient2dVal_eq_explicit
#assert_std3 orient2dVal_swap_bc
#assert_std3 orient2dSgn_swap_bc
#assert_std3 orient2dVal_cyclic
#assert_std3 orient2dVal_translate
#assert_std3 orient2dSgn_scale_pos
#assert_std3 orient2dVal_degen_ab
#assert_std3 det3Val_eq_sarrus
#assert_std3 det3Val_swap_vw
#assert_std3 det3Val_swap_uv
#assert_std3 det3Val_cyclic
#assert_std3 orient3dVal_swap_cd
#assert_std3 orient3dSgn_swap_cd
#assert_std3 orient3dVal_swap_bc
#assert_std3 orient3dVal_translate
#assert_std3 orient3dSgn_scale_pos
#assert_std3 orient3dVal_degen_ab
#assert_std3 halfPlane_lt_two
#assert_std3 halfPlane_upper_iff
#assert_std3 halfPlane_lower_iff
#assert_std3 halfPlane_scale_pos
#assert_std3 halfPlane_neg_flip
#assert_std3 radialCmp_trichotomy
#assert_std3 radialCmp_refl
#assert_std3 radialCmp_antisymm
#assert_std3 radialCmp_scale_pos
#assert_std3 radialCmp_eq_zero_iff
#assert_std3 radialCmp_trans
#assert_std3 radialCmp_eq_trans
#assert_std3 radialCmp_congr_left
#assert_std3 radialCmp_congr_right
#assert_std3 radialCmp_unit_eq_zero_iff
#assert_std3 radialCmp_neg_upper
#assert_std3 sectorJetCmp_trichotomy
#assert_std3 sectorJetCmp_refl
#assert_std3 sectorJetCmp_antisymm
#assert_std3 sectorJetCmp_scale_pos
#assert_std3 sectorJetCmp_tangent_tiebreak
#assert_std3 sectorJetCmp_eq_zero_iff
#assert_std3 sectorJetCmp_trans
#assert_std3 sectorJetCmp_unit_eq_zero_iff

end LeanQbe.T.Examples.BRep.Proofs
