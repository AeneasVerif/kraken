/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeStereo
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Curved Witness-Bridge Discharges: Exact Right Circular Cylinder & Coaxial Hollow Pipe
  (`BRep/Proofs/CurvedBridgeCyl.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) production module
discharging `RaySamplesCoverSolids`, `hBvhModels`, `uv_loops_ok`, stereographic pullback, and
implicit-equation equivalence (`GeomBoundary cylBRepRef = Boundary CylSolidSet3`) for right
circular cylinders and coaxial hollow-pipe dual-partition Booleans.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit (at_inv_pos at_mul_lt_of_pos_left
  at_mul_lt_of_pos_right bsp_inv_one unit_interp_cb)

/-! ## 0. Pure-Kernel `CReal` Micro-Kit -/

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem c_two_eq : (2 : CReal) = 1 + 1 := by
  change CReal.ofRat (2 : Rat) = CReal.ofRat 1 + CReal.ofRat 1
  rw [← CReal.ofRat_add]
  exact congrArg CReal.ofRat (by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])

private theorem c_two_pos : (0 : CReal) < 2 := cReal_ofRat_lt_iff.mpr (by decide)

private theorem c_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)

private theorem c_lt_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩

private theorem c_le_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨CReal.le_trans h1 h2.1, fun heq => h2.2 (CReal.le_antisymm h2.1 (heq ▸ h1))⟩

private theorem c_lt_tr {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c := c_lt_le h1 h2.1

private theorem c_not_le_of_lt {a b : CReal} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => h.2 (CReal.le_antisymm h.1 hba)

private theorem c_lt_of_not_le {a b : CReal} (h : ¬ (b ≤ a)) : a < b :=
  (CReal.le_total a b).elim (fun hab => ⟨hab, fun heq => h (heq ▸ CReal.le_refl _)⟩)
    (fun hba => absurd hba h)

private theorem c_le_of_not_lt {a b : CReal} (h : ¬ (b < a)) : a ≤ b :=
  (CReal.le_total a b).elim id fun hba =>
    Classical.byContradiction fun hnab => h ⟨hba, fun heq => hnab (heq ▸ CReal.le_refl _)⟩

private theorem c_add_lt_r {a b : CReal} (c : CReal) (h : a < b) : a + c < b + c :=
  ⟨CReal.add_le_add_right c h.1, fun heq => h.2 (by
    have h1 := congrArg (· + -c) heq
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1)⟩

private theorem c_add_lt_l {a b : CReal} (c : CReal) (h : a < b) : c + a < c + b := by
  rw [CReal.add_comm c a, CReal.add_comm c b]; exact c_add_lt_r c h

private theorem c_add_le_lt {a b c d : CReal} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  c_le_lt (CReal.add_le_add_right c h1) (c_add_lt_l b h2)

private theorem c_add_lt_le {a b c d : CReal} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  c_lt_le (c_add_lt_r c h1) (CReal.add_le_add_left b h2)

private theorem c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  have h1 := c_add_lt_r (-a) h; rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem c_sub_neg {a b : CReal} (h : a < b) : a - b < (0 : CReal) := by
  have h1 := c_add_lt_r (-b) h; rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem c_neg_nonneg {a : CReal} (h : a ≤ 0) : (0 : CReal) ≤ -a := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_mul_neg (a b : CReal) : (-a) * (-b) = a * b := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

private theorem c_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]

private theorem c_add_sub_cancel (a b : CReal) : a + b - b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]

private theorem c_sub_sub_cancel (a b : CReal) : a - (a - b) = b := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
    ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]

private theorem c_sub_add_left (a b : CReal) : a - (a + b) = -b := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]

private theorem c_half_add_half (a : CReal) : a / (2 : CReal) + a / (2 : CReal) = a := by
  calc a / (2 : CReal) + a / (2 : CReal)
      = a / (2 : CReal) * (1 + 1) := by rw [CReal.mul_add, CReal.mul_one]
    _ = a / (2 : CReal) * (2 : CReal) := by rw [← c_two_eq]
    _ = a := cReal_div_cancel_right c_two_pos.2.symm

private theorem c_half_lt {r : CReal} (hr : (0 : CReal) < r) : r / (2 : CReal) < r := by
  have h := c_add_lt_l (r / (2 : CReal)) (cReal_half_pos hr)
  rwa [CReal.add_zero, c_half_add_half] at h

private theorem c_half_sq_lt_sq {r : CReal} (hr : (0 : CReal) < r) :
    (r / (2 : CReal)) * (r / (2 : CReal)) < r * r :=
  cReal_sq_lt_sq_of_nonneg (cReal_half_pos hr).1 (c_half_lt hr)

private theorem c_mid_bounds {a b : CReal} (hab : a < b) :
    a < (a + b) / (2 : CReal) ∧ (a + b) / (2 : CReal) < b := by
  have hdiv : (a + b) / (2 : CReal) = a / (2 : CReal) + b / (2 : CReal) := by
    rw [CReal.div_eq_mul_inv, CReal.add_mul, ← CReal.div_eq_mul_inv, ← CReal.div_eq_mul_inv]
  have hlt : a / (2 : CReal) < b / (2 : CReal) := by
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    exact at_mul_lt_of_pos_right hab (at_inv_pos c_two_pos)
  rw [hdiv]
  exact ⟨by have h := c_add_lt_l (a / (2 : CReal)) hlt; rwa [c_half_add_half] at h,
         by have h := c_add_lt_r (b / (2 : CReal)) hlt; rwa [c_half_add_half] at h⟩

private theorem c_lerp_const (t a : CReal) : (1 - t) * a + t * a = a := by
  rw [← CReal.add_mul, c_sub_add_cancel, CReal.one_mul]

private theorem c_two_mul_div (a : CReal) : (2 : CReal) * (a / (2 : CReal)) = a := by
  rw [CReal.mul_comm]; exact cReal_div_cancel_right c_two_pos.2.symm

private theorem c_div_two_mul_eq {r R : CReal} (hR : (0 : CReal) < R) :
    r / ((2 : CReal) * R) * R = r / (2 : CReal) := by
  have h2R : (2 : CReal) * R ≠ 0 := (cReal_mul_pos c_two_pos hR).2.symm
  have hcan := cReal_div_cancel_right (a := r) h2R
  have h2can := cReal_div_cancel_right (a := r) c_two_pos.2.symm
  have hmul : (2 : CReal) * (r / ((2 : CReal) * R) * R - r / (2 : CReal)) = 0 := by
    rw [CReal.mul_sub]
    calc (2 : CReal) * (r / ((2 : CReal) * R) * R) - (2 : CReal) * (r / (2 : CReal))
        = r / ((2 : CReal) * R) * ((2 : CReal) * R) - r / (2 : CReal) * (2 : CReal) := by
            congr 1 <;> ac_rfl
      _ = r - r := by rw [hcan, h2can]
      _ = 0 := CReal.sub_self r
  rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
  · exact absurd h0 c_two_pos.2.symm
  · exact CReal.sub_eq_zero_iff.mp h0

private theorem c_sq_add_expand (a b : CReal) :
    (a + b) * (a + b) = a * a + (2 : CReal) * (a * b) + b * b := by
  rw [c_two_eq, CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.add_mul, CReal.one_mul]
  ac_rfl

private theorem c_lagrange_2d (a b c d : CReal) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have hlag := CReal.sq_nonneg (a * d - b * c)
  have hid : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
      (a * d - b * c) * (a * d - b * c) := by
    rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.add_mul, CReal.mul_add, CReal.mul_add,
      CReal.sub_mul, CReal.mul_sub, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    have hm1 : a * c * (a * c) = a * a * (c * c) := by ac_rfl
    have hm2 : b * d * (b * d) = b * b * (d * d) := by ac_rfl
    have hm3 : a * d * (a * d) = a * a * (d * d) := by ac_rfl
    have hm4 : b * c * (b * c) = b * b * (c * c) := by ac_rfl
    have hm5 : b * d * (a * c) = a * c * (b * d) := by ac_rfl
    have hm6 : a * d * (b * c) = a * c * (b * d) := by ac_rfl
    have hm7 : b * c * (a * d) = a * c * (b * d) := by ac_rfl
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    calc a * a * (c * c) + a * a * (d * d) + (b * b * (c * c) + b * b * (d * d)) +
          (-(a * a * (c * c)) + -(a * c * (b * d)) + (-(a * c * (b * d)) + -(b * b * (d * d))))
        = (a * a * (c * c) + -(a * a * (c * c))) + (b * b * (d * d) + -(b * b * (d * d))) +
          (a * a * (d * d) + -(a * c * (b * d)) + (-(a * c * (b * d)) + b * b * (c * c))) := by
            ac_rfl
      _ = _ := by rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add, CReal.zero_add]
  exact CReal.sub_nonneg_iff.mp (hid ▸ hlag)

private theorem c_norm2d_split (x1 y1 x2 y2 : CReal) :
    (x1 + x2) * (x1 + x2) + (y1 + y2) * (y1 + y2) =
      (x1 * x1 + y1 * y1) + (2 : CReal) * (x1 * x2 + y1 * y2) + (x2 * x2 + y2 * y2) := by
  rw [c_sq_add_expand x1 x2, c_sq_add_expand y1 y2, CReal.mul_add]; ac_rfl

private theorem c_one_lt_one_add_sq {s : CReal} (hs : (0 : CReal) < s) :
    (1 : CReal) < ((1 : CReal) + s) * ((1 : CReal) + s) := by
  rw [c_sq_add_expand, CReal.one_mul, CReal.one_mul]
  have h1 : (0 : CReal) < (2 : CReal) * s + s * s := by
    have h := c_add_lt_le (cReal_mul_pos c_two_pos hs) (CReal.sq_nonneg s)
    rwa [CReal.add_zero] at h
  have h2 := c_add_lt_l (1 : CReal) h1
  rwa [CReal.add_zero, ← CReal.add_assoc] at h2

private theorem c_one_le_one_add_sq {s : CReal} (hs : (0 : CReal) ≤ s) :
    (1 : CReal) ≤ ((1 : CReal) + s) * ((1 : CReal) + s) := by
  rw [c_sq_add_expand, CReal.one_mul, CReal.one_mul]
  have h1 : (0 : CReal) ≤ (2 : CReal) * s + s * s :=
    CReal.add_nonneg (CReal.mul_nonneg c_two_pos.1 hs) (CReal.sq_nonneg s)
  have h2 := CReal.add_le_add_left (1 : CReal) h1
  rwa [CReal.add_zero, ← CReal.add_assoc] at h2

private theorem c_distSq_lerp (p q : Pt3) (t : CReal) :
    distSq p ((1 - t) * p.1 + t * q.1, (1 - t) * p.2.1 + t * q.2.1, (1 - t) * p.2.2 + t * q.2.2) =
      (t * t) * distSq p q := by
  dsimp only [distSq]
  have hstep : ∀ a b : CReal, a - ((1 - t) * a + t * b) = t * (a - b) := fun a b => by
    rw [CReal.sub_mul, CReal.one_mul, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    calc a + (-a + t * a + -(t * b)) = (a + -a) + (t * a + -(t * b)) := by ac_rfl
      _ = t * a + -(t * b) := by rw [CReal.add_neg_cancel, CReal.zero_add]
  rw [hstep p.1 q.1, hstep p.2.1 q.2.1, hstep p.2.2 q.2.2]
  simp only [CReal.mul_add]
  have hsq : ∀ z : CReal, t * z * (t * z) = (t * t) * (z * z) := fun z => by ac_rfl
  rw [hsq, hsq, hsq]

private theorem c_ball_z_shift_m {p : Pt3} {r d : CReal} (hsq : d * d < r * r) :
    Ball p r (p.1, p.2.1, p.2.2 - d) := by
  dsimp only [Ball, distSq]
  rwa [CReal.sub_self, CReal.sub_self, c_sub_sub_cancel, CReal.mul_zero,
    CReal.zero_add, CReal.zero_add]

private theorem c_ball_z_shift_p {p : Pt3} {r d : CReal} (hsq : d * d < r * r) :
    Ball p r (p.1, p.2.1, p.2.2 + d) := by
  dsimp only [Ball, distSq]
  rwa [CReal.sub_self, CReal.sub_self, c_sub_add_left, c_neg_mul_neg, CReal.mul_zero,
    CReal.zero_add, CReal.zero_add]

private theorem c_stereo_wsum (u : CReal) :
    (1 - u) * (1 - u) + 2 * u * (1 - u) + u * u * 2 = 1 + u * u := by
  rw [c_two_eq, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.add_mul, CReal.add_mul,
    CReal.mul_add, CReal.mul_sub]
  simp only [CReal.one_mul, CReal.mul_one, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
  calc 1 + -u + (-u + u * u) + (u + -(u * u) + (u + -(u * u))) + (u * u + u * u)
      = (u + -u) + (u + -u) + (u * u + -(u * u)) + (u * u + -(u * u)) + (1 + u * u) := by ac_rfl
    _ = 1 + u * u := by
        rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add,
          CReal.zero_add, CReal.zero_add, CReal.zero_add]

private theorem c_stereo_cos_w (u : CReal) :
    (1 - u) * (1 - u) + 2 * u * (1 - u) = 1 - u * u := by
  rw [c_two_eq, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.add_mul, CReal.add_mul,
    CReal.mul_sub]
  simp only [CReal.one_mul, CReal.mul_one, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
  calc 1 + -u + (-u + u * u) + (u + -(u * u) + (u + -(u * u)))
      = (u + -u) + (u + -u) + (u * u + -(u * u)) + (1 + -(u * u)) := by ac_rfl
    _ = 1 + -(u * u) := by
        rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add,
          CReal.zero_add, CReal.zero_add]

private theorem c_stereo_sin_w (u : CReal) :
    2 * u * (1 - u) + u * u * 2 = (2 : CReal) * u := by
  rw [CReal.mul_sub, CReal.mul_one, CReal.sub_eq_add_neg]
  calc (2 : CReal) * u + -((2 : CReal) * u * u) + u * u * 2
      = (2 : CReal) * u + ((2 : CReal) * u * u + -((2 : CReal) * u * u)) := by ac_rfl
    _ = (2 : CReal) * u := by rw [CReal.add_neg_cancel, CReal.add_zero]

private theorem c_lerp_v_const (a v : CReal) : a * (1 - v) + a * v = a := by
  rw [CReal.mul_comm a (1 - v), CReal.mul_comm a v]; exact c_lerp_const v a

private theorem c_lerp_v_pair (a b v : CReal) :
    (1 - v) * a + v * b = a + v * (b - a) := by
  rw [CReal.sub_mul, CReal.one_mul, CReal.mul_sub, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
  ac_rfl

private theorem c_box_pm_bounds {c R s : CReal} (hR : (0 : CReal) ≤ R)
    (hs : s = -1 ∨ s = 0 ∨ s = 1) : c - R ≤ c + s * R ∧ c + s * R ≤ c + R := by
  have hle1 : c - R ≤ c := by
    have h := CReal.add_le_add_left c (CReal.neg_le_neg hR)
    rwa [CReal.neg_zero, CReal.add_zero, ← CReal.sub_eq_add_neg] at h
  have hle2 : c ≤ c + R := by
    have h := CReal.add_le_add_left c hR; rwa [CReal.add_zero] at h
  rcases hs with rfl | rfl | rfl
  · rw [CReal.neg_mul, CReal.one_mul, ← CReal.sub_eq_add_neg]
    exact ⟨CReal.le_refl _, CReal.le_trans hle1 hle2⟩
  · rw [CReal.zero_mul, CReal.add_zero]; exact ⟨hle1, hle2⟩
  · rw [CReal.one_mul]; exact ⟨CReal.le_trans hle1 hle2, CReal.le_refl _⟩

/-! ## 3. Exact Right Circular Cylinder (`x² + y² ≤ R² ∧ z0 ≤ z ≤ z1`) -/

/-- Closed right circular cylinder along the Z-axis in `ℝ³`. -/
@[expose] public def CylSolidSet3 (cx cy R z0 z1 : CReal) : Set3 :=
  fun p =>
    (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ≤ R * R ∧
    z0 ≤ p.2.2 ∧ p.2.2 ≤ z1

/-- Open interior predicate of `CylSolidSet3`. -/
@[expose] public def CylSolidOpen (cx cy R z0 z1 : CReal) : Set3 :=
  fun p =>
    (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) < R * R ∧
    z0 < p.2.2 ∧ p.2.2 < z1

/-- Exact topological boundary locus of `CylSolidSet3` (lateral wall + two circular disk caps). -/
@[expose] public def CylSolidBnd (cx cy R z0 z1 : CReal) : Set3 :=
  fun p =>
    ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) = R * R ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1) ∨
    ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ≤ R * R ∧ (p.2.2 = z0 ∨ p.2.2 = z1))

/-- Tight enclosing rational AABB of a rational Z-cylinder
`[cx-R, cx+R] × [cy-R, cy+R] × [z0, z1]`. -/
@[expose] public noncomputable def cylBox3Rat (cx cy R z0 z1 : Rat) : Box3Rat :=
  { xmin := cx - R, xmax := cx + R
    ymin := cy - R, ymax := cy + R
    zmin := z0, zmax := z1 }

/-- Pure-`ℚ` stereographic `(1, 1, 2)` bidegree-`(2, 1)` rational Bézier lateral cylinder quadrant
patch (`(sx, sy) ∈ {±1}²`, zero `√2`!). -/
@[expose] public noncomputable def cylQuadPatch (cx cy R z0 z1 sx sy : CReal) : RatBezierPatch :=
  { degU := 2
    degV := 1
    ctrl := fun i j =>
      let zv := if j == 0 then z0 else z1
      { x := cx + sx * R * stereoCx i
        y := cy + sy * R * stereoSy i
        z := zv
        w := stereoW i } }

private theorem cylQuadPatch_eval (cx cy R z0 z1 sx sy u v : CReal) :
    (cylQuadPatch cx cy R z0 z1 sx sy).eval u v =
      (cx + sx * R * stereoCos u,
       cy + sy * R * stereoSin u,
       z0 + v * (z1 - z0)) := by
  have hW := stereo_den_pos u
  have hWne := hW.2.symm
  simp only [RatBezierPatch.eval, RatBezierPatch.evalDen, RatBezierPatch.evalNumX,
    RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, cylQuadPatch, stereoW,
    stereoCx, stereoSy, Nat.zero_add, show (1 + 1 : Nat) = 2 from rfl,
    beq_self_eq_true, show (1 == 0) = false by decide,
    ↓reduceIte, Bool.false_eq_true, bernstein_2_0_cb, bernstein_2_1_cb, bernstein_2_2_cb,
    bernstein_1_0_cb, bernstein_1_1_cb]
  have hden :
      ((1 - u) * (1 - u) * (1 - v) * 1 + (1 - u) * (1 - u) * v * 1) +
        (2 * u * (1 - u) * (1 - v) * 1 + 2 * u * (1 - u) * v * 1) +
        (u * u * (1 - v) * 2 + u * u * v * 2) = 1 + u * u := by
    simp only [CReal.mul_one]
    have h3 : u * u * (1 - v) * 2 + u * u * v * 2 = u * u * 2 := by
      calc u * u * (1 - v) * 2 + u * u * v * 2
          = u * u * 2 * (1 - v) + u * u * 2 * v := by congr 1 <;> ac_rfl
        _ = u * u * 2 := c_lerp_v_const _ v
    rw [c_lerp_v_const, c_lerp_v_const, h3, c_stereo_wsum]
  rw [hden]
  have hpair : ∀ w A : CReal, w * (1 - v) * A + w * v * A = w * A := fun w A => by
    calc w * (1 - v) * A + w * v * A
        = (w * A) * (1 - v) + (w * A) * v := by congr 1 <;> ac_rfl
      _ = w * A := c_lerp_v_const _ v
  have hnx :
      ((1 - u) * (1 - u) * (1 - v) * 1 * (cx + sx * R * 1) +
          (1 - u) * (1 - u) * v * 1 * (cx + sx * R * 1)) +
        (2 * u * (1 - u) * (1 - v) * 1 * (cx + sx * R * 1) +
          2 * u * (1 - u) * v * 1 * (cx + sx * R * 1)) +
        (u * u * (1 - v) * 2 * (cx + sx * R * 0) +
          u * u * v * 2 * (cx + sx * R * 0)) =
      cx * (1 + u * u) + sx * R * (1 - u * u) := by
    simp only [CReal.mul_one, CReal.mul_zero, CReal.add_zero]
    have h3 : u * u * (1 - v) * 2 * cx + u * u * v * 2 * cx = u * u * 2 * cx := by
      calc u * u * (1 - v) * 2 * cx + u * u * v * 2 * cx
          = (u * u * 2 * cx) * (1 - v) + (u * u * 2 * cx) * v := by congr 1 <;> ac_rfl
        _ = u * u * 2 * cx := c_lerp_v_const _ v
    rw [hpair, hpair, h3, ← c_stereo_wsum u, ← c_stereo_cos_w u]
    simp only [CReal.mul_add]; ac_rfl
  have hny :
      ((1 - u) * (1 - u) * (1 - v) * 1 * (cy + sy * R * 0) +
          (1 - u) * (1 - u) * v * 1 * (cy + sy * R * 0)) +
        (2 * u * (1 - u) * (1 - v) * 1 * (cy + sy * R * 1) +
          2 * u * (1 - u) * v * 1 * (cy + sy * R * 1)) +
        (u * u * (1 - v) * 2 * (cy + sy * R * 1) +
          u * u * v * 2 * (cy + sy * R * 1)) =
      cy * (1 + u * u) + sy * R * ((2 : CReal) * u) := by
    simp only [CReal.mul_one, CReal.mul_zero, CReal.add_zero]
    have h3 : u * u * (1 - v) * 2 * (cy + sy * R) + u * u * v * 2 * (cy + sy * R) =
        u * u * 2 * (cy + sy * R) := by
      calc _ = (u * u * 2 * (cy + sy * R)) * (1 - v) + (u * u * 2 * (cy + sy * R)) * v := by
              congr 1 <;> ac_rfl
        _ = u * u * 2 * (cy + sy * R) := c_lerp_v_const _ v
    rw [hpair, hpair, h3]
    calc (1 - u) * (1 - u) * cy + 2 * u * (1 - u) * (cy + sy * R) + u * u * 2 * (cy + sy * R)
        = cy * ((1 - u) * (1 - u) + 2 * u * (1 - u) + u * u * 2) +
            sy * R * (2 * u * (1 - u) + u * u * 2) := by simp only [CReal.mul_add]; ac_rfl
      _ = cy * (1 + u * u) + sy * R * ((2 : CReal) * u) := by rw [c_stereo_wsum, c_stereo_sin_w]
  have hnz :
      ((1 - u) * (1 - u) * (1 - v) * 1 * z0 + (1 - u) * (1 - u) * v * 1 * z1) +
        (2 * u * (1 - u) * (1 - v) * 1 * z0 + 2 * u * (1 - u) * v * 1 * z1) +
        (u * u * (1 - v) * 2 * z0 + u * u * v * 2 * z1) =
      (z0 + v * (z1 - z0)) * (1 + u * u) := by
    simp only [CReal.mul_one]
    rw [← c_lerp_v_pair z0 z1 v, ← c_stereo_wsum u]
    simp only [CReal.mul_add, CReal.add_mul]; ac_rfl
  rw [hnx, hny, hnz]
  have hcan : (1 + u * u) * (1 + u * u)⁻¹ = 1 := CReal.mul_inv_cancel hWne
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    calc
      (cx * (1 + u * u) + sx * R * (1 - u * u)) * (1 + u * u)⁻¹
          = cx * ((1 + u * u) * (1 + u * u)⁻¹) + sx * R * ((1 - u * u) * (1 + u * u)⁻¹) := by
              rw [CReal.add_mul]; congr 1 <;> ac_rfl
      _ = cx + sx * R * ((1 - u * u) * (1 + u * u)⁻¹) := by rw [hcan, CReal.mul_one]
  · simp only [stereoSin]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    calc
      (cy * (1 + u * u) + sy * R * ((2 : CReal) * u)) * (1 + u * u)⁻¹
          = cy * ((1 + u * u) * (1 + u * u)⁻¹) +
              sy * R * (((2 : CReal) * u) * (1 + u * u)⁻¹) := by
              rw [CReal.add_mul]; congr 1 <;> ac_rfl
      _ = cy + sy * R * (((2 : CReal) * u) * (1 + u * u)⁻¹) := by rw [hcan, CReal.mul_one]
  · simp only; rw [CReal.div_eq_mul_inv, CReal.mul_assoc, hcan, CReal.mul_one]

/-- Circular-trimmed planar disk cap face on `z = zCap` over `[cx-R, cx+R] × [cy-R, cy+R]`. -/
@[expose] public noncomputable def cylCapFace (cx cy R zCap nrmZ : CReal) : TrimmedFaceRef :=
  { patch := rectPatch (cx - R, cy - R, zCap) (cx + R, cy - R, zCap)
               (cx - R, cy + R, zCap) (cx + R, cy + R, zCap)
    implEval := fun p => p.2.2 - zCap
    inUvDom := fun u v =>
      ((2 : CReal) * u - 1) * ((2 : CReal) * u - 1) +
        ((2 : CReal) * v - 1) * ((2 : CReal) * v - 1) ≤ 1
    outNormal := fun _ => (0, 0, nrmZ) }

/-- Lateral stereographic `(1, 1, 2)` trimmed face of a Z-cylinder. -/
@[expose] public noncomputable def cylLatFace (cx cy R z0 z1 sx sy : CReal) : TrimmedFaceRef :=
  { patch := cylQuadPatch cx cy R z0 z1 sx sy
    implEval := fun p => (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R
    inUvDom := fun _ _ => True
    outNormal := fun p => (p.1 - cx, p.2.1 - cy, 0) }

/-- All 6 trimmed faces of a right circular cylinder: 2 circular disk caps + 4 stereographic
`(1, 1, 2)` lateral quadrant patches. -/
@[expose] public noncomputable def cylFaces (cx cy R z0 z1 : CReal) : List TrimmedFaceRef :=
  [ cylCapFace cx cy R z0 (-1)
  , cylCapFace cx cy R z1 1
  , cylLatFace cx cy R z0 z1 1 1
  , cylLatFace cx cy R z0 z1 (-1) 1
  , cylLatFace cx cy R z0 z1 (-1) (-1)
  , cylLatFace cx cy R z0 z1 1 (-1) ]

/-- Watertight 6-face, 24-half-edge manifold sheet for a right circular cylinder (`χ = 2`). -/
@[expose] public noncomputable def cylSheet (cx cy R z0 z1 : CReal) : SheetRef :=
  { numTopoVerts := 8
    numTopoEdges := 12
    numInnerRings := 0
    halfEdges := cubeHalfEdges
    faces := cylFaces cx cy R z0 z1 }

/-- Exact 8 boundary vertices on the bottom and top circular rims of a right circular cylinder. -/
@[expose] public noncomputable def cylVerts (cx cy R z0 z1 : CReal) : List Pt3 :=
  [ (cx + R, cy, z0), (cx, cy + R, z0), (cx - R, cy, z0), (cx, cy - R, z0)
  , (cx + R, cy, z1), (cx, cy + R, z1), (cx - R, cy, z1), (cx, cy - R, z1) ]

/-- Full concrete `BRepRef` for a right circular cylinder. -/
@[expose] public noncomputable def cylBRepRef (cx cy R z0 z1 : CReal) : BRepRef :=
  { geomVerts := cylVerts cx cy R z0 z1
    sheets := [cylSheet cx cy R z0 z1] }

/-- **Cylinder Watertightness (`WatertightSheets`):** exact genus-0 closed 2-manifold sheet
topology (`V=8, E=12, F=6, 24 HEs, χ=2`). -/
public theorem cylBRepRef_watertight (cx cy R z0 z1 : CReal) :
    WatertightSheets (cylBRepRef cx cy R z0 z1) := by
  intro s hs
  simp only [cylBRepRef, List.mem_singleton] at hs
  subst hs
  have hbox := boxSheet_isWatertight ⟨0, 1, 0, 1, 0, 1⟩
  simpa only [SheetRef.IsWatertight, SheetRef.eulerChar, cylSheet, boxSheet, cylFaces, boxFaces,
    List.length_cons, List.length_nil] using hbox

/-- **Cylinder Closedness (`IsClosed3`).** -/
public theorem cylSolidSet3_isClosed3 {cx cy R z0 z1 : CReal} (hR : (0 : CReal) < R) :
    IsClosed3 (CylSolidSet3 cx cy R z0 z1) := by
  intro p hcl
  unfold CylSolidSet3
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro hgt
    let dx := p.1 - cx
    let dy := p.2.1 - cy
    let ρ := cSqrt (dx * dx + dy * dy)
    have hR2Lt : R * R < dx * dx + dy * dy := c_lt_of_not_le hgt
    have hd2 : (0 : CReal) < dx * dx + dy * dy := c_lt_tr (cReal_mul_pos hR hR) hR2Lt
    have hρPos : (0 : CReal) < ρ := cSqrt_pos_of_pos_cb hd2
    have hρSq : ρ * ρ = dx * dx + dy * dy := cSqrt_mul_self hd2.1
    have hRltρ : R < ρ := by
      apply Classical.byContradiction; intro hle
      have hsq := cReal_sq_le_sq_of_nonneg hρPos.1 (c_le_of_not_lt hle)
      rw [hρSq] at hsq
      exact hgt hsq
    let ε := (ρ - R) / (2 : CReal)
    have hεPos : (0 : CReal) < ε := cReal_half_pos (c_sub_pos hRltρ)
    obtain ⟨q, hqBall, hqMem⟩ := hcl ε hεPos
    have hqR := hqMem.1
    have hdpq : (p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < ε * ε := by
      dsimp only [Ball, distSq] at hqBall
      have h := CReal.add_le_add_left
        ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1))
        (CReal.sq_nonneg (p.2.2 - q.2.2))
      rw [CReal.add_zero] at h
      exact c_le_lt h hqBall
    let α := cSqrt ((q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy))
    have hαnn : (0 : CReal) ≤ α := cSqrt_nonneg _
    have hαSq : α * α = (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
    have hαLeR : α ≤ R := (cReal_le_of_sq_le_sq hR.1 (by rw [hαSq]; exact hqR)).2
    have hcs : ((q.1 - cx) * (p.1 - q.1) + (q.2.1 - cy) * (p.2.1 - q.2.1)) *
        ((q.1 - cx) * (p.1 - q.1) + (q.2.1 - cy) * (p.2.1 - q.2.1)) ≤
        (α * α) * ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1)) := by
      rw [hαSq]; exact c_lagrange_2d (q.1 - cx) (q.2.1 - cy) (p.1 - q.1) (p.2.1 - q.2.1)
    have hcsLe : ((q.1 - cx) * (p.1 - q.1) + (q.2.1 - cy) * (p.2.1 - q.2.1)) *
        ((q.1 - cx) * (p.1 - q.1) + (q.2.1 - cy) * (p.2.1 - q.2.1)) ≤ (R * ε) * (R * ε) := by
      have h1 : (α * α) * ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1)) ≤
          (R * R) * (ε * ε) :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hdpq.1 (CReal.sq_nonneg α))
          (CReal.mul_le_mul_of_nonneg_right (cReal_sq_le_sq_of_nonneg hαnn hαLeR)
            (CReal.sq_nonneg ε))
      have heq : (R * R) * (ε * ε) = (R * ε) * (R * ε) := by ac_rfl
      exact CReal.le_trans hcs (heq ▸ h1)
    have hdotLe : (q.1 - cx) * (p.1 - q.1) + (q.2.1 - cy) * (p.2.1 - q.2.1) ≤ R * ε :=
      (cReal_le_of_sq_le_sq (CReal.mul_nonneg hR.1 hεPos.1) hcsLe).2
    have hρLt : ρ * ρ < (R + ε) * (R + ε) := by
      rw [hρSq, c_sq_add_expand R ε]
      have hdx_eq : dx = (q.1 - cx) + (p.1 - q.1) := by
        dsimp only [dx]; rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.sub_eq_add_neg, CReal.add_assoc, ← CReal.add_assoc (-q.1) q.1,
          CReal.neg_add_cancel, CReal.zero_add]
      have hdy_eq : dy = (q.2.1 - cy) + (p.2.1 - q.2.1) := by
        dsimp only [dy]; rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.sub_eq_add_neg, CReal.add_assoc, ← CReal.add_assoc (-q.2.1) q.2.1,
          CReal.neg_add_cancel, CReal.zero_add]
      rw [hdx_eq, hdy_eq, c_norm2d_split]
      exact c_add_le_lt
        (c_add_le hqR (CReal.mul_le_mul_of_nonneg_left hdotLe c_two_pos.1)) hdpq
    have hρLtRe : ρ < R + ε := (cReal_lt_of_sq_lt_sq (cReal_add_pos hR hεPos) hρLt).2
    have hReLtρ : R + ε < ρ := by
      have h := c_add_lt_l R (c_half_lt (c_sub_pos hRltρ))
      rwa [CReal.add_comm R (ρ - R), c_sub_add_cancel] at h
    exact c_not_le_of_lt hρLtRe hReLtρ.1
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < z0 - p.2.2 := c_sub_pos (c_lt_of_not_le h)
    obtain ⟨q, hq, hqm⟩ := hcl _ hr
    have hb := ball_coord_bounds_cb hr hq
    have hqlt : q.2.2 < z0 := by
      have h1 := hb.2.2.2.2.2
      rwa [CReal.add_comm p.2.2, c_sub_add_cancel] at h1
    exact c_not_le_of_lt hqlt hqm.2.1
  · apply Classical.byContradiction; intro h
    have hr : (0 : CReal) < p.2.2 - z1 := c_sub_pos (c_lt_of_not_le h)
    obtain ⟨q, hq, hqm⟩ := hcl _ hr
    have hb := ball_coord_bounds_cb hr hq
    have hqgt : z1 < q.2.2 := by
      have h1 := hb.2.2.2.2.1
      rwa [c_sub_sub_cancel] at h1
    exact c_not_le_of_lt hqgt hqm.2.2

/-- **Cylinder Open Interior Characterization (`Interior (CylSolidSet3) = CylSolidOpen`).** -/
public theorem cylSolidSet3_interior_eq {cx cy R z0 z1 : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (Interior (CylSolidSet3 cx cy R z0 z1)) (CylSolidOpen cx cy R z0 z1) := by
  intro p
  constructor
  · rintro ⟨r, hr, hball⟩
    have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := c_half_sq_lt_sq hr
    have hzm : CylSolidSet3 cx cy R z0 z1 (p.1, p.2.1, p.2.2 - r / (2 : CReal)) :=
      hball _ (c_ball_z_shift_m hsq)
    have hzp : CylSolidSet3 cx cy R z0 z1 (p.1, p.2.1, p.2.2 + r / (2 : CReal)) :=
      hball _ (c_ball_z_shift_p hsq)
    have hSelf : CylSolidSet3 cx cy R z0 z1 p := hball p (cReal_ball_self hr)
    refine ⟨?_, ?_, ?_⟩
    · have hle : (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ≤ R * R := hSelf.1
      refine ⟨hle, fun heq => ?_⟩
      let step := r / ((2 : CReal) * R)
      have hstepPos : (0 : CReal) < step := cReal_div_pos hr (cReal_mul_pos c_two_pos hR)
      let q : Pt3 := (p.1 + step * (p.1 - cx), p.2.1 + step * (p.2.1 - cy), p.2.2)
      have hstepR : step * R = r / (2 : CReal) := c_div_two_mul_eq hR
      have hqBall : Ball p r q := by
        dsimp only [Ball, distSq, q]
        rw [c_sub_add_left, c_sub_add_left, CReal.sub_self, CReal.mul_zero, CReal.add_zero,
          c_neg_mul_neg, c_neg_mul_neg]
        have hd : step * (p.1 - cx) * (step * (p.1 - cx)) +
            step * (p.2.1 - cy) * (step * (p.2.1 - cy)) = (step * R) * (step * R) := by
          calc _ = (step * step) * ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = (step * step) * (R * R) := by rw [heq]
            _ = (step * R) * (step * R) := by ac_rfl
        rw [hd, hstepR]; exact hsq
      have hqMem := (hball q hqBall).1
      dsimp only [q] at hqMem
      have hshift : ∀ a c : CReal, a + step * (a - c) - c = ((1 : CReal) + step) * (a - c) :=
        fun a c => by
          rw [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
      have hqRad : (p.1 + step * (p.1 - cx) - cx) * (p.1 + step * (p.1 - cx) - cx) +
          (p.2.1 + step * (p.2.1 - cy) - cy) * (p.2.1 + step * (p.2.1 - cy) - cy) =
          ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by
        rw [hshift p.1 cx, hshift p.2.1 cy]
        calc _ = ((1 : CReal) + step) * ((1 : CReal) + step) *
              ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) := by
                rw [CReal.mul_add]; congr 1 <;> ac_rfl
          _ = ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by rw [heq]
      rw [hqRad] at hqMem
      have hgt := at_mul_lt_of_pos_right (c_one_lt_one_add_sq hstepPos) (cReal_mul_pos hR hR)
      rw [CReal.one_mul] at hgt
      exact c_not_le_of_lt hgt hqMem
    · have h := c_add_lt_l (p.2.2 - r / (2 : CReal)) hr2
      rw [CReal.add_zero, c_sub_add_cancel] at h
      exact c_le_lt hzm.2.1 h
    · have h := c_add_lt_l p.2.2 hr2; rw [CReal.add_zero] at h
      exact c_lt_le h hzp.2.2
  · rintro ⟨hRadLt, hz0, hz1⟩
    let ρ := cSqrt ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    have hρnn := cSqrt_nonneg ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    have hρSq : ρ * ρ = (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
    have hρLtR : ρ < R := (cReal_lt_of_sq_lt_sq hR (by rw [hρSq]; exact hRadLt)).2
    obtain ⟨rz, hrz, hrz0, hrz1⟩ := exists_min2_pos_cb (c_sub_pos hz0) (c_sub_pos hz1)
    obtain ⟨r, hrPos, hrRad, hrZ⟩ := exists_min2_pos_cb (c_sub_pos hρLtR) hrz
    refine ⟨r, hrPos, fun q hqBall => ?_⟩
    have hbb := ball_coord_bounds_cb hrPos hqBall
    refine ⟨?_, ?_, ?_⟩
    · have hdpq : (q.1 - p.1) * (q.1 - p.1) + (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < r * r := by
        dsimp only [Ball, distSq] at hqBall
        have hsym : ∀ a b : CReal, (b - a) * (b - a) = (a - b) * (a - b) := fun a b => by
          have hneg : b - a = -(a - b) := by
            rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
              CReal.add_comm]
          rw [hneg, c_neg_mul_neg]
        rw [hsym p.1 q.1, hsym p.2.1 q.2.1]
        have h := CReal.add_le_add_left
          ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1))
          (CReal.sq_nonneg (p.2.2 - q.2.2))
        rw [CReal.add_zero] at h
        exact c_le_lt h hqBall
      have hcs : ((p.1 - cx) * (q.1 - p.1) + (p.2.1 - cy) * (q.2.1 - p.2.1)) *
          ((p.1 - cx) * (q.1 - p.1) + (p.2.1 - cy) * (q.2.1 - p.2.1)) ≤ (ρ * r) * (ρ * r) := by
        have hlag := c_lagrange_2d (p.1 - cx) (p.2.1 - cy) (q.1 - p.1) (q.2.1 - p.2.1)
        have h1 : ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) *
            ((q.1 - p.1) * (q.1 - p.1) + (q.2.1 - p.2.1) * (q.2.1 - p.2.1)) ≤
            (ρ * ρ) * (r * r) := by
          rw [← hρSq]; exact CReal.mul_le_mul_of_nonneg_left hdpq.1 (CReal.sq_nonneg ρ)
        have heq : (ρ * ρ) * (r * r) = (ρ * r) * (ρ * r) := by ac_rfl
        exact CReal.le_trans hlag (heq ▸ h1)
      have hdot : (p.1 - cx) * (q.1 - p.1) + (p.2.1 - cy) * (q.2.1 - p.2.1) ≤ ρ * r :=
        (cReal_le_of_sq_le_sq (CReal.mul_nonneg hρnn hrPos.1) hcs).2
      have hqLe : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) ≤ (ρ + r) * (ρ + r) := by
        have hqx : q.1 - cx = (p.1 - cx) + (q.1 - p.1) := by
          rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
            CReal.add_assoc, ← CReal.add_assoc (-p.1) p.1, CReal.neg_add_cancel, CReal.zero_add]
        have hqy : q.2.1 - cy = (p.2.1 - cy) + (q.2.1 - p.2.1) := by
          rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
            CReal.add_assoc, ← CReal.add_assoc (-p.2.1) p.2.1, CReal.neg_add_cancel, CReal.zero_add]
        rw [hqx, hqy, c_norm2d_split, ← hρSq, c_sq_add_expand ρ r]
        exact c_add_le
          (c_add_le (CReal.le_refl _) (CReal.mul_le_mul_of_nonneg_left hdot c_two_pos.1)) hdpq.1
      have hρrLeR : ρ + r ≤ R := by
        have h := CReal.add_le_add_left ρ hrRad
        rwa [CReal.add_comm ρ (R - ρ), c_sub_add_cancel] at h
      exact CReal.le_trans hqLe
        (cReal_sq_le_sq_of_nonneg (CReal.add_nonneg hρnn hrPos.1) hρrLeR)
    · have h1 := CReal.add_le_add_left p.2.2 (CReal.neg_le_neg (CReal.le_trans hrZ hrz0))
      rw [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg, c_sub_sub_cancel] at h1
      exact CReal.le_trans h1 hbb.2.2.2.2.1.1
    · have h1 := CReal.add_le_add_left p.2.2 (CReal.le_trans hrZ hrz1)
      rw [CReal.add_comm p.2.2 (z1 - p.2.2), c_sub_add_cancel] at h1
      exact CReal.le_trans hbb.2.2.2.2.2.1 h1

/-- **Cylinder Regular-Closedness (`IsRegularClosed`).** -/
public theorem cylSolidSet3_isRegularClosed {cx cy R z0 z1 : CReal}
    (hR : (0 : CReal) < R) (hz : z0 < z1) :
    IsRegularClosed (CylSolidSet3 cx cy R z0 z1) := by
  intro p
  constructor
  · intro hp r hr
    let c : Pt3 := (cx, cy, (z0 + z1) / (2 : CReal))
    have hzm := c_mid_bounds hz
    have hcOpen : CylSolidOpen cx cy R z0 z1 c := by
      unfold CylSolidOpen; dsimp only [c]
      rw [CReal.sub_self, CReal.sub_self, CReal.mul_zero, CReal.add_zero]
      exact ⟨cReal_mul_pos hR hR, hzm.1, hzm.2⟩
    by_cases hpc : distSq p c = 0
    · have heq := cReal_distSq_eq_zero_iff.mp hpc
      exact ⟨c, by rw [heq]; exact cReal_ball_self hr,
        (cylSolidSet3_interior_eq hR c).mpr hcOpen⟩
    · have hDpos : (0 : CReal) < distSq p c := ⟨cReal_distSq_nonneg p c, fun h => hpc h.symm⟩
      let D := distSq p c
      let t1 : CReal := (1 : CReal) / (2 : CReal)
      let t2 : CReal := (r * r) / ((2 : CReal) * D)
      have ht1 : (0 : CReal) < t1 := cReal_half_pos cReal_zero_lt_one
      have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos c_two_pos hDpos
      have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hr hr) h2D
      obtain ⟨t, htpos, htle1, htle2⟩ := exists_min2_pos_cb ht1 ht2
      have htlt1 : t < 1 := c_le_lt htle1 (c_half_lt cReal_zero_lt_one)
      let q : Pt3 := ((1 - t) * p.1 + t * cx, (1 - t) * p.2.1 + t * cy,
        (1 - t) * p.2.2 + t * ((z0 + z1) / (2 : CReal)))
      have hqOpen : CylSolidOpen cx cy R z0 z1 q := by
        unfold CylSolidOpen; dsimp only [q]
        have h1tPos : (0 : CReal) < 1 - t := c_sub_pos htlt1
        have h1tLt1 : 1 - t < 1 := by
          have h := c_add_lt_r (-t) (by
            have h' := c_add_lt_l (1 : CReal) htpos; rwa [CReal.add_zero] at h')
          rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h
        have h1tSq : (1 - t) * (1 - t) < 1 := by
          have h := cReal_sq_lt_sq_of_nonneg h1tPos.1 h1tLt1; rwa [CReal.one_mul] at h
        have hrad : ((1 - t) * p.1 + t * cx - cx) * ((1 - t) * p.1 + t * cx - cx) +
            ((1 - t) * p.2.1 + t * cy - cy) * ((1 - t) * p.2.1 + t * cy - cy) < R * R := by
          have hstep : ∀ a b : CReal, (1 - t) * a + t * b - b = (1 - t) * (a - b) := fun a b => by
            rw [CReal.sub_mul (1 : CReal), CReal.one_mul, CReal.mul_sub (1 - t),
              CReal.sub_mul (1 : CReal), CReal.one_mul, CReal.sub_mul (1 : CReal), CReal.one_mul]
            simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
          have hfac : ((1 - t) * p.1 + t * cx - cx) * ((1 - t) * p.1 + t * cx - cx) +
              ((1 - t) * p.2.1 + t * cy - cy) * ((1 - t) * p.2.1 + t * cy - cy) =
              ((1 - t) * (1 - t)) * ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) := by
            rw [hstep p.1 cx, hstep p.2.1 cy, CReal.mul_add]; congr 1 <;> ac_rfl
          rw [hfac]
          have h1 := CReal.mul_le_mul_of_nonneg_left hp.1 (CReal.sq_nonneg (1 - t))
          have h2 := at_mul_lt_of_pos_right h1tSq (cReal_mul_pos hR hR)
          rw [CReal.one_mul] at h2
          exact c_le_lt h1 h2
        have h1z0 := CReal.mul_le_mul_of_nonneg_left hp.2.1 h1tPos.1
        have h2z0 := at_mul_lt_of_pos_left hzm.1 htpos
        have h1z1 := CReal.mul_le_mul_of_nonneg_left hp.2.2 h1tPos.1
        have h2z1 := at_mul_lt_of_pos_left hzm.2 htpos
        exact ⟨hrad, by have h := c_add_le_lt h1z0 h2z0; rwa [c_lerp_const] at h,
                     by have h := c_add_le_lt h1z1 h2z1; rwa [c_lerp_const] at h⟩
      have hqBall : Ball p r q := by
        unfold Ball
        rw [c_distSq_lerp p c t]
        have htSqLe : t * t ≤ t := by
          have h := CReal.mul_le_mul_of_nonneg_left htlt1.1 htpos.1; rwa [CReal.mul_one] at h
        have h1 : (t * t) * D ≤ t2 * D :=
          CReal.mul_le_mul_of_nonneg_right (CReal.le_trans htSqLe htle2) hDpos.1
        rw [c_div_two_mul_eq hDpos] at h1
        exact c_le_lt h1 (c_half_lt (cReal_mul_pos hr hr))
      exact ⟨q, hqBall, (cylSolidSet3_interior_eq hR q).mpr hqOpen⟩
  · intro hp
    apply cylSolidSet3_isClosed3 hR p
    intro r hr
    obtain ⟨q, hq, ⟨δ, hδ, hsub⟩⟩ := hp r hr
    exact ⟨q, hq, hsub q (cReal_ball_self hδ)⟩

/-- **Cylinder Boundary Characterization (`Boundary (CylSolidSet3) = CylSolidBnd`).** -/
public theorem cylSolidSet3_boundary_eq {cx cy R z0 z1 : CReal}
    (hR : (0 : CReal) < R) (hz : z0 < z1) :
    SetEq3 (Boundary (CylSolidSet3 cx cy R z0 z1)) (CylSolidBnd cx cy R z0 z1) := by
  intro p
  constructor
  · rintro ⟨hclIn, hclOut⟩
    have hin : CylSolidSet3 cx cy R z0 z1 p := cylSolidSet3_isClosed3 hR p hclIn
    apply Classical.byContradiction; intro hnb
    have hOpen : CylSolidOpen cx cy R z0 z1 p := by
      unfold CylSolidOpen
      refine ⟨⟨hin.1, fun heq => hnb (Or.inl ⟨heq, hin.2.1, hin.2.2⟩)⟩,
        ⟨hin.2.1, fun heq => hnb (Or.inr ⟨hin.1, Or.inl heq.symm⟩)⟩,
        ⟨hin.2.2, fun heq => hnb (Or.inr ⟨hin.1, Or.inr heq⟩)⟩⟩
    obtain ⟨r, hr, hball⟩ := (cylSolidSet3_interior_eq hR p).mpr hOpen
    obtain ⟨q, hq, hnq⟩ := hclOut r hr
    exact hnq (hball q hq)
  · intro hbnd
    have hin : CylSolidSet3 cx cy R z0 z1 p := by
      rcases hbnd with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩
      · exact ⟨by rw [h1]; exact CReal.le_refl _, h2, h3⟩
      · exact ⟨h1, by rw [h2]; exact CReal.le_refl _, by rw [h2]; exact hz.1⟩
      · exact ⟨h1, by rw [h2]; exact hz.1, by rw [h2]; exact CReal.le_refl _⟩
    refine ⟨fun r hr => ⟨p, cReal_ball_self hr, hin⟩, fun r hr => ?_⟩
    have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := c_half_sq_lt_sq hr
    rcases hbnd with ⟨hRad, _, _⟩ | ⟨_, hzEq | hzEq⟩
    · let step := r / ((2 : CReal) * R)
      have hstepPos : (0 : CReal) < step := cReal_div_pos hr (cReal_mul_pos c_two_pos hR)
      let q : Pt3 := (p.1 + step * (p.1 - cx), p.2.1 + step * (p.2.1 - cy), p.2.2)
      have hstepR : step * R = r / (2 : CReal) := c_div_two_mul_eq hR
      refine ⟨q, ?_, fun hqMem => ?_⟩
      · dsimp only [Ball, distSq, q]
        rw [c_sub_add_left, c_sub_add_left, CReal.sub_self, CReal.mul_zero, CReal.add_zero,
          c_neg_mul_neg, c_neg_mul_neg]
        have hd : step * (p.1 - cx) * (step * (p.1 - cx)) +
            step * (p.2.1 - cy) * (step * (p.2.1 - cy)) = (step * R) * (step * R) := by
          calc _ = (step * step) * ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = (step * step) * (R * R) := by rw [hRad]
            _ = (step * R) * (step * R) := by ac_rfl
        rw [hd, hstepR]; exact hsq
      · have hqRad := hqMem.1; dsimp only [q] at hqRad
        have hshift : ∀ a c : CReal, a + step * (a - c) - c = ((1 : CReal) + step) * (a - c) :=
          fun a c => by
            rw [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
        have hfac : (p.1 + step * (p.1 - cx) - cx) * (p.1 + step * (p.1 - cx) - cx) +
            (p.2.1 + step * (p.2.1 - cy) - cy) * (p.2.1 + step * (p.2.1 - cy) - cy) =
            ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by
          rw [hshift p.1 cx, hshift p.2.1 cy]
          calc _ = ((1 : CReal) + step) * ((1 : CReal) + step) *
                ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by rw [hRad]
        rw [hfac] at hqRad
        have hgt := at_mul_lt_of_pos_right (c_one_lt_one_add_sq hstepPos) (cReal_mul_pos hR hR)
        rw [CReal.one_mul] at hgt
        exact c_not_le_of_lt hgt hqRad
    · refine ⟨(p.1, p.2.1, p.2.2 - r / (2 : CReal)), c_ball_z_shift_m hsq, fun hq => ?_⟩
      have h := c_add_lt_l (z0 - r / (2 : CReal)) hr2
      rw [CReal.add_zero, c_sub_add_cancel] at h
      exact c_not_le_of_lt h (hzEq ▸ hq.2.1)
    · refine ⟨(p.1, p.2.1, p.2.2 + r / (2 : CReal)), c_ball_z_shift_p hsq, fun hq => ?_⟩
      have h := c_add_lt_l z1 hr2; rw [CReal.add_zero] at h
      exact c_not_le_of_lt h (hzEq ▸ hq.2.2)

private theorem cylCapFace_pointSet_iff {cx cy R zCap nrmZ : CReal}
    (hR : (0 : CReal) < R) (p : Pt3) :
    (cylCapFace cx cy R zCap nrmZ).PointSet p ↔
      (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ≤ R * R ∧ p.2.2 = zCap := by
  unfold TrimmedFaceRef.PointSet cylCapFace
  have hev : ∀ u v : CReal,
      (rectPatch (cx - R, cy - R, zCap) (cx + R, cy - R, zCap)
        (cx - R, cy + R, zCap) (cx + R, cy + R, zCap)).eval u v =
      (cx + R * ((2 : CReal) * u - 1), cy + R * ((2 : CReal) * v - 1), zCap) := fun u v => by
    simp only [RatBezierPatch.eval, RatBezierPatch.evalDen, RatBezierPatch.evalNumX,
      RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, rectPatch, Nat.zero_add,
      bernstein_1_0_cb, bernstein_1_1_cb]
    have hden :
        ((1 - u) * (1 - v) * 1 + (1 - u) * v * 1) + (u * (1 - v) * 1 + u * v * 1) = 1 := by
      simp only [CReal.mul_one]
      rw [c_lerp_v_const, c_lerp_v_const, c_sub_add_cancel]
    rw [hden]
    have hdiv1 : ∀ z : CReal, z / (1 : CReal) = z := fun z => by
      rw [CReal.div_eq_mul_inv, bsp_inv_one, CReal.mul_one]
    rw [hdiv1, hdiv1, hdiv1]
    have hlin : ∀ c t : CReal, (1 - t) * (c - R) + t * (c + R) = c + R * ((2 : CReal) * t - 1) :=
      fun c t => by
        rw [c_two_eq, CReal.add_mul 1 1 t, CReal.one_mul, CReal.mul_sub (1 - t) c R,
          CReal.mul_add t c R, CReal.mul_sub R (t + t) 1, CReal.mul_add R t t, CReal.mul_one,
          CReal.sub_mul 1 t c, CReal.one_mul, CReal.sub_mul 1 t R, CReal.one_mul]
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        calc c + -(t * c) + (-R + t * R) + (t * c + t * R)
            = (t * c + -(t * c)) + (c + (R * t + R * t + -R)) := by ac_rfl
          _ = c + (R * t + R * t + -R) := by rw [CReal.add_neg_cancel, CReal.zero_add]
    have hpair : ∀ w A : CReal, w * (1 - v) * A + w * v * A = w * A := fun w A => by
      calc _ = (w * A) * (1 - v) + (w * A) * v := by congr 1 <;> ac_rfl
        _ = w * A := c_lerp_v_const _ v
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [CReal.mul_one]; rw [hpair, hpair, hlin cx u]
    · simp only [CReal.mul_one]
      calc (1 - u) * (1 - v) * (cy - R) + (1 - u) * v * (cy + R) +
            (u * (1 - v) * (cy - R) + u * v * (cy + R))
          = ((1 - v) * (cy - R) * (1 - u) + (1 - v) * (cy - R) * u) +
            (v * (cy + R) * (1 - u) + v * (cy + R) * u) := by ac_rfl
        _ = (1 - v) * (cy - R) + v * (cy + R) := by rw [c_lerp_v_const, c_lerp_v_const]
        _ = cy + R * ((2 : CReal) * v - 1) := hlin cy v
    · simp only [CReal.mul_one]
      rw [hpair, hpair, c_lerp_const]
  constructor
  · rintro ⟨u, v, _, _, _, _, hdom, hp⟩
    rw [hev] at hp
    have hx : p.1 - cx = R * ((2 : CReal) * u - 1) := by
      have h := congrArg Prod.fst hp; dsimp only at h; rw [← h, CReal.add_comm cx, c_add_sub_cancel]
    have hy : p.2.1 - cy = R * ((2 : CReal) * v - 1) := by
      have h := congrArg (fun q : Pt3 => q.2.1) hp; dsimp only at h
      rw [← h, CReal.add_comm cy, c_add_sub_cancel]
    have hz : p.2.2 = zCap := (congrArg (fun q : Pt3 => q.2.2) hp).symm
    refine ⟨?_, hz⟩
    rw [hx, hy]
    have hmul := CReal.mul_le_mul_of_nonneg_left hdom (CReal.sq_nonneg R)
    rw [CReal.mul_one, CReal.mul_add] at hmul
    have hlhs : R * ((2 : CReal) * u - 1) * (R * ((2 : CReal) * u - 1)) +
        R * ((2 : CReal) * v - 1) * (R * ((2 : CReal) * v - 1)) =
        R * R * (((2 : CReal) * u - 1) * ((2 : CReal) * u - 1)) +
        R * R * (((2 : CReal) * v - 1) * ((2 : CReal) * v - 1)) := by
      congr 1 <;> ac_rfl
    exact hlhs.symm ▸ hmul
  · rintro ⟨hRad, hz⟩
    let u := ((p.1 - cx) / R + 1) / (2 : CReal)
    let v := ((p.2.1 - cy) / R + 1) / (2 : CReal)
    have hdxB := cReal_le_of_sq_le_sq hR.1 (CReal.le_trans
      (by have h := CReal.add_le_add_left ((p.1 - cx) * (p.1 - cx)) (CReal.sq_nonneg (p.2.1 - cy))
          rwa [CReal.add_zero] at h) hRad)
    have hdyB := cReal_le_of_sq_le_sq hR.1 (CReal.le_trans
      (by
        have h := CReal.add_le_add_right ((p.2.1 - cy) * (p.2.1 - cy)) (CReal.sq_nonneg (p.1 - cx))
        rwa [CReal.zero_add] at h) hRad)
    have hu2 : (2 : CReal) * u - 1 = (p.1 - cx) / R := by
      dsimp only [u]; rw [c_two_mul_div, c_add_sub_cancel]
    have hv2 : (2 : CReal) * v - 1 = (p.2.1 - cy) / R := by
      dsimp only [v]; rw [c_two_mul_div, c_add_sub_cancel]
    have hdivX : -1 ≤ (p.1 - cx) / R ∧ (p.1 - cx) / R ≤ 1 :=
      ⟨by rw [cReal_le_div_iff hR, CReal.neg_mul, CReal.one_mul]; exact hdxB.1,
       by rw [cReal_div_le_iff hR, CReal.one_mul]; exact hdxB.2⟩
    have hdivY : -1 ≤ (p.2.1 - cy) / R ∧ (p.2.1 - cy) / R ≤ 1 :=
      ⟨by rw [cReal_le_div_iff hR, CReal.neg_mul, CReal.one_mul]; exact hdyB.1,
       by rw [cReal_div_le_iff hR, CReal.one_mul]; exact hdyB.2⟩
    have hunit : ∀ {a : CReal}, -1 ≤ a ∧ a ≤ 1 →
        (0 : CReal) ≤ (a + 1) / (2 : CReal) ∧ (a + 1) / (2 : CReal) ≤ 1 := fun {a} ha =>
      ⟨by rw [cReal_le_div_iff c_two_pos, CReal.zero_mul]
          have h := CReal.add_le_add_right (1 : CReal) ha.1; rwa [CReal.neg_add_cancel] at h,
       by rw [cReal_div_le_iff c_two_pos, CReal.one_mul, c_two_eq]
          exact CReal.add_le_add_right (1 : CReal) ha.2⟩
    have huB := hunit hdivX
    have hvB := hunit hdivY
    refine ⟨u, v, huB.1, huB.2, hvB.1, hvB.2, ?_, ?_⟩
    · dsimp only; rw [hu2, hv2]
      have hR2Pos := cReal_mul_pos hR hR
      have hcan := cReal_div_cancel_right (a := p.1 - cx) hR.2.symm
      have hcanY := cReal_div_cancel_right (a := p.2.1 - cy) hR.2.symm
      have hmul : (((p.1 - cx) / R) * ((p.1 - cx) / R) +
          ((p.2.1 - cy) / R) * ((p.2.1 - cy) / R)) * (R * R) =
          (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) := by
        calc
          _ = (((p.1 - cx) / R) * R) * (((p.1 - cx) / R) * R) +
                (((p.2.1 - cy) / R) * R) * (((p.2.1 - cy) / R) * R) := by
                rw [CReal.add_mul]; congr 1 <;> ac_rfl
          _ = (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) := by rw [hcan, hcanY]
      have hle : (((p.1 - cx) / R) * ((p.1 - cx) / R) +
          ((p.2.1 - cy) / R) * ((p.2.1 - cy) / R)) * (R * R) ≤ 1 * (R * R) := by
        rw [hmul, CReal.one_mul]; exact hRad
      apply Classical.byContradiction; intro hgt
      have hmulGt := at_mul_lt_of_pos_right (c_lt_of_not_le hgt) hR2Pos
      exact c_not_le_of_lt hmulGt hle
    · rw [hev, hu2, hv2]
      have hcx : R * ((p.1 - cx) / R) = p.1 - cx := by
        rw [CReal.mul_comm]; exact cReal_div_cancel_right hR.2.symm
      have hcy : R * ((p.2.1 - cy) / R) = p.2.1 - cy := by
        rw [CReal.mul_comm]; exact cReal_div_cancel_right hR.2.symm
      rw [hcx, hcy]
      exact Prod.ext (by rw [CReal.add_comm cx, c_sub_add_cancel])
        (Prod.ext (by rw [CReal.add_comm cy, c_sub_add_cancel]) hz.symm)

private theorem cylLatFace_pointSet_sub {cx cy R z0 z1 sx sy : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hz : z0 < z1) (p : Pt3)
    (hp : (cylLatFace cx cy R z0 z1 sx sy).PointSet p) :
    (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) = R * R ∧ z0 ≤ p.2.2 ∧ p.2.2 ≤ z1 := by
  rcases hp with ⟨u, v, _, _, hv0, hv1, _, hev⟩
  dsimp only [cylLatFace] at hev
  rw [cylQuadPatch_eval] at hev
  have hx : p.1 - cx = sx * R * stereoCos u := by
    have h := congrArg Prod.fst hev; dsimp only at h; rw [← h, CReal.add_comm cx, c_add_sub_cancel]
  have hy : p.2.1 - cy = sy * R * stereoSin u := by
    have h := congrArg (fun q : Pt3 => q.2.1) hev; dsimp only at h
    rw [← h, CReal.add_comm cy, c_add_sub_cancel]
  have hzp : z0 + v * (z1 - z0) = p.2.2 := congrArg (fun q : Pt3 => q.2.2) hev
  have hzb := (unit_interp_cb hz).mpr ⟨v, hv0, hv1, hzp.symm⟩
  have hnorm := stereoArcPt2_normSq (R := R) (t := u) hsx hsy
  dsimp only [stereoArcPt2] at hnorm
  rw [hx, hy]
  exact ⟨hnorm, hzb.1, hzb.2⟩

/-- **Exact Cylinder Boundary Equivalence (`GeomBoundary cylBRepRef = Boundary CylSolidSet3`):**
4 stereographic `(1, 1, 2)` lateral patches + 2 circular-trimmed disk caps cover `∂Cyl` EXACTLY! -/
public theorem cylBRepRef_geomBoundary_eq {cx cy R z0 z1 : CReal}
    (hR : (0 : CReal) < R) (hz : z0 < z1) :
    SetEq3 (GeomBoundary (cylBRepRef cx cy R z0 z1)) (Boundary (CylSolidSet3 cx cy R z0 z1)) := by
  apply setEq3_trans _ (setEq3_symm (cylSolidSet3_boundary_eq hR hz))
  intro p
  simp only [GeomBoundary, cylBRepRef, cylSheet, cylFaces, exists_eq_left,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    cylCapFace_pointSet_iff hR]
  unfold CylSolidBnd
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | hq1 | hq2 | hq3 | hq4)
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inl (cylLatFace_pointSet_sub (Or.inl rfl) (Or.inl rfl) hz p hq1)
    · exact Or.inl (cylLatFace_pointSet_sub (Or.inr rfl) (Or.inl rfl) hz p hq2)
    · exact Or.inl (cylLatFace_pointSet_sub (Or.inr rfl) (Or.inr rfl) hz p hq3)
    · exact Or.inl (cylLatFace_pointSet_sub (Or.inl rfl) (Or.inr rfl) hz p hq4)
  · rintro (⟨hRad, hz0, hz1⟩ | ⟨hRad, hz0 | hz1⟩)
    · obtain ⟨v, hv0, hv1, hvEq⟩ := (unit_interp_cb hz).mp ⟨hz0, hz1⟩
      have hvEq := hvEq.symm
      rcases CReal.le_total 0 (p.1 - cx) with hxP | hxN <;>
        rcases CReal.le_total 0 (p.2.1 - cy) with hyP | hyN
      · obtain ⟨u, hu0, hu1, hcu, hsu⟩ := stereo_first_quadrant_surj hR hxP hyP hRad
        exact Or.inr (Or.inr (Or.inl ⟨u, v, hu0, hu1, hv0, hv1, trivial, by
          dsimp only [cylLatFace]; rw [cylQuadPatch_eval]
          refine Prod.ext ?_ (Prod.ext ?_ hvEq)
          · rw [CReal.one_mul, hcu, CReal.add_comm cx, c_sub_add_cancel]
          · rw [CReal.one_mul, hsu, CReal.add_comm cy, c_sub_add_cancel]⟩))
      · obtain ⟨u, hu0, hu1, hcu, hsu⟩ := stereo_first_quadrant_surj hR hxP
          (c_neg_nonneg hyN) (by rwa [c_neg_mul_neg])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, hu0, hu1, hv0, hv1, trivial, by
          dsimp only [cylLatFace]; rw [cylQuadPatch_eval]
          refine Prod.ext ?_ (Prod.ext ?_ hvEq)
          · rw [CReal.one_mul, hcu, CReal.add_comm cx, c_sub_add_cancel]
          · rw [CReal.neg_mul, CReal.one_mul, CReal.neg_mul, hsu, CReal.neg_neg,
              CReal.add_comm cy, c_sub_add_cancel]⟩))))
      · obtain ⟨u, hu0, hu1, hcu, hsu⟩ := stereo_first_quadrant_surj hR
          (c_neg_nonneg hxN) hyP (by rwa [c_neg_mul_neg])
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, hu0, hu1, hv0, hv1, trivial, by
          dsimp only [cylLatFace]; rw [cylQuadPatch_eval]
          refine Prod.ext ?_ (Prod.ext ?_ hvEq)
          · rw [CReal.neg_mul, CReal.one_mul, CReal.neg_mul, hcu, CReal.neg_neg,
              CReal.add_comm cx, c_sub_add_cancel]
          · rw [CReal.one_mul, hsu, CReal.add_comm cy, c_sub_add_cancel]⟩)))
      · obtain ⟨u, hu0, hu1, hcu, hsu⟩ := stereo_first_quadrant_surj hR
          (c_neg_nonneg hxN) (c_neg_nonneg hyN) (by rwa [c_neg_mul_neg, c_neg_mul_neg])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, hu0, hu1, hv0, hv1, trivial, by
          dsimp only [cylLatFace]; rw [cylQuadPatch_eval]
          refine Prod.ext ?_ (Prod.ext ?_ hvEq)
          · dsimp only
            rw [CReal.neg_mul, CReal.one_mul, CReal.neg_mul, hcu, CReal.neg_neg,
              CReal.add_comm cx, c_sub_add_cancel]
          · dsimp only
            rw [CReal.neg_mul, CReal.one_mul, CReal.neg_mul, hsu, CReal.neg_neg,
              CReal.add_comm cy, c_sub_add_cancel]⟩))))
    · exact Or.inl ⟨hRad, hz0⟩
    · exact Or.inr (Or.inl ⟨hRad, hz1⟩)

/-- **Exact Cylinder Control-Net AABB Enclosure (`CtrlInBox`):** every control point of all 6 faces
(4 stereographic `(2,1)` lateral patches + 2 caps) lies inside `cylBox3Rat cx cy R z0 z1`! -/
public theorem cylBRepRef_ctrlInBox {cx cy R z0 z1 : Rat} (hR : 0 < R) (hz : z0 < z1) :
    let b := cylBox3Rat cx cy R z0 z1
    ∀ s ∈ (cylBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
        (CReal.ofRat z0) (CReal.ofRat z1)).sheets,
      ∀ f ∈ s.faces, f.patch.PosWeights ∧ f.patch.CtrlInBox b := by
  intro b s hs f hf
  simp only [cylBRepRef, List.mem_singleton] at hs; subst hs
  have hRR : (0 : CReal) < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hR
  have hzR : CReal.ofRat z0 < CReal.ofRat z1 := cReal_ofRat_lt_iff.mpr hz
  have hxmin : CReal.ofRat b.xmin = CReal.ofRat cx - CReal.ofRat R := by
    dsimp only [b, cylBox3Rat]; exact CReal.ofRat_sub cx R
  have hxmax : CReal.ofRat b.xmax = CReal.ofRat cx + CReal.ofRat R := by
    dsimp only [b, cylBox3Rat]; exact CReal.ofRat_add cx R
  have hymin : CReal.ofRat b.ymin = CReal.ofRat cy - CReal.ofRat R := by
    dsimp only [b, cylBox3Rat]; exact CReal.ofRat_sub cy R
  have hymax : CReal.ofRat b.ymax = CReal.ofRat cy + CReal.ofRat R := by
    dsimp only [b, cylBox3Rat]; exact CReal.ofRat_add cy R
  have hzmin : CReal.ofRat b.zmin = CReal.ofRat z0 := rfl
  have hzmax : CReal.ofRat b.zmax = CReal.ofRat z1 := rfl
  have hxm := c_box_pm_bounds (c := CReal.ofRat cx) hRR.1 (Or.inl rfl)
  have hxp := c_box_pm_bounds (c := CReal.ofRat cx) hRR.1 (Or.inr (Or.inr rfl))
  have hym := c_box_pm_bounds (c := CReal.ofRat cy) hRR.1 (Or.inl rfl)
  have hyp := c_box_pm_bounds (c := CReal.ofRat cy) hRR.1 (Or.inr (Or.inr rfl))
  rw [CReal.neg_mul, CReal.one_mul, ← CReal.sub_eq_add_neg] at hxm hym
  rw [CReal.one_mul] at hxp hyp
  have hcap : ∀ zCap nrmZ, CReal.ofRat z0 ≤ zCap → zCap ≤ CReal.ofRat z1 →
      (cylCapFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R) zCap nrmZ).patch.PosWeights ∧
      (cylCapFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R) zCap nrmZ).patch.CtrlInBox b :=
    fun zCap _ hz0' hz1' =>
      ⟨fun _ _ _ _ => cReal_zero_lt_one, fun i j _ _ => by
        rcases i with _ | i'
        · rcases j with _ | _ <;>
            simp only [cylCapFace, rectPatch, InBox3, hxmin, hxmax, hymin, hymax, hzmin, hzmax]
          · exact ⟨hxm.1, hxm.2, hym.1, hym.2, hz0', hz1'⟩
          · exact ⟨hxm.1, hxm.2, hyp.1, hyp.2, hz0', hz1'⟩
        · rcases i' with _ | _ <;> rcases j with _ | _ <;>
            simp only [cylCapFace, rectPatch, InBox3, hxmin, hxmax, hymin, hymax, hzmin, hzmax]
          · exact ⟨hxp.1, hxp.2, hym.1, hym.2, hz0', hz1'⟩
          · exact ⟨hxp.1, hxp.2, hyp.1, hyp.2, hz0', hz1'⟩
          · exact ⟨hxp.1, hxp.2, hyp.1, hyp.2, hz0', hz1'⟩
          · exact ⟨hxp.1, hxp.2, hyp.1, hyp.2, hz0', hz1'⟩⟩
  have hlat : ∀ sx sy : CReal, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
      (cylLatFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
        (CReal.ofRat z0) (CReal.ofRat z1) sx sy).patch.PosWeights ∧
      (cylLatFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
        (CReal.ofRat z0) (CReal.ofRat z1) sx sy).patch.CtrlInBox b := fun sx sy hsx hsy => by
    have hst : ∀ s t : CReal, (s = 1 ∨ s = -1) → (t = 0 ∨ t = 1) →
        (s * t = -1 ∨ s * t = 0 ∨ s * t = 1) := fun s t hs ht => by
      rcases ht with rfl | rfl
      · exact Or.inr (Or.inl (CReal.mul_zero s))
      · rcases hs with rfl | rfl
        · exact Or.inr (Or.inr (CReal.mul_one 1))
        · exact Or.inl (CReal.mul_one (-1))
    have hcx_b : ∀ i : Nat,
        CReal.ofRat cx - CReal.ofRat R ≤ CReal.ofRat cx + sx * CReal.ofRat R * stereoCx i ∧
        CReal.ofRat cx + sx * CReal.ofRat R * stereoCx i ≤ CReal.ofRat cx + CReal.ofRat R := by
      intro i
      have hst' : stereoCx i = 0 ∨ stereoCx i = 1 := by
        rcases i with _ | i'
        · exact Or.inr rfl
        · rcases i' with _ | _
          · exact Or.inr rfl
          · exact Or.inl rfl
      have heq : sx * CReal.ofRat R * stereoCx i = (sx * stereoCx i) * CReal.ofRat R := by ac_rfl
      rw [heq]; exact c_box_pm_bounds hRR.1 (hst sx (stereoCx i) hsx hst')
    have hcy_b : ∀ i : Nat,
        CReal.ofRat cy - CReal.ofRat R ≤ CReal.ofRat cy + sy * CReal.ofRat R * stereoSy i ∧
        CReal.ofRat cy + sy * CReal.ofRat R * stereoSy i ≤ CReal.ofRat cy + CReal.ofRat R := by
      intro i
      have hst' : stereoSy i = 0 ∨ stereoSy i = 1 := by
        rcases i with _ | i'
        · exact Or.inl rfl
        · rcases i' with _ | _
          · exact Or.inr rfl
          · exact Or.inr rfl
      have heq : sy * CReal.ofRat R * stereoSy i = (sy * stereoSy i) * CReal.ofRat R := by ac_rfl
      rw [heq]; exact c_box_pm_bounds hRR.1 (hst sy (stereoSy i) hsy hst')
    refine ⟨?_, ?_⟩
    · intro i _ _ _
      rcases i with _ | i'
      · exact cReal_zero_lt_one
      · rcases i' with _ | _
        · exact cReal_zero_lt_one
        · exact c_two_pos
    · intro i j _ _
      simp only [cylLatFace, cylQuadPatch, InBox3, hxmin, hxmax, hymin, hymax, hzmin, hzmax]
      refine ⟨(hcx_b i).1, (hcx_b i).2, (hcy_b i).1, (hcy_b i).2, ?_, ?_⟩
      · split
        · exact CReal.le_refl _
        · exact hzR.1
      · split
        · exact hzR.1
        · exact CReal.le_refl _
  simp only [cylSheet, cylFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcap _ _ (CReal.le_refl _) hzR.1
  · exact hcap _ _ hzR.1 (CReal.le_refl _)
  · exact hlat 1 1 (Or.inl rfl) (Or.inl rfl)
  · exact hlat (-1) 1 (Or.inr rfl) (Or.inl rfl)
  · exact hlat (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  · exact hlat 1 (-1) (Or.inl rfl) (Or.inr rfl)

/-- **Exact Cylinder Point-Set AABB Enclosure:**
every point in `CylSolidSet3` lies in `cylBox3Rat`. -/
public theorem cylSolidSet3_sub_box {cx cy R z0 z1 : Rat} (hR : 0 < R) :
    ∀ p : Pt3,
      CylSolidSet3 (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
        (CReal.ofRat z0) (CReal.ofRat z1) p →
      InBox3 p (cylBox3Rat cx cy R z0 z1) := by
  intro p hp
  have hRR : (0 : CReal) < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hR
  have hdx := cReal_le_of_sq_le_sq hRR.1 (CReal.le_trans
    (by have h := CReal.add_le_add_left ((p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx))
          (CReal.sq_nonneg (p.2.1 - CReal.ofRat cy))
        rwa [CReal.add_zero] at h) hp.1)
  have hdy := cReal_le_of_sq_le_sq hRR.1 (CReal.le_trans
    (by have h := CReal.add_le_add_right ((p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy))
          (CReal.sq_nonneg (p.1 - CReal.ofRat cx))
        rwa [CReal.zero_add] at h) hp.1)
  unfold InBox3 cylBox3Rat
  rw [CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add]
  have hsh : ∀ {c x : CReal}, -CReal.ofRat R ≤ x - c ∧ x - c ≤ CReal.ofRat R →
      c - CReal.ofRat R ≤ x ∧ x ≤ c + CReal.ofRat R := fun {c x} h =>
    ⟨by have h1 := CReal.add_le_add_left c h.1
        rwa [← CReal.sub_eq_add_neg, CReal.add_comm c, c_sub_add_cancel] at h1,
     by have h1 := CReal.add_le_add_left c h.2
        rwa [CReal.add_comm c (x - c), c_sub_add_cancel] at h1⟩
  have ⟨hx1, hx2⟩ := hsh hdx
  have ⟨hy1, hy2⟩ := hsh hdy
  exact ⟨hx1, hx2, hy1, hy2, hp.2.1, hp.2.2⟩

/-- 11-node multi-level binary AABB `BvhTree` covering all 6 curved/cap faces of a cylinder
enclosed by finite IEEE-754 order-key box `k`. -/
@[expose] public noncomputable def cylFaceBvhTree
    (cx cy R z0 z1 : CReal) (k : IvBox3Keys) : BvhTree :=
  match cylFaces cx cy R z0 z1 with
  | f0 :: rest => bvhTreeOfFaceBoxes 0 (f0, k) (rest.map fun f => (f, k))
  | [] => .leaf k 0 (fun _ => False)

/-- **Cylinder `BvhTree.LeafSound` & `hRootEnc` Discharge via `bezier_convex_hull_sound`!** -/
public theorem cylFaceBvhTree_sound {cx cy R z0 z1 : Rat} {k : IvBox3Keys}
    (hR : 0 < R) (hz : z0 < z1) (hk : k.Wf)
    (hEncBox : k.toBox3Rat.xmin ≤ cx - R ∧ cx + R ≤ k.toBox3Rat.xmax ∧
               k.toBox3Rat.ymin ≤ cy - R ∧ cy + R ≤ k.toBox3Rat.ymax ∧
               k.toBox3Rat.zmin ≤ z0 ∧ z1 ≤ k.toBox3Rat.zmax) :
    let t := cylFaceBvhTree (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
      (CReal.ofRat z0) (CReal.ofRat z1) k
    t.LeafSound ∧ t.bbox = k ∧
    ∀ (ha : 0 < t.flatten.length) (p : Pt3),
      GeomBoundary (cylBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
        (CReal.ofRat z0) (CReal.ofRat z1)) p →
      (t.flatten[0]'ha).pointSet p := by
  have hCtrlAll := cylBRepRef_ctrlInBox (cx := cx) (cy := cy) hR hz
    (cylSheet (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R) (CReal.ofRat z0) (CReal.ofRat z1))
    (by simp [cylBRepRef])
  have hBoxLift : ∀ p : Pt3, InBox3 p (cylBox3Rat cx cy R z0 z1) → InBox3 p k.toBox3Rat := by
    intro p hp
    unfold InBox3 cylBox3Rat at hp
    unfold InBox3
    have h1 := (CReal.ofRat_le_iff _ _).mpr hEncBox.1
    have h2 := (CReal.ofRat_le_iff _ _).mpr hEncBox.2.1
    have h3 := (CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.1
    have h4 := (CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.1
    have h5 := (CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.1
    have h6 := (CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.2
    exact ⟨CReal.le_trans h1 hp.1, CReal.le_trans hp.2.1 h2,
           CReal.le_trans h3 hp.2.2.1, CReal.le_trans hp.2.2.2.1 h4,
           CReal.le_trans h5 hp.2.2.2.2.1, CReal.le_trans hp.2.2.2.2.2 h6⟩
  have hu : IvBox3Keys.union k k = k := by unfold IvBox3Keys.union; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold cylFaceBvhTree cylFaces
    apply bvhTreeOfFaceBoxes_leafSound
    intro fb hfb
    simp only [List.mem_cons, List.mem_map] at hfb
    rcases hfb with rfl | ⟨f, hf, rfl⟩
    · have ⟨hP, hC⟩ := hCtrlAll (cylCapFace (CReal.ofRat cx) (CReal.ofRat cy)
          (CReal.ofRat R) (CReal.ofRat z0) (-1)) (by simp [cylSheet, cylFaces])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
    · have ⟨hP, hC⟩ := hCtrlAll f (by
        simp only [cylSheet, cylFaces, List.mem_cons]
        exact Or.inr (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hf))
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
  · unfold cylFaceBvhTree cylFaces
    dsimp only [bvhTreeOfFaceBoxes, List.map, BvhTree.bbox]
    simp only [hu]
  · unfold cylFaceBvhTree
    have hUnfold : ∃ f0 rest, cylFaces (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat R)
        (CReal.ofRat z0) (CReal.ofRat z1) = f0 :: rest := by unfold cylFaces; exact ⟨_, _, rfl⟩
    rcases hUnfold with ⟨f0, rest, hEq⟩
    rw [hEq]
    apply bvhTree_rootEnc_of_faces
    intro s hs f hf
    simp only [cylBRepRef, List.mem_singleton] at hs; subst hs
    simp only [cylSheet, hEq, List.mem_cons] at hf
    refine ⟨k, ?_⟩
    rcases hf with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hrest, rfl⟩)

/-- **Exact Quadratic Ray-Cylinder Crossing Parity (`<= std3`):**
1. Every strictly interior point `p ∈ CylSolidOpen` has a **UNIQUE** positive transverse `+X` ray
   crossing on the lateral boundary `(p.1 + t, p.2.1, p.2.2) ∈ CylSolidBnd` (odd parity = `1`).
2. Every strictly exterior point `p ∉ CylSolidSet3` has an explicit ray with **0** boundary
   crossings (even parity = `0`), AND every secant `+X` ray with `p.1 < cx`, `(p.2.1 - cy)² < R²`,
   `z0 < p.2.2 < z1` has **2** distinct positive transverse crossings (even parity `2 % 2 = 0`). -/
public theorem cyl_ray_crossing_parity {cx cy R z0 z1 : CReal}
    (hR : (0 : CReal) < R) (_hz : z0 < z1) (p : Pt3) :
    -- Case 1: Inside -> unique positive transverse +X hit (parity 1)
    (CylSolidOpen cx cy R z0 z1 p →
      ∃ t0 : CReal, (0 : CReal) < t0 ∧
        CylSolidBnd cx cy R z0 z1 (p.1 + t0, p.2.1, p.2.2) ∧
        ∀ t : CReal, (0 : CReal) < t →
          CylSolidBnd cx cy R z0 z1 (p.1 + t, p.2.1, p.2.2) → t = t0) ∧
    -- Case 2: Outside -> explicit ray with 0 crossings (parity 0)
    (¬ CylSolidSet3 cx cy R z0 z1 p →
      ∃ d : Pt3, d ≠ (0, 0, 0) ∧
        ∀ t : CReal, (0 : CReal) ≤ t →
          ¬ CylSolidSet3 cx cy R z0 z1 (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2)) ∧
    -- Case 3: Outside secant +X chord -> 2 distinct positive transverse crossings (parity 2)
    (¬ CylSolidSet3 cx cy R z0 z1 p →
      p.1 < cx → (p.2.1 - cy) * (p.2.1 - cy) < R * R → z0 < p.2.2 → p.2.2 < z1 →
      ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
        ∀ t : CReal, ((0 : CReal) < t ∧ CylSolidBnd cx cy R z0 z1 (p.1 + t, p.2.1, p.2.2)) ↔
          t = t1 ∨ t = t2) := by
  have hQuadEq : ∀ t : CReal,
      (p.1 + t - cx) * (p.1 + t - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R =
      1 * t * t + (2 : CReal) * (p.1 - cx) * t +
        ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R) := fun t => by
    have h1 : p.1 + t - cx = (p.1 - cx) + t := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
    rw [h1, c_sq_add_expand, CReal.one_mul]
    simp only [CReal.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hRad, hz0, hz1⟩
    obtain ⟨t0, ht0Pos, hRoot, _, hUniq⟩ :=
      quadRay_inside_unique_hit (A := 1) (B := p.1 - cx)
        (C := (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R)
        cReal_zero_lt_one (c_sub_neg hRad)
    have hEq0 : (p.1 + t0 - cx) * (p.1 + t0 - cx) + (p.2.1 - cy) * (p.2.1 - cy) = R * R :=
      CReal.sub_eq_zero_iff.mp ((hQuadEq t0).trans hRoot)
    refine ⟨t0, ht0Pos, Or.inl ⟨hEq0, hz0.1, hz1.1⟩, fun t htPos hBnd => ?_⟩
    rcases hBnd with ⟨hLat, _, _⟩ | ⟨_, hCap | hCap⟩
    · exact hUniq t htPos ((hQuadEq t).symm.trans (CReal.sub_eq_zero_iff.mpr hLat))
    · exact absurd hCap.symm hz0.2
    · exact absurd hCap hz1.2
  · intro hOut
    by_cases hRad : (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ≤ R * R
    · refine ⟨(1, 0, 0), fun h => CReal.one_ne_zero (congrArg Prod.fst h), fun t _ hMem => ?_⟩
      have h1 := hMem.2.1; have h2 := hMem.2.2; simp only [CReal.mul_zero, CReal.add_zero] at h1 h2
      exact hOut ⟨hRad, h1, h2⟩
    · have hGt : R * R < (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) :=
        c_lt_of_not_le hRad
      have hR2Pos := cReal_mul_pos hR hR
      refine ⟨(p.1 - cx, p.2.1 - cy, 0), fun h => ?_, fun t ht hMem => ?_⟩
      · have hx0 : p.1 - cx = 0 := congrArg Prod.fst h
        have hy0 : p.2.1 - cy = 0 := congrArg (fun q : Pt3 => q.2.1) h
        rw [hx0, hy0, CReal.mul_zero, CReal.add_zero] at hGt
        exact c_not_le_of_lt (c_lt_tr hR2Pos hGt) (CReal.le_refl 0)
      · have hm1 := hMem.1; simp only at hm1
        have hshift : ∀ a c : CReal, a + t * (a - c) - c = (1 + t) * (a - c) := fun a c => by
          rw [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
        have hfac : (p.1 + t * (p.1 - cx) - cx) * (p.1 + t * (p.1 - cx) - cx) +
            (p.2.1 + t * (p.2.1 - cy) - cy) * (p.2.1 + t * (p.2.1 - cy) - cy) =
            (1 + t) * (1 + t) * ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)) := by
          rw [hshift p.1 cx, hshift p.2.1 cy, CReal.mul_add]; congr 1 <;> ac_rfl
        rw [hfac] at hm1
        have hmul := CReal.mul_le_mul_of_nonneg_right (c_one_le_one_add_sq ht)
          (CReal.add_nonneg (CReal.sq_nonneg (p.1 - cx)) (CReal.sq_nonneg (p.2.1 - cy)))
        rw [CReal.one_mul] at hmul
        exact c_not_le_of_lt (c_lt_le hGt hmul) hm1
  · intro hOut hxLt hyLt hz0 hz1
    have hCpos : (0 : CReal) < (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R := by
      apply Classical.byContradiction; intro hle
      exact hOut ⟨CReal.sub_nonneg_iff.mp (by
        have h := CReal.neg_le_neg (c_le_of_not_lt hle)
        rwa [CReal.neg_zero, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
          CReal.add_comm, ← CReal.sub_eq_add_neg] at h), hz0.1, hz1.1⟩
    have hDisc : (0 : CReal) < (p.1 - cx) * (p.1 - cx) -
        1 * ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R) := by
      have hid : ∀ x y z : CReal, x - 1 * (x + y - z) = z - y := fun x y z => by
        rw [CReal.one_mul]
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        calc x + (-x + -y + z) = (x + -x) + (z + -y) := by ac_rfl
          _ = z + -y := by rw [CReal.add_neg_cancel, CReal.zero_add]
      rw [hid]; exact c_sub_pos hyLt
    obtain ⟨t1, t2, ht1, ht12, hIff, _, _⟩ :=
      quadRay_outside_two_hits (A := 1) (B := p.1 - cx)
        (C := (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) - R * R)
        cReal_zero_lt_one hCpos (c_sub_neg hxLt) hDisc
    refine ⟨t1, t2, ht1, ht12, fun t => ?_⟩
    rw [← hIff t]
    constructor
    · rintro ⟨htPos, ⟨hLat, _, _⟩ | ⟨_, hCap | hCap⟩⟩
      · exact ⟨htPos, (hQuadEq t).symm.trans (CReal.sub_eq_zero_iff.mpr hLat)⟩
      · exact absurd hCap.symm hz0.2
      · exact absurd hCap hz1.2
    · rintro ⟨htPos, hQ⟩
      exact ⟨htPos, Or.inl ⟨CReal.sub_eq_zero_iff.mp ((hQuadEq t).trans hQ), hz0.1, hz1.1⟩⟩

/-- **Flagship Cylinder Corollary 1 (Disjoint Right Circular Cylinders — 0 Open Witness Bridges):**
For ANY two AABB-separated right circular cylinders enclosed by non-overlapping finite IEEE-754
order-key boxes `kA, kB : IvBox3Keys` and ANY `op : BoolOp`, unconditionally discharges:
- 11-node multi-level `BvhTree` (`BvhTreeCoverWf`, `BvhNodesBoxSound`, `BvhLeafDisjCert` /
  `hBvhModels`, `BvhCoverStepsValid`, `hRootEncA`, `hRootEncB`),
- `RaySamplesCoverSolids` + `RaySamplesCertOk` via `canonicalRaySamples`,
- `WatertightSheets`, `IsRegularClosed`, `GeomBoundary = Boundary`, AND
- `MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem cyl_disjoint_master_sound_set3 (op : BoolOp)
    {cxA cyA RA z0A z1A cxB cyB RB z0B z1B : Rat} {kA kB : IvBox3Keys}
    (hRA : 0 < RA) (hzA : z0A < z1A) (hRB : 0 < RB) (hzB : z0B < z1B)
    (hkA : kA.Wf) (hkB : kB.Wf)
    (hEncA : kA.toBox3Rat.xmin ≤ cxA - RA ∧ cxA + RA ≤ kA.toBox3Rat.xmax ∧
             kA.toBox3Rat.ymin ≤ cyA - RA ∧ cyA + RA ≤ kA.toBox3Rat.ymax ∧
             kA.toBox3Rat.zmin ≤ z0A ∧ z1A ≤ kA.toBox3Rat.zmax)
    (hEncB : kB.toBox3Rat.xmin ≤ cxB - RB ∧ cxB + RB ≤ kB.toBox3Rat.xmax ∧
             kB.toBox3Rat.ymin ≤ cyB - RB ∧ cyB + RB ≤ kB.toBox3Rat.ymax ∧
             kB.toBox3Rat.zmin ≤ z0B ∧ z1B ≤ kB.toBox3Rat.zmax)
    (hNoOv : IvBox3Keys.overlaps kA kB = false) :
    let SA := CylSolidSet3 (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat RA)
      (CReal.ofRat z0A) (CReal.ofRat z1A)
    let SB := CylSolidSet3 (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat RB)
      (CReal.ofRat z0B) (CReal.ofRat z1B)
    let BA := cylBRepRef (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat RA)
      (CReal.ofRat z0A) (CReal.ofRat z1A)
    let BB := cylBRepRef (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat RB)
      (CReal.ofRat z0B) (CReal.ofRat z1B)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    let nodesA := (cylFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat RA)
      (CReal.ofRat z0A) (CReal.ofRat z1A) kA).flatten
    let nodesB := (cylFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat RB)
      (CReal.ofRat z0B) (CReal.ofRat z1B) kB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) := by
  intro SA SB BA BB SC BC nodesA nodesB
  have hRA_R : (0 : CReal) < CReal.ofRat RA := cReal_ofRat_lt_iff.mpr hRA
  have hzA_R : CReal.ofRat z0A < CReal.ofRat z1A := cReal_ofRat_lt_iff.mpr hzA
  have hRB_R : (0 : CReal) < CReal.ofRat RB := cReal_ofRat_lt_iff.mpr hRB
  have hzB_R : CReal.ofRat z0B < CReal.ofRat z1B := cReal_ofRat_lt_iff.mpr hzB
  have hRegA := cylSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxA) (cy := CReal.ofRat cyA) hRA_R hzA_R
  have hRegB := cylSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxB) (cy := CReal.ofRat cyB) hRB_R hzB_R
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs
      simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact cylBRepRef_watertight _ _ _ _ _ s h1
      · exact cylBRepRef_watertight _ _ _ _ _ s h2
    · intro s hs; simp [BC] at hs
    · exact cylBRepRef_watertight _ _ _ _ _
  have ⟨hLA, hBboxA, hRootEncA⟩ := cylFaceBvhTree_sound hRA hzA hkA hEncA
  have ⟨hLB, hBboxB, hRootEncB⟩ := cylFaceBvhTree_sound hRB hzB hkB hEncB
  let tA := cylFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat RA)
    (CReal.ofRat z0A) (CReal.ofRat z1A) kA
  let tB := cylFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat RB)
    (CReal.ofRat z0B) (CReal.ofRat z1B) kB
  have hWfA := bvhTree_flatten_coverWf tA
  have hWfB := bvhTree_flatten_coverWf tB
  have hSndA := bvhTree_flatten_boxSound hLA
  have hSndB := bvhTree_flatten_boxSound hLB
  have haPos := bvhTree_flatten_length_pos tA
  have hbPos := bvhTree_flatten_length_pos tB
  have hSteps := bvhCoverStepsValid_rootLeaf haPos hbPos
  have hLeafDisj : BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] := by
    apply bvhLeafDisjCert_of_ivBox3_no_overlap hSndA hSndB
    intro it hit; simp only [List.mem_singleton] at hit; rw [hit]
    refine ⟨haPos, hbPos, ?_⟩
    dsimp only [mkRootLeafDisjointItem, nodesA, nodesB, BvhTree.flatten]
    rw [(bvhTree_flattenAt_head tA 0 haPos).1, (bvhTree_flattenAt_head tB 0 hbPos).1,
      hBboxA, hBboxB]
    exact hNoOv
  have hRootDisj := bvhRootDisj_of_coverSteps hWfA hWfB hLeafDisj hSteps
  have hDisjSolids : SetDisjoint3 SA SB := by
    have hBoxDisj := ivbox3Keys_overlaps_false_sound kA kB hkA hkB hNoOv
    intro p hpA hpB
    have hIA := cylSolidSet3_sub_box hRA p hpA
    have hIB := cylSolidSet3_sub_box hRB p hpB
    have liftBox : ∀ (cx cy R z0 z1 : Rat) (k : IvBox3Keys),
        (k.toBox3Rat.xmin ≤ cx - R ∧ cx + R ≤ k.toBox3Rat.xmax ∧
         k.toBox3Rat.ymin ≤ cy - R ∧ cy + R ≤ k.toBox3Rat.ymax ∧
         k.toBox3Rat.zmin ≤ z0 ∧ z1 ≤ k.toBox3Rat.zmax) →
        InBox3 p (cylBox3Rat cx cy R z0 z1) → InBox3 p k.toBox3Rat := fun _ _ _ _ _ _ hE hI =>
      ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.1) hI.1,
       CReal.le_trans hI.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.1) hI.2.2.1,
       CReal.le_trans hI.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.1) hI.2.2.2.2.1,
       CReal.le_trans hI.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.2)⟩
    exact hBoxDisj p (liftBox _ _ _ _ _ kA hEncA hIA) (liftBox _ _ _ _ _ kB hEncB hIB)
  have hCover : RaySamplesCoverSolids SA SB SC
      (fun p => GeomBoundary BA p ∨ GeomBoundary BB p) (canonicalRaySamples op) := by
    apply raySamplesCoverSolids_of_realized_table
    rintro a b c ⟨p, _, ha, hb, hc⟩
    have hcEq : c = regOpBitBool (boolOpCode op) a b := by
      have hDisjP := hDisjSolids p
      by_cases hA : SA p <;> by_cases hB : SB p
      · exact False.elim (hDisjP hA hB)
      · have ha' : a = true := ha.mpr hA
        have hb' : b = false := Bool.eq_false_iff.mpr fun h => hB (hb.mp h)
        subst ha'; subst hb'
        cases op <;> (apply Bool.eq_iff_iff.mpr; rw [hc])
        · simp [SC, boolOpCode, regOpBitBool, hA]
        · simp [SC, boolOpCode, regOpBitBool]
        · simp [SC, boolOpCode, regOpBitBool, hA]
      · have ha' : a = false := Bool.eq_false_iff.mpr fun h => hA (ha.mp h)
        have hb' : b = true := hb.mpr hB
        subst ha'; subst hb'
        cases op <;> (apply Bool.eq_iff_iff.mpr; rw [hc])
        · simp [SC, boolOpCode, regOpBitBool, hB]
        · simp [SC, boolOpCode, regOpBitBool]
        · simp [SC, boolOpCode, regOpBitBool, hA]
      · have ha' : a = false := Bool.eq_false_iff.mpr fun h => hA (ha.mp h)
        have hb' : b = false := Bool.eq_false_iff.mpr fun h => hB (hb.mp h)
        subst ha'; subst hb'
        cases op <;> (apply Bool.eq_iff_iff.mpr; rw [hc])
        · simp [SC, boolOpCode, regOpBitBool, hA, hB]
        · simp [SC, boolOpCode, regOpBitBool]
        · simp [SC, boolOpCode, regOpBitBool, hA]
    subst hcEq
    cases a <;> cases b
    · exact ⟨mkRaySample false false (regOpBitBool (boolOpCode op) false false) 0,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 0⟩
    · exact ⟨mkRaySample false true (regOpBitBool (boolOpCode op) false true) 2,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 2⟩
    · exact ⟨mkRaySample true false (regOpBitBool (boolOpCode op) true false) 1,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 1⟩
    · exact ⟨mkRaySample true true (regOpBitBool (boolOpCode op) true true) 3,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 3⟩
  have hLenC : BC.sheets.length = separatedPairSheetCountC op := by cases op <;> rfl
  have hSheetMap : DisjointSheetMapCertOk op (separatedPairSheetMap op)
      BA.sheets.length BB.sheets.length BC.sheets.length := by
    rw [hLenC]; exact disjointSheetMapCertOk_separatedPair op
  obtain ⟨hW, hD, hEq, _⟩ := brep_disjoint_boolean_cert_sound_set3
    hRegA hRegB hRegC
    (cylBRepRef_geomBoundary_eq hRA_R hzA_R) (cylBRepRef_geomBoundary_eq hRB_R hzB_R)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hWfA, hWfB, hSndA, hSndB, hLeafDisj, hW, hD, hEq⟩

/-- **Hollow Circular Pipe Solid** (`R_in² ≤ x² + y² ≤ R_out² ∧ z0 ≤ z ≤ z1`): exact regularized
difference of two coaxial right circular cylinders! -/
@[expose] public def HollowPipeSet3 (cx cy R_in R_out z0 z1 : CReal) : Set3 :=
  fun p =>
    R_in * R_in ≤ (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ∧
    (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) ≤ R_out * R_out ∧
    z0 ≤ p.2.2 ∧ p.2.2 ≤ z1

/-- **Coaxial Hollow-Pipe Regular-Closedness (`IsRegularClosed`).** -/
public theorem hollowPipeSet3_isRegularClosed {cx cy R_in R_out z0 z1 : CReal}
    (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) (hz : z0 < z1) :
    IsRegularClosed (HollowPipeSet3 cx cy R_in R_out z0 z1) := by
  have hOut : (0 : CReal) < R_out := c_lt_tr hIn hLt
  have hzm := c_mid_bounds hz
  have hEq : SetEq3 (HollowPipeSet3 cx cy R_in R_out z0 z1)
      (RegDiff (CylSolidSet3 cx cy R_out z0 z1) (CylSolidSet3 cx cy R_in z0 z1)) := by
    intro p
    constructor
    · intro hp r hr
      let dx := p.1 - cx
      let dy := p.2.1 - cy
      have hd2Pos : (0 : CReal) < dx * dx + dy * dy := c_lt_le (cReal_mul_pos hIn hIn) hp.1
      let ρ := cSqrt (dx * dx + dy * dy)
      have hρPos : (0 : CReal) < ρ := cSqrt_pos_of_pos_cb hd2Pos
      have hρSq : ρ * ρ = dx * dx + dy * dy := cSqrt_mul_self hd2Pos.1
      have hρLo : R_in ≤ ρ := by
        apply Classical.byContradiction; intro h
        have hsq := cReal_sq_lt_sq_of_nonneg hρPos.1 (c_lt_of_not_le h)
        rw [hρSq] at hsq
        exact c_not_le_of_lt hsq hp.1
      have hρHi : ρ ≤ R_out := (cReal_le_of_sq_le_sq hOut.1 (by rw [hρSq]; exact hp.2.1)).2
      let rMid := (R_in + R_out) / (2 : CReal)
      let zMid := (z0 + z1) / (2 : CReal)
      let target : Pt3 := (cx + (rMid / ρ) * dx, cy + (rMid / ρ) * dy, zMid)
      let D := distSq p target
      have hrm := c_mid_bounds hLt
      have hMidLo : R_in < rMid := hrm.1
      have hMidHi : rMid < R_out := hrm.2
      have hOpenAt : ∀ q : Pt3,
          R_in * R_in < (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) →
          (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) < R_out * R_out →
          z0 < q.2.2 → q.2.2 < z1 →
          Interior (fun w =>
            CylSolidSet3 cx cy R_out z0 z1 w ∧ ¬ CylSolidSet3 cx cy R_in z0 z1 w) q := by
        intro q hqIn hqOut hqz0 hqz1
        obtain ⟨r1, hr1, hb1⟩ := (cylSolidSet3_interior_eq hOut q).mpr ⟨hqOut, hqz0, hqz1⟩
        have hNotClIn : ¬ Closure (CylSolidSet3 cx cy R_in z0 z1) q := fun hcl =>
          c_not_le_of_lt hqIn (cylSolidSet3_isClosed3 hIn q hcl).1
        obtain ⟨r2, hr2, hb2⟩ : ∃ r2 : CReal, (0 : CReal) < r2 ∧
            ∀ w : Pt3, Ball q r2 w → ¬ CylSolidSet3 cx cy R_in z0 z1 w := by
          apply Classical.byContradiction; intro hno
          apply hNotClIn; intro ε hε
          apply Classical.byContradiction; intro hnone
          exact hno ⟨ε, hε, fun w hw hmw => hnone ⟨w, hw, hmw⟩⟩
        obtain ⟨δ, hδ, hd1, hd2⟩ := exists_min2_pos_cb hr1 hr2
        exact ⟨δ, hδ, fun w hw => ⟨hb1 w (cReal_ball_mono hδ.1 hd1 hw),
          hb2 w (cReal_ball_mono hδ.1 hd2 hw)⟩⟩
      by_cases hD0 : D = 0
      · have hpt : p = target := cReal_distSq_eq_zero_iff.mp hD0
        have htrSq : (target.1 - cx) * (target.1 - cx) + (target.2.1 - cy) * (target.2.1 - cy) =
            rMid * rMid := by
          dsimp only [target]
          rw [CReal.add_comm cx, c_add_sub_cancel, CReal.add_comm cy, c_add_sub_cancel]
          have hcan := cReal_div_cancel_right (a := rMid) hρPos.2.symm
          calc
            _ = (rMid / ρ) * (rMid / ρ) * (dx * dx + dy * dy) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = ((rMid / ρ) * ρ) * ((rMid / ρ) * ρ) := by rw [← hρSq]; ac_rfl
            _ = rMid * rMid := by rw [hcan]
        refine ⟨target, by rw [hpt]; exact cReal_ball_self hr,
          hOpenAt target (by rw [htrSq]; exact cReal_sq_lt_sq_of_nonneg hIn.1 hMidLo)
            (by rw [htrSq]; exact cReal_sq_lt_sq_of_nonneg (c_lt_tr hIn hMidLo).1 hMidHi)
            hzm.1 hzm.2⟩
      · have hDpos : (0 : CReal) < D := ⟨cReal_distSq_nonneg p target, fun h => hD0 h.symm⟩
        let t1 : CReal := (1 : CReal) / (2 : CReal)
        let t2 : CReal := (r * r) / ((2 : CReal) * D)
        have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos c_two_pos hDpos
        have ht1 : (0 : CReal) < t1 := cReal_half_pos cReal_zero_lt_one
        have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hr hr) h2D
        obtain ⟨t, htPos, htle1, htle2⟩ := exists_min2_pos_cb ht1 ht2
        have htLt1 : t < 1 := c_le_lt htle1 (c_half_lt cReal_zero_lt_one)
        let q : Pt3 := ((1 - t) * p.1 + t * target.1, (1 - t) * p.2.1 + t * target.2.1,
          (1 - t) * p.2.2 + t * zMid)
        let ρq := (1 - t) * ρ + t * rMid
        have h1tPos : (0 : CReal) < 1 - t := c_sub_pos htLt1
        have hρqLo : R_in < ρq := by
          dsimp only [ρq]
          have h := c_add_le_lt (CReal.mul_le_mul_of_nonneg_left hρLo h1tPos.1)
            (at_mul_lt_of_pos_left hMidLo htPos)
          rwa [c_lerp_const] at h
        have hρqHi : ρq < R_out := by
          dsimp only [ρq]
          have h := c_add_le_lt (CReal.mul_le_mul_of_nonneg_left hρHi h1tPos.1)
            (at_mul_lt_of_pos_left hMidHi htPos)
          rwa [c_lerp_const] at h
        have hqRadEq : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) = ρq * ρq := by
          dsimp only [q, target, ρq]
          have hcan := cReal_div_cancel_right (a := rMid) hρPos.2.symm
          have hlin : ∀ a c : CReal, (1 - t) * a + t * (c + rMid / ρ * (a - c)) - c =
              ((1 - t) + t * (rMid / ρ)) * (a - c) := fun a c => by
            have hstep : (1 - t) * a + t * c - c = (1 - t) * (a - c) := by
              rw [CReal.sub_mul (1 : CReal), CReal.one_mul, CReal.mul_sub (1 - t),
                CReal.sub_mul (1 : CReal), CReal.one_mul, CReal.sub_mul (1 : CReal), CReal.one_mul]
              simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
            calc (1 - t) * a + t * (c + rMid / ρ * (a - c)) - c
                = ((1 - t) * a + t * c - c) + t * (rMid / ρ) * (a - c) := by
                    rw [CReal.mul_add, CReal.mul_assoc t (rMid / ρ)]
                    simp only [CReal.sub_eq_add_neg]; ac_rfl
              _ = ((1 - t) + t * (rMid / ρ)) * (a - c) := by rw [hstep, ← CReal.add_mul]
          rw [hlin p.1 cx, hlin p.2.1 cy]
          change ((1 - t) + t * (rMid / ρ)) * dx * (((1 - t) + t * (rMid / ρ)) * dx) +
            ((1 - t) + t * (rMid / ρ)) * dy * (((1 - t) + t * (rMid / ρ)) * dy) = _
          calc
            ((1 - t) + t * (rMid / ρ)) * dx * (((1 - t) + t * (rMid / ρ)) * dx) +
                ((1 - t) + t * (rMid / ρ)) * dy * (((1 - t) + t * (rMid / ρ)) * dy)
                = ((1 - t) + t * (rMid / ρ)) * ((1 - t) + t * (rMid / ρ)) *
                    (dx * dx + dy * dy) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = (((1 - t) + t * (rMid / ρ)) * ρ) * (((1 - t) + t * (rMid / ρ)) * ρ) := by
                rw [← hρSq]; ac_rfl
            _ = ((1 - t) * ρ + t * rMid) * ((1 - t) * ρ + t * rMid) := by
                have hs : ((1 - t) + t * (rMid / ρ)) * ρ = (1 - t) * ρ + t * rMid := by
                  rw [CReal.add_mul, CReal.mul_assoc, hcan]
                rw [hs]
        have hqBall : Ball p r q := by
          unfold Ball
          rw [c_distSq_lerp p target t]
          have htSqLe : t * t ≤ t := by
            have h := CReal.mul_le_mul_of_nonneg_left htLt1.1 htPos.1; rwa [CReal.mul_one] at h
          have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans htSqLe htle2) hDpos.1
          rw [c_div_two_mul_eq hDpos] at h1
          exact c_le_lt h1 (c_half_lt (cReal_mul_pos hr hr))
        have hqz0 : z0 < q.2.2 := by
          dsimp only [q, zMid]
          have h := c_add_le_lt (CReal.mul_le_mul_of_nonneg_left hp.2.2.1 h1tPos.1)
            (at_mul_lt_of_pos_left hzm.1 htPos)
          rwa [c_lerp_const] at h
        have hqz1 : q.2.2 < z1 := by
          dsimp only [q, zMid]
          have h := c_add_le_lt (CReal.mul_le_mul_of_nonneg_left hp.2.2.2 h1tPos.1)
            (at_mul_lt_of_pos_left hzm.2 htPos)
          rwa [c_lerp_const] at h
        refine ⟨q, hqBall, hOpenAt q
          (by rw [hqRadEq]; exact cReal_sq_lt_sq_of_nonneg hIn.1 hρqLo)
          (by rw [hqRadEq]; exact cReal_sq_lt_sq_of_nonneg (c_lt_tr hIn hρqLo).1 hρqHi) hqz0 hqz1⟩
    · intro hcl
      have hOutMem : CylSolidSet3 cx cy R_out z0 z1 p :=
        cylSolidSet3_isClosed3 hOut p fun r hr => by
          obtain ⟨q, hq, ⟨δ, hδ, hball⟩⟩ := hcl r hr
          exact ⟨q, hq, (hball q (cReal_ball_self hδ)).1⟩
      refine ⟨?_, hOutMem.1, hOutMem.2.1, hOutMem.2.2⟩
      apply Classical.byContradiction; intro hlt
      have hInRad : (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) < R_in * R_in :=
        c_lt_of_not_le hlt
      obtain ⟨r1, hr1, hb1⟩ :=
        (cylSolidSet3_interior_eq hIn (p.1, p.2.1, (z0 + z1) / (2 : CReal))).mpr
        (by unfold CylSolidOpen; simp only; exact ⟨hInRad, hzm.1, hzm.2⟩)
      obtain ⟨q, hqBall, ⟨δ, hδ, hqDiff⟩⟩ := hcl r1 hr1
      have hqMem := hqDiff q (cReal_ball_self hδ)
      have hqIn2d : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) ≤ R_in * R_in := by
        have hqProjBall : Ball (p.1, p.2.1, (z0 + z1) / (2 : CReal)) r1
            (q.1, q.2.1, (z0 + z1) / (2 : CReal)) := by
          dsimp only [Ball, distSq] at hqBall ⊢
          rw [CReal.sub_self, CReal.mul_zero, CReal.add_zero]
          have h := CReal.add_le_add_left
            ((p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1))
            (CReal.sq_nonneg (p.2.2 - q.2.2))
          rw [CReal.add_zero] at h
          exact c_le_lt h hqBall
        exact (hb1 _ hqProjBall).1
      exact hqMem.2 ⟨hqIn2d, hqMem.1.2.1, hqMem.1.2.2⟩
  exact isRegularClosed_of_eq (setEq3_symm hEq) (isRegularClosed_regOp .diff _ _)

/-- Annular planar cap face (`R_in² ≤ (x - cx)² + (y - cy)² ≤ R_out²` at `z = zCap`)
on the bilinear chart `[cx - R_out, cx + R_out] × [cy - R_out, cy + R_out]`. -/
@[expose] public noncomputable def hollowPipeCapFace
    (cx cy R_in R_out zCap nrmZ : CReal) : TrimmedFaceRef :=
  { patch := rectPatch (cx - R_out, cy - R_out, zCap) (cx + R_out, cy - R_out, zCap)
               (cx - R_out, cy + R_out, zCap) (cx + R_out, cy + R_out, zCap)
    implEval := fun p => p.2.2 - zCap
    inUvDom := fun u v =>
      let x := (2 : CReal) * u - 1
      let y := (2 : CReal) * v - 1
      R_in * R_in ≤ R_out * R_out * (x * x + y * y) ∧ x * x + y * y ≤ 1
    outNormal := fun _ => (0, 0, nrmZ) }

/-- Inward-pointing bore lateral face (`R_in`, outward normal points radially toward axis). -/
@[expose] public noncomputable def hollowPipeInnerLatFace
    (cx cy R_in z0 z1 sx sy : CReal) : TrimmedFaceRef :=
  { patch := cylQuadPatch cx cy R_in z0 z1 sx sy
    implEval := fun p =>
      R_in * R_in - ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    inUvDom := fun _ _ => True
    outNormal := fun p => (cx - p.1, cy - p.2.1, 0) }

/-- All 10 trimmed faces of a genus-1 hollow pipe: 2 annular caps + 4 outer + 4 inner bore faces. -/
@[expose] public noncomputable def hollowPipeFaces
    (cx cy R_in R_out z0 z1 : CReal) : List TrimmedFaceRef :=
  [ hollowPipeCapFace cx cy R_in R_out z0 (-1)
  , hollowPipeCapFace cx cy R_in R_out z1 1
  , cylLatFace cx cy R_out z0 z1 1 1
  , cylLatFace cx cy R_out z0 z1 (-1) 1
  , cylLatFace cx cy R_out z0 z1 (-1) (-1)
  , cylLatFace cx cy R_out z0 z1 1 (-1)
  , hollowPipeInnerLatFace cx cy R_in z0 z1 1 1
  , hollowPipeInnerLatFace cx cy R_in z0 z1 (-1) 1
  , hollowPipeInnerLatFace cx cy R_in z0 z1 (-1) (-1)
  , hollowPipeInnerLatFace cx cy R_in z0 z1 1 (-1) ]

/-- Genuine 48-half-edge genus-1 hollow-pipe topology (`V=16, E=24, F=10, R=2, χ=0`):
* Face 0 (bottom annular cap): outer CW loop (HEs `0..3`) + inner CCW hole loop (HEs `4..7`)
* Face 1 (top annular cap): outer CCW loop (HEs `8..11`) + inner CW hole loop (HEs `12..15`)
* Faces `2..5` (outer lateral): HEs `16..31`
* Faces `6..9` (inner bore): HEs `32..47`. -/
@[expose] public def hollowPipeHalfEdges : List HalfEdgeRef :=
  (List.range 4).map (fun q =>
    let qn := (q + 1) % 4; let qp := (q + 3) % 4
    ⟨qn, q, qn, q, q, q, 0, 16 + 4 * q, qp, qn, false⟩) ++
  (List.range 4).map (fun q =>
    let qn := (q + 1) % 4; let qp := (q + 3) % 4
    ⟨8 + q, 8 + qn, 8 + q, 8 + qn, 12 + q, 12 + q, 0, 32 + 4 * q, 4 + qn, 4 + qp, false⟩) ++
  (List.range 4).map (fun q =>
    let qn := (q + 1) % 4; let qp := (q + 3) % 4
    ⟨4 + q, 4 + qn, 4 + q, 4 + qn, 4 + q, 4 + q, 1, 16 + 4 * q + 2, 8 + qn, 8 + qp, false⟩) ++
  (List.range 4).map (fun q =>
    let qn := (q + 1) % 4; let qp := (q + 3) % 4
    ⟨12 + qn, 12 + q, 12 + qn, 12 + q, 16 + q, 16 + q, 1, 32 + 4 * q + 2,
      12 + qp, 12 + qn, false⟩) ++
  (List.range 4).flatMap (fun q =>
    let qn := (q + 1) % 4; let qp := (q + 3) % 4; let b := 16 + 4 * q
    [ ⟨q, qn, q, qn, q, q, 2 + q, q, b + 1, b + 3, false⟩
    , ⟨qn, 4 + qn, qn, 4 + qn, 8 + qn, 8 + qn, 2 + q, 16 + 4 * qn + 3, b + 2, b, false⟩
    , ⟨4 + qn, 4 + q, 4 + qn, 4 + q, 4 + q, 4 + q, 2 + q, 8 + q, b + 3, b + 1, false⟩
    , ⟨4 + q, q, 4 + q, q, 8 + q, 8 + q, 2 + q, 16 + 4 * qp + 1, b, b + 2, false⟩ ]) ++
  (List.range 4).flatMap (fun q =>
    let qn := (q + 1) % 4; let qp := (q + 3) % 4; let b := 32 + 4 * q
    [ ⟨8 + qn, 8 + q, 8 + qn, 8 + q, 12 + q, 12 + q, 6 + q, 4 + q, b + 1, b + 3, false⟩
    , ⟨8 + q, 12 + q, 8 + q, 12 + q, 20 + q, 20 + q, 6 + q, 32 + 4 * qp + 3, b + 2, b, false⟩
    , ⟨12 + q, 12 + qn, 12 + q, 12 + qn, 16 + q, 16 + q, 6 + q, 12 + q, b + 3, b + 1, false⟩
    , ⟨12 + qn, 8 + qn, 12 + qn, 8 + qn, 20 + qn, 20 + qn, 6 + q,
        32 + 4 * qn + 1, b, b + 2, false⟩ ])

private theorem hollowPipeCheck_eq_true :
    polarSheetTopoCheck hollowPipeHalfEdges 16 24 10 = true := by decide

/-- Genus-1 watertight 10-face hollow-pipe sheet (`V=16, E=24, F=10, R=2, χ=0`). -/
@[expose] public noncomputable def hollowPipeSheet
    (cx cy R_in R_out z0 z1 : CReal) : SheetRef :=
  { numTopoVerts := 16
    numTopoEdges := 24
    numInnerRings := 2
    halfEdges := hollowPipeHalfEdges
    faces := hollowPipeFaces cx cy R_in R_out z0 z1 }

/-- All 16 canonical 3D vertices of the genus-1 hollow pipe matching `hollowPipeHalfEdges`. -/
@[expose] public noncomputable def hollowPipeVerts
    (cx cy R_in R_out z0 z1 : CReal) : List Pt3 :=
  cylVerts cx cy R_out z0 z1 ++ cylVerts cx cy R_in z0 z1

/-- Complete genus-1 10-face hollow-pipe `BRepRef`. -/
@[expose] public noncomputable def hollowPipeBRepRef
    (cx cy R_in R_out z0 z1 : CReal) : BRepRef :=
  { geomVerts := hollowPipeVerts cx cy R_in R_out z0 z1
    sheets := [hollowPipeSheet cx cy R_in R_out z0 z1] }

/-- **Hollow Pipe Genus-1 Watertightness (`WatertightSheets` with `eulerChar = 0`)!** -/
public theorem hollowPipeBRepRef_watertight (cx cy R_in R_out z0 z1 : CReal) :
    WatertightSheets (hollowPipeBRepRef cx cy R_in R_out z0 z1) ∧
    (hollowPipeSheet cx cy R_in R_out z0 z1).eulerChar = 0 := by
  have hflen : (hollowPipeSheet cx cy R_in R_out z0 z1).faces.length = 10 := rfl
  have heul : (hollowPipeSheet cx cy R_in R_out z0 z1).eulerChar = 0 := by
    unfold SheetRef.eulerChar; rw [hflen]; rfl
  refine ⟨fun s hs => ?_, heul⟩
  simp only [hollowPipeBRepRef, List.mem_singleton] at hs; subst hs
  apply sheetIsWatertight_of_polarCheck
  · change 0 < hollowPipeHalfEdges.length; decide
  · change hollowPipeHalfEdges.length ≤ 0x1FFFFFFF; decide
  · change 0 < 16; decide
  · change 0 < 24; decide
  · rw [hflen]; decide
  · change (hollowPipeHalfEdges.filter fun h => !h.isPoleEdge).length = 2 * 24; decide
  · rw [hflen]; exact hollowPipeCheck_eq_true
  · rw [heul]; decide
  · rw [heul]; decide

/-- **Flagship Cylinder Corollary 2 (Coaxial Intersecting/Nested Cylinder Dual-Partition —
Hollow Pipe `.diff` / `.inter` / `.union`):** discharges
`MasterSoundness.brep_full_dual_partition_cert_sound_set3` with the exact per-op watertight
output `B_C` (`BA` for `.union`, `BB` for `.inter`, genus-1 10-face `hollowPipeBRepRef` for
`.diff`), full 14-subface dual partition yielding exact closed face counts (`8` / `6` / `10`),
true 2-loop annular `faceNestingValid_curved_annulus` (`faceHeCnt = 8`) + `StereoAnnulusNoCross`,
and `RaySamplesCoverSolids` over all 3 curved cells! -/
public theorem cyl_coaxial_nested_dual_partition_sound_set3 (op : BoolOp)
    {cx cy R_in R_out z0 z1 : CReal}
    (hIn : (0 : CReal) < R_in) (hLt : R_in < R_out) (hz : z0 < z1) :
    let SA := CylSolidSet3 cx cy R_out z0 z1
    let SB := CylSolidSet3 cx cy R_in z0 z1
    let BA := cylBRepRef cx cy R_out z0 z1
    let BB := cylBRepRef cx cy R_in z0 z1
    let BC : BRepRef := match op with
      | .union => BA
      | .inter => BB
      | .diff  => hollowPipeBRepRef cx cy R_in R_out z0 z1
    let SC : Set3 := match op with
      | .union => SA
      | .inter => SB
      | .diff  => HollowPipeSet3 cx cy R_in R_out z0 z1
    let uvSpecs : List CertifiedUvFaceSpec :=
      [ mkCurvedAnnulusUvFaceSpec 0 0 0 (by decide) (by decide) hIn hLt
      , mkCurvedAnnulusUvFaceSpec 0 1 0 (by decide) (by decide) hIn hLt
      , mkCurvedCircleUvFaceSpec  0 0 2 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  0 1 2 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  0 2 0 (by decide) (by decide)
          (⟨CReal.le_trans hIn.1 hLt.1, fun h => hIn.2 (CReal.le_antisymm hIn.1 (h ▸ hLt.1))⟩)
      , mkCurvedCircleUvFaceSpec  0 3 0 (by decide) (by decide)
          (⟨CReal.le_trans hIn.1 hLt.1, fun h => hIn.2 (CReal.le_antisymm hIn.1 (h ▸ hLt.1))⟩)
      , mkCurvedCircleUvFaceSpec  0 4 0 (by decide) (by decide)
          (⟨CReal.le_trans hIn.1 hLt.1, fun h => hIn.2 (CReal.le_antisymm hIn.1 (h ▸ hLt.1))⟩)
      , mkCurvedCircleUvFaceSpec  0 5 0 (by decide) (by decide)
          (⟨CReal.le_trans hIn.1 hLt.1, fun h => hIn.2 (CReal.le_antisymm hIn.1 (h ▸ hLt.1))⟩)
      , mkCurvedCircleUvFaceSpec  1 0 2 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  1 1 2 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  1 2 1 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  1 3 1 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  1 4 1 (by decide) (by decide) hIn
      , mkCurvedCircleUvFaceSpec  1 5 1 (by decide) (by decide) hIn ]
    let fmap := buildFaceMapEntries op uvSpecs
    let keptCnt := match op with | .union => 8 | .inter => 6 | .diff => 10
    WatertightSheets BC ∧
    SetEq3 SC (RegOp op SA SB) ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    UvFaceCoverCertOk op fmap keptCnt := by
  intro SA SB BA BB BC SC uvSpecs fmap keptCnt
  have hOut : (0 : CReal) < R_out := c_lt_tr hIn hLt
  have hRegA := cylSolidSet3_isRegularClosed (cx := cx) (cy := cy) hOut hz
  have hRegB := cylSolidSet3_isRegularClosed (cx := cx) (cy := cy) hIn hz
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact hRegA
    · exact hRegB
    · exact hollowPipeSet3_isRegularClosed hIn hLt hz
  have hWaterC : WatertightSheets BC := by
    cases op
    · exact cylBRepRef_watertight _ _ _ _ _
    · exact cylBRepRef_watertight _ _ _ _ _
    · exact (hollowPipeBRepRef_watertight _ _ _ _ _ _).1
  have hKeptEq : (uvSpecs.filter fun s => faceKeptBool op s.originShell s.inOther).length =
      keptCnt := by
    cases op <;> simp [uvSpecs, keptCnt, mkCurvedAnnulusUvFaceSpec, mkCurvedCircleUvFaceSpec,
      faceKeptBool]
  have hUvOk : UvFaceCoverCertOk op fmap keptCnt := by
    rw [← hKeptEq]
    apply uvFaceCoverCertOk_buildFaceMapEntries
    · simp [uvSpecs]
    · intro _
      exact ⟨mkCurvedAnnulusUvFaceSpec 0 0 0 (by decide) (by decide) hIn hLt,
        by simp [uvSpecs], by simp [mkCurvedAnnulusUvFaceSpec, faceKeptBool]⟩
  have hSub : ∀ p, SB p → SA p := fun p hp =>
    ⟨CReal.le_trans hp.1 (cReal_sq_le_sq_of_nonneg hIn.1 hLt.1), hp.2.1, hp.2.2⟩
  have hCover : RaySamplesCoverSolids SA SB SC
      (fun p => GeomBoundary BA p ∨ GeomBoundary BB p)
      (canonicalRaySamples op) := by
    apply raySamplesCoverSolids_of_realized_table
    rintro a b c ⟨p, hnp, ha, hb, hc⟩
    have hnbB : ¬ CylSolidBnd cx cy R_in z0 z1 p := fun h =>
      hnp (Or.inr ((cylBRepRef_geomBoundary_eq hIn hz p).mpr
        ((cylSolidSet3_boundary_eq hIn hz p).mpr h)))
    have hnbA : ¬ CylSolidBnd cx cy R_out z0 z1 p := fun h =>
      hnp (Or.inl ((cylBRepRef_geomBoundary_eq hOut hz p).mpr
        ((cylSolidSet3_boundary_eq hOut hz p).mpr h)))
    have hcEq : c = regOpBitBool (boolOpCode op) a b := by
      have hSubP := hSub p
      cases op
      · by_cases hA : SA p <;> by_cases hB : SB p
        · have ha' := ha.mpr hA; have hb' := hb.mpr hB; have hc' := hc.mpr hA
          rw [ha', hb', hc']; rfl
        · have ha' := ha.mpr hA; have hb' := Bool.eq_false_iff.mpr (fun h => hB (hb.mp h))
          have hc' := hc.mpr hA; rw [ha', hb', hc']; rfl
        · exact False.elim (hA (hSubP hB))
        · have ha' := Bool.eq_false_iff.mpr (fun h => hA (ha.mp h))
          have hb' := Bool.eq_false_iff.mpr (fun h => hB (hb.mp h))
          have hc' := Bool.eq_false_iff.mpr (fun h => hA (hc.mp h))
          rw [ha', hb', hc']; rfl
      · by_cases hA : SA p <;> by_cases hB : SB p
        · have ha' := ha.mpr hA; have hb' := hb.mpr hB; have hc' := hc.mpr hB
          rw [ha', hb', hc']; rfl
        · have ha' := ha.mpr hA; have hb' := Bool.eq_false_iff.mpr (fun h => hB (hb.mp h))
          have hc' := Bool.eq_false_iff.mpr (fun h => hB (hc.mp h))
          rw [ha', hb', hc']; rfl
        · exact False.elim (hA (hSubP hB))
        · have ha' := Bool.eq_false_iff.mpr (fun h => hA (ha.mp h))
          have hb' := Bool.eq_false_iff.mpr (fun h => hB (hb.mp h))
          have hc' := Bool.eq_false_iff.mpr (fun h => hB (hc.mp h))
          rw [ha', hb', hc']; rfl
      · cases a <;> cases b <;> cases c <;> simp [SC, boolOpCode, regOpBitBool] at ha hb hc ⊢
        · exact absurd ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩ ha
        · exact absurd (hSubP hb) ha
        · have hRge : R_in * R_in ≤ (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) := by
            apply Classical.byContradiction; intro hlt
            exact hb ⟨(c_lt_of_not_le hlt).1, ha.2.1, ha.2.2⟩
          exact absurd ⟨hRge, ha.1, ha.2.1, ha.2.2⟩ hc
        · have hRadEq : (p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy) = R_in * R_in :=
            CReal.le_antisymm hb.1 hc.1
          exact hnbB (Or.inl ⟨hRadEq, hb.2.1, hb.2.2⟩)
    subst hcEq
    cases a <;> cases b
    · exact ⟨mkRaySample false false (regOpBitBool (boolOpCode op) false false) 0,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 0⟩
    · exact ⟨mkRaySample false true (regOpBitBool (boolOpCode op) false true) 2,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 2⟩
    · exact ⟨mkRaySample true false (regOpBitBool (boolOpCode op) true false) 1,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 1⟩
    · exact ⟨mkRaySample true true (regOpBitBool (boolOpCode op) true true) 3,
        by simp [canonicalRaySamples], mkRaySample_bits _ _ _ 3⟩
  obtain ⟨hW, hEq, _, _, hLoops, _, _⟩ := brep_full_dual_partition_cert_sound_set3
    (B_A := BA) (B_B := BB) (B_C := BC) (l3Disj := []) (l3Coinc := [])
    hRegA hRegB hRegC
    (cylBRepRef_geomBoundary_eq hOut hz) (cylBRepRef_geomBoundary_eq hIn hz)
    hWaterC hUvOk (raySamplesCertOk_canonical op) hCover
  exact ⟨hW, hEq, hLoops, hUvOk⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 CylSolidSet3
#assert_std3 CylSolidOpen
#assert_std3 CylSolidBnd
#assert_std3 cylBox3Rat
#assert_std3 cylQuadPatch
#assert_std3 cylCapFace
#assert_std3 cylLatFace
#assert_std3 cylFaces
#assert_std3 cylSheet
#assert_std3 cylVerts
#assert_std3 cylBRepRef
#assert_std3 cylBRepRef_watertight
#assert_std3 cylSolidSet3_isClosed3
#assert_std3 cylSolidSet3_interior_eq
#assert_std3 cylSolidSet3_isRegularClosed
#assert_std3 cylSolidSet3_boundary_eq
#assert_std3 cylBRepRef_geomBoundary_eq
#assert_std3 cylBRepRef_ctrlInBox
#assert_std3 cylSolidSet3_sub_box
#assert_std3 cylFaceBvhTree
#assert_std3 cylFaceBvhTree_sound
#assert_std3 cyl_ray_crossing_parity
#assert_std3 cyl_disjoint_master_sound_set3
#assert_std3 HollowPipeSet3
#assert_std3 hollowPipeSet3_isRegularClosed
#assert_std3 hollowPipeCapFace
#assert_std3 hollowPipeInnerLatFace
#assert_std3 hollowPipeFaces
#assert_std3 hollowPipeHalfEdges
#assert_std3 hollowPipeSheet
#assert_std3 hollowPipeVerts
#assert_std3 hollowPipeBRepRef
#assert_std3 hollowPipeBRepRef_watertight
#assert_std3 cyl_coaxial_nested_dual_partition_sound_set3

end LeanQbe.T.Examples.BRep.Proofs
