/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeStereo
public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeCyl
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Curved Witness-Bridge Discharges: Cylinder (Re-exported) & 8-Octant Polar Sphere
  (`BRep/Proofs/CurvedBridgeCylSphere.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) production module
publicly re-exporting `CurvedBridgeStereo` + `CurvedBridgeCyl` and discharging
`RaySamplesCoverSolids`, `hBvhModels`, `uv_loops_ok`, 32-half-edge polar `WatertightSheets`
(`V=6, E=12, F=8, χ=2`), stereographic octant pullback, and implicit-equation equivalence
(`GeomBoundary sphereBRepRef = Boundary SphereSolidSet3`) for exact 8-octant spheres.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit (at_mul_lt_of_pos_right)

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

private theorem c_neg_nonpos {a : CReal} (h : 0 ≤ a) : -a ≤ (0 : CReal) := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_mul_neg (a b : CReal) : (-a) * (-b) = a * b := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

private theorem c_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]

private theorem c_sub_add_left (a b : CReal) : a - (a + b) = -b := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]

private theorem c_sub_sq_symm (a b : CReal) : (a - b) * (a - b) = (b - a) * (b - a) := by
  have h : a - b = -(b - a) := by
    rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm]
  rw [h, c_neg_mul_neg]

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
  rw [c_two_eq, CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.add_mul, CReal.one_mul]; ac_rfl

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

private theorem c_sum2_eq_zero {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := CReal.le_antisymm
    (by have := CReal.add_le_add_left a hb; rwa [CReal.add_zero, h] at this) ha
  rw [ha0, CReal.zero_add] at h; exact ⟨ha0, h⟩

private theorem c_sum3_eq_zero {a b c : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b)
    (hc : (0 : CReal) ≤ c) (h : a + b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ⟨hab, hc0⟩ := c_sum2_eq_zero (CReal.add_nonneg ha hb) hc h
  have ⟨ha0, hb0⟩ := c_sum2_eq_zero ha hb hab
  exact ⟨ha0, hb0, hc0⟩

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

private theorem c_lagrange_3d (ux uy uz vx vy vz : CReal) :
    (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
      (ux * ux + uy * uy + uz * uz) * (vx * vx + vy * vy + vz * vz) := by
  have hnn : (0 : CReal) ≤
      (ux * vy - uy * vx) * (ux * vy - uy * vx) +
      (uy * vz - uz * vy) * (uy * vz - uz * vy) +
      (uz * vx - ux * vz) * (uz * vx - ux * vz) :=
    CReal.add_nonneg (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _)) (CReal.sq_nonneg _)
  have hid :
      (ux * ux + uy * uy + uz * uz) * (vx * vx + vy * vy + vz * vz) -
        (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) =
      (ux * vy - uy * vx) * (ux * vy - uy * vx) +
      (uy * vz - uz * vy) * (uy * vz - uz * vy) +
      (uz * vx - ux * vz) * (uz * vx - ux * vz) := by
    have hsq3 : ∀ a b c : CReal, (a + b + c) * (a + b + c) =
        a * a + b * b + c * c + (a * b + a * b) + (b * c + b * c) + (c * a + c * a) :=
      fun a b c => by simp only [CReal.add_mul, CReal.mul_add]; ac_rfl
    have hsqd : ∀ a b : CReal, (a - b) * (a - b) = a * a + b * b + -(a * b) + -(a * b) :=
      fun a b => by
        rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub]
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
    rw [hsq3, hsqd, hsqd, hsqd]
    have h1 : ux * vx * (ux * vx) = ux * ux * (vx * vx) := by ac_rfl
    have h2 : uy * vy * (uy * vy) = uy * uy * (vy * vy) := by ac_rfl
    have h3 : uz * vz * (uz * vz) = uz * uz * (vz * vz) := by ac_rfl
    have h4 : ux * vy * (ux * vy) = ux * ux * (vy * vy) := by ac_rfl
    have h5 : uy * vx * (uy * vx) = uy * uy * (vx * vx) := by ac_rfl
    have h6 : uy * vz * (uy * vz) = uy * uy * (vz * vz) := by ac_rfl
    have h7 : uz * vy * (uz * vy) = uz * uz * (vy * vy) := by ac_rfl
    have h8 : uz * vx * (uz * vx) = uz * uz * (vx * vx) := by ac_rfl
    have h9 : ux * vz * (ux * vz) = ux * ux * (vz * vz) := by ac_rfl
    have hc1 : ux * vy * (uy * vx) = ux * vx * (uy * vy) := by ac_rfl
    have hc2 : uy * vz * (uz * vy) = uy * vy * (uz * vz) := by ac_rfl
    have hc3 : uz * vx * (ux * vz) = uz * vz * (ux * vx) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hc1, hc2, hc3]
    simp only [CReal.add_mul, CReal.mul_add, CReal.sub_eq_add_neg, CReal.neg_add]
    calc _ = (ux * ux * (vx * vx) + -(ux * ux * (vx * vx))) +
          (uy * uy * (vy * vy) + -(uy * uy * (vy * vy))) +
          (uz * uz * (vz * vz) + -(uz * uz * (vz * vz))) +
          (ux * ux * (vy * vy) + uy * uy * (vx * vx) + -(ux * vx * (uy * vy)) +
            -(ux * vx * (uy * vy)) +
            (uy * uy * (vz * vz) + uz * uz * (vy * vy) + -(uy * vy * (uz * vz)) +
              -(uy * vy * (uz * vz))) +
            (uz * uz * (vx * vx) + ux * ux * (vz * vz) + -(uz * vz * (ux * vx)) +
              -(uz * vz * (ux * vx)))) := by ac_rfl
      _ = _ := by
          rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.add_neg_cancel,
            CReal.zero_add, CReal.zero_add, CReal.zero_add]
  exact CReal.sub_nonneg_iff.mp (hid ▸ hnn)

private theorem c_norm3d_split (ux uy uz vx vy vz : CReal) :
    (ux + vx) * (ux + vx) + (uy + vy) * (uy + vy) + (uz + vz) * (uz + vz) =
      (ux * ux + uy * uy + uz * uz) + (2 : CReal) * (ux * vx + uy * vy + uz * vz) +
      (vx * vx + vy * vy + vz * vz) := by
  rw [c_sq_add_expand ux vx, c_sq_add_expand uy vy, c_sq_add_expand uz vz,
    CReal.mul_add, CReal.mul_add]
  ac_rfl

private theorem c_distSq_push_self (c p : Pt3) (s : CReal) :
    distSq p (p.1 + s * (p.1 - c.1), p.2.1 + s * (p.2.1 - c.2.1), p.2.2 + s * (p.2.2 - c.2.2)) =
      (s * s) * distSq c p := by
  dsimp only [distSq]
  rw [c_sub_add_left, c_sub_add_left, c_sub_add_left,
    c_neg_mul_neg, c_neg_mul_neg, c_neg_mul_neg,
    c_sub_sq_symm c.1 p.1, c_sub_sq_symm c.2.1 p.2.1, c_sub_sq_symm c.2.2 p.2.2]
  simp only [CReal.mul_add]; ac_rfl

private theorem c_distSq_push_center (c p : Pt3) (s : CReal) :
    distSq c (p.1 + s * (p.1 - c.1), p.2.1 + s * (p.2.1 - c.2.1), p.2.2 + s * (p.2.2 - c.2.2)) =
      ((1 : CReal) + s) * ((1 : CReal) + s) * distSq c p := by
  dsimp only [distSq]
  have h1 : ∀ a b : CReal, a - (b + s * (b - a)) = ((1 : CReal) + s) * (a - b) := fun a b => by
    rw [CReal.add_mul, CReal.one_mul, CReal.mul_sub, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
  rw [h1 c.1 p.1, h1 c.2.1 p.2.1, h1 c.2.2 p.2.2]
  rw [CReal.mul_add (((1 : CReal) + s) * ((1 : CReal) + s)),
    CReal.mul_add (((1 : CReal) + s) * ((1 : CReal) + s))]
  ac_rfl

private theorem c_distSq_lerp_center (c p : Pt3) (t : CReal) :
    distSq c ((1 - t) * p.1 + t * c.1, (1 - t) * p.2.1 + t * c.2.1, (1 - t) * p.2.2 + t * c.2.2) =
      ((1 - t) * (1 - t)) * distSq c p := by
  dsimp only [distSq]
  have h1 : ∀ a b : CReal, a - ((1 - t) * b + t * a) = (1 - t) * (a - b) := fun a b => by
    rw [CReal.mul_sub (1 - t), CReal.sub_mul 1 t a, CReal.one_mul, CReal.sub_mul 1 t b,
      CReal.one_mul]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
  rw [h1 c.1 p.1, h1 c.2.1 p.2.1, h1 c.2.2 p.2.2]
  simp only [CReal.mul_add]; ac_rfl

private theorem c_distSq_lerp_self (p c : Pt3) (t : CReal) :
    distSq p ((1 - t) * p.1 + t * c.1, (1 - t) * p.2.1 + t * c.2.1, (1 - t) * p.2.2 + t * c.2.2) =
      (t * t) * distSq p c := by
  dsimp only [distSq]
  have h1 : ∀ a b : CReal, a - ((1 - t) * a + t * b) = t * (a - b) := fun a b => by
    rw [CReal.sub_mul 1 t a, CReal.one_mul, CReal.mul_sub]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    calc a + (-a + t * a + -(t * b)) = (a + -a) + (t * a + -(t * b)) := by ac_rfl
      _ = t * a + -(t * b) := by rw [CReal.add_neg_cancel, CReal.zero_add]
  rw [h1 p.1 c.1, h1 p.2.1 c.2.1, h1 p.2.2 c.2.2]
  simp only [CReal.mul_add]; ac_rfl

/-! ## 4. Exact Sphere (`(x - cx)² + (y - cy)² + (z - cz)² ≤ R²`) -/

/-- Closed Euclidean ball centered at `(cx, cy, cz)` of radius `R` in `ℝ³`. -/
@[expose] public def SphereSolidSet3 (cx cy cz R : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p ≤ R * R

/-- Open Euclidean ball interior predicate. -/
@[expose] public def SphereSolidOpen (cx cy cz R : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p < R * R

/-- Exact spherical boundary surface `distSq (cx, cy, cz) p = R²`. -/
@[expose] public def SphereSolidBnd (cx cy cz R : CReal) : Set3 :=
  fun p => distSq (cx, cy, cz) p = R * R

/-- Tight enclosing rational AABB `[cx-R, cx+R] × [cy-R, cy+R] × [cz-R, cz+R]`. -/
@[expose] public noncomputable def sphereBox3Rat (cx cy cz R : Rat) : Box3Rat :=
  { xmin := cx - R, xmax := cx + R
    ymin := cy - R, ymax := cy + R
    zmin := cz - R, zmax := cz + R }

/-- Pure-`ℚ` stereographic `(1, 1, 2) × (1, 1, 2)` bidegree-`(2, 2)` octant rational Bézier patch
on the sphere of radius `R` (zero `√2`, weights `∈ {1, 2, 4} > 0`!). -/
@[expose] public noncomputable def sphereOctantPatch
    (cx cy cz R sx sy sz : CReal) : RatBezierPatch :=
  { degU := 2
    degV := 2
    ctrl := fun i j =>
      { x := cx + sx * R * stereoCx i * stereoCx j
        y := cy + sy * R * stereoSy i * stereoCx j
        z := cz + sz * R * stereoSy j
        w := stereoW i * stereoW j } }

/-- Exact algebraic evaluation of `sphereOctantPatch` over `CReal`! -/
public theorem sphereOctantPatch_eval (cx cy cz R sx sy sz u v : CReal) :
    (sphereOctantPatch cx cy cz R sx sy sz).eval u v =
      (cx + sx * R * stereoCos u * stereoCos v,
       cy + sy * R * stereoSin u * stereoCos v,
       cz + sz * R * stereoSin v) := by
  have hWu := stereo_den_pos u
  have hWv := stereo_den_pos v
  have hWuv : (0 : CReal) < ((1 : CReal) + u * u) * ((1 : CReal) + v * v) := cReal_mul_pos hWu hWv
  have hcanU : ((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹ = 1 :=
    CReal.mul_inv_cancel hWu.2.symm
  have hcanV : ((1 : CReal) + v * v) * ((1 : CReal) + v * v)⁻¹ = 1 :=
    CReal.mul_inv_cancel hWv.2.symm
  have hcanUV : (((1 : CReal) + u * u) * ((1 : CReal) + v * v)) *
      (((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ = 1 :=
    CReal.mul_inv_cancel hWuv.2.symm
  have hinvProd : (((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ =
      ((1 : CReal) + u * u)⁻¹ * ((1 : CReal) + v * v)⁻¹ := by
    have hmul : (((1 : CReal) + u * u) * ((1 : CReal) + v * v)) *
        ((((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ -
          ((1 : CReal) + u * u)⁻¹ * ((1 : CReal) + v * v)⁻¹) = 0 := by
      calc
        _ = (((1 : CReal) + u * u) * ((1 : CReal) + v * v)) *
              (((1 : CReal) + u * u) * ((1 : CReal) + v * v))⁻¹ -
            (((1 : CReal) + u * u) * ((1 : CReal) + u * u)⁻¹) *
              (((1 : CReal) + v * v) * ((1 : CReal) + v * v)⁻¹) := by
              rw [CReal.mul_sub]; congr 1; ac_rfl
        _ = 0 := by rw [hcanUV, hcanU, hcanV, CReal.one_mul, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
    · exact absurd h0 hWuv.2.symm
    · exact CReal.sub_eq_zero_iff.mp h0
  simp only [RatBezierPatch.eval, RatBezierPatch.evalDen, RatBezierPatch.evalNumX,
    RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, sphereOctantPatch,
    stereoW, stereoCx, stereoSy, Nat.zero_add, show (1 + 1 : Nat) = 2 from rfl,
    bernstein_2_0_cb, bernstein_2_1_cb, bernstein_2_2_cb]
  have hden :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) +
          u * u * (2 * v * (1 - v)) * (2 * 1) +
          u * u * (v * v) * (2 * 2)) =
      (1 + u * u) * (1 + v * v) := by
    rw [← c_stereo_wsum u, ← c_stereo_wsum v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_add, CReal.add_mul]; ac_rfl
  rw [hden]
  have hnx :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cx + sx * R * 1 * 0)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * R * 1 * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cx + sx * R * 1 * 0)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cx + sx * R * 0 * 1) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cx + sx * R * 0 * 1) +
          u * u * (v * v) * (2 * 2) * (cx + sx * R * 0 * 0)) =
      cx * ((1 + u * u) * (1 + v * v)) + sx * R * (1 - u * u) * (1 - v * v) := by
    conv => rhs; rw [← c_stereo_wsum u, ← c_stereo_wsum v, ← c_stereo_cos_w u, ← c_stereo_cos_w v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_zero, CReal.add_zero,
      CReal.mul_add, CReal.add_mul]; ac_rfl
  have hny :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * R * 0 * 1) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * R * 0 * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cy + sy * R * 0 * 0)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * R * 1 * 1) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * R * 1 * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cy + sy * R * 1 * 0)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cy + sy * R * 1 * 1) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cy + sy * R * 1 * 1) +
          u * u * (v * v) * (2 * 2) * (cy + sy * R * 1 * 0)) =
      cy * ((1 + u * u) * (1 + v * v)) + sy * R * ((2 : CReal) * u) * (1 - v * v) := by
    conv => rhs; rw [← c_stereo_sin_w u, ← c_stereo_wsum u, ← c_stereo_wsum v, ← c_stereo_cos_w v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_zero, CReal.add_zero,
      CReal.mul_add, CReal.add_mul]; ac_rfl
  have hnz :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * R * 0) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * R * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cz + sz * R * 1)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * R * 0) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * R * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cz + sz * R * 1)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cz + sz * R * 0) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cz + sz * R * 1) +
          u * u * (v * v) * (2 * 2) * (cz + sz * R * 1)) =
      cz * ((1 + u * u) * (1 + v * v)) + sz * R * (1 + u * u) * ((2 : CReal) * v) := by
    conv => rhs; rw [← c_stereo_sin_w v, ← c_stereo_wsum u, ← c_stereo_wsum v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_zero, CReal.add_zero,
      CReal.mul_add, CReal.add_mul]; ac_rfl
  rw [hnx, hny, hnz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      hinvProd]
    calc
      (cx * ((1 + u * u) * (1 + v * v)) + sx * R * (1 - u * u) * (1 - v * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cx * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sx * R * ((1 - u * u) * (1 + u * u)⁻¹) * ((1 - v * v) * (1 + v * v)⁻¹) := by
              rw [CReal.add_mul]; congr 1 <;> ac_rfl
      _ = cx + sx * R * ((1 - u * u) * (1 + u * u)⁻¹) * ((1 - v * v) * (1 + v * v)⁻¹) := by
            rw [hcanU, hcanV, CReal.mul_one, CReal.mul_one]
  · simp only [stereoSin, stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      CReal.div_eq_mul_inv, hinvProd]
    calc
      (cy * ((1 + u * u) * (1 + v * v)) + sy * R * ((2 : CReal) * u) * (1 - v * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cy * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sy * R * (((2 : CReal) * u) * (1 + u * u)⁻¹) *
                ((1 - v * v) * (1 + v * v)⁻¹) := by
              rw [CReal.add_mul]; congr 1 <;> ac_rfl
      _ = cy + sy * R * (((2 : CReal) * u) * (1 + u * u)⁻¹) *
            ((1 - v * v) * (1 + v * v)⁻¹) := by rw [hcanU, hcanV, CReal.mul_one, CReal.mul_one]
  · simp only [stereoSin]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, hinvProd]
    calc
      (cz * ((1 + u * u) * (1 + v * v)) + sz * R * (1 + u * u) * ((2 : CReal) * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cz * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sz * R * ((1 + u * u) * (1 + u * u)⁻¹) * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by
            rw [CReal.add_mul]; congr 1 <;> ac_rfl
      _ = cz + sz * R * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by
            rw [hcanU, hcanV, CReal.mul_one, CReal.mul_one, CReal.mul_one]

/-- Every stereographic `(2, 2)` octant patch lies identically on `distSq (cx, cy, cz) p = R²`! -/
public theorem sphereOctantPatch_on_sphere {cx cy cz R sx sy sz : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1) (u v : CReal) :
    distSq (cx, cy, cz) ((sphereOctantPatch cx cy cz R sx sy sz).eval u v) = R * R := by
  rw [sphereOctantPatch_eval]
  dsimp only [distSq]
  have hx2 : sx * sx = 1 := by
    rcases hsx with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hy2 : sy * sy = 1 := by
    rcases hsy with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hz2 : sz * sz = 1 := by
    rcases hsz with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hu := stereo_unit_circle u
  have hv := stereo_unit_circle v
  rw [c_sub_add_left, c_sub_add_left, c_sub_add_left,
    c_neg_mul_neg, c_neg_mul_neg, c_neg_mul_neg]
  calc
    sx * R * stereoCos u * stereoCos v * (sx * R * stereoCos u * stereoCos v) +
      sy * R * stereoSin u * stereoCos v * (sy * R * stereoSin u * stereoCos v) +
      sz * R * stereoSin v * (sz * R * stereoSin v)
        = (R * R) * (((sx * sx) * (stereoCos u * stereoCos u) +
            (sy * sy) * (stereoSin u * stereoSin u)) * (stereoCos v * stereoCos v) +
            (sz * sz) * (stereoSin v * stereoSin v)) := by
            simp only [CReal.mul_add, CReal.add_mul]; ac_rfl
    _ = (R * R) * ((stereoCos u * stereoCos u + stereoSin u * stereoSin u) *
          (stereoCos v * stereoCos v) + stereoSin v * stereoSin v) := by
          rw [hx2, hy2, hz2, CReal.one_mul, CReal.one_mul, CReal.one_mul]
    _ = (R * R) * (stereoCos v * stereoCos v + stereoSin v * stereoSin v) := by
          rw [hu, CReal.one_mul]
    _ = R * R := by rw [hv, CReal.mul_one]

/-- One trimmed octant face of a sphere. -/
@[expose] public noncomputable def sphereOctantFace
    (cx cy cz R sx sy sz : CReal) : TrimmedFaceRef :=
  { patch := sphereOctantPatch cx cy cz R sx sy sz
    implEval := fun p => distSq (cx, cy, cz) p - R * R
    inUvDom := fun _ _ => True
    outNormal := fun p => (p.1 - cx, p.2.1 - cy, p.2.2 - cz) }

/-- All 8 stereographic `(2, 2)` octant faces of a sphere. -/
@[expose] public noncomputable def sphereFaces (cx cy cz R : CReal) : List TrimmedFaceRef :=
  [ sphereOctantFace cx cy cz R 1 1 1
  , sphereOctantFace cx cy cz R (-1) 1 1
  , sphereOctantFace cx cy cz R (-1) (-1) 1
  , sphereOctantFace cx cy cz R 1 (-1) 1
  , sphereOctantFace cx cy cz R 1 1 (-1)
  , sphereOctantFace cx cy cz R (-1) 1 (-1)
  , sphereOctantFace cx cy cz R (-1) (-1) (-1)
  , sphereOctantFace cx cy cz R 1 (-1) (-1) ]

/-- Genuine 32-half-edge polar octahedron topology for an 8-octant stereographic sphere:
`V = 6` (4 equator + N/S poles), `E = 12` non-pole arcs, `F = 8` octants, `8` `isPoleEdge = true`
polar edges (one at each octant's `v = 1` pole collapse), `24 = 2*E` non-pole HEs, `χ = 2`! -/
@[expose] public def spherePolarHalfEdges : List HalfEdgeRef :=
  (List.range 4).flatMap (fun q =>
    let qn := (q + 1) % 4
    let qp := (q + 3) % 4
    let b := 4 * q
    [ ⟨q, qn, q, qn, q, q, q, 16 + b, b + 1, b + 3, false⟩
    , ⟨qn, 4, qn, 4, 4 + qn, 4 + qn, q, 4 * qn + 3, b + 2, b, false⟩
    , ⟨4, 4, 4, 4, 0, 0, q, 0, b + 3, b + 1, true⟩
    , ⟨4, q, 4, q, 4 + q, 4 + q, q, 4 * qp + 1, b, b + 2, false⟩ ]) ++
  (List.range 4).flatMap (fun q =>
    let qn := (q + 1) % 4
    let qp := (q + 3) % 4
    let b := 16 + 4 * q
    [ ⟨qn, q, qn, q, q, q, 4 + q, 4 * q, b + 1, b + 3, false⟩
    , ⟨q, 5, q, 5, 8 + q, 8 + q, 4 + q, 16 + 4 * qp + 3, b + 2, b, false⟩
    , ⟨5, 5, 5, 5, 0, 0, 4 + q, 0, b + 3, b + 1, true⟩
    , ⟨5, qn, 5, qn, 8 + qn, 8 + qn, 4 + q, 16 + 4 * qn + 1, b, b + 2, false⟩ ])


private theorem spherePolarCheck_eq_true :
    polarSheetTopoCheck spherePolarHalfEdges 6 12 8 = true := by decide

/-- Watertight 8-octant polar sphere sheet
(`V=6, E=12, F=8, 32 HEs [8 pole + 24 non-pole], χ=2`). -/
@[expose] public noncomputable def sphereSheet (cx cy cz R : CReal) : SheetRef :=
  { numTopoVerts := 6
    numTopoEdges := 12
    numInnerRings := 0
    halfEdges := spherePolarHalfEdges
    faces := sphereFaces cx cy cz R }

@[expose] public noncomputable def sphereVerts (cx cy cz R : CReal) : List Pt3 :=
  [ (cx + R, cy, cz), (cx, cy + R, cz), (cx - R, cy, cz), (cx, cy - R, cz)
  , (cx, cy, cz + R), (cx, cy, cz - R) ]

@[expose] public noncomputable def sphereBRepRef (cx cy cz R : CReal) : BRepRef :=
  { geomVerts := sphereVerts cx cy cz R
    sheets := [sphereSheet cx cy cz R] }

/-- **Sphere Polar Watertightness (`WatertightSheets`):** proves closed genus-0 2-manifold sheet
topology with 8 genuine `isPoleEdge = true` polar collapses (`V=6, E=12, F=8, χ=2`)! -/
public theorem sphereBRepRef_watertight (cx cy cz R : CReal) :
    WatertightSheets (sphereBRepRef cx cy cz R) := by
  intro s hs
  simp only [sphereBRepRef, List.mem_singleton] at hs; subst hs
  have hflen : (sphereSheet cx cy cz R).faces.length = 8 := rfl
  have heul : (sphereSheet cx cy cz R).eulerChar = 2 := by
    unfold SheetRef.eulerChar; rw [hflen]; rfl
  apply sheetIsWatertight_of_polarCheck
  · change 0 < spherePolarHalfEdges.length; decide
  · change spherePolarHalfEdges.length ≤ 0x1FFFFFFF; decide
  · change 0 < 6; decide
  · change 0 < 12; decide
  · rw [hflen]; decide
  · change (spherePolarHalfEdges.filter fun h => !h.isPoleEdge).length = 2 * 12; decide
  · rw [hflen]; exact spherePolarCheck_eq_true
  · rw [heul]; decide
  · rw [heul]; decide

/-- **Sphere Closedness (`IsClosed3`).** -/
public theorem sphereSolidSet3_isClosed3 {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    IsClosed3 (SphereSolidSet3 cx cy cz R) := by
  intro p hcl
  unfold SphereSolidSet3
  apply Classical.byContradiction; intro hgt
  let d := cSqrt (distSq (cx, cy, cz) p)
  have hR2Lt : R * R < distSq (cx, cy, cz) p := c_lt_of_not_le hgt
  have hd2Pos : (0 : CReal) < distSq (cx, cy, cz) p := c_lt_tr (cReal_mul_pos hR hR) hR2Lt
  have hdPos : (0 : CReal) < d := cSqrt_pos_of_pos_cb hd2Pos
  have hdSq : d * d = distSq (cx, cy, cz) p := cSqrt_mul_self hd2Pos.1
  have hRltd : R < d := by
    apply Classical.byContradiction; intro hle
    have hsq := cReal_sq_le_sq_of_nonneg hdPos.1 (c_le_of_not_lt hle)
    rw [hdSq] at hsq; exact hgt hsq
  let ε := (d - R) / (2 : CReal)
  have hεPos : (0 : CReal) < ε := cReal_half_pos (c_sub_pos hRltd)
  obtain ⟨q, hqBall, hqMem⟩ := hcl ε hεPos
  let α := cSqrt (distSq (cx, cy, cz) q)
  have hαnn := cSqrt_nonneg (distSq (cx, cy, cz) q)
  have hαSq : α * α = distSq (cx, cy, cz) q := cSqrt_mul_self (cReal_distSq_nonneg _ _)
  have hαLeR : α ≤ R := (cReal_le_of_sq_le_sq hR.1 (by rw [hαSq]; exact hqMem)).2
  let ux := q.1 - cx; let uy := q.2.1 - cy; let uz := q.2.2 - cz
  let vx := p.1 - q.1; let vy := p.2.1 - q.2.1; let vz := p.2.2 - q.2.2
  have hlag := c_lagrange_3d ux uy uz vx vy vz
  have huEq : ux * ux + uy * uy + uz * uz = α * α := by
    rw [hαSq]; dsimp only [distSq, ux, uy, uz]
    rw [c_sub_sq_symm cx q.1, c_sub_sq_symm cy q.2.1, c_sub_sq_symm cz q.2.2]
  have hvLt : vx * vx + vy * vy + vz * vz < ε * ε := hqBall
  have hdotSq : (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
      (R * ε) * (R * ε) := by
    have h1 : (α * α) * (vx * vx + vy * vy + vz * vz) ≤ (R * R) * (ε * ε) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hvLt.1 (CReal.sq_nonneg α))
        (CReal.mul_le_mul_of_nonneg_right (cReal_sq_le_sq_of_nonneg hαnn hαLeR) (CReal.sq_nonneg ε))
    rw [huEq] at hlag
    have heq : (R * R) * (ε * ε) = (R * ε) * (R * ε) := by ac_rfl
    exact CReal.le_trans hlag (heq ▸ h1)
  have hdot : ux * vx + uy * vy + uz * vz ≤ R * ε :=
    (cReal_le_of_sq_le_sq (CReal.mul_nonneg hR.1 hεPos.1) hdotSq).2
  have hdLt : d * d < (R + ε) * (R + ε) := by
    rw [hdSq, c_sq_add_expand R ε]
    have hadd3 : ∀ a b c : CReal, (a - c) * (a - c) = ((b - a) + (c - b)) * ((b - a) + (c - b)) :=
      fun a b c => by
        rw [c_sub_sq_symm a c]
        have h : c - a = (b - a) + (c - b) := by
          rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
            CReal.add_assoc, ← CReal.add_assoc (-b) b, CReal.neg_add_cancel, CReal.zero_add]
        rw [h]
    have hexp : distSq (cx, cy, cz) p =
        (ux * ux + uy * uy + uz * uz) + (2 : CReal) * (ux * vx + uy * vy + uz * vz) +
        (vx * vx + vy * vy + vz * vz) := by
      dsimp only [distSq, ux, uy, uz, vx, vy, vz]
      rw [hadd3 cx q.1 p.1, hadd3 cy q.2.1 p.2.1, hadd3 cz q.2.2 p.2.2, c_norm3d_split]
    rw [hexp, huEq]
    have hα2 : α * α ≤ R * R := cReal_sq_le_sq_of_nonneg hαnn hαLeR
    exact c_add_le_lt (c_add_le hα2 (CReal.mul_le_mul_of_nonneg_left hdot c_two_pos.1)) hvLt
  have hdLtRe := (cReal_lt_of_sq_lt_sq (cReal_add_pos hR hεPos) hdLt).2
  have hReLtd : R + ε < d := by
    have h := c_add_lt_l R (c_half_lt (c_sub_pos hRltd))
    rwa [CReal.add_comm R (d - R), c_sub_add_cancel] at h
  exact c_not_le_of_lt hdLtRe hReLtd.1

/-- **Sphere Open Interior Characterization (`Interior (SphereSolidSet3) = SphereSolidOpen`).** -/
public theorem sphereSolidSet3_interior_eq {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (Interior (SphereSolidSet3 cx cy cz R)) (SphereSolidOpen cx cy cz R) := by
  intro p
  constructor
  · rintro ⟨r, hr, hball⟩
    have hSelf : distSq (cx, cy, cz) p ≤ R * R := hball p (cReal_ball_self hr)
    refine ⟨hSelf, fun heq => ?_⟩
    let step := r / ((2 : CReal) * R)
    have hstepPos : (0 : CReal) < step := cReal_div_pos hr (cReal_mul_pos c_two_pos hR)
    let q : Pt3 := (p.1 + step * (p.1 - cx), p.2.1 + step * (p.2.1 - cy),
      p.2.2 + step * (p.2.2 - cz))
    have hstepR : step * R = r / (2 : CReal) := c_div_two_mul_eq hR
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := c_half_sq_lt_sq hr
    have hqBall : Ball p r q := by
      unfold Ball
      have hd : distSq p q = (step * R) * (step * R) := by
        calc
          distSq p q = (step * step) * distSq (cx, cy, cz) p :=
            c_distSq_push_self (cx, cy, cz) p step
          _ = (step * step) * (R * R) := by rw [heq]
          _ = (step * R) * (step * R) := by ac_rfl
      rw [hd, hstepR]; exact hsq
    have hqMem := hball q hqBall
    have hqDist : distSq (cx, cy, cz) q =
        ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by
      rw [c_distSq_push_center (cx, cy, cz) p step, heq]
    rw [SphereSolidSet3, hqDist] at hqMem
    have hgt := at_mul_lt_of_pos_right (c_one_lt_one_add_sq hstepPos) (cReal_mul_pos hR hR)
    rw [CReal.one_mul] at hgt
    exact c_not_le_of_lt hgt hqMem
  · intro hLt
    let d := cSqrt (distSq (cx, cy, cz) p)
    have hdnn := cSqrt_nonneg (distSq (cx, cy, cz) p)
    have hdSq : d * d = distSq (cx, cy, cz) p := cSqrt_mul_self (cReal_distSq_nonneg _ _)
    have hdLtR : d < R := (cReal_lt_of_sq_lt_sq hR (by rw [hdSq]; exact hLt)).2
    let r := R - d
    have hrPos : (0 : CReal) < r := c_sub_pos hdLtR
    refine ⟨r, hrPos, fun q hqBall => ?_⟩
    let ux := p.1 - cx; let uy := p.2.1 - cy; let uz := p.2.2 - cz
    let vx := q.1 - p.1; let vy := q.2.1 - p.2.1; let vz := q.2.2 - p.2.2
    have hlag := c_lagrange_3d ux uy uz vx vy vz
    have huEq : ux * ux + uy * uy + uz * uz = d * d := by
      rw [hdSq]; dsimp only [distSq, ux, uy, uz]
      rw [c_sub_sq_symm cx p.1, c_sub_sq_symm cy p.2.1, c_sub_sq_symm cz p.2.2]
    have hvLt : vx * vx + vy * vy + vz * vz < r * r := by
      dsimp only [Ball, distSq] at hqBall
      dsimp only [vx, vy, vz]
      rwa [c_sub_sq_symm q.1 p.1, c_sub_sq_symm q.2.1 p.2.1, c_sub_sq_symm q.2.2 p.2.2]
    have hdotSq : (ux * vx + uy * vy + uz * vz) * (ux * vx + uy * vy + uz * vz) ≤
        (d * r) * (d * r) := by
      rw [huEq] at hlag
      have h1 := CReal.mul_le_mul_of_nonneg_left hvLt.1 (CReal.sq_nonneg d)
      have heq : (d * d) * (r * r) = (d * r) * (d * r) := by ac_rfl
      exact CReal.le_trans hlag (heq ▸ h1)
    have hdot : ux * vx + uy * vy + uz * vz ≤ d * r :=
      (cReal_le_of_sq_le_sq (CReal.mul_nonneg hdnn hrPos.1) hdotSq).2
    have hadd3 : ∀ a b c : CReal, (a - c) * (a - c) = ((b - a) + (c - b)) * ((b - a) + (c - b)) :=
      fun a b c => by
        rw [c_sub_sq_symm a c]
        have h : c - a = (b - a) + (c - b) := by
          rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
            CReal.add_assoc, ← CReal.add_assoc (-b) b, CReal.neg_add_cancel, CReal.zero_add]
        rw [h]
    have hexp : distSq (cx, cy, cz) q =
        (ux * ux + uy * uy + uz * uz) + (2 : CReal) * (ux * vx + uy * vy + uz * vz) +
        (vx * vx + vy * vy + vz * vz) := by
      dsimp only [distSq, ux, uy, uz, vx, vy, vz]
      rw [hadd3 cx p.1 q.1, hadd3 cy p.2.1 q.2.1, hadd3 cz p.2.2 q.2.2, c_norm3d_split]
    unfold SphereSolidSet3; rw [hexp, huEq]
    have hsum : d + r = R := by dsimp only [r]; rw [CReal.add_comm d, c_sub_add_cancel]
    have hsqEq : d * d + (2 : CReal) * (d * r) + r * r = R * R := by
      rw [← c_sq_add_expand d r, hsum]
    rw [← hsqEq]
    exact c_add_le
      (c_add_le (CReal.le_refl _) (CReal.mul_le_mul_of_nonneg_left hdot c_two_pos.1)) hvLt.1

/-- **Sphere Regular-Closedness (`IsRegularClosed`).** -/
public theorem sphereSolidSet3_isRegularClosed {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    IsRegularClosed (SphereSolidSet3 cx cy cz R) := by
  intro p
  constructor
  · intro hp r hr
    let c : Pt3 := (cx, cy, cz)
    have hcOpen : SphereSolidOpen cx cy cz R c := by
      unfold SphereSolidOpen; rw [cReal_distSq_self]; exact cReal_mul_pos hR hR
    by_cases hpc : distSq p c = 0
    · have heq := cReal_distSq_eq_zero_iff.mp hpc
      exact ⟨c, by rw [heq]; exact cReal_ball_self hr,
        (sphereSolidSet3_interior_eq hR c).mpr hcOpen⟩
    · have hDpos : (0 : CReal) < distSq p c := ⟨cReal_distSq_nonneg p c, fun h => hpc h.symm⟩
      let D := distSq p c
      let t1 : CReal := (1 : CReal) / (2 : CReal)
      let t2 : CReal := (r * r) / ((2 : CReal) * D)
      have ht1 : (0 : CReal) < t1 := cReal_half_pos cReal_zero_lt_one
      have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos c_two_pos hDpos
      have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hr hr) h2D
      obtain ⟨t, htPos, htle1, htle2⟩ := exists_min2_pos_cb ht1 ht2
      have htLt1 : t < 1 := c_le_lt htle1 (c_half_lt cReal_zero_lt_one)
      let q : Pt3 := ((1 - t) * p.1 + t * cx, (1 - t) * p.2.1 + t * cy, (1 - t) * p.2.2 + t * cz)
      have h1tPos : (0 : CReal) < 1 - t := c_sub_pos htLt1
      have h1tLt1 : 1 - t < 1 := by
        have h := c_add_lt_r (-t) (by
          have h' := c_add_lt_l (1 : CReal) htPos; rwa [CReal.add_zero] at h')
        rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h
      have hqOpen : SphereSolidOpen cx cy cz R q := by
        unfold SphereSolidOpen
        rw [c_distSq_lerp_center (cx, cy, cz) p t]
        have h1tSq : (1 - t) * (1 - t) < 1 := by
          have h := cReal_sq_lt_sq_of_nonneg h1tPos.1 h1tLt1; rwa [CReal.one_mul] at h
        have h1 := CReal.mul_le_mul_of_nonneg_left hp (CReal.sq_nonneg (1 - t))
        have h2 := at_mul_lt_of_pos_right h1tSq (cReal_mul_pos hR hR)
        rw [CReal.one_mul] at h2
        exact c_le_lt h1 h2
      have hqBall : Ball p r q := by
        unfold Ball
        rw [c_distSq_lerp_self p c t]
        have htSqLe : t * t ≤ t := by
          have h := CReal.mul_le_mul_of_nonneg_left htLt1.1 htPos.1; rwa [CReal.mul_one] at h
        have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans htSqLe htle2) hDpos.1
        rw [c_div_two_mul_eq hDpos] at h1
        exact c_le_lt h1 (c_half_lt (cReal_mul_pos hr hr))
      exact ⟨q, hqBall, (sphereSolidSet3_interior_eq hR q).mpr hqOpen⟩
  · intro hp
    apply sphereSolidSet3_isClosed3 hR p
    intro r hr
    obtain ⟨q, hq, ⟨δ, hδ, hsub⟩⟩ := hp r hr
    exact ⟨q, hq, hsub q (cReal_ball_self hδ)⟩

/-- **Sphere Boundary Characterization (`Boundary (SphereSolidSet3) = SphereSolidBnd`).** -/
public theorem sphereSolidSet3_boundary_eq {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (Boundary (SphereSolidSet3 cx cy cz R)) (SphereSolidBnd cx cy cz R) := by
  intro p
  constructor
  · rintro ⟨hclIn, hclOut⟩
    have hin : distSq (cx, cy, cz) p ≤ R * R := sphereSolidSet3_isClosed3 hR p hclIn
    apply Classical.byContradiction; intro hne
    obtain ⟨r, hr, hball⟩ := (sphereSolidSet3_interior_eq hR p).mpr ⟨hin, hne⟩
    obtain ⟨q, hq, hnq⟩ := hclOut r hr
    exact hnq (hball q hq)
  · intro hEq
    refine ⟨fun r hr => ⟨p, cReal_ball_self hr,
      by unfold SphereSolidSet3; rw [hEq]; exact CReal.le_refl _⟩,
      fun r hr => ?_⟩
    let step := r / ((2 : CReal) * R)
    have hstepPos : (0 : CReal) < step := cReal_div_pos hr (cReal_mul_pos c_two_pos hR)
    let q : Pt3 := (p.1 + step * (p.1 - cx), p.2.1 + step * (p.2.1 - cy),
      p.2.2 + step * (p.2.2 - cz))
    have hstepR : step * R = r / (2 : CReal) := c_div_two_mul_eq hR
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := c_half_sq_lt_sq hr
    refine ⟨q, ?_, fun hqMem => ?_⟩
    · unfold Ball
      have hd : distSq p q = (step * R) * (step * R) := by
        calc
          distSq p q = (step * step) * distSq (cx, cy, cz) p :=
            c_distSq_push_self (cx, cy, cz) p step
          _ = (step * step) * (R * R) := by rw [hEq]
          _ = (step * R) * (step * R) := by ac_rfl
      rw [hd, hstepR]; exact hsq
    · have hqDist : distSq (cx, cy, cz) q =
          ((1 : CReal) + step) * ((1 : CReal) + step) * (R * R) := by
        rw [c_distSq_push_center (cx, cy, cz) p step, hEq]
      rw [SphereSolidSet3, hqDist] at hqMem
      have hgt := at_mul_lt_of_pos_right (c_one_lt_one_add_sq hstepPos) (cReal_mul_pos hR hR)
      rw [CReal.one_mul] at hgt
      exact c_not_le_of_lt hgt hqMem

/-- **Exact Sphere 8-Octant Boundary Equivalence
(`GeomBoundary sphereBRepRef = Boundary SphereSolidSet3`).** -/
public theorem sphereBRepRef_geomBoundary_eq {cx cy cz R : CReal} (hR : (0 : CReal) < R) :
    SetEq3 (GeomBoundary (sphereBRepRef cx cy cz R)) (Boundary (SphereSolidSet3 cx cy cz R)) := by
  apply setEq3_trans _ (setEq3_symm (sphereSolidSet3_boundary_eq hR))
  intro p
  simp only [GeomBoundary, sphereBRepRef, sphereSheet, sphereFaces, exists_eq_left,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
  unfold SphereSolidBnd
  constructor
  · rintro (⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩ |
            ⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩ |
            ⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩ |
            ⟨u, v, _, _, _, _, _, hev⟩ | ⟨u, v, _, _, _, _, _, hev⟩)
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) u v
    · dsimp only [sphereOctantFace] at hev; rw [← hev]
      exact sphereOctantPatch_on_sphere (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) u v
  · intro hDist
    let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
    have hsum : dx * dx + dy * dy + dz * dz = R * R := by
      dsimp only [distSq] at hDist
      dsimp only [dx, dy, dz]
      rwa [c_sub_sq_symm p.1 cx, c_sub_sq_symm p.2.1 cy, c_sub_sq_symm p.2.2 cz]
    let ρ := cSqrt (dx * dx + dy * dy)
    have hρnn : (0 : CReal) ≤ ρ := cSqrt_nonneg _
    have hρSq : ρ * ρ = dx * dx + dy * dy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
    have hρz : ρ * ρ + dz * dz = R * R := by rw [hρSq]; exact hsum
    have hitOctant : ∀ (sx sy sz : CReal),
        (0 : CReal) ≤ sx * dx → (0 : CReal) ≤ sy * dy → (0 : CReal) ≤ sz * dz →
        (sx * sx = 1) → (sy * sy = 1) → (sz * sz = 1) →
        (sphereOctantFace cx cy cz R sx sy sz).PointSet p := by
      intro sx sy sz hxd hyd hzd hsx2 hsy2 hsz2
      obtain ⟨v, hv0, hv1, hcv, hsv⟩ :=
        stereo_first_quadrant_surj hR hρnn hzd (by
          have h1 : (sz * dz) * (sz * dz) = (sz * sz) * (dz * dz) := by ac_rfl
          rw [h1, hsz2, CReal.one_mul]; exact hρz)
      by_cases hρ0 : ρ = 0
      · have h0 : dx * dx + dy * dy = 0 := by rw [← hρSq, hρ0, CReal.zero_mul]
        have ⟨hx0, hy0⟩ := c_sum2_eq_zero (CReal.sq_nonneg dx) (CReal.sq_nonneg dy) h0
        have hdx0 : dx = 0 := (CReal.mul_eq_zero_iff.mp hx0).elim id id
        have hdy0 : dy = 0 := (CReal.mul_eq_zero_iff.mp hy0).elim id id
        have hcv0 : stereoCos v = 0 := by
          rw [hρ0] at hcv
          rcases CReal.mul_eq_zero_iff.mp hcv with h0' | h0'
          · exact absurd h0' hR.2.symm
          · exact h0'
        refine ⟨0, v, CReal.le_refl _, cReal_zero_lt_one.1, hv0, hv1, trivial, ?_⟩
        dsimp only [sphereOctantFace]; rw [sphereOctantPatch_eval, hcv0]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; rw [CReal.mul_zero, CReal.add_zero]
          exact (CReal.sub_eq_zero_iff.mp hdx0).symm
        · dsimp only; rw [CReal.mul_zero, CReal.add_zero]
          exact (CReal.sub_eq_zero_iff.mp hdy0).symm
        · dsimp only
          have hzEq : sz * R * stereoSin v = dz := by
            rw [CReal.mul_assoc, hsv, ← CReal.mul_assoc, hsz2, CReal.one_mul]
          rw [hzEq]; dsimp only [dz]; rw [CReal.add_comm cz, c_sub_add_cancel]
      · have hρPos : (0 : CReal) < ρ := ⟨hρnn, fun h => hρ0 h.symm⟩
        obtain ⟨u, hu0, hu1, hcu, hsu⟩ :=
          stereo_first_quadrant_surj hρPos hxd hyd (by
            have h1 : (sx * dx) * (sx * dx) = (sx * sx) * (dx * dx) := by ac_rfl
            have h2 : (sy * dy) * (sy * dy) = (sy * sy) * (dy * dy) := by ac_rfl
            rw [h1, h2, hsx2, hsy2, CReal.one_mul, CReal.one_mul, ← hρSq])
        refine ⟨u, v, hu0, hu1, hv0, hv1, trivial, ?_⟩
        dsimp only [sphereOctantFace]; rw [sphereOctantPatch_eval]
        have hxEq : sx * R * stereoCos u * stereoCos v = dx := by
          calc
            sx * R * stereoCos u * stereoCos v = sx * ((R * stereoCos v) * stereoCos u) := by ac_rfl
            _ = sx * (ρ * stereoCos u) := by rw [hcv]
            _ = sx * (sx * dx) := by rw [hcu]
            _ = (sx * sx) * dx := by ac_rfl
            _ = dx := by rw [hsx2, CReal.one_mul]
        have hyEq : sy * R * stereoSin u * stereoCos v = dy := by
          calc
            sy * R * stereoSin u * stereoCos v = sy * ((R * stereoCos v) * stereoSin u) := by ac_rfl
            _ = sy * (ρ * stereoSin u) := by rw [hcv]
            _ = sy * (sy * dy) := by rw [hsu]
            _ = (sy * sy) * dy := by ac_rfl
            _ = dy := by rw [hsy2, CReal.one_mul]
        have hzEq : sz * R * stereoSin v = dz := by
          calc
            sz * R * stereoSin v = sz * (R * stereoSin v) := by ac_rfl
            _ = sz * (sz * dz) := by rw [hsv]
            _ = (sz * sz) * dz := by ac_rfl
            _ = dz := by rw [hsz2, CReal.one_mul]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; rw [hxEq]; dsimp only [dx]; rw [CReal.add_comm cx, c_sub_add_cancel]
        · dsimp only; rw [hyEq]; dsimp only [dy]; rw [CReal.add_comm cy, c_sub_add_cancel]
        · dsimp only; rw [hzEq]; dsimp only [dz]; rw [CReal.add_comm cz, c_sub_add_cancel]
    have hp1 : ∀ {x : CReal}, (0 : CReal) ≤ x → (0 : CReal) ≤ 1 * x := fun h => by
      rwa [CReal.one_mul]
    have hm1 : ∀ {x : CReal}, x ≤ 0 → (0 : CReal) ≤ -1 * x := fun h => by
      rw [CReal.neg_mul, CReal.one_mul]; exact c_neg_nonneg h
    have h1sq : (1 : CReal) * 1 = 1 := CReal.one_mul 1
    have hm1sq : (-1 : CReal) * -1 = 1 := by rw [c_neg_mul_neg, CReal.one_mul]
    rcases CReal.le_total 0 dz with hzP | hzN <;>
      rcases CReal.le_total 0 dx with hxP | hxN <;>
      rcases CReal.le_total 0 dy with hyP | hyN
    · exact Or.inl (hitOctant 1 1 1 (hp1 hxP) (hp1 hyP) (hp1 hzP) h1sq h1sq h1sq)
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant 1 (-1) 1 (hp1 hxP) (hm1 hyN) (hp1 hzP) h1sq hm1sq h1sq))))
    · exact Or.inr (Or.inl
        (hitOctant (-1) 1 1 (hm1 hxN) (hp1 hyP) (hp1 hzP) hm1sq h1sq h1sq))
    · exact Or.inr (Or.inr (Or.inl
        (hitOctant (-1) (-1) 1 (hm1 hxN) (hm1 hyN) (hp1 hzP) hm1sq hm1sq h1sq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant 1 1 (-1) (hp1 hxP) (hp1 hyP) (hm1 hzN) h1sq h1sq hm1sq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hitOctant 1 (-1) (-1) (hp1 hxP) (hm1 hyN) (hm1 hzN) h1sq hm1sq hm1sq)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant (-1) 1 (-1) (hm1 hxN) (hp1 hyP) (hm1 hzN) hm1sq h1sq hm1sq))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hitOctant (-1) (-1) (-1) (hm1 hxN) (hm1 hyN) (hm1 hzN) hm1sq hm1sq hm1sq)))))))

/-- **Exact Sphere Control-Net AABB Enclosure (`CtrlInBox`):** all 8 octant `(2, 2)` patches have
strictly positive weights `{1, 2, 4}` and control nets inside `sphereBox3Rat cx cy cz R`! -/
public theorem sphereBRepRef_ctrlInBox {cx cy cz R : Rat} (hR : 0 < R) :
    let b := sphereBox3Rat cx cy cz R
    ∀ s ∈ (sphereBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R)).sheets,
      ∀ f ∈ s.faces, f.patch.PosWeights ∧ f.patch.CtrlInBox b := by
  intro b s hs f hf
  simp only [sphereBRepRef, List.mem_singleton] at hs; subst hs
  have hRR : (0 : CReal) < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hR
  have hxmin : CReal.ofRat b.xmin = CReal.ofRat cx - CReal.ofRat R := CReal.ofRat_sub cx R
  have hxmax : CReal.ofRat b.xmax = CReal.ofRat cx + CReal.ofRat R := CReal.ofRat_add cx R
  have hymin : CReal.ofRat b.ymin = CReal.ofRat cy - CReal.ofRat R := CReal.ofRat_sub cy R
  have hymax : CReal.ofRat b.ymax = CReal.ofRat cy + CReal.ofRat R := CReal.ofRat_add cy R
  have hzmin : CReal.ofRat b.zmin = CReal.ofRat cz - CReal.ofRat R := CReal.ofRat_sub cz R
  have hzmax : CReal.ofRat b.zmax = CReal.ofRat cz + CReal.ofRat R := CReal.ofRat_add cz R
  have hWpos : ∀ k : Nat, (0 : CReal) < stereoW k := fun k => by
    rcases k with _ | k'
    · exact cReal_zero_lt_one
    · rcases k' with _ | _
      · exact cReal_zero_lt_one
      · exact c_two_pos
  have hCx01 : ∀ k : Nat, stereoCx k = 0 ∨ stereoCx k = 1 := fun k => by
    rcases k with _ | k'
    · exact Or.inr rfl
    · rcases k' with _ | _
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hSy01 : ∀ k : Nat, stereoSy k = 0 ∨ stereoSy k = 1 := fun k => by
    rcases k with _ | k'
    · exact Or.inl rfl
    · rcases k' with _ | _
      · exact Or.inr rfl
      · exact Or.inr rfl
  have hSignBound : ∀ (s a b : CReal), (s = 1 ∨ s = -1) →
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      -(CReal.ofRat R) ≤ s * CReal.ofRat R * a * b ∧ s * CReal.ofRat R * a * b ≤ CReal.ofRat R := by
    intro s a b hs ha hb
    have hab : a * b = 0 ∨ a * b = 1 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl (CReal.mul_zero 0)
      · exact Or.inl (CReal.zero_mul 1)
      · exact Or.inl (CReal.mul_zero 1)
      · exact Or.inr (CReal.one_mul 1)
    have hnegR : -(CReal.ofRat R) ≤ 0 := c_neg_nonpos hRR.1
    rcases hs with rfl | rfl <;> rcases hab with h0 | h1
    · have h : (1 : CReal) * CReal.ofRat R * a * b = 0 := by
        rw [CReal.one_mul, CReal.mul_assoc, h0, CReal.mul_zero]
      rw [h]; exact ⟨hnegR, hRR.1⟩
    · have h : (1 : CReal) * CReal.ofRat R * a * b = CReal.ofRat R := by
        rw [CReal.one_mul, CReal.mul_assoc, h1, CReal.mul_one]
      rw [h]; exact ⟨CReal.le_trans hnegR hRR.1, CReal.le_refl _⟩
    · have h : (-1 : CReal) * CReal.ofRat R * a * b = 0 := by
        rw [CReal.neg_mul, CReal.one_mul, CReal.mul_assoc, h0, CReal.mul_zero]
      rw [h]; exact ⟨hnegR, hRR.1⟩
    · have h : (-1 : CReal) * CReal.ofRat R * a * b = -(CReal.ofRat R) := by
        rw [CReal.neg_mul, CReal.one_mul, CReal.mul_assoc, h1, CReal.mul_one]
      rw [h]; exact ⟨CReal.le_refl _, CReal.le_trans hnegR hRR.1⟩
  have hOct : ∀ (sx sy sz : CReal), (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) → (sz = 1 ∨ sz = -1) →
      (sphereOctantFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R)
        sx sy sz).patch.PosWeights ∧
      (sphereOctantFace (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R)
        sx sy sz).patch.CtrlInBox b := by
    intro sx sy sz hsx hsy hsz
    refine ⟨fun i j _ _ => cReal_mul_pos (hWpos i) (hWpos j), fun i j _ _ => ?_⟩
    simp only [sphereOctantFace, sphereOctantPatch, InBox3,
      hxmin, hxmax, hymin, hymax, hzmin, hzmax]
    have hxB := hSignBound sx (stereoCx i) (stereoCx j) hsx (hCx01 i) (hCx01 j)
    have hyB := hSignBound sy (stereoSy i) (stereoCx j) hsy (hSy01 i) (hCx01 j)
    have hzB := hSignBound sz (stereoSy j) 1 hsz (hSy01 j) (Or.inr rfl)
    rw [CReal.mul_one] at hzB
    have hshift : ∀ {c d : CReal}, -(CReal.ofRat R) ≤ d ∧ d ≤ CReal.ofRat R →
        c - CReal.ofRat R ≤ c + d ∧ c + d ≤ c + CReal.ofRat R := fun {c d} h =>
      ⟨by rw [CReal.sub_eq_add_neg]; exact CReal.add_le_add_left c h.1,
       CReal.add_le_add_left c h.2⟩
    have ⟨hx1, hx2⟩ := hshift (c := CReal.ofRat cx) hxB
    have ⟨hy1, hy2⟩ := hshift (c := CReal.ofRat cy) hyB
    have ⟨hz1, hz2⟩ := hshift (c := CReal.ofRat cz) hzB
    exact ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
  simp only [sphereSheet, sphereFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hOct 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · exact hOct (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  · exact hOct (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  · exact hOct 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  · exact hOct 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  · exact hOct (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  · exact hOct (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  · exact hOct 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)

/-- **Exact Sphere Point-Set AABB Enclosure.** -/
public theorem sphereSolidSet3_sub_box {cx cy cz R : Rat} (hR : 0 < R) :
    ∀ p : Pt3,
      SphereSolidSet3 (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R) p →
      InBox3 p (sphereBox3Rat cx cy cz R) := by
  intro p hp
  have hRR : (0 : CReal) < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hR
  dsimp only [SphereSolidSet3, distSq] at hp
  have hx0 := CReal.sq_nonneg (CReal.ofRat cx - p.1)
  have hy0 := CReal.sq_nonneg (CReal.ofRat cy - p.2.1)
  have hz0 := CReal.sq_nonneg (CReal.ofRat cz - p.2.2)
  have hdx := cReal_le_of_sq_le_sq hRR.1 (CReal.le_trans
    (by have h := CReal.add_le_add_left ((CReal.ofRat cx - p.1) * (CReal.ofRat cx - p.1))
          (CReal.add_nonneg hy0 hz0)
        rwa [CReal.add_zero, ← CReal.add_assoc] at h) hp)
  have hdy := cReal_le_of_sq_le_sq hRR.1 (CReal.le_trans
    (by have h := CReal.add_le_add_left ((CReal.ofRat cy - p.2.1) * (CReal.ofRat cy - p.2.1))
          (CReal.add_nonneg hx0 hz0)
        rw [CReal.add_zero] at h
        have heq : (CReal.ofRat cy - p.2.1) * (CReal.ofRat cy - p.2.1) +
            ((CReal.ofRat cx - p.1) * (CReal.ofRat cx - p.1) +
              (CReal.ofRat cz - p.2.2) * (CReal.ofRat cz - p.2.2)) =
            (CReal.ofRat cx - p.1) * (CReal.ofRat cx - p.1) +
            (CReal.ofRat cy - p.2.1) * (CReal.ofRat cy - p.2.1) +
            (CReal.ofRat cz - p.2.2) * (CReal.ofRat cz - p.2.2) := by ac_rfl
        rwa [heq] at h) hp)
  have hdz := cReal_le_of_sq_le_sq hRR.1 (CReal.le_trans
    (by have h := CReal.add_le_add_right ((CReal.ofRat cz - p.2.2) * (CReal.ofRat cz - p.2.2))
          (CReal.add_nonneg hx0 hy0)
        rwa [CReal.zero_add] at h) hp)
  unfold InBox3 sphereBox3Rat
  rw [CReal.ofRat_sub, CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_add,
      CReal.ofRat_sub, CReal.ofRat_add]
  have hsh : ∀ {c x : CReal}, -CReal.ofRat R ≤ c - x ∧ c - x ≤ CReal.ofRat R →
      c - CReal.ofRat R ≤ x ∧ x ≤ c + CReal.ofRat R := fun {c x} h =>
    ⟨by have h1 := CReal.add_le_add_right x h.2
        rw [c_sub_add_cancel] at h1
        have h2 := CReal.add_le_add_right (-CReal.ofRat R) h1
        rwa [← CReal.sub_eq_add_neg, CReal.add_comm (CReal.ofRat R) x,
          CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h2,
     by have h1 := CReal.add_le_add_right x h.1
        rw [c_sub_add_cancel] at h1
        have h2 := CReal.add_le_add_left (CReal.ofRat R) h1
        rwa [← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add,
          CReal.add_comm (CReal.ofRat R) c] at h2⟩
  have ⟨hx1, hx2⟩ := hsh hdx
  have ⟨hy1, hy2⟩ := hsh hdy
  have ⟨hz1, hz2⟩ := hsh hdz
  exact ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩

/-- 15-node multi-level binary AABB `BvhTree` covering all 8 stereographic octant faces. -/
@[expose] public noncomputable def sphereFaceBvhTree
    (cx cy cz R : CReal) (k : IvBox3Keys) : BvhTree :=
  match sphereFaces cx cy cz R with
  | f0 :: rest => bvhTreeOfFaceBoxes 0 (f0, k) (rest.map fun f => (f, k))
  | [] => .leaf k 0 (fun _ => False)

/-- **Sphere 15-Node `BvhTree.LeafSound` & `hRootEnc` Discharge via `bezier_convex_hull_sound`!** -/
public theorem sphereFaceBvhTree_sound {cx cy cz R : Rat} {k : IvBox3Keys}
    (hR : 0 < R) (hk : k.Wf)
    (hEncBox : k.toBox3Rat.xmin ≤ cx - R ∧ cx + R ≤ k.toBox3Rat.xmax ∧
               k.toBox3Rat.ymin ≤ cy - R ∧ cy + R ≤ k.toBox3Rat.ymax ∧
               k.toBox3Rat.zmin ≤ cz - R ∧ cz + R ≤ k.toBox3Rat.zmax) :
    let t := sphereFaceBvhTree (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R) k
    t.LeafSound ∧ t.bbox = k ∧
    ∀ (ha : 0 < t.flatten.length) (p : Pt3),
      GeomBoundary (sphereBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R)) p →
      (t.flatten[0]'ha).pointSet p := by
  have hCtrlAll := sphereBRepRef_ctrlInBox (cx := cx) (cy := cy) (cz := cz) hR
    (sphereSheet (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R))
    (by simp [sphereBRepRef])
  have hBoxLift : ∀ p : Pt3, InBox3 p (sphereBox3Rat cx cy cz R) → InBox3 p k.toBox3Rat := by
    intro p hp
    unfold InBox3 sphereBox3Rat at hp
    unfold InBox3
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.1) hp.1,
           CReal.le_trans hp.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.1) hp.2.2.1,
           CReal.le_trans hp.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.1) hp.2.2.2.2.1,
           CReal.le_trans hp.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.2)⟩
  have hu : IvBox3Keys.union k k = k := by unfold IvBox3Keys.union; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold sphereFaceBvhTree sphereFaces
    apply bvhTreeOfFaceBoxes_leafSound
    intro fb hfb
    simp only [List.mem_cons, List.mem_map] at hfb
    rcases hfb with rfl | ⟨f, hf, rfl⟩
    · have ⟨hP, hC⟩ := hCtrlAll (sphereOctantFace (CReal.ofRat cx) (CReal.ofRat cy)
          (CReal.ofRat cz) (CReal.ofRat R) 1 1 1) (by simp [sphereSheet, sphereFaces])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
    · have ⟨hP, hC⟩ := hCtrlAll f (by
        simp only [sphereSheet, sphereFaces, List.mem_cons]
        exact Or.inr (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hf))
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
  · unfold sphereFaceBvhTree sphereFaces
    dsimp only [bvhTreeOfFaceBoxes, List.map, BvhTree.bbox]
    simp only [hu]
  · unfold sphereFaceBvhTree
    have hUnfold : ∃ f0 rest, sphereFaces (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R) = f0 :: rest := by unfold sphereFaces; exact ⟨_, _, rfl⟩
    rcases hUnfold with ⟨f0, rest, hEq⟩
    rw [hEq]
    apply bvhTree_rootEnc_of_faces
    intro s hs f hf
    simp only [sphereBRepRef, List.mem_singleton] at hs; subst hs
    simp only [sphereSheet, hEq, List.mem_cons] at hf
    refine ⟨k, ?_⟩
    rcases hf with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hrest, rfl⟩)

/-- **Exact Quadratic Ray-Sphere Crossing Parity (`<= std3`):**
1. Inside (`distSq c p < R²`): ANY nonzero ray direction `d ≠ 0` hits `∂Sphere` at a **UNIQUE**
   positive transverse parameter `t0 > 0` (odd parity = `1`).
2. Outside (`distSq c p > R²`): the outward radial ray `d = p - c` has **0** hits (parity `0`).
3. Outside secant `+X` chord (`p.1 < cx ∧ (p.2.1 - cy)² + (p.2.2 - cz)² < R²`): **2** distinct
   positive transverse hits `0 < t1 < t2` (even parity = `2 % 2 = 0`). -/
public theorem sphere_ray_crossing_parity {cx cy cz R : CReal} (hR : (0 : CReal) < R) (p : Pt3) :
    (SphereSolidOpen cx cy cz R p → ∀ d : Pt3, d ≠ (0, 0, 0) →
      ∃ t0 : CReal, (0 : CReal) < t0 ∧
        SphereSolidBnd cx cy cz R (p.1 + t0 * d.1, p.2.1 + t0 * d.2.1, p.2.2 + t0 * d.2.2) ∧
        ∀ t : CReal, (0 : CReal) < t →
          SphereSolidBnd cx cy cz R (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2) →
          t = t0) ∧
    (¬ SphereSolidSet3 cx cy cz R p →
      ∃ d : Pt3, d ≠ (0, 0, 0) ∧
        ∀ t : CReal, (0 : CReal) ≤ t →
          ¬ SphereSolidSet3 cx cy cz R (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2)) ∧
    (¬ SphereSolidSet3 cx cy cz R p →
      p.1 < cx → (p.2.1 - cy) * (p.2.1 - cy) + (p.2.2 - cz) * (p.2.2 - cz) < R * R →
      ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
        ∀ t : CReal, ((0 : CReal) < t ∧ SphereSolidBnd cx cy cz R (p.1 + t, p.2.1, p.2.2)) ↔
          t = t1 ∨ t = t2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOpen d hdNe
    let A := d.1 * d.1 + d.2.1 * d.2.1 + d.2.2 * d.2.2
    let B := (p.1 - cx) * d.1 + (p.2.1 - cy) * d.2.1 + (p.2.2 - cz) * d.2.2
    let C := distSq (cx, cy, cz) p - R * R
    have hApos : (0 : CReal) < A := by
      have hnn : (0 : CReal) ≤ A :=
        CReal.add_nonneg (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
          (CReal.sq_nonneg _)
      refine ⟨hnn, fun h0 => hdNe ?_⟩
      have ⟨h1, h2, h3⟩ := c_sum3_eq_zero (CReal.sq_nonneg d.1) (CReal.sq_nonneg d.2.1)
        (CReal.sq_nonneg d.2.2) h0.symm
      have hx : d.1 = 0 := (CReal.mul_eq_zero_iff.mp h1).elim id id
      have hy : d.2.1 = 0 := (CReal.mul_eq_zero_iff.mp h2).elim id id
      have hz : d.2.2 = 0 := (CReal.mul_eq_zero_iff.mp h3).elim id id
      exact Prod.ext hx (Prod.ext hy hz)
    have hCneg : C < 0 := c_sub_neg hOpen
    obtain ⟨t0, ht0Pos, hRoot, _, hUniq⟩ :=
      quadRay_inside_unique_hit (A := A) (B := B) (C := C) hApos hCneg
    have hPolyEq : ∀ t : CReal,
        distSq (cx, cy, cz) (p.1 + t * d.1, p.2.1 + t * d.2.1, p.2.2 + t * d.2.2) - R * R =
          A * t * t + (2 : CReal) * B * t + C := fun t => by
      dsimp only [A, B, C, distSq]
      have hcoord : ∀ a b e : CReal, (a - (b + t * e)) * (a - (b + t * e)) =
          (a - b) * (a - b) + (2 : CReal) * ((b - a) * e) * t + (e * e) * t * t := fun a b e => by
        rw [c_sub_sq_symm a (b + t * e), c_sub_sq_symm a b]
        have h1 : b + t * e - a = (b - a) + t * e := by
          rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
        rw [h1, c_sq_add_expand]; ac_rfl
      rw [hcoord cx p.1 d.1, hcoord cy p.2.1 d.2.1, hcoord cz p.2.2 d.2.2]
      simp only [CReal.add_mul, CReal.mul_add, CReal.sub_eq_add_neg]; ac_rfl
    refine ⟨t0, ht0Pos, ?_, fun t htPos hBnd => hUniq t htPos ?_⟩
    · unfold SphereSolidBnd
      rw [← hPolyEq t0] at hRoot
      exact CReal.sub_eq_zero_iff.mp hRoot
    · unfold SphereSolidBnd at hBnd
      rw [← hPolyEq t, hBnd, CReal.sub_self]
  · intro hOut
    have hGt : R * R < distSq (cx, cy, cz) p := c_lt_of_not_le hOut
    have hR2Pos := cReal_mul_pos hR hR
    refine ⟨(p.1 - cx, p.2.1 - cy, p.2.2 - cz), fun h => ?_, fun t ht hMem => ?_⟩
    · have hx : cx - p.1 = 0 := by
        have h1 := CReal.sub_eq_zero_iff.mp (congrArg Prod.fst h)
        exact CReal.sub_eq_zero_iff.mpr h1.symm
      have hy : cy - p.2.1 = 0 := by
        have h1 := CReal.sub_eq_zero_iff.mp (congrArg (fun q : Pt3 => q.2.1) h)
        exact CReal.sub_eq_zero_iff.mpr h1.symm
      have hz : cz - p.2.2 = 0 := by
        have h1 := CReal.sub_eq_zero_iff.mp (congrArg (fun q : Pt3 => q.2.2) h)
        exact CReal.sub_eq_zero_iff.mpr h1.symm
      dsimp only [distSq] at hGt
      rw [hx, hy, hz, CReal.mul_zero, CReal.add_zero, CReal.add_zero] at hGt
      exact c_not_le_of_lt (c_lt_tr hR2Pos hGt) (CReal.le_refl 0)
    · unfold SphereSolidSet3 at hMem
      rw [c_distSq_push_center (cx, cy, cz) p t] at hMem
      have hmul := CReal.mul_le_mul_of_nonneg_right (c_one_le_one_add_sq ht)
        (cReal_distSq_nonneg (cx, cy, cz) p)
      rw [CReal.one_mul] at hmul
      exact c_not_le_of_lt (c_lt_le hGt hmul) hMem
  · intro hOut hxLt hyzLt
    have hCpos : (0 : CReal) < distSq (cx, cy, cz) p - R * R := c_sub_pos (c_lt_of_not_le hOut)
    have hDisc : (0 : CReal) <
        (p.1 - cx) * (p.1 - cx) - (1 : CReal) * (distSq (cx, cy, cz) p - R * R) := by
      dsimp only [distSq]
      rw [c_sub_sq_symm cx p.1, c_sub_sq_symm cy p.2.1, c_sub_sq_symm cz p.2.2]
      have hid : ∀ x y z : CReal, x - 1 * (x + y - z) = z - y := fun x y z => by
        rw [CReal.one_mul]
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        calc x + (-x + -y + z) = (x + -x) + (z + -y) := by ac_rfl
          _ = z + -y := by rw [CReal.add_neg_cancel, CReal.zero_add]
      rw [CReal.add_assoc ((p.1 - cx) * (p.1 - cx)), hid]
      exact c_sub_pos hyzLt
    obtain ⟨t1, t2, ht1, ht12, hIff, _, _⟩ :=
      quadRay_outside_two_hits (A := 1) (B := p.1 - cx) (C := distSq (cx, cy, cz) p - R * R)
        cReal_zero_lt_one hCpos (c_sub_neg hxLt) hDisc
    refine ⟨t1, t2, ht1, ht12, fun t => ?_⟩
    rw [← hIff t]
    have hEq : distSq (cx, cy, cz) (p.1 + t, p.2.1, p.2.2) - R * R =
        (1 : CReal) * t * t + (2 : CReal) * (p.1 - cx) * t + (distSq (cx, cy, cz) p - R * R) := by
      dsimp only [distSq]
      rw [c_sub_sq_symm cx (p.1 + t), c_sub_sq_symm cx p.1]
      have h1 : p.1 + t - cx = (p.1 - cx) + t := by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
      rw [h1, c_sq_add_expand, CReal.one_mul]
      simp only [CReal.sub_eq_add_neg]; ac_rfl
    unfold SphereSolidBnd
    constructor
    · rintro ⟨htPos, h⟩; exact ⟨htPos, hEq.symm.trans (CReal.sub_eq_zero_iff.mpr h)⟩
    · rintro ⟨htPos, h⟩; exact ⟨htPos, CReal.sub_eq_zero_iff.mp (hEq.trans h)⟩

/-- **Flagship Sphere Corollary 1 (Disjoint Spheres — 0 Open Witness Bridges):**
For ANY two AABB-separated spheres enclosed by non-overlapping finite `IvBox3Keys` and ANY `op`,
discharges 15-node `BvhTree`, `hBvhModels`, `RaySamplesCoverSolids`, polar `WatertightSheets`,
`GeomBoundary = Boundary`, and `MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem sphere_disjoint_master_sound_set3 (op : BoolOp)
    {cxA cyA czA RA cxB cyB czB RB : Rat} {kA kB : IvBox3Keys}
    (hRA : 0 < RA) (hRB : 0 < RB) (hkA : kA.Wf) (hkB : kB.Wf)
    (hEncA : kA.toBox3Rat.xmin ≤ cxA - RA ∧ cxA + RA ≤ kA.toBox3Rat.xmax ∧
             kA.toBox3Rat.ymin ≤ cyA - RA ∧ cyA + RA ≤ kA.toBox3Rat.ymax ∧
             kA.toBox3Rat.zmin ≤ czA - RA ∧ czA + RA ≤ kA.toBox3Rat.zmax)
    (hEncB : kB.toBox3Rat.xmin ≤ cxB - RB ∧ cxB + RB ≤ kB.toBox3Rat.xmax ∧
             kB.toBox3Rat.ymin ≤ cyB - RB ∧ cyB + RB ≤ kB.toBox3Rat.ymax ∧
             kB.toBox3Rat.zmin ≤ czB - RB ∧ czB + RB ≤ kB.toBox3Rat.zmax)
    (hNoOv : IvBox3Keys.overlaps kA kB = false) :
    let SA := SphereSolidSet3 (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA) (CReal.ofRat RA)
    let SB := SphereSolidSet3 (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB) (CReal.ofRat RB)
    let BA := sphereBRepRef (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA) (CReal.ofRat RA)
    let BB := sphereBRepRef (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB) (CReal.ofRat RB)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    let nodesA :=
      (sphereFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
        (CReal.ofRat RA) kA).flatten
    let nodesB :=
      (sphereFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
        (CReal.ofRat RB) kB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) := by
  intro SA SB BA BB SC BC nodesA nodesB
  have hRA_R : (0 : CReal) < CReal.ofRat RA := cReal_ofRat_lt_iff.mpr hRA
  have hRB_R : (0 : CReal) < CReal.ofRat RB := cReal_ofRat_lt_iff.mpr hRB
  have hRegA := sphereSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxA) (cy := CReal.ofRat cyA) (cz := CReal.ofRat czA) hRA_R
  have hRegB := sphereSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxB) (cy := CReal.ofRat cyB) (cz := CReal.ofRat czB) hRB_R
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs; simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact sphereBRepRef_watertight _ _ _ _ s h1
      · exact sphereBRepRef_watertight _ _ _ _ s h2
    · intro s hs; simp [BC] at hs
    · exact sphereBRepRef_watertight _ _ _ _
  have ⟨hLA, hBboxA, hRootEncA⟩ := sphereFaceBvhTree_sound hRA hkA hEncA
  have ⟨hLB, hBboxB, hRootEncB⟩ := sphereFaceBvhTree_sound hRB hkB hEncB
  let tA :=
    sphereFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA) (CReal.ofRat RA) kA
  let tB :=
    sphereFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB) (CReal.ofRat RB) kB
  have hWfA := bvhTree_flatten_coverWf tA
  have hWfB := bvhTree_flatten_coverWf tB
  have hSndA := bvhTree_flatten_boxSound hLA
  have hSndB := bvhTree_flatten_boxSound hLB
  have haPos := bvhTree_flatten_length_pos tA
  have hbPos := bvhTree_flatten_length_pos tB
  have hLeafDisj : BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] := by
    apply bvhLeafDisjCert_of_ivBox3_no_overlap hSndA hSndB
    intro it hit; simp only [List.mem_singleton] at hit; rw [hit]
    refine ⟨haPos, hbPos, ?_⟩
    dsimp only [mkRootLeafDisjointItem, nodesA, nodesB, BvhTree.flatten]
    rw [(bvhTree_flattenAt_head tA 0 haPos).1, (bvhTree_flattenAt_head tB 0 hbPos).1,
      hBboxA, hBboxB]
    exact hNoOv
  have hRootDisj :=
    bvhRootDisj_of_coverSteps hWfA hWfB hLeafDisj (bvhCoverStepsValid_rootLeaf haPos hbPos)
  have hDisjSolids : SetDisjoint3 SA SB := by
    have hBoxDisj := ivbox3Keys_overlaps_false_sound kA kB hkA hkB hNoOv
    intro p hpA hpB
    have liftBox : ∀ (cx cy cz R : Rat) (k : IvBox3Keys),
        (k.toBox3Rat.xmin ≤ cx - R ∧ cx + R ≤ k.toBox3Rat.xmax ∧
         k.toBox3Rat.ymin ≤ cy - R ∧ cy + R ≤ k.toBox3Rat.ymax ∧
         k.toBox3Rat.zmin ≤ cz - R ∧ cz + R ≤ k.toBox3Rat.zmax) →
        InBox3 p (sphereBox3Rat cx cy cz R) → InBox3 p k.toBox3Rat := fun _ _ _ _ _ hE hI =>
      ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.1) hI.1,
       CReal.le_trans hI.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.1) hI.2.2.1,
       CReal.le_trans hI.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.1) hI.2.2.2.2.1,
       CReal.le_trans hI.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.2)⟩
    exact hBoxDisj p (liftBox _ _ _ _ kA hEncA (sphereSolidSet3_sub_box hRA p hpA))
      (liftBox _ _ _ _ kB hEncB (sphereSolidSet3_sub_box hRB p hpB))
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
    (sphereBRepRef_geomBoundary_eq hRA_R) (sphereBRepRef_geomBoundary_eq hRB_R)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hWfA, hWfB, hSndA, hSndB, hLeafDisj, hW, hD, hEq⟩

/-! ## 5. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 SphereSolidSet3
#assert_std3 SphereSolidOpen
#assert_std3 SphereSolidBnd
#assert_std3 sphereBox3Rat
#assert_std3 sphereOctantPatch
#assert_std3 sphereOctantPatch_eval
#assert_std3 sphereOctantPatch_on_sphere
#assert_std3 sphereOctantFace
#assert_std3 sphereFaces
#assert_std3 spherePolarHalfEdges
#assert_std3 sphereSheet
#assert_std3 sphereVerts
#assert_std3 sphereBRepRef
#assert_std3 sphereBRepRef_watertight
#assert_std3 sphereSolidSet3_isClosed3
#assert_std3 sphereSolidSet3_interior_eq
#assert_std3 sphereSolidSet3_isRegularClosed
#assert_std3 sphereSolidSet3_boundary_eq
#assert_std3 sphereBRepRef_geomBoundary_eq
#assert_std3 sphereBRepRef_ctrlInBox
#assert_std3 sphereSolidSet3_sub_box
#assert_std3 sphereFaceBvhTree
#assert_std3 sphereFaceBvhTree_sound
#assert_std3 sphere_ray_crossing_parity
#assert_std3 sphere_disjoint_master_sound_set3

end LeanQbe.T.Examples.BRep.Proofs
