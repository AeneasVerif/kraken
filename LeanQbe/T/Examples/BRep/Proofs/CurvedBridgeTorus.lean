/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeStereo
public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeCyl
public import LeanQbe.T.Examples.BRep.Proofs.CurvedBridgeCylSphere
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Curved Witness-Bridge Discharges: Exact Degree-4 Genus-1 Torus
  (`BRep/Proofs/CurvedBridgeTorus.lean`)

Zero-Mathlib (`<= std3`, `0` sorry, `0` ISA imports, `100%` `#assert_std3`) production module
discharging polar quartic factorization, AABB + central-hole emptiness, 16-patch stereographic
quartic pullback, genus-1 `WatertightSheets` (`V=16, E=32, F=16, 64 HEs, χ=0`),
`GeomBoundary torusBRepRef = Boundary TorusSolidSet3`, 31-node `BvhTree` / `hBvhModels`,
quartic ray parity, and end-to-end `MasterSoundness` discharges for both AABB-separated tori
and a coaxial cylinder threaded through the torus central hole (overlapping AABBs!).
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

private theorem c_four_eq : (4 : CReal) = (2 : CReal) * 2 := by
  change CReal.ofRat (4 : Rat) = CReal.ofRat 2 * CReal.ofRat 2
  rw [← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by
    change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul])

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

private theorem c_le_of_sub_nonpos {a b : CReal} (h : a - b ≤ 0) : a ≤ b := by
  have h1 := CReal.add_le_add_right b h
  rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
    CReal.zero_add] at h1

private theorem c_sub_nonpos_of_le {a b : CReal} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem c_lt_of_sub_neg {a b : CReal} (h : a - b < 0) : a < b := by
  have h1 := c_add_lt_r b h
  rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
    CReal.zero_add] at h1

private theorem c_neg_nonneg {a : CReal} (h : a ≤ 0) : (0 : CReal) ≤ -a := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_nonpos {a : CReal} (h : 0 ≤ a) : -a ≤ (0 : CReal) := by
  have h1 := CReal.neg_le_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => by
    have h1 := congrArg Neg.neg heq; rw [CReal.neg_neg, CReal.neg_neg] at h1; exact h.2 h1.symm⟩

private theorem c_neg_pos {a : CReal} (h : a < 0) : (0 : CReal) < -a := by
  have h1 := c_neg_lt_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_lt_zero {a : CReal} (h : (0 : CReal) < a) : -a < (0 : CReal) := by
  have h1 := c_neg_lt_neg h; rwa [CReal.neg_zero] at h1

private theorem c_neg_mul_neg (a b : CReal) : (-a) * (-b) = a * b := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

private theorem c_sub_add_cancel (a b : CReal) : a - b + b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]

private theorem c_add_sub_cancel (a b : CReal) : a + b - b = a := by
  rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]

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

private theorem c_diff_sq (a b : CReal) : (a - b) * (a + b) = a * a - b * b := by
  rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm b a]
  simp only [CReal.sub_eq_add_neg, CReal.neg_add]
  calc a * a + a * b + (-(a * b) + -(b * b))
      = (a * b + -(a * b)) + (a * a + -(b * b)) := by ac_rfl
    _ = a * a + -(b * b) := by rw [CReal.add_neg_cancel, CReal.zero_add]

private theorem c_sq_add_expand (a b : CReal) :
    (a + b) * (a + b) = a * a + (2 : CReal) * (a * b) + b * b := by
  rw [c_two_eq, CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.add_mul, CReal.one_mul]; ac_rfl

private theorem c_sq_sub_expand (a b : CReal) :
    (a - b) * (a - b) = a * a - (2 : CReal) * (a * b) + b * b := by
  rw [c_two_eq, CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.add_mul, CReal.one_mul]
  simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl

private theorem c_one_lt_one_add_sq {s : CReal} (hs : (0 : CReal) < s) :
    (1 : CReal) < ((1 : CReal) + s) * ((1 : CReal) + s) := by
  rw [c_sq_add_expand, CReal.one_mul, CReal.one_mul]
  have h1 : (0 : CReal) < (2 : CReal) * s + s * s := by
    have h := c_add_lt_le (cReal_mul_pos c_two_pos hs) (CReal.sq_nonneg s)
    rwa [CReal.add_zero] at h
  have h2 := c_add_lt_l (1 : CReal) h1
  rwa [CReal.add_zero, ← CReal.add_assoc] at h2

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

private theorem c_rad_diff_le {dx dy qdx qdy ρ ρq : CReal}
    (hρnn : (0 : CReal) ≤ ρ) (hρqnn : (0 : CReal) ≤ ρq)
    (hρSq : ρ * ρ = dx * dx + dy * dy) (hρqSq : ρq * ρq = qdx * qdx + qdy * qdy) :
    (ρ - ρq) * (ρ - ρq) ≤ (dx - qdx) * (dx - qdx) + (dy - qdy) * (dy - qdy) := by
  have hcs : (dx * qdx + dy * qdy) * (dx * qdx + dy * qdy) ≤ (ρ * ρq) * (ρ * ρq) := by
    have hprod : (dx * dx + dy * dy) * (qdx * qdx + qdy * qdy) = (ρ * ρq) * (ρ * ρq) := by
      rw [← hρSq, ← hρqSq]; ac_rfl
    exact hprod ▸ c_lagrange_2d dx dy qdx qdy
  have hdot : dx * qdx + dy * qdy ≤ ρ * ρq :=
    (cReal_le_of_sq_le_sq (CReal.mul_nonneg hρnn hρqnn) hcs).2
  have h1 : (dx - qdx) * (dx - qdx) + (dy - qdy) * (dy - qdy) =
      ρ * ρ + ρq * ρq - (2 : CReal) * (dx * qdx + dy * qdy) := by
    rw [c_sq_sub_expand dx qdx, c_sq_sub_expand dy qdy, CReal.mul_add, hρSq, hρqSq]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add]; ac_rfl
  rw [h1, c_sq_sub_expand ρ ρq]
  have h2 := CReal.neg_le_neg (CReal.mul_le_mul_of_nonneg_left hdot c_two_pos.1)
  have h3 := CReal.add_le_add_left (ρ * ρ + ρq * ρq) h2
  have hlhs : ρ * ρ + ρq * ρq + -((2 : CReal) * (ρ * ρq)) =
      ρ * ρ - (2 : CReal) * (ρ * ρq) + ρq * ρq := by
    rw [CReal.sub_eq_add_neg]; ac_rfl
  rwa [hlhs, ← CReal.sub_eq_add_neg] at h3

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

/-! ## 5. Exact Degree-4 Quartic Torus (`(x² + y² + z² + R² - r²)² ≤ 4 R² (x² + y²)`) -/

/-- Exact degree-4 quartic implicit polynomial of a Z-axis torus centered at `(cx, cy, cz)` with
major radius `R` and minor tube radius `r` (`0 < r < R`). -/
@[expose] public noncomputable def torusQuartic (cx cy cz R r : CReal) (p : Pt3) : CReal :=
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  let s := dx * dx + dy * dy + dz * dz + R * R - r * r
  s * s - (4 : CReal) * R * R * (dx * dx + dy * dy)

/-- Closed solid torus `torusQuartic cx cy cz R r p ≤ 0` in `ℝ³`. -/
@[expose] public def TorusSolidSet3 (cx cy cz R r : CReal) : Set3 :=
  fun p => torusQuartic cx cy cz R r p ≤ 0

/-- Open interior of the solid torus `torusQuartic cx cy cz R r p < 0`. -/
@[expose] public def TorusSolidOpen (cx cy cz R r : CReal) : Set3 :=
  fun p => torusQuartic cx cy cz R r p < 0

/-- Exact degree-4 quartic torus boundary surface `torusQuartic cx cy cz R r p = 0`. -/
@[expose] public def TorusSolidBnd (cx cy cz R r : CReal) : Set3 :=
  fun p => torusQuartic cx cy cz R r p = 0

/-- Tight enclosing rational AABB `[cx-(R+r), cx+(R+r)] × [cy-(R+r), cy+(R+r)] × [cz-r, cz+r]`. -/
@[expose] public noncomputable def torusBox3Rat (cx cy cz R r : Rat) : Box3Rat :=
  { xmin := cx - (R + r), xmax := cx + (R + r)
    ymin := cy - (R + r), ymax := cy + (R + r)
    zmin := cz - r, zmax := cz + r }

/-- **Exact Polar Factorization of the Degree-4 Quartic Torus Polynomial:**
with `ρ = √((x - cx)² + (y - cy)²)`,
`torusQuartic cx cy cz R r p = ((ρ - R)² + (z - cz)² - r²) * ((ρ + R)² + (z - cz)² - r²)`! -/
public theorem torusQuartic_factor_polar (cx cy cz R r : CReal) (p : Pt3) :
    let dx := p.1 - cx
    let dy := p.2.1 - cy
    let dz := p.2.2 - cz
    let ρ := cSqrt (dx * dx + dy * dy)
    torusQuartic cx cy cz R r p =
      ((ρ - R) * (ρ - R) + dz * dz - r * r) * ((ρ + R) * (ρ + R) + dz * dz - r * r) := by
  intro dx dy dz ρ
  have hρSq : ρ * ρ = dx * dx + dy * dy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
  unfold torusQuartic; dsimp only [dx, dy, dz] at hρSq ⊢
  rw [← hρSq]
  have h4 : (4 : CReal) * R * R * (ρ * ρ) = ((2 : CReal) * R * ρ) * ((2 : CReal) * R * ρ) := by
    rw [c_four_eq]; ac_rfl
  rw [h4, ← c_diff_sq]
  congr 1
  · rw [c_sq_sub_expand ρ R]; simp only [CReal.sub_eq_add_neg]; ac_rfl
  · rw [c_sq_add_expand ρ R]; simp only [CReal.sub_eq_add_neg]; ac_rfl

private theorem torus_outer_factor_pos {R r ρ dz : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) (hρ : (0 : CReal) ≤ ρ) :
    (0 : CReal) < (ρ + R) * (ρ + R) + dz * dz - r * r := by
  have hRpos : (0 : CReal) < R := c_lt_tr hr hrR
  have hRle : R ≤ ρ + R := by have h := CReal.add_le_add_right R hρ; rwa [CReal.zero_add] at h
  have h1 : R * R ≤ (ρ + R) * (ρ + R) := cReal_sq_le_sq_of_nonneg hRpos.1 hRle
  have h2 : r * r < R * R := cReal_sq_lt_sq_of_nonneg hr.1 hrR
  have h3 : (0 : CReal) ≤ dz * dz := CReal.sq_nonneg dz
  have h4 : r * r < (ρ + R) * (ρ + R) + dz * dz := by
    have h := CReal.add_le_add_left ((ρ + R) * (ρ + R)) h3; rw [CReal.add_zero] at h
    exact c_lt_le (c_lt_le h2 h1) h
  exact c_sub_pos h4

/-- **Polar-Sign Equivalence for the Degree-4 Quartic Torus:** since `(ρ + R)² + dz² - r² > 0`
strictly everywhere when `0 < r < R`, the degree-4 quartic has the EXACT same sign (`≤ 0`, `< 0`,
`= 0`) as the tube cross-section quadratic `(ρ - R)² + dz² - r²`! -/
public theorem torusQuartic_sign_iff_polar {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) (p : Pt3) :
    let ρ := cSqrt ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    let q := (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r
    (torusQuartic cx cy cz R r p ≤ 0 ↔ q ≤ 0) ∧
    (torusQuartic cx cy cz R r p < 0 ↔ q < 0) ∧
    (torusQuartic cx cy cz R r p = 0 ↔ q = 0) := by
  intro ρ q
  have hfac := torusQuartic_factor_polar cx cy cz R r p
  have hpos := torus_outer_factor_pos (dz := p.2.2 - cz) hr hrR
    (cSqrt_nonneg ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)))
  let f2 := (ρ + R) * (ρ + R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r
  change torusQuartic cx cy cz R r p = q * f2 at hfac
  change (0 : CReal) < f2 at hpos
  rw [hfac]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hle
    apply Classical.byContradiction; intro hgt
    exact c_not_le_of_lt (cReal_mul_pos (c_lt_of_not_le hgt) hpos) hle
  · intro hle
    have h := CReal.mul_le_mul_of_nonneg_right hle hpos.1; rwa [CReal.zero_mul] at h
  · intro hlt
    apply Classical.byContradiction; intro hge
    exact c_not_le_of_lt hlt (CReal.mul_nonneg (c_le_of_not_lt hge) hpos.1)
  · intro hlt
    have h := at_mul_lt_of_pos_right hlt hpos; rwa [CReal.zero_mul] at h
  · intro h0
    rcases CReal.mul_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hpos.2.symm
  · intro h0; rw [h0, CReal.zero_mul]

/-- **Exact Torus AABB Enclosure & Central-Hole Emptiness:**
every point `p ∈ TorusSolidSet3 cx cy cz R r` (`0 < r < R`) lies strictly inside
`torusBox3Rat cx cy cz R r` AND strictly outside the open central donut cylinder of radius `R - r`
(`(R - r)² ≤ (p.1 - cx)² + (p.2.1 - cy)²`)! -/
public theorem torusSolidSet3_aabb_and_hole {cx cy cz R r : Rat}
    (hr : 0 < r) (hrR : r < R) (p : Pt3)
    (hp : TorusSolidSet3 (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
      (CReal.ofRat R) (CReal.ofRat r) p) :
    InBox3 p (torusBox3Rat cx cy cz R r) ∧
    (CReal.ofRat R - CReal.ofRat r) * (CReal.ofRat R - CReal.ofRat r) ≤
      (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
        (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy) := by
  have hrC : (0 : CReal) < CReal.ofRat r := cReal_ofRat_lt_iff.mpr hr
  have hrRC : CReal.ofRat r < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hrR
  have hRC : (0 : CReal) < CReal.ofRat R := c_lt_tr hrC hrRC
  let ρ := cSqrt ((p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
    (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy))
  have hρSq : ρ * ρ = (p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx) +
      (p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy) :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
  have hpol : (ρ - CReal.ofRat R) * (ρ - CReal.ofRat R) +
      (p.2.2 - CReal.ofRat cz) * (p.2.2 - CReal.ofRat cz) ≤ CReal.ofRat r * CReal.ofRat r :=
    c_le_of_sub_nonpos ((torusQuartic_sign_iff_polar hrC hrRC p).1.mp hp)
  have hdzB := cReal_le_of_sq_le_sq hrC.1 (CReal.le_trans
    (by have h := CReal.add_le_add_right ((p.2.2 - CReal.ofRat cz) * (p.2.2 - CReal.ofRat cz))
          (CReal.sq_nonneg (ρ - CReal.ofRat R))
        rwa [CReal.zero_add] at h) hpol)
  have hρB := cReal_le_of_sq_le_sq hrC.1 (CReal.le_trans
    (by have h := CReal.add_le_add_left ((ρ - CReal.ofRat R) * (ρ - CReal.ofRat R))
          (CReal.sq_nonneg (p.2.2 - CReal.ofRat cz))
        rwa [CReal.add_zero] at h) hpol)
  have hsh : ∀ {c d x : CReal}, -d ≤ x - c ∧ x - c ≤ d → c - d ≤ x ∧ x ≤ c + d := fun {c d x} h =>
    ⟨by have h1 := CReal.add_le_add_left c h.1
        rwa [← CReal.sub_eq_add_neg, CReal.add_comm c, c_sub_add_cancel] at h1,
     by have h1 := CReal.add_le_add_left c h.2
        rwa [CReal.add_comm c (x - c), c_sub_add_cancel] at h1⟩
  have ⟨hρGe, hρLe⟩ := hsh hρB
  have hρ2Le : ρ * ρ ≤ (CReal.ofRat R + CReal.ofRat r) * (CReal.ofRat R + CReal.ofRat r) :=
    cReal_sq_le_sq_of_nonneg (cSqrt_nonneg _) hρLe
  have hρ2Ge : (CReal.ofRat R - CReal.ofRat r) * (CReal.ofRat R - CReal.ofRat r) ≤ ρ * ρ :=
    cReal_sq_le_sq_of_nonneg (CReal.sub_nonneg_iff.mpr hrRC.1) hρGe
  have hRr_nn : (0 : CReal) ≤ CReal.ofRat R + CReal.ofRat r := CReal.add_nonneg hRC.1 hrC.1
  rw [hρSq] at hρ2Le
  have hdxB := cReal_le_of_sq_le_sq hRr_nn (CReal.le_trans
    (by have h := CReal.add_le_add_left ((p.1 - CReal.ofRat cx) * (p.1 - CReal.ofRat cx))
          (CReal.sq_nonneg (p.2.1 - CReal.ofRat cy))
        rwa [CReal.add_zero] at h) hρ2Le)
  have hdyB := cReal_le_of_sq_le_sq hRr_nn (CReal.le_trans
    (by have h := CReal.add_le_add_right ((p.2.1 - CReal.ofRat cy) * (p.2.1 - CReal.ofRat cy))
          (CReal.sq_nonneg (p.1 - CReal.ofRat cx))
        rwa [CReal.zero_add] at h) hρ2Le)
  refine ⟨?_, by rw [← hρSq]; exact hρ2Ge⟩
  simp only [InBox3, torusBox3Rat, CReal.ofRat_sub, CReal.ofRat_add]
  have ⟨hx1, hx2⟩ := hsh hdxB
  have ⟨hy1, hy2⟩ := hsh hdyB
  have ⟨hz1, hz2⟩ := hsh hdzB
  exact ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩

/-- Pure-`ℚ` stereographic `(1, 1, 2) × (1, 1, 2)` bidegree-`(2, 2)` rational Bézier patch on the
degree-4 quartic torus (`(sx, sy) ∈ {±1}²` major quadrant, `(sr, sz) ∈ {±1}²` minor tube quadrant;
weights `∈ {1, 2, 4} > 0`, ZERO `√2`!). -/
@[expose] public noncomputable def torusPatch (cx cy cz R r sx sy sr sz : CReal) : RatBezierPatch :=
  { degU := 2
    degV := 2
    ctrl := fun i j =>
      let ρj := R + sr * r * stereoCx j
      { x := cx + sx * stereoCx i * ρj
        y := cy + sy * stereoSy i * ρj
        z := cz + sz * r * stereoSy j
        w := stereoW i * stereoW j } }

/-- Exact closed-form evaluation of `torusPatch` over `CReal`! -/
public theorem torusPatch_eval (cx cy cz R r sx sy sr sz u v : CReal) :
    (torusPatch cx cy cz R r sx sy sr sz).eval u v =
      (cx + sx * (R + sr * r * stereoCos v) * stereoCos u,
       cy + sy * (R + sr * r * stereoCos v) * stereoSin u,
       cz + sz * r * stereoSin v) := by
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
    RatBezierPatch.evalNumY, RatBezierPatch.evalNumZ, sumUpTo, torusPatch,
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
    conv => rhs; rw [← c_stereo_wsum u, ← c_stereo_wsum v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_add, CReal.add_mul]; ac_rfl
  rw [hden]
  have hnx :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cx + sx * 1 * (R + sr * r * 0))) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cx + sx * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cx + sx * 1 * (R + sr * r * 0))) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cx + sx * 0 * (R + sr * r * 1)) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cx + sx * 0 * (R + sr * r * 1)) +
          u * u * (v * v) * (2 * 2) * (cx + sx * 0 * (R + sr * r * 0))) =
      cx * ((1 + u * u) * (1 + v * v)) +
        sx * (R * (1 + v * v) + sr * r * (1 - v * v)) * (1 - u * u) := by
    conv => rhs; rw [← c_stereo_wsum u, ← c_stereo_wsum v, ← c_stereo_cos_w u, ← c_stereo_cos_w v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_zero, CReal.zero_mul, CReal.add_zero,
      CReal.mul_add, CReal.add_mul]; ac_rfl
  have hny :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * 0 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * 0 * (R + sr * r * 1)) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cy + sy * 0 * (R + sr * r * 0))) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cy + sy * 1 * (R + sr * r * 0))) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cy + sy * 1 * (R + sr * r * 1)) +
          u * u * (v * v) * (2 * 2) * (cy + sy * 1 * (R + sr * r * 0))) =
      cy * ((1 + u * u) * (1 + v * v)) +
        sy * (R * (1 + v * v) + sr * r * (1 - v * v)) * ((2 : CReal) * u) := by
    conv => rhs; rw [← c_stereo_sin_w u, ← c_stereo_wsum u, ← c_stereo_wsum v, ← c_stereo_cos_w v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_zero, CReal.zero_mul, CReal.add_zero,
      CReal.mul_add, CReal.add_mul]; ac_rfl
  have hnz :
      ((1 - u) * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * r * 0) +
          (1 - u) * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * r * 1) +
          (1 - u) * (1 - u) * (v * v) * (1 * 2) * (cz + sz * r * 1)) +
        (2 * u * (1 - u) * ((1 - v) * (1 - v)) * (1 * 1) * (cz + sz * r * 0) +
          2 * u * (1 - u) * (2 * v * (1 - v)) * (1 * 1) * (cz + sz * r * 1) +
          2 * u * (1 - u) * (v * v) * (1 * 2) * (cz + sz * r * 1)) +
        (u * u * ((1 - v) * (1 - v)) * (2 * 1) * (cz + sz * r * 0) +
          u * u * (2 * v * (1 - v)) * (2 * 1) * (cz + sz * r * 1) +
          u * u * (v * v) * (2 * 2) * (cz + sz * r * 1)) =
      cz * ((1 + u * u) * (1 + v * v)) + sz * r * (1 + u * u) * ((2 : CReal) * v) := by
    conv => rhs; rw [← c_stereo_sin_w v, ← c_stereo_wsum u, ← c_stereo_wsum v]
    simp only [CReal.one_mul, CReal.mul_one, CReal.mul_zero, CReal.add_zero,
      CReal.mul_add, CReal.add_mul]; ac_rfl
  rw [hnx, hny, hnz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      hinvProd]
    calc
      (cx * ((1 + u * u) * (1 + v * v)) +
          sx * (R * (1 + v * v) + sr * r * (1 - v * v)) * (1 - u * u)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cx * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sx * (R * ((1 + v * v) * (1 + v * v)⁻¹) +
                sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) * ((1 - u * u) * (1 + u * u)⁻¹) := by
                simp only [CReal.add_mul, CReal.mul_add]; ac_rfl
      _ = cx + sx * (R + sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) *
            ((1 - u * u) * (1 + u * u)⁻¹) := by
            rw [hcanU, hcanV, CReal.mul_one, CReal.mul_one, CReal.mul_one]
  · simp only [stereoSin, stereoCos]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      CReal.div_eq_mul_inv, hinvProd]
    calc
      (cy * ((1 + u * u) * (1 + v * v)) +
          sy * (R * (1 + v * v) + sr * r * (1 - v * v)) * ((2 : CReal) * u)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cy * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sy * (R * ((1 + v * v) * (1 + v * v)⁻¹) +
                sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) *
                (((2 : CReal) * u) * (1 + u * u)⁻¹) := by
                simp only [CReal.add_mul, CReal.mul_add]; ac_rfl
      _ = cy + sy * (R + sr * r * ((1 - v * v) * (1 + v * v)⁻¹)) *
            (((2 : CReal) * u) * (1 + u * u)⁻¹) := by
            rw [hcanU, hcanV, CReal.mul_one, CReal.mul_one, CReal.mul_one]
  · simp only [stereoSin]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, hinvProd]
    calc
      (cz * ((1 + u * u) * (1 + v * v)) + sz * r * (1 + u * u) * ((2 : CReal) * v)) *
          ((1 + u * u)⁻¹ * (1 + v * v)⁻¹)
          = cz * (((1 + u * u) * (1 + u * u)⁻¹) * ((1 + v * v) * (1 + v * v)⁻¹)) +
              sz * r * ((1 + u * u) * (1 + u * u)⁻¹) * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by
            rw [CReal.add_mul]; congr 1 <;> ac_rfl
      _ = cz + sz * r * (((2 : CReal) * v) * (1 + v * v)⁻¹) := by
            rw [hcanU, hcanV, CReal.mul_one, CReal.mul_one, CReal.mul_one]

/-- **Exact Degree-4 Implicitization of `torusPatch`:** EVERY point on EVERY stereographic
`(2, 2)` torus patch satisfies `torusQuartic cx cy cz R r p = 0` identically! -/
public theorem torusPatch_on_quartic {cx cy cz R r sx sy sr sz : CReal}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hsr : sr = 1 ∨ sr = -1) (hsz : sz = 1 ∨ sz = -1) (u v : CReal) :
    torusQuartic cx cy cz R r ((torusPatch cx cy cz R r sx sy sr sz).eval u v) = 0 := by
  rw [torusPatch_eval]
  dsimp only [torusQuartic]
  have hx2 : sx * sx = 1 := by
    rcases hsx with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hy2 : sy * sy = 1 := by
    rcases hsy with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hr2 : sr * sr = 1 := by
    rcases hsr with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hz2 : sz * sz = 1 := by
    rcases hsz with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
  have hu := stereo_unit_circle u
  have hv := stereo_unit_circle v
  let ρv := R + sr * r * stereoCos v
  have hxy : (cx + sx * ρv * stereoCos u - cx) * (cx + sx * ρv * stereoCos u - cx) +
      (cy + sy * ρv * stereoSin u - cy) * (cy + sy * ρv * stereoSin u - cy) = ρv * ρv := by
    rw [CReal.add_comm cx, c_add_sub_cancel, CReal.add_comm cy, c_add_sub_cancel]
    calc
      _ = (ρv * ρv) * ((sx * sx) * (stereoCos u * stereoCos u) +
            (sy * sy) * (stereoSin u * stereoSin u)) := by
            conv => rhs; rw [CReal.mul_add]
            congr 1 <;> ac_rfl
      _ = (ρv * ρv) * (stereoCos u * stereoCos u + stereoSin u * stereoSin u) := by
            rw [hx2, hy2, CReal.one_mul, CReal.one_mul]
      _ = ρv * ρv := by rw [hu, CReal.mul_one]
  have hzsq : (cz + sz * r * stereoSin v - cz) * (cz + sz * r * stereoSin v - cz) =
      r * r * (stereoSin v * stereoSin v) := by
    rw [CReal.add_comm cz, c_add_sub_cancel]
    calc
      _ = (sz * sz) * (r * r) * (stereoSin v * stereoSin v) := by ac_rfl
      _ = r * r * (stereoSin v * stereoSin v) := by rw [hz2, CReal.one_mul]
  rw [hxy, hzsq]
  have hsEq : ρv * ρv + r * r * (stereoSin v * stereoSin v) + R * R - r * r =
      (2 : CReal) * R * ρv := by
    dsimp only [ρv]
    calc
      (R + sr * r * stereoCos v) * (R + sr * r * stereoCos v) +
          r * r * (stereoSin v * stereoSin v) + R * R - r * r
          = (2 : CReal) * R * (R + sr * r * stereoCos v) +
              (r * r) * ((sr * sr) * (stereoCos v * stereoCos v) +
                stereoSin v * stereoSin v - 1) := by
              rw [c_sq_add_expand R (sr * r * stereoCos v), CReal.mul_add ((2 : CReal) * R),
                CReal.mul_sub (r * r), CReal.mul_add (r * r), CReal.mul_one, c_two_eq]
              simp only [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg]
              ac_rfl
      _ = (2 : CReal) * R * (R + sr * r * stereoCos v) +
            (r * r) * (stereoCos v * stereoCos v + stereoSin v * stereoSin v - 1) := by
            rw [hr2, CReal.one_mul]
      _ = (2 : CReal) * R * (R + sr * r * stereoCos v) := by
            rw [hv, CReal.sub_self, CReal.mul_zero, CReal.add_zero]
  rw [hsEq]
  have h4 : (4 : CReal) * R * R * (ρv * ρv) = (2 : CReal) * R * ρv * ((2 : CReal) * R * ρv) := by
    rw [c_four_eq]; ac_rfl
  rw [h4, CReal.sub_self]

/-- Exact polynomial outward normal of the quartic torus (`∇ torusQuartic / 4`, zero `sqrt`):
points outward (`+X`) at the outer equator `ρ = R + r` and away from the solid into the central
hole (`-X`) at the inner equator `ρ = R - r`! -/
@[expose] public noncomputable def torusQuarticOutNormal
    (cx cy cz R r : CReal) (p : Pt3) : Pt3 :=
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  let s := dx * dx + dy * dy + dz * dz + R * R - r * r
  ((s - (2 : CReal) * R * R) * dx, (s - (2 : CReal) * R * R) * dy, s * dz)

/-- **Torus Outward-Normal Equator Sign Verification:** proves `torusQuarticOutNormal` points
strictly outward (`> 0` in X) at the outer equator `(cx + R + r, cy, cz)` and strictly into the
central hole (`< 0` in X, i.e., away from the torus solid) at the inner equator
`(cx + R - r, cy, cz)` whenever `0 < r < R`. -/
public theorem torusQuarticOutNormal_equator_signs {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    (0 : CReal) < (torusQuarticOutNormal cx cy cz R r (cx + R + r, cy, cz)).1 ∧
    (torusQuarticOutNormal cx cy cz R r (cx + R - r, cy, cz)).1 < (0 : CReal) := by
  have hR : (0 : CReal) < R := c_lt_tr hr hrR
  have hRr : (0 : CReal) < R + r := cReal_add_pos hR hr
  have hRmr : (0 : CReal) < R - r := c_sub_pos hrR
  have h2Rr : (0 : CReal) < (2 : CReal) * R * r :=
    cReal_mul_pos (cReal_mul_pos c_two_pos hR) hr
  constructor
  · have hEq : (torusQuarticOutNormal cx cy cz R r (cx + R + r, cy, cz)).1 =
        ((2 : CReal) * R * r) * (R + r) := by
      dsimp only [torusQuarticOutNormal]
      have hdx : cx + R + r - cx = R + r := by
        rw [CReal.add_assoc, CReal.add_comm cx, c_add_sub_cancel]
      rw [hdx, CReal.sub_self, CReal.sub_self, CReal.mul_zero, CReal.add_zero, CReal.add_zero,
        c_sq_add_expand R r]
      congr 1
      rw [c_two_eq]
      simp only [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.neg_add]
      calc R * R + (R * r + R * r) + r * r + R * R + -(r * r) + (-(R * R) + -(R * R))
          = (R * R + -(R * R)) + (R * R + -(R * R)) + (r * r + -(r * r)) + (R * r + R * r) := by
              ac_rfl
        _ = R * r + R * r := by
            rw [CReal.add_neg_cancel, CReal.add_neg_cancel,
              CReal.zero_add, CReal.zero_add, CReal.zero_add]
    rw [hEq]; exact cReal_mul_pos h2Rr hRr
  · have hEq : (torusQuarticOutNormal cx cy cz R r (cx + R - r, cy, cz)).1 =
        -(((2 : CReal) * R * r) * (R - r)) := by
      dsimp only [torusQuarticOutNormal]
      have hdx : cx + R - r - cx = R - r := by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        calc cx + R + -r + -cx = (cx + -cx) + (R + -r) := by ac_rfl
          _ = R + -r := by rw [CReal.add_neg_cancel, CReal.zero_add]
      rw [hdx, CReal.sub_self, CReal.sub_self, CReal.mul_zero, CReal.add_zero, CReal.add_zero,
        c_sq_sub_expand R r, ← CReal.neg_mul]
      congr 1
      rw [c_two_eq]
      simp only [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.neg_add]
      calc R * R + (-(R * r) + -(R * r)) + r * r + R * R + -(r * r) + (-(R * R) + -(R * R))
          = (R * R + -(R * R)) + (R * R + -(R * R)) + (r * r + -(r * r)) +
            (-(R * r) + -(R * r)) := by ac_rfl
        _ = -(R * r) + -(R * r) := by
            rw [CReal.add_neg_cancel, CReal.add_neg_cancel,
              CReal.zero_add, CReal.zero_add, CReal.zero_add]
    rw [hEq]; exact c_neg_lt_zero (cReal_mul_pos h2Rr hRmr)

/-- One trimmed bidegree-`(2, 2)` torus face patch with exact quartic-gradient outward normal. -/
@[expose] public noncomputable def torusFace (cx cy cz R r sx sy sr sz : CReal) : TrimmedFaceRef :=
  { patch := torusPatch cx cy cz R r sx sy sr sz
    implEval := torusQuartic cx cy cz R r
    inUvDom := fun _ _ => True
    outNormal := torusQuarticOutNormal cx cy cz R r }

/-- All 16 stereographic `(2, 2)` faces covering a full genus-1 torus (4 major × 4 minor). -/
@[expose] public noncomputable def torusFaces (cx cy cz R r : CReal) : List TrimmedFaceRef :=
  let quadSigns : List (CReal × CReal) := [(1, 1), (-1, 1), (-1, -1), (1, -1)]
  quadSigns.flatMap fun (sx, sy) =>
    quadSigns.map fun (sr, sz) => torusFace cx cy cz R r sx sy sr sz

/-- Genuine 64-half-edge genus-1 periodic `4 × 4` quad topology (`V=16, E=32, F=16, χ=0`)! -/
@[expose] public def torus16HalfEdges : List HalfEdgeRef :=
  (List.range 4).flatMap fun a =>
    (List.range 4).flatMap fun b =>
      let an := (a + 1) % 4
      let ap := (a + 3) % 4
      let bn := (b + 1) % 4
      let bp := (b + 3) % 4
      let f := 4 * a + b
      let base := 4 * f
      let v00 := 4 * a + b
      let v10 := 4 * an + b
      let v11 := 4 * an + bn
      let v01 := 4 * a + bn
      let hBot := 4 * a + b
      let hTop := 4 * a + bn
      let vLft := 16 + 4 * a + b
      let vRgt := 16 + 4 * an + b
      [ ⟨v00, v10, v00, v10, hBot, hBot, f, 4 * (4 * a + bp) + 2, base + 1, base + 3, false⟩
      , ⟨v10, v11, v10, v11, vRgt, vRgt, f, 4 * (4 * an + b) + 3, base + 2, base + 0, false⟩
      , ⟨v11, v01, v11, v01, hTop, hTop, f, 4 * (4 * a + bn) + 0, base + 3, base + 1, false⟩
      , ⟨v01, v00, v01, v00, vLft, vLft, f, 4 * (4 * ap + b) + 1, base + 0, base + 2, false⟩ ]

private theorem torus16Check_eq_true :
    polarSheetTopoCheck torus16HalfEdges 16 32 16 = true := by decide

/-- Genus-1 watertight 16-face torus sheet (`V=16, E=32, F=16, 64 HEs, χ = 0`). -/
@[expose] public noncomputable def torusSheet (cx cy cz R r : CReal) : SheetRef :=
  { numTopoVerts := 16
    numTopoEdges := 32
    numInnerRings := 0
    halfEdges := torus16HalfEdges
    faces := torusFaces cx cy cz R r }

/-- Canonical `4 × 4` torus grid vertices (`v = 4 * a + b` matching `torus16HalfEdges`:
major azimuth `a ∈ {0,1,2,3}` × minor poloidal `b ∈ {0,1,2,3}`). -/
@[expose] public noncomputable def torusVerts (cx cy cz R r : CReal) : List Pt3 :=
  let dirs : List (CReal × CReal) := [(1, 0), (0, 1), (-1, 0), (0, -1)]
  dirs.flatMap fun (cθ, sθ) =>
    dirs.map fun (cφ, sφ) =>
      let ρ := R + r * cφ
      (cx + ρ * cθ, cy + ρ * sθ, cz + r * sφ)

@[expose] public noncomputable def torusBRepRef (cx cy cz R r : CReal) : BRepRef :=
  { geomVerts := torusVerts cx cy cz R r
    sheets := [torusSheet cx cy cz R r] }

/-- **Torus Genus-1 Watertightness (`WatertightSheets` with `eulerChar = 0`)!** -/
public theorem torusBRepRef_watertight (cx cy cz R r : CReal) :
    WatertightSheets (torusBRepRef cx cy cz R r) ∧
    (torusSheet cx cy cz R r).eulerChar = 0 := by
  have hflen : (torusSheet cx cy cz R r).faces.length = 16 := rfl
  have heul : (torusSheet cx cy cz R r).eulerChar = 0 := by
    unfold SheetRef.eulerChar; rw [hflen]; rfl
  refine ⟨fun s hs => ?_, heul⟩
  simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
  apply sheetIsWatertight_of_polarCheck
  · change 0 < torus16HalfEdges.length; decide
  · change torus16HalfEdges.length ≤ 0x1FFFFFFF; decide
  · change 0 < 16; decide
  · change 0 < 32; decide
  · rw [hflen]; decide
  · change (torus16HalfEdges.filter fun h => !h.isPoleEdge).length = 2 * 32; decide
  · rw [hflen]; exact torus16Check_eq_true
  · rw [heul]; decide
  · rw [heul]; decide

/-- **Torus Closedness (`IsClosed3`).** -/
public theorem torusSolidSet3_isClosed3 {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    IsClosed3 (TorusSolidSet3 cx cy cz R r) := by
  intro p hcl
  apply (torusQuartic_sign_iff_polar hr hrR p).1.mpr
  apply Classical.byContradiction; intro hgt
  let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
  let ρ := cSqrt (dx * dx + dy * dy)
  have hρnn : (0 : CReal) ≤ ρ := cSqrt_nonneg _
  have hρSq : ρ * ρ = dx * dx + dy * dy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
  let d2 := (ρ - R) * (ρ - R) + dz * dz
  have hr2Lt : r * r < d2 := by
    have h := c_lt_of_not_le hgt
    have h1 := c_add_lt_r (r * r) h
    rwa [CReal.zero_add, c_sub_add_cancel] at h1
  have hd2Pos : (0 : CReal) < d2 := c_lt_tr (cReal_mul_pos hr hr) hr2Lt
  let d := cSqrt d2
  have hdPos : (0 : CReal) < d := cSqrt_pos_of_pos_cb hd2Pos
  have hdSq : d * d = d2 := cSqrt_mul_self hd2Pos.1
  have hrLtd : r < d := by
    apply Classical.byContradiction; intro hle
    have hsq := cReal_sq_le_sq_of_nonneg hdPos.1 (c_le_of_not_lt hle)
    rw [hdSq] at hsq
    exact c_not_le_of_lt hr2Lt hsq
  let ε := (d - r) / (2 : CReal)
  have hεPos : (0 : CReal) < ε := cReal_half_pos (c_sub_pos hrLtd)
  obtain ⟨q, hqBall, hqMem⟩ := hcl ε hεPos
  let qdx := q.1 - cx; let qdy := q.2.1 - cy; let qdz := q.2.2 - cz
  let ρq := cSqrt (qdx * qdx + qdy * qdy)
  have hρqnn : (0 : CReal) ≤ ρq := cSqrt_nonneg _
  have hρqSq : ρq * ρq = qdx * qdx + qdy * qdy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg qdx) (CReal.sq_nonneg qdy))
  have hqPol : (ρq - R) * (ρq - R) + qdz * qdz ≤ r * r :=
    c_le_of_sub_nonpos ((torusQuartic_sign_iff_polar hr hrR q).1.mp hqMem)
  have h2dIneq : (ρ - ρq) * (ρ - ρq) ≤ (dx - qdx) * (dx - qdx) + (dy - qdy) * (dy - qdy) :=
    c_rad_diff_le hρnn hρqnn hρSq hρqSq
  have hTubeDistLt : (ρ - ρq) * (ρ - ρq) + (dz - qdz) * (dz - qdz) < ε * ε := by
    have hdsub : ∀ a b c : CReal, (a - c) - (b - c) = a - b := fun a b c => by
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      calc a + -c + (-b + c) = (c + -c) + (a + -b) := by ac_rfl
        _ = a + -b := by rw [CReal.add_neg_cancel, CReal.zero_add]
    dsimp only [dx, dy, dz, qdx, qdy, qdz] at h2dIneq ⊢
    rw [hdsub p.1 q.1 cx, hdsub p.2.1 q.2.1 cy] at h2dIneq
    rw [hdsub p.2.2 q.2.2 cz]
    exact c_le_lt (CReal.add_le_add_right ((p.2.2 - q.2.2) * (p.2.2 - q.2.2)) h2dIneq) hqBall
  let α := cSqrt ((ρq - R) * (ρq - R) + qdz * qdz)
  have hαnn : (0 : CReal) ≤ α := cSqrt_nonneg _
  have hαSq : α * α = (ρq - R) * (ρq - R) + qdz * qdz :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
  have hαLer : α ≤ r := (cReal_le_of_sq_le_sq hr.1 (by rw [hαSq]; exact hqPol)).2
  have hcs2 : ((ρq - R) * (ρ - ρq) + qdz * (dz - qdz)) *
      ((ρq - R) * (ρ - ρq) + qdz * (dz - qdz)) ≤ (r * ε) * (r * ε) := by
    have hlag := c_lagrange_2d (ρq - R) qdz (ρ - ρq) (dz - qdz)
    have h1 : (α * α) * ((ρ - ρq) * (ρ - ρq) + (dz - qdz) * (dz - qdz)) ≤ (r * r) * (ε * ε) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hTubeDistLt.1 (CReal.sq_nonneg α))
        (CReal.mul_le_mul_of_nonneg_right (cReal_sq_le_sq_of_nonneg hαnn hαLer) (CReal.sq_nonneg ε))
    rw [hαSq] at h1
    have heq : (r * r) * (ε * ε) = (r * ε) * (r * ε) := by ac_rfl
    exact CReal.le_trans hlag (heq ▸ h1)
  have hdot2 : (ρq - R) * (ρ - ρq) + qdz * (dz - qdz) ≤ r * ε :=
    (cReal_le_of_sq_le_sq (CReal.mul_nonneg hr.1 hεPos.1) hcs2).2
  have hdLt : d * d < (r + ε) * (r + ε) := by
    rw [hdSq, c_sq_add_expand r ε]; dsimp only [d2]
    have h1 : ρ - R = (ρq - R) + (ρ - ρq) := by
      rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.add_assoc, ← CReal.add_assoc (-ρq) ρq, CReal.neg_add_cancel, CReal.zero_add]
    have h2 : dz = qdz + (dz - qdz) := by rw [CReal.add_comm, c_sub_add_cancel]
    conv => lhs; rw [h1, h2]
    rw [c_norm2d_split]
    exact c_add_le_lt (c_add_le hqPol (CReal.mul_le_mul_of_nonneg_left hdot2 c_two_pos.1))
      hTubeDistLt
  have hdLtre := (cReal_lt_of_sq_lt_sq (cReal_add_pos hr hεPos) hdLt).2
  have hreLtd : r + ε < d := by
    have h := c_add_lt_l r (c_half_lt (c_sub_pos hrLtd))
    rwa [CReal.add_comm r (d - r), c_sub_add_cancel] at h
  exact c_not_le_of_lt hdLtre hreLtd.1

/-- **Torus Open Interior Characterization (`Interior (TorusSolidSet3) = TorusSolidOpen`).** -/
public theorem torusSolidSet3_interior_eq {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    SetEq3 (Interior (TorusSolidSet3 cx cy cz R r)) (TorusSolidOpen cx cy cz R r) := by
  intro p
  let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
  let ρ := cSqrt (dx * dx + dy * dy)
  have hρnn : (0 : CReal) ≤ ρ := cSqrt_nonneg _
  have hρSq : ρ * ρ = dx * dx + dy * dy :=
    cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
  constructor
  · rintro ⟨δ, hδ, hball⟩
    have hSelf := (torusQuartic_sign_iff_polar hr hrR p).1.mp (hball p (cReal_ball_self hδ))
    apply (torusQuartic_sign_iff_polar hr hrR p).2.1.mpr
    refine ⟨hSelf, fun heq => ?_⟩
    have hpolEq : (ρ - R) * (ρ - R) + dz * dz = r * r := CReal.sub_eq_zero_iff.mp heq
    have hρB := cReal_le_of_sq_le_sq (a := ρ - R) hr.1 (by
      rw [← hpolEq]; have h := CReal.add_le_add_left ((ρ - R) * (ρ - R)) (CReal.sq_nonneg dz)
      rwa [CReal.add_zero] at h)
    have hρGe : R - r ≤ ρ := by
      have h := CReal.add_le_add_left R hρB.1
      rwa [← CReal.sub_eq_add_neg, CReal.add_comm R, c_sub_add_cancel] at h
    have hρPos : (0 : CReal) < ρ := c_lt_le (c_sub_pos hrR) hρGe
    let lam1 := δ / ((2 : CReal) * r)
    let lam2 := (R - r) / ((2 : CReal) * r)
    have hlam1 : (0 : CReal) < lam1 := cReal_div_pos hδ (cReal_mul_pos c_two_pos hr)
    have hlam2 : (0 : CReal) < lam2 := cReal_div_pos (c_sub_pos hrR) (cReal_mul_pos c_two_pos hr)
    obtain ⟨lam, hlamPos, hlamLe1, hlamLe2⟩ := exists_min2_pos_cb hlam1 hlam2
    let ρ' := ρ + lam * (ρ - R)
    have hρ'Pos : (0 : CReal) < ρ' := by
      dsimp only [ρ']
      have h1 : lam * r ≤ (R - r) / (2 : CReal) := by
        have hle := CReal.mul_le_mul_of_nonneg_right hlamLe2 hr.1
        dsimp only [lam2] at hle; rwa [c_div_two_mul_eq hr] at hle
      have h2 : -(lam * r) ≤ lam * (ρ - R) := by
        have h := CReal.mul_le_mul_of_nonneg_left hρB.1 hlamPos.1; rwa [CReal.mul_neg] at h
      have h3 : -((R - r) / (2 : CReal)) ≤ lam * (ρ - R) :=
        CReal.le_trans (CReal.neg_le_neg h1) h2
      have h4 : (R - r) / (2 : CReal) ≤ ρ + lam * (ρ - R) := by
        have h := c_add_le hρGe h3
        have hlhs : R - r + -((R - r) / (2 : CReal)) = (R - r) / (2 : CReal) := by
          conv => lhs; arg 1; rw [← c_half_add_half (R - r)]
          rw [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
        rwa [hlhs] at h
      exact c_lt_le (cReal_half_pos (c_sub_pos hrR)) h4
    let q : Pt3 := (cx + (ρ' / ρ) * dx, cy + (ρ' / ρ) * dy, cz + (1 + lam) * dz)
    have hcanρ := cReal_div_cancel_right (a := ρ') hρPos.2.symm
    have hqBall : Ball p δ q := by
      unfold Ball
      have hratio : ρ' / ρ - 1 = lam * (ρ - R) / ρ := by
        dsimp only [ρ']; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.add_mul,
          CReal.mul_inv_cancel hρPos.2.symm, CReal.add_comm 1, c_add_sub_cancel]
      have hsubq : ∀ a c : CReal, a - (c + ρ' / ρ * (a - c)) = -(lam * (ρ - R) / ρ) * (a - c) :=
        fun a c => by
          have h1 : a - (c + ρ' / ρ * (a - c)) = -(ρ' / ρ - 1) * (a - c) := by
            rw [CReal.neg_mul (ρ' / ρ - 1), CReal.sub_mul (ρ' / ρ) 1 (a - c), CReal.one_mul]
            simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
            ac_rfl
          rw [h1, hratio]
      have hdxq : p.1 - q.1 = -(lam * (ρ - R) / ρ) * dx := hsubq p.1 cx
      have hdyq : p.2.1 - q.2.1 = -(lam * (ρ - R) / ρ) * dy := hsubq p.2.1 cy
      have hdzq : p.2.2 - q.2.2 = -(lam * dz) := by
        dsimp only [q, dz]
        rw [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.neg_add, CReal.neg_add, CReal.neg_add, CReal.neg_neg]
        calc p.2.2 + (-cz + (-p.2.2 + cz + -(lam * (p.2.2 + -cz))))
            = (p.2.2 + -p.2.2) + (cz + -cz) + -(lam * (p.2.2 + -cz)) := by ac_rfl
          _ = -(lam * (p.2.2 + -cz)) := by
              rw [CReal.add_neg_cancel, CReal.add_neg_cancel, CReal.zero_add, CReal.zero_add]
      have hdist : distSq p q = (lam * r) * (lam * r) := by
        dsimp only [distSq]; rw [hdxq, hdyq, hdzq]
        have hcanL := cReal_div_cancel_right (a := lam * (ρ - R)) hρPos.2.symm
        simp only [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
        calc
          lam * (ρ - R) / ρ * dx * (lam * (ρ - R) / ρ * dx) +
              lam * (ρ - R) / ρ * dy * (lam * (ρ - R) / ρ * dy) +
              lam * dz * (lam * dz)
              = (lam * (ρ - R) / ρ) * (lam * (ρ - R) / ρ) * (dx * dx + dy * dy) +
                  (lam * dz) * (lam * dz) := by
                  rw [CReal.mul_add]; congr 1; congr 1 <;> ac_rfl
          _ = ((lam * (ρ - R) / ρ) * ρ) * ((lam * (ρ - R) / ρ) * ρ) +
                (lam * dz) * (lam * dz) := by rw [← hρSq]; congr 1; ac_rfl
          _ = (lam * (ρ - R)) * (lam * (ρ - R)) + (lam * dz) * (lam * dz) := by rw [hcanL]
          _ = (lam * lam) * ((ρ - R) * (ρ - R) + dz * dz) := by
                rw [CReal.mul_add]; congr 1 <;> ac_rfl
          _ = (lam * lam) * (r * r) := by rw [hpolEq]
          _ = (lam * r) * (lam * r) := by ac_rfl
      rw [hdist]
      have hlamr : lam * r ≤ δ / (2 : CReal) := by
        have h := CReal.mul_le_mul_of_nonneg_right hlamLe1 hr.1
        dsimp only [lam1] at h; rwa [c_div_two_mul_eq hr] at h
      have hsqLe := cReal_sq_le_sq_of_nonneg (CReal.mul_nonneg hlamPos.1 hr.1) hlamr
      exact c_le_lt hsqLe (c_half_sq_lt_sq hδ)
    have hqPol := c_le_of_sub_nonpos ((torusQuartic_sign_iff_polar hr hrR q).1.mp (hball q hqBall))
    have hqρ : cSqrt ((q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy)) = ρ' := by
      have hqSq : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) = ρ' * ρ' := by
        dsimp only [q]
        rw [CReal.add_comm cx, c_add_sub_cancel, CReal.add_comm cy, c_add_sub_cancel]
        calc
          ρ' / ρ * dx * (ρ' / ρ * dx) + ρ' / ρ * dy * (ρ' / ρ * dy)
              = (ρ' / ρ) * (ρ' / ρ) * (dx * dx + dy * dy) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
          _ = ((ρ' / ρ) * ρ) * ((ρ' / ρ) * ρ) := by rw [← hρSq]; ac_rfl
          _ = ρ' * ρ' := by rw [hcanρ]
      rw [hqSq]; exact cSqrt_sq_eq_self hρ'Pos.1
    rw [hqρ] at hqPol
    have hqExp : (ρ' - R) * (ρ' - R) + (q.2.2 - cz) * (q.2.2 - cz) =
        ((1 + lam) * (1 + lam)) * (r * r) := by
      have h1 : ρ' - R = (1 + lam) * (ρ - R) := by
        dsimp only [ρ']; rw [CReal.add_mul, CReal.one_mul, CReal.sub_eq_add_neg,
          CReal.sub_eq_add_neg]; ac_rfl
      have h2 : q.2.2 - cz = (1 + lam) * dz := by
        dsimp only [q]; rw [CReal.add_comm cz, c_add_sub_cancel]
      rw [h1, h2]
      calc
        _ = ((1 + lam) * (1 + lam)) * ((ρ - R) * (ρ - R) + dz * dz) := by
              rw [CReal.mul_add]; congr 1 <;> ac_rfl
        _ = ((1 + lam) * (1 + lam)) * (r * r) := by rw [hpolEq]
    rw [hqExp] at hqPol
    have hgt := at_mul_lt_of_pos_right (c_one_lt_one_add_sq hlamPos) (cReal_mul_pos hr hr)
    rw [CReal.one_mul] at hgt
    exact c_not_le_of_lt hgt hqPol
  · intro hOpen
    have hpolLt := c_lt_of_sub_neg ((torusQuartic_sign_iff_polar hr hrR p).2.1.mp hOpen)
    let d := cSqrt ((ρ - R) * (ρ - R) + dz * dz)
    have hdnn : (0 : CReal) ≤ d := cSqrt_nonneg _
    have hdSq : d * d = (ρ - R) * (ρ - R) + dz * dz :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg _) (CReal.sq_nonneg _))
    have hdLtr : d < r := (cReal_lt_of_sq_lt_sq hr (by rw [hdSq]; exact hpolLt)).2
    let δ := r - d
    have hδPos : (0 : CReal) < δ := c_sub_pos hdLtr
    refine ⟨δ, hδPos, fun q hqBall => ?_⟩
    apply (torusQuartic_sign_iff_polar hr hrR q).1.mpr
    let qdx := q.1 - cx; let qdy := q.2.1 - cy; let qdz := q.2.2 - cz
    let ρq := cSqrt (qdx * qdx + qdy * qdy)
    have hρqnn : (0 : CReal) ≤ ρq := cSqrt_nonneg _
    have hρqSq : ρq * ρq = qdx * qdx + qdy * qdy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg qdx) (CReal.sq_nonneg qdy))
    have h2dIneq : (ρq - ρ) * (ρq - ρ) ≤ (qdx - dx) * (qdx - dx) + (qdy - dy) * (qdy - dy) :=
      c_rad_diff_le hρqnn hρnn hρqSq hρSq
    have hTubeLt : (ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz) < δ * δ := by
      have hdsub : ∀ a b c : CReal, (a - c) - (b - c) = a - b := fun a b c => by
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        calc a + -c + (-b + c) = (c + -c) + (a + -b) := by ac_rfl
          _ = a + -b := by rw [CReal.add_neg_cancel, CReal.zero_add]
      dsimp only [dx, dy, dz, qdx, qdy, qdz] at h2dIneq ⊢
      rw [hdsub q.1 p.1 cx, hdsub q.2.1 p.2.1 cy,
        c_sub_sq_symm q.1 p.1, c_sub_sq_symm q.2.1 p.2.1] at h2dIneq
      rw [hdsub q.2.2 p.2.2 cz, c_sub_sq_symm q.2.2 p.2.2]
      exact c_le_lt (CReal.add_le_add_right ((p.2.2 - q.2.2) * (p.2.2 - q.2.2)) h2dIneq) hqBall
    have hcs2 : ((ρ - R) * (ρq - ρ) + dz * (qdz - dz)) *
        ((ρ - R) * (ρq - ρ) + dz * (qdz - dz)) ≤ (d * δ) * (d * δ) := by
      have hlag := c_lagrange_2d (ρ - R) dz (ρq - ρ) (qdz - dz)
      have h1 : (d * d) * ((ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz)) ≤ (d * d) * (δ * δ) :=
        CReal.mul_le_mul_of_nonneg_left hTubeLt.1 (CReal.sq_nonneg d)
      conv at h1 => lhs; rw [hdSq]
      have heq : (d * d) * (δ * δ) = (d * δ) * (d * δ) := by ac_rfl
      exact CReal.le_trans hlag (heq ▸ h1)
    have hdot2 : (ρ - R) * (ρq - ρ) + dz * (qdz - dz) ≤ d * δ :=
      (cReal_le_of_sq_le_sq (CReal.mul_nonneg hdnn hδPos.1) hcs2).2
    have h1 : ρq - R = (ρ - R) + (ρq - ρ) := by
      rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.add_assoc, ← CReal.add_assoc (-ρ) ρ, CReal.neg_add_cancel, CReal.zero_add]
    have h2 : qdz = dz + (qdz - dz) := by rw [CReal.add_comm, c_sub_add_cancel]
    have hexp : (ρq - R) * (ρq - R) + qdz * qdz =
        ((ρ - R) * (ρ - R) + dz * dz) + (2 : CReal) * ((ρ - R) * (ρq - ρ) + dz * (qdz - dz)) +
        ((ρq - ρ) * (ρq - ρ) + (qdz - dz) * (qdz - dz)) := by
      conv => lhs; rw [h1, h2]
      exact c_norm2d_split (ρ - R) dz (ρq - ρ) (qdz - dz)
    have hsum : d + δ = r := by dsimp only [δ]; rw [CReal.add_comm d, c_sub_add_cancel]
    have hsqEq : d * d + (2 : CReal) * (d * δ) + δ * δ = r * r := by
      rw [← c_sq_add_expand d δ, hsum]
    change (ρq - R) * (ρq - R) + qdz * qdz - r * r ≤ 0
    apply c_sub_nonpos_of_le
    rw [hexp, ← hdSq, ← hsqEq]
    exact c_add_le
      (c_add_le (CReal.le_refl _) (CReal.mul_le_mul_of_nonneg_left hdot2 c_two_pos.1)) hTubeLt.1

/-- **Torus Regular-Closedness (`IsRegularClosed`).** -/
public theorem torusSolidSet3_isRegularClosed {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    IsRegularClosed (TorusSolidSet3 cx cy cz R r) := by
  have hRpos : (0 : CReal) < R := c_lt_tr hr hrR
  intro p
  constructor
  · intro hp ε hε
    let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
    let ρ := cSqrt (dx * dx + dy * dy)
    have hρSq : ρ * ρ = dx * dx + dy * dy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
    have hpol := c_le_of_sub_nonpos ((torusQuartic_sign_iff_polar hr hrR p).1.mp hp)
    have hρB := cReal_le_of_sq_le_sq hr.1 (CReal.le_trans
      (by have h := CReal.add_le_add_left ((ρ - R) * (ρ - R)) (CReal.sq_nonneg dz)
          rwa [CReal.add_zero] at h) hpol)
    have hρGe : R - r ≤ ρ := by
      have h := CReal.add_le_add_left R hρB.1
      rwa [← CReal.sub_eq_add_neg, CReal.add_comm R, c_sub_add_cancel] at h
    have hρPos : (0 : CReal) < ρ := c_lt_le (c_sub_pos hrR) hρGe
    let cTube : Pt3 := (cx + (R / ρ) * dx, cy + (R / ρ) * dy, cz)
    have hcanR := cReal_div_cancel_right (a := R) hρPos.2.symm
    have hcOpen : TorusSolidOpen cx cy cz R r cTube := by
      apply (torusQuartic_sign_iff_polar hr hrR cTube).2.1.mpr
      have hcρ :
          cSqrt ((cTube.1 - cx) * (cTube.1 - cx) + (cTube.2.1 - cy) * (cTube.2.1 - cy)) = R := by
        have hsq :
            (cTube.1 - cx) * (cTube.1 - cx) + (cTube.2.1 - cy) * (cTube.2.1 - cy) = R * R := by
          dsimp only [cTube]
          rw [CReal.add_comm cx, c_add_sub_cancel, CReal.add_comm cy, c_add_sub_cancel]
          calc
            R / ρ * dx * (R / ρ * dx) + R / ρ * dy * (R / ρ * dy)
                = (R / ρ) * (R / ρ) * (dx * dx + dy * dy) := by
                    rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = ((R / ρ) * ρ) * ((R / ρ) * ρ) := by rw [← hρSq]; ac_rfl
            _ = R * R := by rw [hcanR]
        rw [hsq]; exact cSqrt_sq_eq_self hRpos.1
      rw [hcρ]; dsimp only [cTube]
      rw [CReal.sub_self, CReal.sub_self, CReal.mul_zero, CReal.add_zero, CReal.zero_sub]
      exact c_neg_lt_zero (cReal_mul_pos hr hr)
    by_cases hpc : distSq p cTube = 0
    · have heq := cReal_distSq_eq_zero_iff.mp hpc
      exact ⟨cTube, by rw [heq]; exact cReal_ball_self hε,
        (torusSolidSet3_interior_eq hr hrR cTube).mpr hcOpen⟩
    · have hDpos : (0 : CReal) < distSq p cTube :=
        ⟨cReal_distSq_nonneg p cTube, fun h => hpc h.symm⟩
      let D := distSq p cTube
      let t1 : CReal := (1 : CReal) / (2 : CReal)
      let t2 : CReal := (ε * ε) / ((2 : CReal) * D)
      have ht1 : (0 : CReal) < t1 := cReal_half_pos cReal_zero_lt_one
      have h2D : (0 : CReal) < (2 : CReal) * D := cReal_mul_pos c_two_pos hDpos
      have ht2 : (0 : CReal) < t2 := cReal_div_pos (cReal_mul_pos hε hε) h2D
      obtain ⟨t, htPos, htle1, htle2⟩ := exists_min2_pos_cb ht1 ht2
      have htLt1 : t < 1 := c_le_lt htle1 (c_half_lt cReal_zero_lt_one)
      let q : Pt3 := ((1 - t) * p.1 + t * cTube.1, (1 - t) * p.2.1 + t * cTube.2.1,
        (1 - t) * p.2.2 + t * cz)
      let ρq := (1 - t) * ρ + t * R
      have h1tPos : (0 : CReal) < 1 - t := c_sub_pos htLt1
      have h1tLt1 : 1 - t < 1 := by
        have h := c_add_lt_r (-t) (by
          have h' := c_add_lt_l (1 : CReal) htPos; rwa [CReal.add_zero] at h')
        rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h
      have hρqPos : (0 : CReal) < ρq :=
        cReal_add_pos (cReal_mul_pos h1tPos hρPos) (cReal_mul_pos htPos hRpos)
      have hqρ : cSqrt ((q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy)) = ρq := by
        have hsq : (q.1 - cx) * (q.1 - cx) + (q.2.1 - cy) * (q.2.1 - cy) = ρq * ρq := by
          dsimp only [q, cTube, ρq]
          have hlin : ∀ a c : CReal, (1 - t) * a + t * (c + R / ρ * (a - c)) - c =
              ((1 - t) + t * (R / ρ)) * (a - c) := fun a c => by
            have hstep : (1 - t) * a + t * c - c = (1 - t) * (a - c) := by
              rw [CReal.sub_mul 1 t a, CReal.one_mul, CReal.mul_sub (1 - t),
                CReal.sub_mul 1 t a, CReal.one_mul, CReal.sub_mul 1 t c, CReal.one_mul]
              simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
            calc (1 - t) * a + t * (c + R / ρ * (a - c)) - c
                = ((1 - t) * a + t * c - c) + t * (R / ρ) * (a - c) := by
                    rw [CReal.mul_add, CReal.mul_assoc t (R / ρ)]
                    simp only [CReal.sub_eq_add_neg]; ac_rfl
              _ = ((1 - t) + t * (R / ρ)) * (a - c) := by rw [hstep, ← CReal.add_mul]
          rw [hlin p.1 cx, hlin p.2.1 cy]
          change ((1 - t) + t * (R / ρ)) * dx * (((1 - t) + t * (R / ρ)) * dx) +
            ((1 - t) + t * (R / ρ)) * dy * (((1 - t) + t * (R / ρ)) * dy) = _
          calc
            _ = (((1 - t) + t * (R / ρ)) * ((1 - t) + t * (R / ρ))) * (dx * dx + dy * dy) := by
                  rw [CReal.mul_add]; congr 1 <;> ac_rfl
            _ = (((1 - t) + t * (R / ρ)) * ρ) * (((1 - t) + t * (R / ρ)) * ρ) := by
                  rw [← hρSq]; ac_rfl
            _ = ((1 - t) * ρ + t * R) * ((1 - t) * ρ + t * R) := by
                  have hs : ((1 - t) + t * (R / ρ)) * ρ = (1 - t) * ρ + t * R := by
                    rw [CReal.add_mul, CReal.mul_assoc, hcanR]
                  rw [hs]
        rw [hsq]; exact cSqrt_sq_eq_self hρqPos.1
      have hqOpen : TorusSolidOpen cx cy cz R r q := by
        apply (torusQuartic_sign_iff_polar hr hrR q).2.1.mpr
        rw [hqρ]
        have hstep : ∀ a b : CReal, (1 - t) * a + t * b - b = (1 - t) * (a - b) := fun a b => by
          rw [CReal.sub_mul 1 t a, CReal.one_mul, CReal.mul_sub (1 - t),
            CReal.sub_mul 1 t a, CReal.one_mul, CReal.sub_mul 1 t b, CReal.one_mul]
          simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
        have hfac : (ρq - R) * (ρq - R) + (q.2.2 - cz) * (q.2.2 - cz) =
            ((1 - t) * (1 - t)) * ((ρ - R) * (ρ - R) + dz * dz) := by
          dsimp only [ρq, q, dz]
          rw [hstep ρ R, hstep p.2.2 cz, CReal.mul_add]; congr 1 <;> ac_rfl
        rw [hfac]
        have h1tSq : (1 - t) * (1 - t) < 1 := by
          have h := cReal_sq_lt_sq_of_nonneg h1tPos.1 h1tLt1; rwa [CReal.one_mul] at h
        have h1 := CReal.mul_le_mul_of_nonneg_left hpol (CReal.sq_nonneg (1 - t))
        have h2 := at_mul_lt_of_pos_right h1tSq (cReal_mul_pos hr hr)
        rw [CReal.one_mul] at h2
        exact c_sub_neg (c_le_lt h1 h2)
      have hqBall : Ball p ε q := by
        unfold Ball
        rw [c_distSq_lerp_self p cTube t]
        have htSqLe : t * t ≤ t := by
          have h := CReal.mul_le_mul_of_nonneg_left htLt1.1 htPos.1; rwa [CReal.mul_one] at h
        have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans htSqLe htle2) hDpos.1
        rw [c_div_two_mul_eq hDpos] at h1
        exact c_le_lt h1 (c_half_lt (cReal_mul_pos hε hε))
      exact ⟨q, hqBall, (torusSolidSet3_interior_eq hr hrR q).mpr hqOpen⟩
  · intro hp
    apply torusSolidSet3_isClosed3 hr hrR p
    intro ε hε
    obtain ⟨q, hq, ⟨δ, hδ, hsub⟩⟩ := hp ε hε
    exact ⟨q, hq, hsub q (cReal_ball_self hδ)⟩

/-- **Torus Boundary Characterization (`Boundary (TorusSolidSet3) = TorusSolidBnd`).** -/
public theorem torusSolidSet3_boundary_eq {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    SetEq3 (Boundary (TorusSolidSet3 cx cy cz R r)) (TorusSolidBnd cx cy cz R r) := by
  intro p
  constructor
  · rintro ⟨hclIn, hclOut⟩
    have hin : torusQuartic cx cy cz R r p ≤ 0 := torusSolidSet3_isClosed3 hr hrR p hclIn
    apply Classical.byContradiction; intro hne
    obtain ⟨ε, hε, hball⟩ := (torusSolidSet3_interior_eq hr hrR p).mpr ⟨hin, hne⟩
    obtain ⟨q, hq, hnq⟩ := hclOut ε hε
    exact hnq (hball q hq)
  · intro hEq
    refine ⟨fun ε hε => ⟨p, cReal_ball_self hε,
      by unfold TorusSolidSet3; rw [hEq]; exact CReal.le_refl _⟩,
      fun ε hε => ?_⟩
    -- Use interior_eq contrapositive! If all q ∈ Ball p ε were in TorusSolidSet3, then p ∈ Interior
    apply Classical.byContradiction; intro hAll
    have hInt : Interior (TorusSolidSet3 cx cy cz R r) p :=
      ⟨ε, hε, fun q hq => Classical.byContradiction fun hnq => hAll ⟨q, hq, hnq⟩⟩
    have hLt : torusQuartic cx cy cz R r p < 0 := (torusSolidSet3_interior_eq hr hrR p).mp hInt
    rw [hEq] at hLt; exact hLt.2 rfl

/-- **Exact Torus 16-Patch Boundary Equivalence
(`GeomBoundary torusBRepRef = Boundary TorusSolidSet3`).** -/
public theorem torusBRepRef_geomBoundary_eq {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) :
    SetEq3 (GeomBoundary (torusBRepRef cx cy cz R r)) (Boundary (TorusSolidSet3 cx cy cz R r)) := by
  apply setEq3_trans _ (setEq3_symm (torusSolidSet3_boundary_eq hr hrR))
  intro p
  constructor
  · rintro ⟨s, hs, f, hf, u, v, _, _, _, _, _, hev⟩
    simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
    simp only [torusSheet, torusFaces, List.mem_flatMap, List.mem_map] at hf
    rcases hf with ⟨⟨sx, sy⟩, hsxy, ⟨sr, sz⟩, hsrsz, rfl⟩
    dsimp only [torusFace] at hev; rw [← hev]
    have hsx : sx = 1 ∨ sx = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
    have hsy : sy = 1 ∨ sy = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
    have hsr : sr = 1 ∨ sr = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
    have hsz : sz = 1 ∨ sz = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
    exact torusPatch_on_quartic hsx hsy hsr hsz u v
  · intro hBnd
    let dx := p.1 - cx; let dy := p.2.1 - cy; let dz := p.2.2 - cz
    let ρ := cSqrt (dx * dx + dy * dy)
    have hρSq : ρ * ρ = dx * dx + dy * dy :=
      cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg dx) (CReal.sq_nonneg dy))
    have hpol : (ρ - R) * (ρ - R) + dz * dz = r * r :=
      CReal.sub_eq_zero_iff.mp ((torusQuartic_sign_iff_polar hr hrR p).2.2.mp hBnd)
    have hρB := cReal_le_of_sq_le_sq (a := ρ - R) hr.1 (by
      rw [← hpol]; have h := CReal.add_le_add_left ((ρ - R) * (ρ - R)) (CReal.sq_nonneg dz)
      rwa [CReal.add_zero] at h)
    have hρGe : R - r ≤ ρ := by
      have h := CReal.add_le_add_left R hρB.1
      rwa [← CReal.sub_eq_add_neg, CReal.add_comm R, c_sub_add_cancel] at h
    have hρPos : (0 : CReal) < ρ := c_lt_le (c_sub_pos hrR) hρGe
    have chooseSign : ∀ x : CReal, ∃ s : CReal, (s = 1 ∨ s = -1) ∧ (0 : CReal) ≤ s * x := fun x =>
      (CReal.le_total 0 x).elim
        (fun h => ⟨1, Or.inl rfl, by rwa [CReal.one_mul]⟩)
        (fun h => ⟨-1, Or.inr rfl, by rw [CReal.neg_mul, CReal.one_mul]; exact c_neg_nonneg h⟩)
    obtain ⟨sx, hsx, hxd⟩ := chooseSign dx
    obtain ⟨sy, hsy, hyd⟩ := chooseSign dy
    obtain ⟨sr, hsr, hrd⟩ := chooseSign (ρ - R)
    obtain ⟨sz, hsz, hzd⟩ := chooseSign dz
    have hsx2 : sx * sx = 1 := by
      rcases hsx with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
    have hsy2 : sy * sy = 1 := by
      rcases hsy with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
    have hsr2 : sr * sr = 1 := by
      rcases hsr with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
    have hsz2 : sz * sz = 1 := by
      rcases hsz with rfl | rfl; exact CReal.one_mul 1; rw [c_neg_mul_neg, CReal.one_mul]
    obtain ⟨u, hu0, hu1, hcu, hsu⟩ := stereo_first_quadrant_surj hρPos hxd hyd (by
      have h1 : (sx * dx) * (sx * dx) = (sx * sx) * (dx * dx) := by ac_rfl
      have h2 : (sy * dy) * (sy * dy) = (sy * sy) * (dy * dy) := by ac_rfl
      rw [h1, h2, hsx2, hsy2, CReal.one_mul, CReal.one_mul, ← hρSq])
    obtain ⟨v, hv0, hv1, hcv, hsv⟩ := stereo_first_quadrant_surj hr hrd hzd (by
      have h1 : (sr * (ρ - R)) * (sr * (ρ - R)) = (sr * sr) * ((ρ - R) * (ρ - R)) := by ac_rfl
      have h2 : (sz * dz) * (sz * dz) = (sz * sz) * (dz * dz) := by ac_rfl
      rw [h1, h2, hsr2, hsz2, CReal.one_mul, CReal.one_mul]; exact hpol)
    refine ⟨torusSheet cx cy cz R r, by simp [torusBRepRef],
      torusFace cx cy cz R r sx sy sr sz, ?_, u, v, hu0, hu1, hv0, hv1, trivial, ?_⟩
    · simp only [torusSheet, torusFaces, List.mem_flatMap, List.mem_map]
      refine ⟨(sx, sy), ?_, (sr, sz), ?_, rfl⟩
      · rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp
      · rcases hsr with rfl | rfl <;> rcases hsz with rfl | rfl <;> simp
    · dsimp only [torusFace]; rw [torusPatch_eval]
      have hρv : R + sr * r * stereoCos v = ρ := by
        calc
          R + sr * r * stereoCos v = R + sr * (r * stereoCos v) := by ac_rfl
          _ = R + sr * (sr * (ρ - R)) := by rw [hcv]
          _ = R + (sr * sr) * (ρ - R) := by ac_rfl
          _ = ρ := by rw [hsr2, CReal.one_mul, CReal.add_comm R, c_sub_add_cancel]
      rw [hρv]
      have hxEq : sx * ρ * stereoCos u = dx := by
        calc
          sx * ρ * stereoCos u = sx * (ρ * stereoCos u) := by ac_rfl
          _ = sx * (sx * dx) := by rw [hcu]
          _ = (sx * sx) * dx := by ac_rfl
          _ = dx := by rw [hsx2, CReal.one_mul]
      have hyEq : sy * ρ * stereoSin u = dy := by
        calc
          sy * ρ * stereoSin u = sy * (ρ * stereoSin u) := by ac_rfl
          _ = sy * (sy * dy) := by rw [hsu]
          _ = (sy * sy) * dy := by ac_rfl
          _ = dy := by rw [hsy2, CReal.one_mul]
      have hzEq : sz * r * stereoSin v = dz := by
        calc
          sz * r * stereoSin v = sz * (r * stereoSin v) := by ac_rfl
          _ = sz * (sz * dz) := by rw [hsv]
          _ = (sz * sz) * dz := by ac_rfl
          _ = dz := by rw [hsz2, CReal.one_mul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; rw [hxEq]; dsimp only [dx]; rw [CReal.add_comm cx, c_sub_add_cancel]
      · dsimp only; rw [hyEq]; dsimp only [dy]; rw [CReal.add_comm cy, c_sub_add_cancel]
      · dsimp only; rw [hzEq]; dsimp only [dz]; rw [CReal.add_comm cz, c_sub_add_cancel]

/-- **Exact Torus Control-Net AABB Enclosure (`CtrlInBox`):** all 16 bidegree-`(2, 2)` patches have
strictly positive weights `{1, 2, 4}` and control nets inside `torusBox3Rat cx cy cz R r`! -/
public theorem torusBRepRef_ctrlInBox {cx cy cz R r : Rat} (hr : 0 < r) (hrR : r < R) :
    let b := torusBox3Rat cx cy cz R r
    ∀ s ∈ (torusBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R) (CReal.ofRat r)).sheets,
      ∀ f ∈ s.faces, f.patch.PosWeights ∧ f.patch.CtrlInBox b := by
  intro b s hs f hf
  simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
  simp only [torusSheet, torusFaces, List.mem_flatMap, List.mem_map] at hf
  rcases hf with ⟨⟨sx, sy⟩, hsxy, ⟨sr, sz⟩, hsrsz, rfl⟩
  have hsx : sx = 1 ∨ sx = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
  have hsy : sy = 1 ∨ sy = -1 := by simp at hsxy; rcases hsxy with h | h | h | h <;> simp [h]
  have hsr : sr = 1 ∨ sr = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
  have hsz : sz = 1 ∨ sz = -1 := by simp at hsrsz; rcases hsrsz with h | h | h | h <;> simp [h]
  have hrC : (0 : CReal) < CReal.ofRat r := cReal_ofRat_lt_iff.mpr hr
  have hrRC : CReal.ofRat r < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hrR
  have hRC : (0 : CReal) < CReal.ofRat R := c_lt_tr hrC hrRC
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
  refine ⟨fun i j _ _ => cReal_mul_pos (hWpos i) (hWpos j), fun i j _ _ => ?_⟩
  simp only [torusFace, torusPatch, InBox3, b, torusBox3Rat, CReal.ofRat_sub, CReal.ofRat_add]
  have hRleRr : CReal.ofRat R ≤ CReal.ofRat R + CReal.ofRat r := by
    have h := CReal.add_le_add_left (CReal.ofRat R) hrC.1; rwa [CReal.add_zero] at h
  have hρj : (0 : CReal) ≤ CReal.ofRat R + sr * CReal.ofRat r * stereoCx j ∧
      CReal.ofRat R + sr * CReal.ofRat r * stereoCx j ≤ CReal.ofRat R + CReal.ofRat r := by
    rcases hsr with rfl | rfl <;> rcases hCx01 j with hj | hj
    · rw [hj, CReal.mul_zero, CReal.add_zero]; exact ⟨hRC.1, hRleRr⟩
    · rw [hj, CReal.one_mul, CReal.mul_one]; exact ⟨CReal.add_nonneg hRC.1 hrC.1, CReal.le_refl _⟩
    · rw [hj, CReal.mul_zero, CReal.add_zero]; exact ⟨hRC.1, hRleRr⟩
    · rw [hj, CReal.neg_mul, CReal.one_mul, CReal.mul_one, ← CReal.sub_eq_add_neg]
      refine ⟨CReal.sub_nonneg_iff.mpr hrRC.1, CReal.le_trans ?_ hRleRr⟩
      have h := CReal.add_le_add_left (CReal.ofRat R) (c_neg_nonpos hrC.1)
      rwa [CReal.add_zero, ← CReal.sub_eq_add_neg] at h
  have hScale : ∀ (sg a v : CReal), (sg = 1 ∨ sg = -1) → (a = 0 ∨ a = 1) →
      (0 : CReal) ≤ v → v ≤ CReal.ofRat R + CReal.ofRat r →
      -(CReal.ofRat R + CReal.ofRat r) ≤ sg * a * v ∧
        sg * a * v ≤ CReal.ofRat R + CReal.ofRat r := by
    intro sg a v hsg ha hv0 hv1
    have hRr_nn : (0 : CReal) ≤ CReal.ofRat R + CReal.ofRat r := CReal.add_nonneg hRC.1 hrC.1
    have hnegRr : -(CReal.ofRat R + CReal.ofRat r) ≤ 0 := c_neg_nonpos hRr_nn
    rcases hsg with rfl | rfl <;> rcases ha with rfl | rfl
    · rw [CReal.mul_zero, CReal.zero_mul]; exact ⟨hnegRr, hRr_nn⟩
    · rw [CReal.one_mul, CReal.one_mul]; exact ⟨CReal.le_trans hnegRr hv0, hv1⟩
    · rw [CReal.mul_zero, CReal.zero_mul]; exact ⟨hnegRr, hRr_nn⟩
    · rw [CReal.mul_one, CReal.neg_mul, CReal.one_mul]
      exact ⟨CReal.neg_le_neg hv1, CReal.le_trans (c_neg_nonpos hv0) hRr_nn⟩
  have hxB := hScale sx (stereoCx i) _ hsx (hCx01 i) hρj.1 hρj.2
  have hyB := hScale sy (stereoSy i) _ hsy (hSy01 i) hρj.1 hρj.2
  have hzB : -(CReal.ofRat r) ≤ sz * CReal.ofRat r * stereoSy j ∧
      sz * CReal.ofRat r * stereoSy j ≤ CReal.ofRat r := by
    have hnegr : -(CReal.ofRat r) ≤ 0 := c_neg_nonpos hrC.1
    rcases hsz with rfl | rfl <;> rcases hSy01 j with hj | hj
    · rw [hj, CReal.mul_zero]; exact ⟨hnegr, hrC.1⟩
    · rw [hj, CReal.one_mul, CReal.mul_one]; exact ⟨CReal.le_trans hnegr hrC.1, CReal.le_refl _⟩
    · rw [hj, CReal.mul_zero]; exact ⟨hnegr, hrC.1⟩
    · rw [hj, CReal.neg_mul, CReal.one_mul, CReal.mul_one]
      exact ⟨CReal.le_refl _, CReal.le_trans hnegr hrC.1⟩
  have hshift : ∀ {c d x : CReal}, -d ≤ x ∧ x ≤ d → c - d ≤ c + x ∧ c + x ≤ c + d :=
    fun {c d x} h =>
      ⟨by rw [CReal.sub_eq_add_neg]; exact CReal.add_le_add_left c h.1, CReal.add_le_add_left c h.2⟩
  have ⟨hx1, hx2⟩ := hshift (c := CReal.ofRat cx) hxB
  have ⟨hy1, hy2⟩ := hshift (c := CReal.ofRat cy) hyB
  have ⟨hz1, hz2⟩ := hshift (c := CReal.ofRat cz) hzB
  exact ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩

/-- 31-node multi-level binary AABB `BvhTree` covering all 16 stereographic `(2, 2)` faces of a
genus-1 torus! -/
@[expose] public noncomputable def torusFaceBvhTree
    (cx cy cz R r : CReal) (k : IvBox3Keys) : BvhTree :=
  match torusFaces cx cy cz R r with
  | f0 :: rest => bvhTreeOfFaceBoxes 0 (f0, k) (rest.map fun f => (f, k))
  | [] => .leaf k 0 (fun _ => False)

/-- **Torus 31-Node `BvhTree.LeafSound` & `hRootEnc` Discharge via `bezier_convex_hull_sound`!** -/
public theorem torusFaceBvhTree_sound {cx cy cz R r : Rat} {k : IvBox3Keys}
    (hr : 0 < r) (hrR : r < R) (hk : k.Wf)
    (hEncBox : k.toBox3Rat.xmin ≤ cx - (R + r) ∧ cx + (R + r) ≤ k.toBox3Rat.xmax ∧
               k.toBox3Rat.ymin ≤ cy - (R + r) ∧ cy + (R + r) ≤ k.toBox3Rat.ymax ∧
               k.toBox3Rat.zmin ≤ cz - r ∧ cz + r ≤ k.toBox3Rat.zmax) :
    let t := torusFaceBvhTree (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
      (CReal.ofRat R) (CReal.ofRat r) k
    t.LeafSound ∧ t.bbox = k ∧
    ∀ (ha : 0 < t.flatten.length) (p : Pt3),
      GeomBoundary (torusBRepRef (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
        (CReal.ofRat R) (CReal.ofRat r)) p →
      (t.flatten[0]'ha).pointSet p := by
  have hCtrlAll := torusBRepRef_ctrlInBox (cx := cx) (cy := cy) (cz := cz) hr hrR
    (torusSheet (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz) (CReal.ofRat R) (CReal.ofRat r))
    (by simp [torusBRepRef])
  have hBoxLift : ∀ p : Pt3, InBox3 p (torusBox3Rat cx cy cz R r) → InBox3 p k.toBox3Rat := by
    intro p hp
    unfold InBox3 torusBox3Rat at hp
    unfold InBox3
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.1) hp.1,
           CReal.le_trans hp.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.1) hp.2.2.1,
           CReal.le_trans hp.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.1),
           CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.1) hp.2.2.2.2.1,
           CReal.le_trans hp.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hEncBox.2.2.2.2.2)⟩
  have hu : IvBox3Keys.union k k = k := by unfold IvBox3Keys.union; simp
  have hUnfold : ∃ f0 rest, torusFaces (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat cz)
      (CReal.ofRat R) (CReal.ofRat r) = f0 :: rest := by
    unfold torusFaces; exact ⟨_, _, rfl⟩
  rcases hUnfold with ⟨f0, rest, hEq⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold torusFaceBvhTree; rw [hEq]
    apply bvhTreeOfFaceBoxes_leafSound
    intro fb hfb
    simp only [List.mem_cons, List.mem_map] at hfb
    rcases hfb with rfl | ⟨f, hf, rfl⟩
    · have ⟨hP, hC⟩ := hCtrlAll f0 (by simp [torusSheet, hEq])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
    · have ⟨hP, hC⟩ := hCtrlAll f (by simp [torusSheet, hEq, hf])
      exact ⟨hk, hP, fun i j hi hj => hBoxLift _ (hC i j hi hj)⟩
  · unfold torusFaceBvhTree; rw [hEq]
    have hBboxConst : ∀ (idx : Nat) (hd : TrimmedFaceRef) (tl : List TrimmedFaceRef),
        (bvhTreeOfFaceBoxes idx (hd, k) (tl.map fun f => (f, k))).bbox = k := by
      intro idx hd tl
      induction tl generalizing idx hd with
      | nil => rfl
      | cons nxt rs ih =>
        simp only [List.map_cons, bvhTreeOfFaceBoxes, BvhTree.bbox, ih (idx + 1) nxt, hu]
    exact hBboxConst 0 f0 rest
  · unfold torusFaceBvhTree; rw [hEq]
    apply bvhTree_rootEnc_of_faces
    intro s hs f hf
    simp only [torusBRepRef, List.mem_singleton] at hs; subst hs
    simp only [torusSheet, hEq, List.mem_cons] at hf
    refine ⟨k, ?_⟩
    rcases hf with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hrest, rfl⟩)

/-- **Exact Degree-4 Quartic Ray-Torus Parity & 4-Root Horizontal Chord (`<= std3`):**
1. **Inside (`torusQuartic < 0`):** the vertical `+Z` ray `(p.1, p.2.1, p.2.2 + t)` has a
   **UNIQUE** positive root `t0 > 0` of the degree-4 quartic `torusQuartic = 0` (odd parity = `1`).
2. **Outside Miss (`(ρ - R)² > r²`):** the vertical `+Z` ray has **0** roots of the degree-4
   quartic for ALL `t ∈ ℝ` (even parity = `0`).
3. **Outside Secant (`(ρ - R)² < r²`, `p.2.2 < cz`, outside torus):** the vertical `+Z` ray has
   exactly **2** distinct positive roots `0 < t1 < t2` of the degree-4 quartic (even parity = `2`).
4. **4-Root Horizontal `+X` Chord:** along `(cx + t, cy, cz)`, the degree-4 quartic factors
   identically as `(t - (R+r))(t - (R-r))(t + (R-r))(t + (R+r))` with 4 distinct real roots! -/
public theorem torus_quartic_ray_parity {cx cy cz R r : CReal}
    (hr : (0 : CReal) < r) (hrR : r < R) (p : Pt3) :
    let ρ := cSqrt ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy))
    (TorusSolidOpen cx cy cz R r p →
      ∃ t0 : CReal, (0 : CReal) < t0 ∧
        TorusSolidBnd cx cy cz R r (p.1, p.2.1, p.2.2 + t0) ∧
        ∀ t : CReal, (0 : CReal) < t →
          TorusSolidBnd cx cy cz R r (p.1, p.2.1, p.2.2 + t) → t = t0) ∧
    (r * r < (ρ - R) * (ρ - R) →
      ∀ t : CReal, (0 : CReal) < torusQuartic cx cy cz R r (p.1, p.2.1, p.2.2 + t)) ∧
    (¬ TorusSolidSet3 cx cy cz R r p → p.2.2 < cz → (ρ - R) * (ρ - R) < r * r →
      ∃ t1 t2 : CReal, (0 : CReal) < t1 ∧ t1 < t2 ∧
        ∀ t : CReal, ((0 : CReal) < t ∧ TorusSolidBnd cx cy cz R r (p.1, p.2.1, p.2.2 + t)) ↔
          t = t1 ∨ t = t2) ∧
    (∀ t : CReal, torusQuartic cx cy cz R r (cx + t, cy, cz) =
      (t - (R + r)) * (t - (R - r)) * (t + (R - r)) * (t + (R + r))) := by
  intro ρ
  have hQuadZ : ∀ t : CReal,
      (ρ - R) * (ρ - R) + (p.2.2 + t - cz) * (p.2.2 + t - cz) - r * r =
      1 * t * t + (2 : CReal) * (p.2.2 - cz) * t +
        ((ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r) := fun t => by
    have h1 : p.2.2 + t - cz = (p.2.2 - cz) + t := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
    rw [h1, c_sq_add_expand, CReal.one_mul]
    simp only [CReal.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hOpen
    have hCneg : (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r < 0 :=
      (torusQuartic_sign_iff_polar hr hrR p).2.1.mp hOpen
    obtain ⟨t0, ht0Pos, hRoot, _, hUniq⟩ :=
      quadRay_inside_unique_hit (A := 1) (B := p.2.2 - cz)
        (C := (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r)
        cReal_zero_lt_one hCneg
    refine ⟨t0, ht0Pos, ?_, fun t htPos hBnd => ?_⟩
    · apply (torusQuartic_sign_iff_polar hr hrR (p.1, p.2.1, p.2.2 + t0)).2.2.mpr
      dsimp only; change (ρ - R) * (ρ - R) + (p.2.2 + t0 - cz) * (p.2.2 + t0 - cz) - r * r = 0
      exact (hQuadZ t0).trans hRoot
    · have h0 := (torusQuartic_sign_iff_polar hr hrR (p.1, p.2.1, p.2.2 + t)).2.2.mp hBnd
      dsimp only at h0
      exact hUniq t htPos ((hQuadZ t).symm.trans h0)
  · intro hMiss t
    rw [torusQuartic_factor_polar]
    have hpos2 := torus_outer_factor_pos (dz := p.2.2 + t - cz) hr hrR
      (cSqrt_nonneg ((p.1 - cx) * (p.1 - cx) + (p.2.1 - cy) * (p.2.1 - cy)))
    have hpos1 : (0 : CReal) < (ρ - R) * (ρ - R) + (p.2.2 + t - cz) * (p.2.2 + t - cz) - r * r := by
      have h := CReal.add_le_add_left ((ρ - R) * (ρ - R)) (CReal.sq_nonneg (p.2.2 + t - cz))
      rw [CReal.add_zero] at h
      exact c_sub_pos (c_lt_le hMiss h)
    exact cReal_mul_pos hpos1 hpos2
  · intro hOut hzLt hInTube
    have hCpos : (0 : CReal) < (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r :=
      c_lt_of_not_le (mt (torusQuartic_sign_iff_polar hr hrR p).1.mpr hOut)
    have hDisc : (0 : CReal) < (p.2.2 - cz) * (p.2.2 - cz) -
        1 * ((ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r) := by
      have hid : ∀ x y z : CReal, y - 1 * (x + y - z) = z - x := fun x y z => by
        rw [CReal.one_mul]; simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
        calc y + (-x + -y + z) = (y + -y) + (z + -x) := by ac_rfl
          _ = z + -x := by rw [CReal.add_neg_cancel, CReal.zero_add]
      rw [hid]; exact c_sub_pos hInTube
    obtain ⟨t1, t2, ht1, ht12, hIff, _, _⟩ :=
      quadRay_outside_two_hits (A := 1) (B := p.2.2 - cz)
        (C := (ρ - R) * (ρ - R) + (p.2.2 - cz) * (p.2.2 - cz) - r * r)
        cReal_zero_lt_one hCpos (c_sub_neg hzLt) hDisc
    refine ⟨t1, t2, ht1, ht12, fun t => ?_⟩
    rw [← hIff t]
    have heq := (torusQuartic_sign_iff_polar (cx := cx) (cy := cy) (cz := cz)
      hr hrR (p.1, p.2.1, p.2.2 + t)).2.2
    dsimp only at heq
    unfold TorusSolidBnd
    rw [heq]
    constructor
    · rintro ⟨htPos, h⟩; exact ⟨htPos, (hQuadZ t).symm.trans h⟩
    · rintro ⟨htPos, h⟩; exact ⟨htPos, (hQuadZ t).trans h⟩
  · intro t; dsimp only [torusQuartic]
    rw [CReal.add_comm cx t, c_add_sub_cancel, CReal.sub_self, CReal.sub_self,
      CReal.mul_zero, CReal.add_zero, CReal.add_zero]
    have h4 : (4 : CReal) * R * R * (t * t) = ((2 : CReal) * R * t) * ((2 : CReal) * R * t) := by
      rw [c_four_eq]; ac_rfl
    have hL : t * t + R * R - r * r - (2 : CReal) * R * t = (t - R) * (t - R) - r * r := by
      rw [c_sq_sub_expand t R]; simp only [CReal.sub_eq_add_neg]; ac_rfl
    have hR' : t * t + R * R - r * r + (2 : CReal) * R * t = (t + R) * (t + R) - r * r := by
      rw [c_sq_add_expand t R]; simp only [CReal.sub_eq_add_neg]; ac_rfl
    rw [h4, ← c_diff_sq, hL, hR', ← c_diff_sq (t - R) r, ← c_diff_sq (t + R) r]
    have ha1 : t - R - r = t - (R + r) := by
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]; ac_rfl
    have ha2 : t - R + r = t - (R - r) := by
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]; ac_rfl
    have ha3 : t + R - r = t + (R - r) := by
      simp only [CReal.sub_eq_add_neg]; ac_rfl
    have ha4 : t + R + r = t + (R + r) := by ac_rfl
    rw [ha1, ha2, ha3, ha4]; ac_rfl

/-- **Flagship Torus Corollary 1 (AABB-Separated Genus-1 Tori — 0 Open Witness Bridges):**
For ANY two AABB-separated genus-1 tori enclosed by non-overlapping finite `IvBox3Keys` and ANY
`op : BoolOp`, unconditionally discharges:
- 31-node multi-level `BvhTree` (`BvhTreeCoverWf`, `BvhNodesBoxSound`, `BvhLeafDisjCert` /
  `hBvhModels`, `hRootEncA`, `hRootEncB`),
- `RaySamplesCoverSolids` + `RaySamplesCertOk`,
- Genus-1 `WatertightSheets` (`χ = 0`), `IsRegularClosed`, `GeomBoundary = Boundary`, AND
- `MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem torus_separated_bvh_master_sound_set3 (op : BoolOp)
    {cxA cyA czA RA rA cxB cyB czB RB rB : Rat} {kA kB : IvBox3Keys}
    (hrA : 0 < rA) (hrRA : rA < RA) (hrB : 0 < rB) (hrRB : rB < RB)
    (hkA : kA.Wf) (hkB : kB.Wf)
    (hEncA : kA.toBox3Rat.xmin ≤ cxA - (RA + rA) ∧ cxA + (RA + rA) ≤ kA.toBox3Rat.xmax ∧
             kA.toBox3Rat.ymin ≤ cyA - (RA + rA) ∧ cyA + (RA + rA) ≤ kA.toBox3Rat.ymax ∧
             kA.toBox3Rat.zmin ≤ czA - rA ∧ czA + rA ≤ kA.toBox3Rat.zmax)
    (hEncB : kB.toBox3Rat.xmin ≤ cxB - (RB + rB) ∧ cxB + (RB + rB) ≤ kB.toBox3Rat.xmax ∧
             kB.toBox3Rat.ymin ≤ cyB - (RB + rB) ∧ cyB + (RB + rB) ≤ kB.toBox3Rat.ymax ∧
             kB.toBox3Rat.zmin ≤ czB - rB ∧ czB + rB ≤ kB.toBox3Rat.zmax)
    (hNoOv : IvBox3Keys.overlaps kA kB = false) :
    let SA := TorusSolidSet3 (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
      (CReal.ofRat RA) (CReal.ofRat rA)
    let SB := TorusSolidSet3 (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
      (CReal.ofRat RB) (CReal.ofRat rB)
    let BA := torusBRepRef (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
      (CReal.ofRat RA) (CReal.ofRat rA)
    let BB := torusBRepRef (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
      (CReal.ofRat RB) (CReal.ofRat rB)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    let nodesA := (torusFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
      (CReal.ofRat RA) (CReal.ofRat rA) kA).flatten
    let nodesB := (torusFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
      (CReal.ofRat RB) (CReal.ofRat rB) kB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) := by
  intro SA SB BA BB SC BC nodesA nodesB
  have hrAC : (0 : CReal) < CReal.ofRat rA := cReal_ofRat_lt_iff.mpr hrA
  have hrRAC : CReal.ofRat rA < CReal.ofRat RA := cReal_ofRat_lt_iff.mpr hrRA
  have hrBC : (0 : CReal) < CReal.ofRat rB := cReal_ofRat_lt_iff.mpr hrB
  have hrRBC : CReal.ofRat rB < CReal.ofRat RB := cReal_ofRat_lt_iff.mpr hrRB
  have hRegA := torusSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxA) (cy := CReal.ofRat cyA) (cz := CReal.ofRat czA) hrAC hrRAC
  have hRegB := torusSolidSet3_isRegularClosed
    (cx := CReal.ofRat cxB) (cy := CReal.ofRat cyB) (cz := CReal.ofRat czB) hrBC hrRBC
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs; simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact (torusBRepRef_watertight _ _ _ _ _).1 s h1
      · exact (torusBRepRef_watertight _ _ _ _ _).1 s h2
    · intro s hs; simp [BC] at hs
    · exact (torusBRepRef_watertight _ _ _ _ _).1
  have ⟨hLA, hBboxA, hRootEncA⟩ := torusFaceBvhTree_sound hrA hrRA hkA hEncA
  have ⟨hLB, hBboxB, hRootEncB⟩ := torusFaceBvhTree_sound hrB hrRB hkB hEncB
  let tA := torusFaceBvhTree (CReal.ofRat cxA) (CReal.ofRat cyA) (CReal.ofRat czA)
    (CReal.ofRat RA) (CReal.ofRat rA) kA
  let tB := torusFaceBvhTree (CReal.ofRat cxB) (CReal.ofRat cyB) (CReal.ofRat czB)
    (CReal.ofRat RB) (CReal.ofRat rB) kB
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
    have liftBox : ∀ (cx cy cz R r : Rat) (k : IvBox3Keys),
        (k.toBox3Rat.xmin ≤ cx - (R + r) ∧ cx + (R + r) ≤ k.toBox3Rat.xmax ∧
         k.toBox3Rat.ymin ≤ cy - (R + r) ∧ cy + (R + r) ≤ k.toBox3Rat.ymax ∧
         k.toBox3Rat.zmin ≤ cz - r ∧ cz + r ≤ k.toBox3Rat.zmax) →
        InBox3 p (torusBox3Rat cx cy cz R r) → InBox3 p k.toBox3Rat := fun _ _ _ _ _ _ hE hI =>
      ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.1) hI.1,
       CReal.le_trans hI.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.1) hI.2.2.1,
       CReal.le_trans hI.2.2.2.1 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.1),
       CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.1) hI.2.2.2.2.1,
       CReal.le_trans hI.2.2.2.2.2 ((CReal.ofRat_le_iff _ _).mpr hE.2.2.2.2.2)⟩
    exact hBoxDisj p (liftBox _ _ _ _ _ kA hEncA (torusSolidSet3_aabb_and_hole hrA hrRA p hpA).1)
      (liftBox _ _ _ _ _ kB hEncB (torusSolidSet3_aabb_and_hole hrB hrRB p hpB).1)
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
    (torusBRepRef_geomBoundary_eq hrAC hrRAC) (torusBRepRef_geomBoundary_eq hrBC hrRBC)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hWfA, hWfB, hSndA, hSndB, hLeafDisj, hW, hD, hEq⟩

/-- **Flagship Torus Corollary 2 (Overlapping-AABB Cylinder Threaded Through Torus Central Hole!):**
Even though the enclosing AABBs of torus `(R, r)` and coaxial cylinder `(R_cyl < R - r, z0 < z1)`
**STRICTLY OVERLAP**, the degree-4 quartic central-hole bound `(R - r)² ≤ x² + y²` proves global
disjointness `SetDisjoint3 Torus Cyl` and unconditionally discharges `MasterSoundness` (combining
genus-1 torus `χ = 0` + genus-0 cylinder `χ = 2` + curved `UvNoCrossCert.curvedDisjoint`)! -/
public theorem torus_hole_cylinder_disjoint_master_sound_set3 (op : BoolOp)
    {R r R_cyl z0 z1 : Rat}
    (hr : 0 < r) (hrR : r < R) (hRcPos : 0 < R_cyl) (hClear : R_cyl < R - r) (hz : z0 < z1) :
    let SA := TorusSolidSet3 0 0 0 (CReal.ofRat R) (CReal.ofRat r)
    let SB := CylSolidSet3 0 0 (CReal.ofRat R_cyl) (CReal.ofRat z0) (CReal.ofRat z1)
    let BA := torusBRepRef 0 0 0 (CReal.ofRat R) (CReal.ofRat r)
    let BB := cylBRepRef 0 0 (CReal.ofRat R_cyl) (CReal.ofRat z0) (CReal.ofRat z1)
    let SC : Set3 := match op with
      | .union => fun p => SA p ∨ SB p | .inter => fun _ => False | .diff => SA
    let BC : BRepRef := match op with
      | .union => { geomVerts := BA.geomVerts ++ BB.geomVerts, sheets := BA.sheets ++ BB.sheets }
      | .inter => { geomVerts := [], sheets := [] }
      | .diff  => BA
    WatertightSheets BC ∧
    SetDisjoint3 (GeomBoundary BA) (GeomBoundary BB) ∧
    SetEq3 SC (RegOp op SA SB) ∧
    (mkCurvedAnnulusUvNoCrossCert 0
      ⟨(CReal.ofRat_le_iff 0 R_cyl).mpr (Rat.le_of_lt hRcPos),
        fun h => Rat.ne_of_lt hRcPos (CReal.ofRat_inj.mp h)⟩
      ⟨(CReal.ofRat_le_iff R_cyl (R - r)).mpr (Rat.le_of_lt hClear),
        fun h => Rat.ne_of_lt hClear (CReal.ofRat_inj.mp h)⟩).Holds := by
  intro SA SB BA BB SC BC
  have hrC : (0 : CReal) < CReal.ofRat r := cReal_ofRat_lt_iff.mpr hr
  have hrRC : CReal.ofRat r < CReal.ofRat R := cReal_ofRat_lt_iff.mpr hrR
  have hRcC : (0 : CReal) < CReal.ofRat R_cyl := cReal_ofRat_lt_iff.mpr hRcPos
  have hClC : CReal.ofRat R_cyl < CReal.ofRat R - CReal.ofRat r := by
    rw [← CReal.ofRat_sub]; exact cReal_ofRat_lt_iff.mpr hClear
  have hzC : CReal.ofRat z0 < CReal.ofRat z1 := cReal_ofRat_lt_iff.mpr hz
  have hRegA := torusSolidSet3_isRegularClosed (cx := 0) (cy := 0) (cz := 0) hrC hrRC
  have hRegB := cylSolidSet3_isRegularClosed (cx := 0) (cy := 0) hRcC hzC
  have hRegC : IsRegularClosed SC := by
    cases op
    · exact isRegularClosed_union hRegA hRegB
    · exact isRegularClosed_empty
    · exact hRegA
  have hTopoC : WatertightSheets BC := by
    cases op
    · intro s hs; simp only [BC, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact (torusBRepRef_watertight _ _ _ _ _).1 s h1
      · exact cylBRepRef_watertight _ _ _ _ _ s h2
    · intro s hs; simp [BC] at hs
    · exact (torusBRepRef_watertight _ _ _ _ _).1
  have hDisjSolids : SetDisjoint3 SA SB := by
    intro p hpA hpB
    have hHole := (torusSolidSet3_aabb_and_hole (cx := 0) (cy := 0) (cz := 0) hr hrR p hpA).2
    have hCyl := hpB.1
    have hsqLt := cReal_sq_lt_sq_of_nonneg hRcC.1 hClC
    change (CReal.ofRat R - CReal.ofRat r) * (CReal.ofRat R - CReal.ofRat r) ≤
      (p.1 - 0) * (p.1 - 0) + (p.2.1 - 0) * (p.2.1 - 0) at hHole
    exact c_not_le_of_lt hsqLt (CReal.le_trans hHole hCyl)
  let dummyKey : IvBox3Keys := ⟨f64Key0, f64Key0, f64Key0, f64Key0, f64Key0, f64Key0⟩
  let nodesA := mkSingletonBvh dummyKey SA
  let nodesB := mkSingletonBvh dummyKey SB
  have hRootDisj : ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet :=
    ⟨by simp [nodesA, mkSingletonBvh], by simp [nodesB, mkSingletonBvh], hDisjSolids⟩
  have hRootEncA :
      ∀ (ha : 0 < nodesA.length) (p : Pt3), GeomBoundary BA p → (nodesA[0]'ha).pointSet p :=
    mkSingletonBvh_rootEnc fun p hp => by
      have hbnd := (torusBRepRef_geomBoundary_eq hrC hrRC p).mp hp
      exact torusSolidSet3_isClosed3 hrC hrRC p hbnd.1
  have hRootEncB :
      ∀ (hb : 0 < nodesB.length) (p : Pt3), GeomBoundary BB p → (nodesB[0]'hb).pointSet p :=
    mkSingletonBvh_rootEnc fun p hp => by
      have hbnd := (cylBRepRef_geomBoundary_eq hRcC hzC p).mp hp
      exact cylSolidSet3_isClosed3 hRcC p hbnd.1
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
    (torusBRepRef_geomBoundary_eq hrC hrRC) (cylBRepRef_geomBoundary_eq hRcC hzC)
    hTopoC hRootDisj hRootEncA hRootEncB hSheetMap (raySamplesCertOk_canonical op) hCover
  exact ⟨hW, hD, hEq, uvNoCrossCert_holds _⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 torusQuartic
#assert_std3 TorusSolidSet3
#assert_std3 TorusSolidOpen
#assert_std3 TorusSolidBnd
#assert_std3 torusBox3Rat
#assert_std3 torusQuartic_factor_polar
#assert_std3 torusQuartic_sign_iff_polar
#assert_std3 torusSolidSet3_aabb_and_hole
#assert_std3 torusPatch
#assert_std3 torusPatch_eval
#assert_std3 torusPatch_on_quartic
#assert_std3 torusQuarticOutNormal
#assert_std3 torusQuarticOutNormal_equator_signs
#assert_std3 torusFace
#assert_std3 torusFaces
#assert_std3 torus16HalfEdges
#assert_std3 torusSheet
#assert_std3 torusVerts
#assert_std3 torusBRepRef
#assert_std3 torusBRepRef_watertight
#assert_std3 torusSolidSet3_isClosed3
#assert_std3 torusSolidSet3_interior_eq
#assert_std3 torusSolidSet3_isRegularClosed
#assert_std3 torusSolidSet3_boundary_eq
#assert_std3 torusBRepRef_geomBoundary_eq
#assert_std3 torusBRepRef_ctrlInBox
#assert_std3 torusFaceBvhTree
#assert_std3 torusFaceBvhTree_sound
#assert_std3 torus_quartic_ray_parity
#assert_std3 torus_separated_bvh_master_sound_set3
#assert_std3 torus_hole_cylinder_disjoint_master_sound_set3

end LeanQbe.T.Examples.BRep.Proofs
