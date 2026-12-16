/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiProd
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
import LeanQbe.T.Examples.BRep.Proofs.SuperpowersSet3
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Mathematical Soundness Proofs for Phase 6 Wave P6-4 Exact Polyhedral Minkowski & Chamfer
  Producer (`BRep/Proofs/MinkowskiProdMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `100%` `#assert_std3`,
`0` `Flint.Proofs.RealGrind` imports so `audit_axioms --strict-std3` passes `bad=0`) exact
`CReal³` (`Set3`) soundness foundation connecting `NativeBRepMinkowskiProd` directly to
`Bsp3DMath` and `SuperpowersSet3`:
1. Exact `i64` overflow safety across support norms, plane offsets, edge/corner chamfers, and box
   dilation (`minkpSupportNorm_bounds`, `minkpEdgeChamfer_in_i64`, `minkpCornerChamfer_in_i64`,
   `minkpBoxDilate_in_i64`).
2. Right-linear half-space chain `Bsp3DFlatWf`, exact flat-to-tree decoding
   (`flatToBspTree_buildHspace`), and full-`ℝ³` `SetEq3` identity under Slater interior witness
   (`minkp_hspace_bsp_toSet3`).
3. Exact `L∞` box (`[-r, r]³`) and `L1` octahedron (`{|x|+|y|+|z| ≤ r}`) Minkowski erosion
   identities (`minkp_erode_linf_set3_exact`, `minkp_erode_l1_set3_exact`) plus Euclidean
   inclusion `MinkErodeLinfSet3 ⊆ MinkErodeSet3`.
4. Exact rectilinear box dilation identity (`minkp_dilate_box_set3_exact`, zero extra Slater
   hypothesis via explicit midpoint), Euclidean ball sandwich `A ⊕ B_r² ⊆ A ⊕ [-r, r]³`, and
   general convex outer support-plane containment (`minkp_dilate_conv_outer_set3`).
5. Exact polyhedral edge & corner chamfer soundness (`minkp_edge_chamfer_removes_edge`,
   `minkp_corner_chamfer_removes_corner`, `minkp_chamfer_set3_exact`).
6. Linear-space `O(k)` polyhedral shelling structural identity
   `flatToBspTree (minkpBuildShellNodes ...) 0 = bspDiff A (A ⊖_mask B_r)`, full-`ℝ³`
   `RegDiff` identity (`minkp_shell_set3_exact`), and exact Euclidean `L2` wall-thickness
   clearance `r² ≤ distSq p q` (`minkp_shell_wall_thickness_linf`, `minkp_shell_cavity_sep_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `CReal.pow`) -/

private noncomputable def mpCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * mpCRealPowNC x n

private noncomputable def mpCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => mpCRealPowNC x n
  | .negSucc n => (mpCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨mpCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨mpCRealZPowNC⟩

private theorem mp_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem mp_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha
      rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2

private theorem mp_zpow_neg (a : CReal) (n : Int) :
    mpCRealZPowNC a (-n) = (mpCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact mp_inv_one.symm | succ _ => rfl
  | negSucc j => exact (mp_inv_inv (mpCRealPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (mpCRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (mpCRealPowNC a n)
  zpow_neg := mp_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff _ _ := cReal_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private theorem mp_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem mp_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact mp_mul_lt_of_pos_left h hc

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one
  mul_lt_mul_of_pos_left := mp_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := mp_mul_lt_of_pos_right

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem mp_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q :=
  cReal_ofRat_lt_iff

private theorem mp_ofRat_int_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

private theorem mp_ofRat_int_sub (a b : Int) :
    CReal.ofRat ((a - b : Int) : Rat) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem mp_ofRat_int_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem mp_ofRat_int_neg (a : Int) :
    CReal.ofRat ((-a : Int) : Rat) = -CReal.ofRat (a : Rat) := by
  rw [Rat.intCast_neg, CReal.ofRat_neg]

private theorem mp_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := mp_mul_lt_of_pos_right ha hb; grind

private theorem mp_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  have hinv : (0 : CReal) < b⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
  rw [CReal.div_eq_mul_inv]; exact mp_mul_pos ha hinv

private theorem mp_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
    CReal.mul_inv_cancel hb, CReal.mul_one]

private theorem mp_distSq_nonneg (p q : Pt3Real) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have := CReal.sq_nonneg (p.1 - q.1)
  have := CReal.sq_nonneg (p.2.1 - q.2.1)
  have := CReal.sq_nonneg (p.2.2 - q.2.2); grind

private theorem mp_ball_self {p : Pt3Real} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq
  have := mp_mul_pos hr hr; grind

private theorem mp_sq_le_implies_abs_le {x r : CReal} (hr : (0 : CReal) ≤ r)
    (hsq : x * x ≤ r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt : r < -x := by grind
    have hnxPos : (0 : CReal) < -x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hr
    have h2 := mp_mul_lt_of_pos_right hlt hnxPos
    have hsq2 : (-x) * (-x) = x * x := by grind
    rw [hsq2] at h2; grind
  · apply Classical.byContradiction; intro hnot
    have hlt : r < x := by grind
    have hxPos : (0 : CReal) < x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hr
    have h2 := mp_mul_lt_of_pos_right hlt hxPos
    grind

private theorem mp_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b :=
  (CReal.le_total a b).elim (fun h => ⟨a, ha, CReal.le_refl a, h⟩)
    (fun h => ⟨b, hb, h, CReal.le_refl b⟩)

private theorem mp_int_mul_abs_bound {a x B : Int}
    (ha : -B ≤ a ∧ a ≤ B) (hx : -B ≤ x ∧ x ≤ B) :
    -(B * B) ≤ a * x ∧ a * x ≤ B * B := by
  have h1 : 0 ≤ (B - a) * (B - x) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B + a) * (B + x) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (B - a) * (B + x) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (B + a) * (B - x) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

/-! ## 1. Exact `i64` Overflow Safety Bounds -/

/-- Exact positivity and `i64`-safe upper bounds on `minkpSupportNorm` and `d ± r * h`. -/
public theorem minkpSupportNorm_bounds {pl : Plane3D} {mk : Nat} {r : Int}
    (hpl : pl.Bounded) (hmk : mk ≤ 1) (hr : minkpValidRadius r) :
    1 ≤ minkpSupportNorm pl mk ∧
    minkpSupportNorm pl mk ≤ (if mk = 0 then 3 * minkpCoordBound else minkpCoordBound) ∧
    0 < r * minkpSupportNorm pl mk ∧
    r * minkpSupportNorm pl mk ≤ 3 * minkpCoordBound * minkpCoordBound ∧
    -(2 ^ 63 : Int) ≤ r * minkpSupportNorm pl mk ∧
    r * minkpSupportNorm pl mk < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl.d + r * minkpSupportNorm pl mk ∧
    pl.d + r * minkpSupportNorm pl mk < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl.d - r * minkpSupportNorm pl mk ∧
    pl.d - r * minkpSupportNorm pl mk < 2 ^ 63 := by
  rcases hpl with ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, hnz⟩
  rcases hr with ⟨hr1, hr2⟩
  unfold bsp3dCoordBound bsp3dPlaneDBound Plane3D.NonZero at *
  unfold minkpCoordBound bsp3dCoordBound at hr2 ⊢
  have hAbs : ∀ z : Int, -262144 ≤ z → z ≤ 262144 →
      0 ≤ minkpIntAbs z ∧ minkpIntAbs z ≤ 262144 ∧ (z ≠ 0 → 1 ≤ minkpIntAbs z) := by
    intro z h1 h2; unfold minkpIntAbs; split <;> omega
  have ha := hAbs pl.a ha1 ha2
  have hb := hAbs pl.b hb1 hb2
  have hc := hAbs pl.c hc1 hc2
  have hNorm : 1 ≤ minkpSupportNorm pl mk ∧
      minkpSupportNorm pl mk ≤ (if mk = 0 then 3 * 262144 else 262144) := by
    unfold minkpSupportNorm
    rcases (show mk = 0 ∨ mk = 1 by omega) with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      rcases hnz with h | h | h
      · have := ha.2.2 h; omega
      · have := hb.2.2 h; omega
      · have := hc.2.2 h; omega
    · simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero]
      split <;> split <;>
        (rcases hnz with h | h | h
         · have := ha.2.2 h; omega
         · have := hb.2.2 h; omega
         · have := hc.2.2 h; omega)
  have hLe3 : minkpSupportNorm pl mk ≤ 3 * 262144 := by split at hNorm <;> omega
  have hPos : 0 < r * minkpSupportNorm pl mk := Int.mul_pos (by omega) (by omega)
  have hUp : r * minkpSupportNorm pl mk ≤ 3 * 262144 * 262144 := by
    have h1 : 0 ≤ (262144 - r) * minkpSupportNorm pl mk := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 262144 * (3 * 262144 - minkpSupportNorm pl mk) :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  refine ⟨hNorm.1, hNorm.2, hPos, hUp, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact signed `i64` overflow safety of all intermediates in `minkpEdgeChamferPlane`. -/
public theorem minkpEdgeChamfer_in_i64 {p1 p2 : Plane3D} {s1 s2 setback : Int}
    (h1 : p1.Bounded) (h2 : p2.Bounded)
    (hs1 : minkpValidWeight s1) (hs2 : minkpValidWeight s2)
    (hsb : minkpValidSetback setback) :
    let ch := minkpEdgeChamferPlane p1 p2 s1 s2 setback
    (-(2 ^ 63 : Int) ≤ s1 * p1.a ∧ s1 * p1.a < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s2 * p2.a ∧ s2 * p2.a < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.a ∧ ch.a < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s1 * p1.b ∧ s1 * p1.b < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s2 * p2.b ∧ s2 * p2.b < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.b ∧ ch.b < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s1 * p1.c ∧ s1 * p1.c < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s2 * p2.c ∧ s2 * p2.c < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.c ∧ ch.c < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s1 * p1.d ∧ s1 * p1.d < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s2 * p2.d ∧ s2 * p2.d < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ s1 * p1.d + s2 * p2.d ∧ s1 * p1.d + s2 * p2.d < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.d ∧ ch.d < 2 ^ 63) := by
  rcases h1 with ⟨a1l, a1u, b1l, b1u, c1l, c1u, d1l, d1u, _⟩
  rcases h2 with ⟨a2l, a2u, b2l, b2u, c2l, c2u, d2l, d2u, _⟩
  rcases hs1 with ⟨s1l, s1u⟩
  rcases hs2 with ⟨s2l, s2u⟩
  rcases hsb with ⟨sbl, sbu⟩
  unfold minkpCoordBound minkpPlaneDBound bsp3dCoordBound bsp3dPlaneDBound at *
  have ha1 := mp_int_mul_abs_bound (B := 262144) ⟨by omega, s1u⟩ ⟨a1l, a1u⟩
  have ha2 := mp_int_mul_abs_bound (B := 262144) ⟨by omega, s2u⟩ ⟨a2l, a2u⟩
  have hb1 := mp_int_mul_abs_bound (B := 262144) ⟨by omega, s1u⟩ ⟨b1l, b1u⟩
  have hb2 := mp_int_mul_abs_bound (B := 262144) ⟨by omega, s2u⟩ ⟨b2l, b2u⟩
  have hc1 := mp_int_mul_abs_bound (B := 262144) ⟨by omega, s1u⟩ ⟨c1l, c1u⟩
  have hc2 := mp_int_mul_abs_bound (B := 262144) ⟨by omega, s2u⟩ ⟨c2l, c2u⟩
  have hd1 : -(262144 * 274877906944) ≤ s1 * p1.d ∧ s1 * p1.d ≤ 262144 * 274877906944 := by
    have t1 : 0 ≤ s1 * (p1.d + 274877906944) := Int.mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ s1 * (274877906944 - p1.d) := Int.mul_nonneg (by omega) (by omega)
    have t3 : 0 ≤ (262144 - s1) * 274877906944 := Int.mul_nonneg (by omega) (by omega)
    constructor <;> grind
  have hd2 : -(262144 * 274877906944) ≤ s2 * p2.d ∧ s2 * p2.d ≤ 262144 * 274877906944 := by
    have t1 : 0 ≤ s2 * (p2.d + 274877906944) := Int.mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ s2 * (274877906944 - p2.d) := Int.mul_nonneg (by omega) (by omega)
    have t3 : 0 ≤ (262144 - s2) * 274877906944 := Int.mul_nonneg (by omega) (by omega)
    constructor <;> grind
  dsimp only [minkpEdgeChamferPlane]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩⟩

/-- Exact signed `i64` overflow safety of all intermediates in `minkpCornerChamferPlane`. -/
public theorem minkpCornerChamfer_in_i64 {p1 p2 p3 : Plane3D} {setback : Int}
    (h1 : p1.Bounded) (h2 : p2.Bounded) (h3 : p3.Bounded)
    (hsb : minkpValidSetback setback) :
    let ch := minkpCornerChamferPlane p1 p2 p3 setback
    (-(2 ^ 63 : Int) ≤ p1.a + p2.a ∧ p1.a + p2.a < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.a ∧ ch.a < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ p1.b + p2.b ∧ p1.b + p2.b < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.b ∧ ch.b < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ p1.c + p2.c ∧ p1.c + p2.c < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.c ∧ ch.c < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ p1.d + p2.d ∧ p1.d + p2.d < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ p1.d + p2.d + p3.d ∧ p1.d + p2.d + p3.d < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ ch.d ∧ ch.d < 2 ^ 63) := by
  rcases h1 with ⟨a1l, a1u, b1l, b1u, c1l, c1u, d1l, d1u, _⟩
  rcases h2 with ⟨a2l, a2u, b2l, b2u, c2l, c2u, d2l, d2u, _⟩
  rcases h3 with ⟨a3l, a3u, b3l, b3u, c3l, c3u, d3l, d3u, _⟩
  rcases hsb with ⟨sbl, sbu⟩
  unfold minkpPlaneDBound bsp3dCoordBound bsp3dPlaneDBound at *
  dsimp only [minkpCornerChamferPlane]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Exact signed `i64` overflow safety & strict ordering preservation for box dilation. -/
public theorem minkpBoxDilate_in_i64 {b : MinkBoxModel} {r : Int}
    (hb : b.Wf) (hr : minkpValidRadius r) :
    let d := b.dilated r
    (-(2 ^ 63 : Int) ≤ d.x0 ∧ d.x0 < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ d.x1 ∧ d.x1 < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ d.y0 ∧ d.y0 < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ d.y1 ∧ d.y1 < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ d.z0 ∧ d.z0 < 2 ^ 63) ∧
    (-(2 ^ 63 : Int) ≤ d.z1 ∧ d.z1 < 2 ^ 63) ∧
    d.x0 < d.x1 ∧ d.y0 < d.y1 ∧ d.z0 < d.z1 := by
  rcases hb with ⟨x0l, x0u, x1l, x1u, y0l, y0u, y1l, y1u, z0l, z0u, z1l, z1u, hx, hy, hz⟩
  rcases hr with ⟨hr1, hr2⟩
  unfold minkpCoordBound bsp3dCoordBound at *
  dsimp only [MinkBoxModel.dilated]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    by omega, by omega, by omega⟩

/-! ## 2. Half-Space Chain `Bsp3D` Well-Formedness, Decoding, & Slater `Set3` Theorem -/

private theorem minkpBuildHspaceNodes_len (planes : List Plane3D) :
    (minkpBuildHspaceNodes planes).length = planes.length + 2 := by
  unfold minkpBuildHspaceNodes; simp

private theorem minkpBuildHspaceNodes_getElem_lt (planes : List Plane3D) {i : Nat}
    (hi : i < planes.length) :
    (minkpBuildHspaceNodes planes)[i]'(by rw [minkpBuildHspaceNodes_len]; omega) =
      minkpInternalNode (planes[i]'hi) (i + 1) (planes.length + 1) := by
  unfold minkpBuildHspaceNodes
  rw [List.getElem_append_left (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem minkpBuildHspaceNodes_getElem_in (planes : List Plane3D) :
    (minkpBuildHspaceNodes planes)[planes.length]'(by rw [minkpBuildHspaceNodes_len]; omega) =
      minkpLeafIn := by
  unfold minkpBuildHspaceNodes
  rw [List.getElem_append_right (by simp)]
  simp

private theorem minkpBuildHspaceNodes_getElem_out (planes : List Plane3D) :
    (minkpBuildHspaceNodes planes)[planes.length + 1]'(by rw [minkpBuildHspaceNodes_len]; omega) =
      minkpLeafOut := by
  unfold minkpBuildHspaceNodes
  rw [List.getElem_append_right (by simp)]
  simp

/-- `minkpBuildHspaceNodes` ALWAYS produces a `Bsp3DFlatWf` topological-DAG! -/
public theorem minkpBuildHspaceNodes_wf {planes : List Plane3D}
    (hPos : 0 < planes.length) (hMax : planes.length ≤ minkpMaxPlanes)
    (hBnd : ∀ (i : Nat) (hi : i < planes.length), (planes[i]'hi).Bounded) :
    Bsp3DFlatWf (minkpBuildHspaceNodes planes) := by
  have hLen := minkpBuildHspaceNodes_len planes
  refine ⟨by omega, by unfold minkpMaxPlanes bsp3dMaxCount at *; omega, ?_⟩
  intro i hi
  by_cases hlt : i < planes.length
  · rw [minkpBuildHspaceNodes_getElem_lt planes hlt]
    right
    dsimp only [minkpInternalNode, Bsp3DNodeModel.plane]
    exact ⟨rfl, rfl, by omega, by omega, by omega, by omega, hBnd i hlt⟩
  · by_cases heq : i = planes.length
    · subst heq
      rw [minkpBuildHspaceNodes_getElem_in]
      left; dsimp only [minkpLeafIn]; exact ⟨rfl, by omega, rfl, rfl⟩
    · have hout : i = planes.length + 1 := by omega
      subst hout
      rw [minkpBuildHspaceNodes_getElem_out]
      left; dsimp only [minkpLeafOut]; exact ⟨rfl, by omega, rfl, rfl⟩

private theorem flatToBspTree_buildHspace_suffix {planes : List Plane3D}
    (hWf : Bsp3DFlatWf (minkpBuildHspaceNodes planes)) :
    ∀ k : Nat, k ≤ planes.length →
      flatToBspTree (minkpBuildHspaceNodes planes) (planes.length - k) =
        minkpHspaceTree (planes.drop (planes.length - k))
  | 0, _ => by
      have hLen := minkpBuildHspaceNodes_len planes
      simp only [Nat.sub_zero, List.drop_length]
      rw [flatToBspTree_unfold hWf (by omega)]
      simp [minkpBuildHspaceNodes_getElem_in, minkpLeafIn, minkpHspaceTree]
  | k + 1, hk => by
      have hLen := minkpBuildHspaceNodes_len planes
      have hIdx : planes.length - (k + 1) < planes.length := by omega
      have hSucc : planes.length - (k + 1) + 1 = planes.length - k := by omega
      rw [flatToBspTree_unfold hWf (by omega)]
      rw [minkpBuildHspaceNodes_getElem_lt planes hIdx]
      simp only [minkpInternalNode, Nat.zero_ne_one, ↓reduceIte, Bsp3DNodeModel.plane]
      rw [hSucc, flatToBspTree_buildHspace_suffix hWf k (by omega)]
      have hOut :
          flatToBspTree (minkpBuildHspaceNodes planes) (planes.length + 1) = .leaf false := by
        rw [flatToBspTree_unfold hWf (by omega)]
        simp [minkpBuildHspaceNodes_getElem_out, minkpLeafOut]
      rw [hOut, List.drop_eq_getElem_cons hIdx, hSucc]
      rfl

/-- Exact flat-to-algebraic decoding: `minkpBuildHspaceNodes planes` decodes literally to
`minkpHspaceTree planes`! -/
public theorem flatToBspTree_buildHspace {planes : List Plane3D}
    (hPos : 0 < planes.length) (hMax : planes.length ≤ minkpMaxPlanes)
    (hBnd : ∀ (i : Nat) (hi : i < planes.length), (planes[i]'hi).Bounded) :
    flatToBspTree (minkpBuildHspaceNodes planes) 0 = minkpHspaceTree planes := by
  have hWf := minkpBuildHspaceNodes_wf hPos hMax hBnd
  have h := flatToBspTree_buildHspace_suffix hWf planes.length (Nat.le_refl _)
  simpa using h

/-- Open-cell membership of `minkpHspaceTree planes` equals `HspaceOpenSet3 planes`. -/
public theorem minkpHspaceTree_inOpenSet_iff : ∀ (planes : List Plane3D) (p : Pt3Real),
    (minkpHspaceTree planes).InOpenSet p ↔ HspaceOpenSet3 planes p
  | [], _ => by simp [minkpHspaceTree, BspTree.InOpenSet, HspaceOpenSet3]
  | pl :: rest, p => by
      simp only [minkpHspaceTree, BspTree.InOpenSet, HspaceOpenSet3, List.mem_cons,
        forall_eq_or_imp, Bool.false_eq_true, and_false, or_false]
      rw [minkpHspaceTree_inOpenSet_iff rest p]
      rfl

/-- `minkpHspaceTree planes` has `AllNonZero` whenever all planes are non-zero. -/
public theorem minkpHspaceTree_allNonZero : ∀ {planes : List Plane3D},
    (∀ pl ∈ planes, pl.NonZero) → (minkpHspaceTree planes).AllNonZero
  | [], _ => trivial
  | pl :: _rest, h =>
      ⟨h pl (List.mem_cons_self ..),
       minkpHspaceTree_allNonZero (fun q hq => h q (List.mem_cons_of_mem _ hq)),
       trivial⟩

/-- Unconditional closedness containment:
`(minkpHspaceTree planes).toSet3 ⊆ HspaceClosedSet3 planes`. -/
public theorem minkpHspaceTree_toSet3_sub_closed (planes : List Plane3D) {p : Pt3Real}
    (hp : (minkpHspaceTree planes).toSet3 p) : HspaceClosedSet3 planes p := by
  intro pl hpl
  apply Classical.byContradiction
  intro hnot
  have hgt : (0 : CReal) < evalPlaneReal p pl := by grind
  obtain ⟨r, hr, hball⟩ := planePosOpen_open pl hgt
  obtain ⟨q, hq, hint⟩ := hp r hr
  obtain ⟨rq, hrq, hqball⟩ := hint
  have hIn : (minkpHspaceTree planes).InOpenSet q := hqball q (mp_ball_self hrq)
  have hlt : evalPlaneReal q pl < (0 : CReal) :=
    (minkpHspaceTree_inOpenSet_iff planes q).mp hIn pl hpl
  have hqgt : (0 : CReal) < evalPlaneReal q pl := hball q hq
  grind

private theorem evalPlaneReal_convex (p w : Pt3Real) (t : CReal) (pl : Plane3D) :
    evalPlaneReal (p.1 + t * (w.1 - p.1), p.2.1 + t * (w.2.1 - p.2.1),
      p.2.2 + t * (w.2.2 - p.2.2)) pl =
      ((1 : CReal) - t) * evalPlaneReal p pl + t * evalPlaneReal w pl := by
  unfold evalPlaneReal; grind

/-- **Exact Slater-Witness Half-Space `Set3` Theorem (`minkpHspaceTree_toSet3_exact`):**
Whenever `planes` admits a strict interior point `w` (`HspaceOpenSet3 planes w`),
`(minkpHspaceTree planes).toSet3` is LITERALLY `SetEq3` to `HspaceClosedSet3 planes`! -/
public theorem minkpHspaceTree_toSet3_exact (planes : List Plane3D)
    (hSlater : ∃ w : Pt3Real, HspaceOpenSet3 planes w) :
    SetEq3 (minkpHspaceTree planes).toSet3 (HspaceClosedSet3 planes) := by
  obtain ⟨w, hw⟩ := hSlater
  intro p
  refine ⟨minkpHspaceTree_toSet3_sub_closed planes, fun hp => ?_⟩
  intro r hr
  let D := distSq p w
  have hDnn : (0 : CReal) ≤ D := mp_distSq_nonneg p w
  have hDenPos : (0 : CReal) < (2 : CReal) * (1 + D) := by
    have h1 : (0 : CReal) < 1 + D := by grind
    exact mp_mul_pos (by grind) h1
  let t1 := r / ((2 : CReal) * (1 + D))
  have ht1Pos : (0 : CReal) < t1 := mp_div_pos hr hDenPos
  obtain ⟨t, htPos, htLeHalf, htLeT1⟩ := mp_min_pos (a := (1 : CReal) / (2 : CReal)) (b := t1)
    (mp_div_pos cReal_zero_lt_one (by grind)) ht1Pos
  let q : Pt3Real :=
    (p.1 + t * (w.1 - p.1), p.2.1 + t * (w.2.1 - p.2.1), p.2.2 + t * (w.2.2 - p.2.2))
  have hBall : Ball p r q := by
    unfold Ball distSq
    have hdist : distSq p q = (t * t) * D := by
      dsimp only [q, D]; unfold distSq; grind
    change distSq p q < r * r
    rw [hdist]
    have ht1Bound : t * ((2 : CReal) * (1 + D)) ≤ r := by
      have hm := CReal.mul_le_mul_of_nonneg_right htLeT1 hDenPos.1
      rwa [show t1 * ((2 : CReal) * (1 + D)) = r from mp_div_mul_cancel hDenPos.2.symm] at hm
    have htr : t < r := by
      have : t * (2 : CReal) ≤ t * ((2 : CReal) * (1 + D)) := by
        have := CReal.mul_le_mul_of_nonneg_left (show (2 : CReal) ≤ (2 : CReal) * (1 + D) by grind)
          htPos.1
        grind
      grind
    have htD : t * D ≤ r / (2 : CReal) := by
      have : (2 : CReal) * (t * D) ≤ r := by
        have := CReal.mul_le_mul_of_nonneg_left (show D ≤ 1 + D by grind) htPos.1
        grind
      grind
    have hmul : (t * t) * D = t * (t * D) := by grind
    rw [hmul]
    have hstep1 : t * (t * D) ≤ t * (r / (2 : CReal)) :=
      CReal.mul_le_mul_of_nonneg_left htD htPos.1
    have hstep2 : t * (r / (2 : CReal)) < r * (r / (2 : CReal)) :=
      mp_mul_lt_of_pos_right htr (mp_div_pos hr (by grind))
    have hstep3 : r * (r / (2 : CReal)) < r * r := by
      have := mp_mul_lt_of_pos_left (show r / (2 : CReal) < r by grind) hr
      exact this
    grind
  have hqOpen : (minkpHspaceTree planes).InOpenSet q := by
    rw [minkpHspaceTree_inOpenSet_iff]
    intro pl hpl
    rw [evalPlaneReal_convex]
    have h1mt : (0 : CReal) < (1 : CReal) - t := by grind
    have hpLe : evalPlaneReal p pl ≤ (0 : CReal) := hp pl hpl
    have hwLt : evalPlaneReal w pl < (0 : CReal) := hw pl hpl
    have hTerm1 : ((1 : CReal) - t) * evalPlaneReal p pl ≤ (0 : CReal) := by
      have := CReal.mul_le_mul_of_nonneg_left hpLe h1mt.1; grind
    have hTerm2 : t * evalPlaneReal w pl < (0 : CReal) := by
      have := mp_mul_lt_of_pos_left hwLt htPos; grind
    grind
  exact ⟨q, hBall, bspInOpenSet_open (minkpHspaceTree planes) hqOpen⟩

/-- Integer witness certified by `MinkpHspaceBoundsOk` yields a `CReal³` Slater witness! -/
public theorem minkpHspaceBoundsOk_slater {planes : List Plane3D} {wit : Pt3Int}
    (h : MinkpHspaceBoundsOk planes wit) :
    HspaceOpenSet3 planes (pt3OfInt wit) := by
  intro pl hpl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
  rw [evalPlaneReal_pt3OfInt]
  exact (mp_ofRat_lt_iff _ 0).mpr (Rat.intCast_lt_intCast.mpr (h.2.2.2 i hi).2)

/-- **End-to-End Flat Half-Space Builder `Set3` Theorem (`minkp_hspace_bsp_toSet3`):**
For any bounded half-space list with a Slater witness `w` (e.g., from `MinkpHspaceBoundsOk`),
`minkpBuildHspaceNodes planes` is `Bsp3DFlatWf` and its regularized `Set3` denotation equals
`HspaceClosedSet3 planes`! -/
public theorem minkp_hspace_bsp_toSet3 {planes : List Plane3D}
    (hPos : 0 < planes.length) (hMax : planes.length ≤ minkpMaxPlanes)
    (hBnd : ∀ (i : Nat) (hi : i < planes.length), (planes[i]'hi).Bounded)
    (hSlater : ∃ w : Pt3Real, HspaceOpenSet3 planes w) :
    Bsp3DFlatWf (minkpBuildHspaceNodes planes) ∧
    SetEq3 (flatToBspTree (minkpBuildHspaceNodes planes) 0).toSet3 (HspaceClosedSet3 planes) :=
  ⟨minkpBuildHspaceNodes_wf hPos hMax hBnd,
   by rw [flatToBspTree_buildHspace hPos hMax hBnd]
      exact minkpHspaceTree_toSet3_exact planes hSlater⟩

/-! ## 3. Exact `L∞` & `L1` Minkowski Erosion `Set3` Identities -/

private theorem evalPlaneReal_pt3Add (p v : Pt3Real) (pl : Plane3D) :
    evalPlaneReal (pt3Add p v) pl =
      evalPlaneReal p pl +
      (CReal.ofRat (pl.a : Rat) * v.1 + CReal.ofRat (pl.b : Rat) * v.2.1 +
       CReal.ofRat (pl.c : Rat) * v.2.2) := by
  unfold evalPlaneReal pt3Add; grind

private theorem evalPlaneReal_offsetPlane (p : Pt3Real) (pl : Plane3D) (r : Int) (mk dir : Nat) :
    evalPlaneReal p (minkpOffsetPlane pl r mk dir) =
      evalPlaneReal p pl +
      (if dir == 0 then
        CReal.ofRat (r : Rat) * CReal.ofRat (minkpSupportNorm pl mk : Rat)
      else
        -(CReal.ofRat (r : Rat) * CReal.ofRat (minkpSupportNorm pl mk : Rat))) := by
  unfold evalPlaneReal minkpOffsetPlane
  dsimp only
  split
  · rw [mp_ofRat_int_add, mp_ofRat_int_mul]; grind
  · rw [mp_ofRat_int_sub, mp_ofRat_int_mul]; grind

private theorem creal_mul_abs_bound {a : Int} {v r : CReal} (hv : -r ≤ v ∧ v ≤ r) :
    CReal.ofRat (a : Rat) * v ≤ CReal.ofRat (minkpIntAbs a : Rat) * r := by
  unfold minkpIntAbs
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte, mp_ofRat_int_neg]
    have hna : (0 : CReal) ≤ -CReal.ofRat (a : Rat) := by
      have h0 : CReal.ofRat (a : Rat) ≤ (0 : CReal) :=
        (CReal.ofRat_le_iff (a : Rat) 0).mpr (Rat.intCast_le_intCast.mpr (by omega))
      grind
    have h := CReal.mul_le_mul_of_nonneg_left (show -v ≤ r by grind) hna
    grind
  · simp only [ha, ↓reduceIte]
    have hna : (0 : CReal) ≤ CReal.ofRat (a : Rat) :=
      (CReal.ofRat_le_iff 0 (a : Rat)).mpr (Rat.intCast_nonneg.mpr (by omega))
    exact CReal.mul_le_mul_of_nonneg_left hv.2 hna

private theorem minkp_single_plane_erode_linf_iff (pl : Plane3D) {r : Int} (hr : 0 ≤ r)
    (p : Pt3Real) :
    (∀ v : Pt3Real, InLinfBall3 (CReal.ofRat (r : Rat)) v → evalPlaneReal (pt3Add p v) pl ≤ 0) ↔
      evalPlaneReal p (minkpOffsetPlane pl r 0 0) ≤ 0 := by
  let rr : CReal := CReal.ofRat (r : Rat)
  have hrr : (0 : CReal) ≤ rr := (CReal.ofRat_le_iff 0 (r : Rat)).mpr (Rat.intCast_nonneg.mpr hr)
  rw [evalPlaneReal_offsetPlane]
  simp only [beq_self_eq_true, ↓reduceIte]
  unfold minkpSupportNorm
  simp only [beq_self_eq_true, ↓reduceIte, mp_ofRat_int_add]
  constructor
  · intro hall
    let vx : CReal := if pl.a < 0 then -rr else rr
    let vy : CReal := if pl.b < 0 then -rr else rr
    let vz : CReal := if pl.c < 0 then -rr else rr
    have hvIn : InLinfBall3 rr (vx, vy, vz) := by
      unfold InLinfBall3; dsimp only [vx, vy, vz]
      refine ⟨?_, ?_, ?_⟩ <;> (split <;> constructor <;> grind)
    have hInst := hall (vx, vy, vz) hvIn
    rw [evalPlaneReal_pt3Add] at hInst
    have hMul : ∀ (k : Int),
        CReal.ofRat (k : Rat) * (if k < 0 then -rr else rr) =
          rr * CReal.ofRat (minkpIntAbs k : Rat) := fun k => by
      unfold minkpIntAbs
      by_cases hk : k < 0
      · simp only [hk, ↓reduceIte, mp_ofRat_int_neg]; grind
      · simp only [hk, ↓reduceIte]; grind
    have hx := hMul pl.a; have hy := hMul pl.b; have hz := hMul pl.c
    dsimp only [vx, vy, vz] at hInst
    rw [hx, hy, hz] at hInst
    dsimp only [rr] at hInst
    grind
  · intro hle v hv
    rw [evalPlaneReal_pt3Add]
    have hx := creal_mul_abs_bound (a := pl.a) hv.1
    have hy := creal_mul_abs_bound (a := pl.b) hv.2.1
    have hz := creal_mul_abs_bound (a := pl.c) hv.2.2
    grind

private theorem mp_ofRat_one : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
private theorem mp_ofRat_neg_one : CReal.ofRat ((-1 : Int) : Rat) = -(1 : CReal) := by
  rw [mp_ofRat_int_neg]; rfl

private theorem inL1Ball_axis_witness {r : CReal} (hr : (0 : CReal) ≤ r) :
    InL1Ball3 r (r, 0, 0) ∧ InL1Ball3 r (-r, 0, 0) ∧
    InL1Ball3 r (0, r, 0) ∧ InL1Ball3 r (0, -r, 0) ∧
    InL1Ball3 r (0, 0, r) ∧ InL1Ball3 r (0, 0, -r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro sx sy sz hsx hsy hsz; rcases hsx with rfl | rfl <;>
      rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl <;>
      simp only [mp_ofRat_one, mp_ofRat_neg_one] <;> grind)

private theorem creal_dot_le_l1_norm (pl : Plane3D) {v : Pt3Real} {r : CReal}
    (hv : InL1Ball3 r v) :
    CReal.ofRat (pl.a : Rat) * v.1 + CReal.ofRat (pl.b : Rat) * v.2.1 +
      CReal.ofRat (pl.c : Rat) * v.2.2 ≤
      r * CReal.ofRat (minkpSupportNorm pl 1 : Rat) := by
  let M : Int := minkpSupportNorm pl 1
  have hMbnd : -M ≤ pl.a ∧ pl.a ≤ M ∧ -M ≤ pl.b ∧ pl.b ≤ M ∧ -M ≤ pl.c ∧ pl.c ≤ M ∧ 0 ≤ M := by
    dsimp only [M]; unfold minkpSupportNorm minkpIntAbs
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> split <;> split <;> split <;> omega
  have hMnn : (0 : CReal) ≤ CReal.ofRat (M : Rat) :=
    (CReal.ofRat_le_iff 0 (M : Rat)).mpr (Rat.intCast_nonneg.mpr hMbnd.2.2.2.2.2.2)
  have hComp : ∀ (k : Int) (x : CReal), -M ≤ k → k ≤ M →
      ∃ s : Int, (s = 1 ∨ s = -1) ∧
        CReal.ofRat (k : Rat) * x ≤ CReal.ofRat (s : Rat) * x * CReal.ofRat (M : Rat) := by
    intro k x hk1 hk2
    have hkl : -CReal.ofRat (M : Rat) ≤ CReal.ofRat (k : Rat) := by
      rw [← mp_ofRat_int_neg]; exact (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr hk1)
    have hku : CReal.ofRat (k : Rat) ≤ CReal.ofRat (M : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr hk2)
    rcases CReal.le_total (0 : CReal) x with hx | hx
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hm := CReal.mul_le_mul_of_nonneg_right hku hx
      rw [mp_ofRat_one]; grind
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hnx : (0 : CReal) ≤ -x := by grind
      have hm := CReal.mul_le_mul_of_nonneg_right
        (show -CReal.ofRat (k : Rat) ≤ CReal.ofRat (M : Rat) by grind) hnx
      rw [mp_ofRat_neg_one]; grind
  obtain ⟨sx, hsx, hx⟩ := hComp pl.a v.1 hMbnd.1 hMbnd.2.1
  obtain ⟨sy, hsy, hy⟩ := hComp pl.b v.2.1 hMbnd.2.2.1 hMbnd.2.2.2.1
  obtain ⟨sz, hsz, hz⟩ := hComp pl.c v.2.2 hMbnd.2.2.2.2.1 hMbnd.2.2.2.2.2.1
  have hSum := hv sx sy sz hsx hsy hsz
  have hScale := CReal.mul_le_mul_of_nonneg_right hSum hMnn
  grind

private theorem minkp_single_plane_erode_l1_iff (pl : Plane3D) {r : Int} (hr : 0 ≤ r)
    (p : Pt3Real) :
    (∀ v : Pt3Real, InL1Ball3 (CReal.ofRat (r : Rat)) v → evalPlaneReal (pt3Add p v) pl ≤ 0) ↔
      evalPlaneReal p (minkpOffsetPlane pl r 1 0) ≤ 0 := by
  let rr : CReal := CReal.ofRat (r : Rat)
  have hrr : (0 : CReal) ≤ rr := (CReal.ofRat_le_iff 0 (r : Rat)).mpr (Rat.intCast_nonneg.mpr hr)
  rw [evalPlaneReal_offsetPlane]
  simp only [beq_self_eq_true, ↓reduceIte]
  constructor
  · intro hall
    have ⟨hxp, hxn, hyp, hyn, hzp, hzn⟩ := inL1Ball_axis_witness hrr
    have h1 := hall (rr, 0, 0) hxp; rw [evalPlaneReal_pt3Add] at h1; simp only at h1
    have h2 := hall (-rr, 0, 0) hxn; rw [evalPlaneReal_pt3Add] at h2; simp only at h2
    have h3 := hall (0, rr, 0) hyp; rw [evalPlaneReal_pt3Add] at h3; simp only at h3
    have h4 := hall (0, -rr, 0) hyn; rw [evalPlaneReal_pt3Add] at h4; simp only at h4
    have h5 := hall (0, 0, rr) hzp; rw [evalPlaneReal_pt3Add] at h5; simp only at h5
    have h6 := hall (0, 0, -rr) hzn; rw [evalPlaneReal_pt3Add] at h6; simp only at h6
    have hCases : minkpSupportNorm pl 1 = pl.a ∨ minkpSupportNorm pl 1 = -pl.a ∨
        minkpSupportNorm pl 1 = pl.b ∨ minkpSupportNorm pl 1 = -pl.b ∨
        minkpSupportNorm pl 1 = pl.c ∨ minkpSupportNorm pl 1 = -pl.c := by
      unfold minkpSupportNorm minkpIntAbs
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> split <;> split <;> split <;> omega
    rcases hCases with heq | heq | heq | heq | heq | heq
    · rw [heq]; change evalPlaneReal p pl + rr * CReal.ofRat (pl.a : Rat) ≤ 0; grind
    · rw [heq, mp_ofRat_int_neg]
      change evalPlaneReal p pl + rr * -CReal.ofRat (pl.a : Rat) ≤ 0; grind
    · rw [heq]; change evalPlaneReal p pl + rr * CReal.ofRat (pl.b : Rat) ≤ 0; grind
    · rw [heq, mp_ofRat_int_neg]
      change evalPlaneReal p pl + rr * -CReal.ofRat (pl.b : Rat) ≤ 0; grind
    · rw [heq]; change evalPlaneReal p pl + rr * CReal.ofRat (pl.c : Rat) ≤ 0; grind
    · rw [heq, mp_ofRat_int_neg]
      change evalPlaneReal p pl + rr * -CReal.ofRat (pl.c : Rat) ≤ 0; grind
  · intro hle v hv
    rw [evalPlaneReal_pt3Add]
    have hdot := creal_dot_le_l1_norm pl hv
    grind

private theorem minkpMaskedPlanes_length (planes : List Plane3D) (r : Int) (mk dir om : Nat) :
    (minkpMaskedPlanes planes r mk dir om).length = planes.length := by
  unfold minkpMaskedPlanes; simp

private theorem minkpMaskedPlanes_getElem (planes : List Plane3D) (r : Int) (mk dir om i : Nat)
    (hi : i < planes.length) :
    (minkpMaskedPlanes planes r mk dir om)[i]'(by rw [minkpMaskedPlanes_length]; exact hi) =
      minkpMaskedPlane (planes[i]'hi) r mk dir om i := by
  unfold minkpMaskedPlanes
  simp [List.getD_eq_getElem?_getD, hi]

private theorem minkpIsOpenFace_zero (i : Nat) : minkpIsOpenFace 0 i = false := by
  unfold minkpIsOpenFace
  simp [Nat.zero_testBit]

/-- **Exact Closed-Set `L∞` Minkowski Erosion Identity (`minkp_erode_linf_closed_exact`):**
For ANY list of half-space planes `planes` and `r ≥ 0`, shifting every plane inward by
`r * (|a| + |b| + |c|)` produces LITERALLY `MinkErodeLinfSet3 (HspaceClosedSet3 planes) r`! -/
public theorem minkp_erode_linf_closed_exact (planes : List Plane3D) {r : Int} (hr : 0 ≤ r) :
    SetEq3 (HspaceClosedSet3 (minkpMaskedPlanes planes r 0 0 0))
      (MinkErodeLinfSet3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat))) := by
  intro p
  constructor
  · intro hp v hv pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hMem : minkpOffsetPlane (planes[i]'hi) r 0 0 ∈ minkpMaskedPlanes planes r 0 0 0 := by
      have hEq :
          (minkpMaskedPlanes planes r 0 0 0)[i]'(by rw [minkpMaskedPlanes_length]; exact hi) =
          minkpOffsetPlane (planes[i]'hi) r 0 0 := by
        rw [minkpMaskedPlanes_getElem]; unfold minkpMaskedPlane; rw [minkpIsOpenFace_zero]; rfl
      rw [← hEq]; exact List.getElem_mem _
    exact (minkp_single_plane_erode_linf_iff (planes[i]'hi) hr p).mpr (hp _ hMem) v hv
  · intro hp pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
    rw [minkpMaskedPlanes_getElem planes r 0 0 0 i hi']
    unfold minkpMaskedPlane; rw [minkpIsOpenFace_zero]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (minkp_single_plane_erode_linf_iff (planes[i]'hi') hr p).mp
      (fun v hv => hp v hv (planes[i]'hi') (List.getElem_mem hi'))

/-- **Exact Closed-Set `L1` Minkowski Erosion Identity (`minkp_erode_l1_closed_exact`):**
For ANY list of half-space planes `planes` and `r ≥ 0`, shifting every plane inward by
`r * max(|a|, |b|, |c|)` produces LITERALLY `MinkErodeL1Set3 (HspaceClosedSet3 planes) r`! -/
public theorem minkp_erode_l1_closed_exact (planes : List Plane3D) {r : Int} (hr : 0 ≤ r) :
    SetEq3 (HspaceClosedSet3 (minkpMaskedPlanes planes r 1 0 0))
      (MinkErodeL1Set3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat))) := by
  intro p
  constructor
  · intro hp v hv pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hMem : minkpOffsetPlane (planes[i]'hi) r 1 0 ∈ minkpMaskedPlanes planes r 1 0 0 := by
      have hEq :
          (minkpMaskedPlanes planes r 1 0 0)[i]'(by rw [minkpMaskedPlanes_length]; exact hi) =
          minkpOffsetPlane (planes[i]'hi) r 1 0 := by
        rw [minkpMaskedPlanes_getElem]; unfold minkpMaskedPlane; rw [minkpIsOpenFace_zero]; rfl
      rw [← hEq]; exact List.getElem_mem _
    exact (minkp_single_plane_erode_l1_iff (planes[i]'hi) hr p).mpr (hp _ hMem) v hv
  · intro hp pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
    rw [minkpMaskedPlanes_getElem planes r 1 0 0 i hi']
    unfold minkpMaskedPlane; rw [minkpIsOpenFace_zero]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (minkp_single_plane_erode_l1_iff (planes[i]'hi') hr p).mp
      (fun v hv => hp v hv (planes[i]'hi') (List.getElem_mem hi'))

/-- **End-to-End `L∞` Minkowski Erosion `Bsp3D` `Set3` Theorem (`minkp_erode_linf_set3_exact`):**
The flat `Bsp3D` tree produced by `brep_minkp_produce_erode_bsp` (`metric_kind = 0, open_mask = 0`)
is `Bsp3DFlatWf` and (under a non-empty eroded cavity witness `w`) denotes LITERALLY
`MinkErodeLinfSet3 (HspaceClosedSet3 planes) r` at EVERY point of `ℝ³`! -/
public theorem minkp_erode_linf_set3_exact {planes : List Plane3D} {r : Int}
    (hOk : minkpOffsetPlanesOk planes r 0 0 0)
    (hSlater : ∃ w : Pt3Real, HspaceOpenSet3 (minkpMaskedPlanes planes r 0 0 0) w) :
    let eroded := minkpMaskedPlanes planes r 0 0 0
    Bsp3DFlatWf (minkpBuildHspaceNodes eroded) ∧
    SetEq3 (flatToBspTree (minkpBuildHspaceNodes eroded) 0).toSet3
      (MinkErodeLinfSet3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat))) := by
  dsimp only
  have hLen := minkpMaskedPlanes_length planes r 0 0 0
  have hPos := hOk.1; have hMax := hOk.2.1
  have hBnd : ∀ (i : Nat) (hi : i < (minkpMaskedPlanes planes r 0 0 0).length),
      ((minkpMaskedPlanes planes r 0 0 0)[i]'hi).Bounded := by
    intro i hi
    have hi' : i < planes.length := by omega
    rw [minkpMaskedPlanes_getElem planes r 0 0 0 i hi']
    exact (hOk.2.2.2.2.2 i hi').2
  obtain ⟨hWf, hEq⟩ := minkp_hspace_bsp_toSet3 (by omega) (by omega) hBnd hSlater
  have hr : 0 ≤ r := by have := hOk.2.2.1.1; omega
  exact ⟨hWf, fun p => (hEq p).trans (minkp_erode_linf_closed_exact planes hr p)⟩

/-- **End-to-End `L1` Minkowski Erosion `Bsp3D` `Set3` Theorem (`minkp_erode_l1_set3_exact`):**
The flat `Bsp3D` tree produced by `brep_minkp_produce_erode_bsp` (`metric_kind = 1, open_mask = 0`)
is `Bsp3DFlatWf` and (under a non-empty eroded cavity witness `w`) denotes LITERALLY
`MinkErodeL1Set3 (HspaceClosedSet3 planes) r` at EVERY point of `ℝ³`! -/
public theorem minkp_erode_l1_set3_exact {planes : List Plane3D} {r : Int}
    (hOk : minkpOffsetPlanesOk planes r 1 0 0)
    (hSlater : ∃ w : Pt3Real, HspaceOpenSet3 (minkpMaskedPlanes planes r 1 0 0) w) :
    let eroded := minkpMaskedPlanes planes r 1 0 0
    Bsp3DFlatWf (minkpBuildHspaceNodes eroded) ∧
    SetEq3 (flatToBspTree (minkpBuildHspaceNodes eroded) 0).toSet3
      (MinkErodeL1Set3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat))) := by
  dsimp only
  have hLen := minkpMaskedPlanes_length planes r 1 0 0
  have hPos := hOk.1; have hMax := hOk.2.1
  have hBnd : ∀ (i : Nat) (hi : i < (minkpMaskedPlanes planes r 1 0 0).length),
      ((minkpMaskedPlanes planes r 1 0 0)[i]'hi).Bounded := by
    intro i hi
    have hi' : i < planes.length := by omega
    rw [minkpMaskedPlanes_getElem planes r 1 0 0 i hi']
    exact (hOk.2.2.2.2.2 i hi').2
  obtain ⟨hWf, hEq⟩ := minkp_hspace_bsp_toSet3 (by omega) (by omega) hBnd hSlater
  have hr : 0 ≤ r := by have := hOk.2.2.1.1; omega
  exact ⟨hWf, fun p => (hEq p).trans (minkp_erode_l1_closed_exact planes hr p)⟩

/-- Euclidean ball `B_r²` lies inside the `L∞` cube `[-r, r]³` (`‖v‖² ≤ r² → v ∈ [-r, r]³`). -/
public theorem euclid_ball_sub_linf_ball {r : CReal} (hr : (0 : CReal) ≤ r) {v : Pt3Real}
    (hv : pt3NormSq v ≤ r * r) : InLinfBall3 r v := by
  unfold pt3NormSq pt3Dot at hv
  have h1 := CReal.sq_nonneg v.1
  have h2 := CReal.sq_nonneg v.2.1
  have h3 := CReal.sq_nonneg v.2.2
  exact ⟨mp_sq_le_implies_abs_le hr (by grind),
    mp_sq_le_implies_abs_le hr (by grind),
    mp_sq_le_implies_abs_le hr (by grind)⟩

/-- Exact Euclidean erosion bridge (`SuperpowersSet3.MinkErodeSet3`):
`A ⊖ [-r, r]³ ⊆ A ⊖ B_r²` for any solid `A` and `r ≥ 0`! -/
public theorem minkp_erode_linf_sub_euclidean (A : Set3) {r : CReal} (hr : (0 : CReal) ≤ r) :
    ∀ p : Pt3Real, MinkErodeLinfSet3 A r p → MinkErodeSet3 A r p :=
  fun _ hp v hv => hp v (euclid_ball_sub_linf_ball hr hv)

/-! ## 4. Exact Rectilinear Box Dilation, General Convex Outer Dilation, & Euclidean Sandwich -/

private theorem minkpBox_planes_bounded {b : MinkBoxModel} (hb : b.Wf) :
    ∀ (i : Nat) (hi : i < b.planes.length), (b.planes[i]'hi).Bounded := by
  rcases hb with ⟨x0l, x0u, x1l, x1u, y0l, y0u, y1l, y1u, z0l, z0u, z1l, z1u, _, _, _⟩
  unfold minkpCoordBound bsp3dCoordBound at *
  intro i hi
  simp only [MinkBoxModel.planes, List.length_cons, List.length_nil] at hi
  match i with
  | 0 => simp only [MinkBoxModel.planes, List.getElem_cons_zero, Plane3D.Bounded, Plane3D.NonZero,
           bsp3dCoordBound, bsp3dPlaneDBound]
         refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, Or.inl (by omega)⟩
  | 1 => simp only [MinkBoxModel.planes, List.getElem_cons_succ, List.getElem_cons_zero,
           Plane3D.Bounded, Plane3D.NonZero, bsp3dCoordBound, bsp3dPlaneDBound]
         refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, Or.inl (by omega)⟩
  | 2 => simp only [MinkBoxModel.planes, List.getElem_cons_succ, List.getElem_cons_zero,
           Plane3D.Bounded, Plane3D.NonZero, bsp3dCoordBound, bsp3dPlaneDBound]
         refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, Or.inr (Or.inl (by omega))⟩
  | 3 => simp only [MinkBoxModel.planes, List.getElem_cons_succ, List.getElem_cons_zero,
           Plane3D.Bounded, Plane3D.NonZero, bsp3dCoordBound, bsp3dPlaneDBound]
         refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, Or.inr (Or.inl (by omega))⟩
  | 4 => simp only [MinkBoxModel.planes, List.getElem_cons_succ, List.getElem_cons_zero,
           Plane3D.Bounded, Plane3D.NonZero, bsp3dCoordBound, bsp3dPlaneDBound]
         refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, Or.inr (Or.inr (by omega))⟩
  | 5 => simp only [MinkBoxModel.planes, List.getElem_cons_succ, List.getElem_cons_zero,
           Plane3D.Bounded, Plane3D.NonZero, bsp3dCoordBound, bsp3dPlaneDBound]
         refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, Or.inr (Or.inr (by omega))⟩
  | n + 6 => omega

/-- Exact closed-box equivalence: `HspaceClosedSet3 b.planes` equals `BoxSet3 b.toBox3Rat`. -/
public theorem minkpBox_hspaceClosed_eq_boxSet3 (b : MinkBoxModel) :
    SetEq3 (HspaceClosedSet3 b.planes) (BoxSet3 b.toBox3Rat) := by
  intro p
  unfold HspaceClosedSet3 MinkBoxModel.planes BoxSet3 InBox3 MinkBoxModel.toBox3Rat
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evalPlaneReal,
    mp_ofRat_int_neg]
  change ((-(1 : CReal) * p.1 + (0 : CReal) * p.2.1 + (0 : CReal) * p.2.2 +
      CReal.ofRat (b.x0 : Rat) ≤ 0) ∧
    ((1 : CReal) * p.1 + (0 : CReal) * p.2.1 + (0 : CReal) * p.2.2 +
      -CReal.ofRat (b.x1 : Rat) ≤ 0) ∧
    ((0 : CReal) * p.1 + -(1 : CReal) * p.2.1 + (0 : CReal) * p.2.2 +
      CReal.ofRat (b.y0 : Rat) ≤ 0) ∧
    ((0 : CReal) * p.1 + (1 : CReal) * p.2.1 + (0 : CReal) * p.2.2 +
      -CReal.ofRat (b.y1 : Rat) ≤ 0) ∧
    ((0 : CReal) * p.1 + (0 : CReal) * p.2.1 + -(1 : CReal) * p.2.2 +
      CReal.ofRat (b.z0 : Rat) ≤ 0) ∧
    ((0 : CReal) * p.1 + (0 : CReal) * p.2.1 + (1 : CReal) * p.2.2 +
      -CReal.ofRat (b.z1 : Rat) ≤ 0)) ↔ _
  constructor <;> (intro h; refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩)

/-- Every well-formed `MinkBoxModel` admits an explicit midpoint Slater witness. -/
public theorem minkpBox_slater_midpoint {b : MinkBoxModel} (hb : b.Wf) :
    ∃ w : Pt3Real, HspaceOpenSet3 b.planes w := by
  let mx : CReal := (CReal.ofRat (b.x0 : Rat) + CReal.ofRat (b.x1 : Rat)) / (2 : CReal)
  let my : CReal := (CReal.ofRat (b.y0 : Rat) + CReal.ofRat (b.y1 : Rat)) / (2 : CReal)
  let mz : CReal := (CReal.ofRat (b.z0 : Rat) + CReal.ofRat (b.z1 : Rat)) / (2 : CReal)
  have hx : CReal.ofRat (b.x0 : Rat) < CReal.ofRat (b.x1 : Rat) :=
    (mp_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr hb.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hy : CReal.ofRat (b.y0 : Rat) < CReal.ofRat (b.y1 : Rat) :=
    (mp_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hz : CReal.ofRat (b.z0 : Rat) < CReal.ofRat (b.z1 : Rat) :=
    (mp_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨(mx, my, mz), ?_⟩
  unfold HspaceOpenSet3 MinkBoxModel.planes
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evalPlaneReal,
    mp_ofRat_int_neg]
  change (-(1 : CReal) * mx + (0 : CReal) * my + (0 : CReal) * mz +
      CReal.ofRat (b.x0 : Rat) < 0) ∧
    ((1 : CReal) * mx + (0 : CReal) * my + (0 : CReal) * mz +
      -CReal.ofRat (b.x1 : Rat) < 0) ∧
    ((0 : CReal) * mx + -(1 : CReal) * my + (0 : CReal) * mz +
      CReal.ofRat (b.y0 : Rat) < 0) ∧
    ((0 : CReal) * mx + (1 : CReal) * my + (0 : CReal) * mz +
      -CReal.ofRat (b.y1 : Rat) < 0) ∧
    ((0 : CReal) * mx + (0 : CReal) * my + -(1 : CReal) * mz +
      CReal.ofRat (b.z0 : Rat) < 0) ∧
    ((0 : CReal) * mx + (0 : CReal) * my + (1 : CReal) * mz +
      -CReal.ofRat (b.z1 : Rat) < 0)
  dsimp only [mx, my, mz]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem clamp_1d_linf {lo hi r x : CReal} (hlo : lo ≤ hi) (hr : (0 : CReal) ≤ r)
    (hxlo : lo - r ≤ x) (hxhi : x ≤ hi + r) :
    ∃ q : CReal, lo ≤ q ∧ q ≤ hi ∧ -r ≤ x - q ∧ x - q ≤ r := by
  rcases CReal.le_total x lo with h1 | h1
  · exact ⟨lo, CReal.le_refl lo, hlo, by grind, by grind⟩
  · rcases CReal.le_total x hi with h2 | h2
    · exact ⟨x, h1, h2, by grind, by grind⟩
    · exact ⟨hi, hlo, CReal.le_refl hi, by grind, by grind⟩

/-- **Exact Rectilinear Box Dilation `Set3` Identity (`minkp_dilate_box_set3_exact`):**
For ANY `b.DilateOk r`, the `8`-node `Bsp3D` tree produced by `brep_minkp_produce_dilate_box_bsp`
is `Bsp3DFlatWf`, denotes LITERALLY `BoxSet3 b.toBox3Rat ⊕ [-r, r]³`, and strictly encloses the
Euclidean ball dilation `MinkDilateSet3 (BoxSet3 b.toBox3Rat) r`! -/
public theorem minkp_dilate_box_set3_exact {b : MinkBoxModel} {r : Int}
    (hOk : b.DilateOk r) :
    let d := b.dilated r
    let nodes := minkpBuildHspaceNodes d.planes
    Bsp3DFlatWf nodes ∧
    SetEq3 (flatToBspTree nodes 0).toSet3
      (MinkDilateLinfSet3 (BoxSet3 b.toBox3Rat) (CReal.ofRat (r : Rat))) ∧
    (∀ p : Pt3Real,
      MinkDilateSet3 (BoxSet3 b.toBox3Rat) (CReal.ofRat (r : Rat)) p →
      (flatToBspTree nodes 0).toSet3 p) := by
  dsimp only
  have hBnd := minkpBox_planes_bounded hOk.2.2
  have hLen : (b.dilated r).planes.length = 6 := rfl
  obtain ⟨hWf, hEq⟩ := minkp_hspace_bsp_toSet3 (by omega)
    (by unfold minkpMaxPlanes; omega) hBnd (minkpBox_slater_midpoint hOk.2.2)
  have hBoxEq : SetEq3 (BoxSet3 (b.dilated r).toBox3Rat)
      (MinkDilateLinfSet3 (BoxSet3 b.toBox3Rat) (CReal.ofRat (r : Rat))) := by
    let rr := CReal.ofRat (r : Rat)
    have hrr : (0 : CReal) ≤ rr :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by have := hOk.2.1.1; omega))
    have hxLe : CReal.ofRat (b.x0 : Rat) ≤ CReal.ofRat (b.x1 : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr
        (Rat.intCast_le_intCast.mpr (by have := hOk.1.2.2.2.2.2.2.2.2.2.2.2.2.1; omega))
    have hyLe : CReal.ofRat (b.y0 : Rat) ≤ CReal.ofRat (b.y1 : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr
        (Rat.intCast_le_intCast.mpr (by have := hOk.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega))
    have hzLe : CReal.ofRat (b.z0 : Rat) ≤ CReal.ofRat (b.z1 : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr
        (Rat.intCast_le_intCast.mpr (by have := hOk.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega))
    intro p
    unfold BoxSet3 InBox3 MinkBoxModel.toBox3Rat MinkBoxModel.dilated
    simp only [mp_ofRat_int_add, mp_ofRat_int_sub]
    constructor
    · intro hp
      obtain ⟨qx, hqx1, hqx2, hdx1, hdx2⟩ := clamp_1d_linf hxLe hrr hp.1 hp.2.1
      obtain ⟨qy, hqy1, hqy2, hdy1, hdy2⟩ := clamp_1d_linf hyLe hrr hp.2.2.1 hp.2.2.2.1
      obtain ⟨qz, hqz1, hqz2, hdz1, hdz2⟩ := clamp_1d_linf hzLe hrr hp.2.2.2.2.1 hp.2.2.2.2.2
      exact ⟨(qx, qy, qz), ⟨hqx1, hqx2, hqy1, hqy2, hqz1, hqz2⟩,
        ⟨⟨hdx1, hdx2⟩, ⟨hdy1, hdy2⟩, ⟨hdz1, hdz2⟩⟩⟩
    · rintro ⟨q, hq, hd⟩
      unfold InLinfBall3 pt3Sub at hd
      refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  have hMain : SetEq3 (flatToBspTree (minkpBuildHspaceNodes (b.dilated r).planes) 0).toSet3
      (MinkDilateLinfSet3 (BoxSet3 b.toBox3Rat) (CReal.ofRat (r : Rat))) := fun p =>
    ((hEq p).trans (minkpBox_hspaceClosed_eq_boxSet3 (b.dilated r) p)).trans (hBoxEq p)
  refine ⟨hWf, hMain, ?_⟩
  intro p ⟨q, hq, hd⟩
  have hrr : (0 : CReal) ≤ CReal.ofRat (r : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by have := hOk.2.1.1; omega))
  exact (hMain p).mpr ⟨q, hq, euclid_ball_sub_linf_ball hrr hd⟩

/-- **General Convex Outer Dilation Containment (`minkp_dilate_conv_outer_set3`):**
For ANY convex half-space polyhedron `A = HspaceClosedSet3 planes` and `r ≥ 0`:
* `A ⊕ [-r, r]³ ⊆ HspaceClosedSet3 (dilated L∞ planes)` (and `A ⊕ B_r² ⊆ A ⊕ [-r, r]³ ⊆ ...`)
* `A ⊕ B_r¹ ⊆ HspaceClosedSet3 (dilated L1 planes)`. -/
public theorem minkp_dilate_conv_outer_set3 (planes : List Plane3D) {r : Int} (hr : 0 ≤ r) :
    (∀ p : Pt3Real,
      MinkDilateLinfSet3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat)) p →
      HspaceClosedSet3 (minkpMaskedPlanes planes r 0 1 0) p) ∧
    (∀ p : Pt3Real,
      MinkDilateSet3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat)) p →
      HspaceClosedSet3 (minkpMaskedPlanes planes r 0 1 0) p) ∧
    (∀ p : Pt3Real,
      MinkDilateL1Set3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat)) p →
      HspaceClosedSet3 (minkpMaskedPlanes planes r 1 1 0) p) := by
  have hLinf : ∀ p : Pt3Real,
      MinkDilateLinfSet3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat)) p →
      HspaceClosedSet3 (minkpMaskedPlanes planes r 0 1 0) p := by
    rintro p ⟨q, hq, hd⟩ pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
    rw [minkpMaskedPlanes_getElem planes r 0 1 0 i hi']
    unfold minkpMaskedPlane; rw [minkpIsOpenFace_zero]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalPlaneReal_offsetPlane]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hqLe : evalPlaneReal q (planes[i]'hi') ≤ 0 := hq _ (List.getElem_mem hi')
    have hpEq : p = pt3Add q (pt3Sub p q) := by
      rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
      unfold pt3Add pt3Sub; simp only
      exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rw [hpEq, evalPlaneReal_pt3Add]
    have hx := creal_mul_abs_bound (a := (planes[i]'hi').a) hd.1
    have hy := creal_mul_abs_bound (a := (planes[i]'hi').b) hd.2.1
    have hz := creal_mul_abs_bound (a := (planes[i]'hi').c) hd.2.2
    unfold minkpSupportNorm; simp only [beq_self_eq_true, ↓reduceIte, mp_ofRat_int_add]
    grind
  refine ⟨hLinf, ?_, ?_⟩
  · intro p ⟨q, hq, hd⟩
    have hrr : (0 : CReal) ≤ CReal.ofRat (r : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hr)
    exact hLinf p ⟨q, hq, euclid_ball_sub_linf_ball hrr hd⟩
  · rintro p ⟨q, hq, hd⟩ pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
    rw [minkpMaskedPlanes_getElem planes r 1 1 0 i hi']
    unfold minkpMaskedPlane; rw [minkpIsOpenFace_zero]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalPlaneReal_offsetPlane]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hqLe : evalPlaneReal q (planes[i]'hi') ≤ 0 := hq _ (List.getElem_mem hi')
    have hpEq : p = pt3Add q (pt3Sub p q) := by
      rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
      unfold pt3Add pt3Sub; simp only
      exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rw [hpEq, evalPlaneReal_pt3Add]
    have hdot := creal_dot_le_l1_norm (planes[i]'hi') hd
    grind

/-! ## 5. Exact Polyhedral Edge & Corner Chamfer Soundness -/

/-- Exact edge-chamfer evaluation identity: `ch(p) = s1 * p1(p) + s2 * p2(p) + setback`. -/
public theorem minkp_edge_chamfer_eval (p1 p2 : Plane3D) (s1 s2 setback : Int) (p : Pt3Real) :
    evalPlaneReal p (minkpEdgeChamferPlane p1 p2 s1 s2 setback) =
      CReal.ofRat (s1 : Rat) * evalPlaneReal p p1 +
      CReal.ofRat (s2 : Rat) * evalPlaneReal p p2 +
      CReal.ofRat (setback : Rat) := by
  unfold evalPlaneReal minkpEdgeChamferPlane
  simp only [mp_ofRat_int_add, mp_ofRat_int_mul]; grind

/-- **Edge Chamfer Strict Removal (`minkp_edge_chamfer_removes_edge`):**
For any `setback > 0`, EVERY point `p` lying on the targeted edge (`p1(p) = 0 ∧ p2(p) = 0`)
evaluates strictly to `+setback > 0` and is STRICTLY REMOVED by the chamfer half-space! -/
public theorem minkp_edge_chamfer_removes_edge (p1 p2 : Plane3D) (s1 s2 setback : Int)
    (hsb : 0 < setback) {p : Pt3Real}
    (hp1 : evalPlaneReal p p1 = (0 : CReal)) (hp2 : evalPlaneReal p p2 = (0 : CReal)) :
    (0 : CReal) < evalPlaneReal p (minkpEdgeChamferPlane p1 p2 s1 s2 setback) := by
  rw [minkp_edge_chamfer_eval, hp1, hp2]
  have hpos : (0 : CReal) < CReal.ofRat (setback : Rat) :=
    (mp_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hsb)
  grind

/-- Exact corner-chamfer evaluation identity: `ch(p) = p1(p) + p2(p) + p3(p) + setback`. -/
public theorem minkp_corner_chamfer_eval (p1 p2 p3 : Plane3D) (setback : Int) (p : Pt3Real) :
    evalPlaneReal p (minkpCornerChamferPlane p1 p2 p3 setback) =
      evalPlaneReal p p1 + evalPlaneReal p p2 + evalPlaneReal p p3 +
      CReal.ofRat (setback : Rat) := by
  unfold evalPlaneReal minkpCornerChamferPlane
  simp only [mp_ofRat_int_add]; grind

/-- **Corner Chamfer Strict Removal (`minkp_corner_chamfer_removes_corner`):**
For any `setback > 0`, EVERY corner vertex `p` (`p1(p) = p2(p) = p3(p) = 0`) evaluates strictly
to `+setback > 0` and is STRICTLY REMOVED by the corner-chamfer clip half-space! -/
public theorem minkp_corner_chamfer_removes_corner (p1 p2 p3 : Plane3D) (setback : Int)
    (hsb : 0 < setback) {p : Pt3Real}
    (hp1 : evalPlaneReal p p1 = (0 : CReal)) (hp2 : evalPlaneReal p p2 = (0 : CReal))
    (hp3 : evalPlaneReal p p3 = (0 : CReal)) :
    (0 : CReal) < evalPlaneReal p (minkpCornerChamferPlane p1 p2 p3 setback) := by
  rw [minkp_corner_chamfer_eval, hp1, hp2, hp3]
  have hpos : (0 : CReal) < CReal.ofRat (setback : Rat) :=
    (mp_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hsb)
  grind

/-- **End-to-End Polyhedral Chamfer `Set3` Theorem (`minkp_chamfer_set3_exact`):**
`minkpBuildHspaceNodes (base ++ ch)` is `Bsp3DFlatWf`, is always contained inside
`HspaceClosedSet3 base`, and (under a Slater interior witness `w`) denotes LITERALLY
`HspaceClosedSet3 base ∩ HspaceClosedSet3 ch`! -/
public theorem minkp_chamfer_set3_exact {base ch : List Plane3D}
    (hPos : 0 < base.length) (hMax : base.length + ch.length ≤ minkpMaxPlanes)
    (hBase : ∀ (i : Nat) (hi : i < base.length), (base[i]'hi).Bounded)
    (hCh : ∀ (j : Nat) (hj : j < ch.length), (ch[j]'hj).Bounded)
    (hSlater : ∃ w : Pt3Real, HspaceOpenSet3 (base ++ ch) w) :
    let nodes := minkpBuildHspaceNodes (base ++ ch)
    Bsp3DFlatWf nodes ∧
    (∀ p : Pt3Real, (flatToBspTree nodes 0).toSet3 p → HspaceClosedSet3 base p) ∧
    SetEq3 (flatToBspTree nodes 0).toSet3
      (fun p => HspaceClosedSet3 base p ∧ HspaceClosedSet3 ch p) := by
  dsimp only
  have hBnd : ∀ (i : Nat) (hi : i < (base ++ ch).length), ((base ++ ch)[i]'hi).Bounded := by
    intro i hi
    by_cases hlt : i < base.length
    · rw [List.getElem_append_left hlt]; exact hBase i hlt
    · rw [List.getElem_append_right (by omega)]
      exact hCh (i - base.length) (by simp at hi; omega)
  have hLen : (base ++ ch).length = base.length + ch.length := List.length_append
  obtain ⟨hWf, hEq⟩ := minkp_hspace_bsp_toSet3 (by omega) (by omega) hBnd hSlater
  have hSplit : SetEq3 (HspaceClosedSet3 (base ++ ch))
      (fun p => HspaceClosedSet3 base p ∧ HspaceClosedSet3 ch p) := by
    intro p; unfold HspaceClosedSet3
    simp only [List.mem_append]
    exact ⟨fun h => ⟨fun pl hpl => h pl (Or.inl hpl), fun pl hpl => h pl (Or.inr hpl)⟩,
      fun ⟨h1, h2⟩ pl hpl => hpl.elim (h1 pl) (h2 pl)⟩
  have hAll : SetEq3 (flatToBspTree (minkpBuildHspaceNodes (base ++ ch)) 0).toSet3
      (fun p => HspaceClosedSet3 base p ∧ HspaceClosedSet3 ch p) :=
    fun p => (hEq p).trans (hSplit p)
  exact ⟨hWf, fun p hp => ((hAll p).mp hp).1, hAll⟩

/-! ## 6. Exact Linear-Space Polyhedral Shelling & Euclidean `L2` Wall-Thickness Clearance -/

private theorem minkpBuildShellNodes_len (planes : List Plane3D) (r : Int) (mk om : Nat) :
    (minkpBuildShellNodes planes r mk om).length = 2 * planes.length + 2 := by
  unfold minkpBuildShellNodes; simp; omega

private theorem minkpBuildShellNodes_getElem_outer (planes : List Plane3D) (r : Int) (mk om i : Nat)
    (hi : i < planes.length) :
    (minkpBuildShellNodes planes r mk om)[i]'(by rw [minkpBuildShellNodes_len]; omega) =
      minkpInternalNode (planes[i]'hi) (i + 1) (2 * planes.length) := by
  unfold minkpBuildShellNodes
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem minkpBuildShellNodes_getElem_inner (planes : List Plane3D) (r : Int) (mk om j : Nat)
    (hj : j < planes.length) :
    (minkpBuildShellNodes planes r mk om)[planes.length + j]'(by
      rw [minkpBuildShellNodes_len]; omega) =
      minkpInternalNode (minkpMaskedPlane (planes[j]'hj) r mk 0 om j)
        (planes.length + j + 1) (2 * planes.length + 1) := by
  unfold minkpBuildShellNodes
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp [List.getD_eq_getElem?_getD, hj]

private theorem minkpBuildShellNodes_getElem_out (planes : List Plane3D) (r : Int) (mk om : Nat) :
    (minkpBuildShellNodes planes r mk om)[2 * planes.length]'(by
      rw [minkpBuildShellNodes_len]; omega) =
      minkpLeafOut := by
  unfold minkpBuildShellNodes
  rw [List.getElem_append_right (by simp; omega)]
  have hsub : 2 * planes.length - (planes.length + planes.length) = 0 := by omega
  simp [hsub]

private theorem minkpBuildShellNodes_getElem_in (planes : List Plane3D) (r : Int) (mk om : Nat) :
    (minkpBuildShellNodes planes r mk om)[2 * planes.length + 1]'(by
      rw [minkpBuildShellNodes_len]; omega) =
      minkpLeafIn := by
  unfold minkpBuildShellNodes
  rw [List.getElem_append_right (by simp; omega)]
  have hsub : 2 * planes.length + 1 - (planes.length + planes.length) = 1 := by omega
  simp [hsub]

/-- `minkpBuildShellNodes` ALWAYS produces a `Bsp3DFlatWf` `(2*k + 2)`-node topological-DAG! -/
public theorem minkpBuildShellNodes_wf {planes : List Plane3D} {r : Int} {mk om : Nat}
    (hOk : minkpOffsetPlanesOk planes r mk 0 om) :
    Bsp3DFlatWf (minkpBuildShellNodes planes r mk om) := by
  have hLen := minkpBuildShellNodes_len planes r mk om
  have hPos := hOk.1; have hMax := hOk.2.1
  refine ⟨by omega, by unfold minkpMaxPlanes bsp3dMaxCount at *; omega, ?_⟩
  intro i hi
  by_cases h1 : i < planes.length
  · rw [minkpBuildShellNodes_getElem_outer planes r mk om i h1]
    right; dsimp only [minkpInternalNode, Bsp3DNodeModel.plane]
    exact ⟨rfl, rfl, by omega, by omega, by omega, by omega, (hOk.2.2.2.2.2 i h1).1⟩
  · by_cases h2 : i < 2 * planes.length
    · have hj : i - planes.length < planes.length := by omega
      have hEq : planes.length + (i - planes.length) = i := by omega
      have hG := minkpBuildShellNodes_getElem_inner planes r mk om (i - planes.length) hj
      simp only [hEq] at hG
      rw [hG]; right; dsimp only [minkpInternalNode, Bsp3DNodeModel.plane]
      exact ⟨rfl, rfl, by omega, by omega, by omega, by omega, (hOk.2.2.2.2.2 _ hj).2⟩
    · by_cases h3 : i = 2 * planes.length
      · subst h3; rw [minkpBuildShellNodes_getElem_out]; left; dsimp only [minkpLeafOut]
        exact ⟨rfl, by omega, rfl, rfl⟩
      · have h4 : i = 2 * planes.length + 1 := by omega
        subst h4; rw [minkpBuildShellNodes_getElem_in]; left; dsimp only [minkpLeafIn]
        exact ⟨rfl, by omega, rfl, rfl⟩

private theorem flatToBspTree_buildShell_inner {planes : List Plane3D} {r : Int} {mk om : Nat}
    (hWf : Bsp3DFlatWf (minkpBuildShellNodes planes r mk om)) :
    ∀ k : Nat, k ≤ planes.length →
      flatToBspTree (minkpBuildShellNodes planes r mk om) (2 * planes.length - k) =
        bspComplement (minkpHspaceTree
          ((minkpMaskedPlanes planes r mk 0 om).drop (planes.length - k)))
  | 0, _ => by
      have hLen := minkpBuildShellNodes_len planes r mk om
      have hMLen := minkpMaskedPlanes_length planes r mk 0 om
      have hDrop : (minkpMaskedPlanes planes r mk 0 om).drop planes.length = [] := by
        rw [← hMLen, List.drop_length]
      simp only [Nat.sub_zero, hDrop]
      rw [flatToBspTree_unfold hWf (by omega)]
      simp [minkpBuildShellNodes_getElem_out, minkpLeafOut, minkpHspaceTree, bspComplement]
  | k + 1, hk => by
      have hLen := minkpBuildShellNodes_len planes r mk om
      have hMLen := minkpMaskedPlanes_length planes r mk 0 om
      let j := planes.length - (k + 1)
      have hj : j < planes.length := by omega
      have hIdx : 2 * planes.length - (k + 1) = planes.length + j := by omega
      have hSucc : planes.length + j + 1 = 2 * planes.length - k := by omega
      have hSuccJ : j + 1 = planes.length - k := by omega
      rw [hIdx, flatToBspTree_unfold hWf (by omega)]
      rw [minkpBuildShellNodes_getElem_inner planes r mk om j hj]
      simp only [minkpInternalNode, Nat.zero_ne_one, ↓reduceIte, Bsp3DNodeModel.plane]
      rw [hSucc, flatToBspTree_buildShell_inner hWf k (by omega)]
      have hIn : flatToBspTree (minkpBuildShellNodes planes r mk om) (2 * planes.length + 1) =
          .leaf true := by
        rw [flatToBspTree_unfold hWf (by omega)]
        simp [minkpBuildShellNodes_getElem_in, minkpLeafIn]
      rw [hIn]
      have hDrop : (minkpMaskedPlanes planes r mk 0 om).drop j =
          minkpMaskedPlane (planes[j]'hj) r mk 0 om j ::
            (minkpMaskedPlanes planes r mk 0 om).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), minkpMaskedPlanes_getElem planes r mk 0 om j hj]
      change BspTree.node (minkpMaskedPlane (planes[j]'hj) r mk 0 om j) _ (.leaf true) =
        bspComplement (minkpHspaceTree ((minkpMaskedPlanes planes r mk 0 om).drop j))
      rw [hDrop, hSuccJ]; rfl

private theorem flatToBspTree_buildShell_outer {planes : List Plane3D} {r : Int} {mk om : Nat}
    (hWf : Bsp3DFlatWf (minkpBuildShellNodes planes r mk om)) :
    ∀ k : Nat, k ≤ planes.length →
      flatToBspTree (minkpBuildShellNodes planes r mk om) (planes.length - k) =
        bspDiff (minkpHspaceTree (planes.drop (planes.length - k)))
          (minkpHspaceTree (minkpMaskedPlanes planes r mk 0 om))
  | 0, _ => by
      simp only [Nat.sub_zero, List.drop_length, minkpHspaceTree, bspDiff]
      have h := flatToBspTree_buildShell_inner hWf planes.length (Nat.le_refl _)
      have hEq : 2 * planes.length - planes.length = planes.length := by omega
      simpa [hEq] using h
  | k + 1, hk => by
      have hLen := minkpBuildShellNodes_len planes r mk om
      let i := planes.length - (k + 1)
      have hi : i < planes.length := by omega
      have hSucc : i + 1 = planes.length - k := by omega
      change flatToBspTree (minkpBuildShellNodes planes r mk om) i = _
      rw [flatToBspTree_unfold hWf (by omega)]
      rw [minkpBuildShellNodes_getElem_outer planes r mk om i hi]
      simp only [minkpInternalNode, Nat.zero_ne_one, ↓reduceIte, Bsp3DNodeModel.plane]
      rw [hSucc, flatToBspTree_buildShell_outer hWf k (by omega)]
      have hOut : flatToBspTree (minkpBuildShellNodes planes r mk om) (2 * planes.length) =
          .leaf false := by
        rw [flatToBspTree_unfold hWf (by omega)]
        simp [minkpBuildShellNodes_getElem_out, minkpLeafOut]
      rw [hOut]
      change BspTree.node (planes[i]'hi) _ (.leaf false) =
        bspDiff (minkpHspaceTree (planes.drop i)) _
      rw [List.drop_eq_getElem_cons hi, hSucc]; rfl

/-- **Exact Structural Shelling Identity (`flatToBspTree_buildShell`):**
The linear-space `(2*k + 2)`-node flat DAG produced by `brep_minkp_produce_shell_bsp` decodes
IDENTICALLY to `bspDiff (minkpHspaceTree planes) (minkpHspaceTree erodedPlanes)`! -/
public theorem flatToBspTree_buildShell {planes : List Plane3D} {r : Int} {mk om : Nat}
    (hOk : minkpOffsetPlanesOk planes r mk 0 om) :
    flatToBspTree (minkpBuildShellNodes planes r mk om) 0 =
      bspDiff (minkpHspaceTree planes)
        (minkpHspaceTree (minkpMaskedPlanes planes r mk 0 om)) := by
  have h :=
    flatToBspTree_buildShell_outer (minkpBuildShellNodes_wf hOk) planes.length (Nat.le_refl _)
  simpa using h

/-- A Slater interior witness for the eroded planes automatically witnesses `planes` as well! -/
public theorem minkp_eroded_slater_implies_base {planes : List Plane3D} {r : Int} {mk om : Nat}
    (hOk : minkpOffsetPlanesOk planes r mk 0 om) {w : Pt3Real}
    (hw : HspaceOpenSet3 (minkpMaskedPlanes planes r mk 0 om) w) :
    HspaceOpenSet3 planes w := by
  intro pl hpl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
  have hEro := hw
    ((minkpMaskedPlanes planes r mk 0 om)[i]'(by rw [minkpMaskedPlanes_length]; exact hi))
    (List.getElem_mem _)
  rw [minkpMaskedPlanes_getElem planes r mk 0 om i hi] at hEro
  unfold minkpMaskedPlane at hEro
  by_cases ho : minkpIsOpenFace om i = true
  · simpa [ho] using hEro
  · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hEro
    rw [evalPlaneReal_offsetPlane] at hEro
    simp only [beq_self_eq_true, ↓reduceIte] at hEro
    have hPos := (minkpSupportNorm_bounds (hOk.2.2.2.2.2 i hi).1 hOk.2.2.2.1 hOk.2.2.1).2.2.1
    have hPosR :
        (0 : CReal) <
          CReal.ofRat (r : Rat) * CReal.ofRat (minkpSupportNorm (planes[i]'hi) mk : Rat) := by
      rw [← mp_ofRat_int_mul]; exact (mp_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hPos)
    grind

/-- **End-to-End Polyhedral Shelling `Set3` Theorem (`minkp_shell_set3_exact`):**
1. Unconditionally: `minkpBuildShellNodes` is `Bsp3DFlatWf` and denotes LITERALLY
   `RegDiff (minkpHspaceTree planes).toSet3 (minkpHspaceTree eroded).toSet3` at every point of `ℝ³`.
2. Under a Slater cavity witness `w` (`HspaceOpenSet3 eroded w`), it denotes LITERALLY
   `RegDiff (HspaceClosedSet3 planes) (HspaceClosedSet3 eroded)`, which for `openMask = 0` is
   exact `RegDiff A (A ⊖ [-r, r]³)` (`mk = 0`) or `RegDiff A (A ⊖ B_r¹)` (`mk = 1`)! -/
public theorem minkp_shell_set3_exact {planes : List Plane3D} {r : Int} {mk om : Nat}
    (hOk : minkpOffsetPlanesOk planes r mk 0 om) :
    let eroded := minkpMaskedPlanes planes r mk 0 om
    let nodes := minkpBuildShellNodes planes r mk om
    Bsp3DFlatWf nodes ∧
    SetEq3 (flatToBspTree nodes 0).toSet3
      (RegDiff (minkpHspaceTree planes).toSet3 (minkpHspaceTree eroded).toSet3) ∧
    ((∃ w : Pt3Real, HspaceOpenSet3 eroded w) →
      SetEq3 (flatToBspTree nodes 0).toSet3
        (RegDiff (HspaceClosedSet3 planes) (HspaceClosedSet3 eroded)) ∧
      (om = 0 → mk = 0 →
        SetEq3 (flatToBspTree nodes 0).toSet3
          (RegDiff (HspaceClosedSet3 planes)
            (MinkErodeLinfSet3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat))))) ∧
      (om = 0 → mk = 1 →
        SetEq3 (flatToBspTree nodes 0).toSet3
          (RegDiff (HspaceClosedSet3 planes)
            (MinkErodeL1Set3 (HspaceClosedSet3 planes) (CReal.ofRat (r : Rat)))))) := by
  dsimp only
  have hWf := minkpBuildShellNodes_wf hOk
  have hDec := flatToBspTree_buildShell hOk
  have hNzA : (minkpHspaceTree planes).AllNonZero :=
    minkpHspaceTree_allNonZero fun pl hpl => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
      exact (hOk.2.2.2.2.2 i hi).1.2.2.2.2.2.2.2.2
  have hNzB : (minkpHspaceTree (minkpMaskedPlanes planes r mk 0 om)).AllNonZero :=
    minkpHspaceTree_allNonZero fun pl hpl => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
      have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
      rw [minkpMaskedPlanes_getElem planes r mk 0 om i hi']
      exact (hOk.2.2.2.2.2 i hi').2.2.2.2.2.2.2.2.2
  have hDiff : SetEq3 (flatToBspTree (minkpBuildShellNodes planes r mk om) 0).toSet3
      (RegDiff (minkpHspaceTree planes).toSet3
        (minkpHspaceTree (minkpMaskedPlanes planes r mk 0 om)).toSet3) := by
    rw [hDec]; exact bspDiff_toSet3 hNzA hNzB
  have hRegDiffCongr : ∀ {A1 A2 B1 B2 : Set3}, SetEq3 A1 A2 → SetEq3 B1 B2 →
      SetEq3 (RegDiff A1 B1) (RegDiff A2 B2) := fun {A1 A2 B1 B2} hA hB p => by
    have hEq : ∀ q, (A1 q ∧ ¬ B1 q) ↔ (A2 q ∧ ¬ B2 q) := fun q => by rw [hA q, hB q]
    have hInt : ∀ q, Interior (fun z => A1 z ∧ ¬ B1 z) q ↔ Interior (fun z => A2 z ∧ ¬ B2 z) q :=
      fun q => ⟨fun ⟨ρ, hρ, hb⟩ => ⟨ρ, hρ, fun z hz => (hEq z).mp (hb z hz)⟩,
                fun ⟨ρ, hρ, hb⟩ => ⟨ρ, hρ, fun z hz => (hEq z).mpr (hb z hz)⟩⟩
    exact ⟨fun hc ρ hρ => let ⟨q, hq, hi⟩ := hc ρ hρ; ⟨q, hq, (hInt q).mp hi⟩,
           fun hc ρ hρ => let ⟨q, hq, hi⟩ := hc ρ hρ; ⟨q, hq, (hInt q).mpr hi⟩⟩
  refine ⟨hWf, hDiff, ?_⟩
  rintro ⟨w, hw⟩
  have hEqA := minkpHspaceTree_toSet3_exact planes ⟨w, minkp_eroded_slater_implies_base hOk hw⟩
  have hEqB := minkpHspaceTree_toSet3_exact (minkpMaskedPlanes planes r mk 0 om) ⟨w, hw⟩
  have hClosed : SetEq3 (flatToBspTree (minkpBuildShellNodes planes r mk om) 0).toSet3
      (RegDiff (HspaceClosedSet3 planes) (HspaceClosedSet3 (minkpMaskedPlanes planes r mk 0 om))) :=
    fun p => (hDiff p).trans (hRegDiffCongr hEqA hEqB p)
  have hr : 0 ≤ r := by have := hOk.2.2.1.1; omega
  refine ⟨hClosed, ?_, ?_⟩
  · rintro rfl rfl
    exact fun p => (hClosed p).trans
      (hRegDiffCongr (fun _ => Iff.rfl) (minkp_erode_linf_closed_exact planes hr) p)
  · rintro rfl rfl
    exact fun p => (hClosed p).trans
      (hRegDiffCongr (fun _ => Iff.rfl) (minkp_erode_l1_closed_exact planes hr) p)

private theorem linf_norm_sq_ge_euclid_sq (pl : Plane3D) :
    let n : Pt3Real :=
      (CReal.ofRat (pl.a : Rat), CReal.ofRat (pl.b : Rat), CReal.ofRat (pl.c : Rat))
    pt3NormSq n ≤
      CReal.ofRat (minkpSupportNorm pl 0 : Rat) * CReal.ofRat (minkpSupportNorm pl 0 : Rat) := by
  dsimp only
  unfold pt3NormSq pt3Dot minkpSupportNorm minkpIntAbs
  simp only [beq_self_eq_true, ↓reduceIte, mp_ofRat_int_add]
  have hAbs : ∀ k : Int,
      (0 : CReal) ≤ CReal.ofRat (minkpIntAbs k : Rat) ∧
      CReal.ofRat (minkpIntAbs k : Rat) * CReal.ofRat (minkpIntAbs k : Rat) =
        CReal.ofRat (k : Rat) * CReal.ofRat (k : Rat) := fun k => by
    unfold minkpIntAbs
    by_cases hk : k < 0
    · simp only [hk, ↓reduceIte, mp_ofRat_int_neg]
      have h0 : CReal.ofRat (k : Rat) ≤ (0 : CReal) :=
        (CReal.ofRat_le_iff (k : Rat) 0).mpr (Rat.intCast_le_intCast.mpr (by omega))
      exact ⟨by grind, by grind⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨(CReal.ofRat_le_iff 0 (k : Rat)).mpr (Rat.intCast_nonneg.mpr (by omega)), trivial⟩
  have ⟨ha1, ha2⟩ := hAbs pl.a
  have ⟨hb1, hb2⟩ := hAbs pl.b
  have ⟨hc1, hc2⟩ := hAbs pl.c
  have hab := CReal.mul_nonneg ha1 hb1
  have hbc := CReal.mul_nonneg hb1 hc1
  have hca := CReal.mul_nonneg hc1 ha1
  unfold minkpIntAbs at ha2 hb2 hc2 ha1 hb1 hc1 hab hbc hca
  grind

/-- **Exact Euclidean `L2` Wall-Thickness Clearance (`minkp_shell_wall_thickness_linf`):**
For EVERY closed outer face `i` (`minkpIsOpenFace om i = false`), EVERY cavity point `p` in the
`L∞`-eroded cavity `HspaceClosedSet3 (minkpMaskedPlanes planes r 0 0 om)`, and EVERY point `q`
on or outside face `i` (`0 ≤ evalPlaneReal q (planes[i]'hi)`), the squared Euclidean distance
satisfies `r² ≤ distSq p q` (exact `L2` clearance `≥ r`, even with open faces `om ≠ 0`!)! -/
public theorem minkp_shell_wall_thickness_linf {planes : List Plane3D} {r : Int} {om : Nat}
    (hOk : minkpOffsetPlanesOk planes r 0 0 om)
    {p q : Pt3Real} (hp : HspaceClosedSet3 (minkpMaskedPlanes planes r 0 0 om) p)
    {i : Nat} (hi : i < planes.length) (hClosed : minkpIsOpenFace om i = false)
    (hq : (0 : CReal) ≤ evalPlaneReal q (planes[i]'hi)) :
    CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) ≤ distSq p q := by
  let pl := planes[i]'hi
  let n : Pt3Real := (CReal.ofRat (pl.a : Rat), CReal.ofRat (pl.b : Rat), CReal.ofRat (pl.c : Rat))
  have hEro : evalPlaneReal p (minkpOffsetPlane pl r 0 0) ≤ 0 := by
    have hMem := hp
      ((minkpMaskedPlanes planes r 0 0 om)[i]'(by rw [minkpMaskedPlanes_length]; exact hi))
      (List.getElem_mem _)
    rw [minkpMaskedPlanes_getElem planes r 0 0 om i hi] at hMem
    unfold minkpMaskedPlane at hMem
    simpa [hClosed] using hMem
  rw [evalPlaneReal_offsetPlane] at hEro
  simp only [beq_self_eq_true, ↓reduceIte] at hEro
  let rr : CReal := CReal.ofRat (r : Rat)
  let hNorm : CReal := CReal.ofRat (minkpSupportNorm pl 0 : Rat)
  have hDotDiff : pt3Dot n (pt3Sub q p) = evalPlaneReal q pl - evalPlaneReal p pl := by
    dsimp only [n]; unfold pt3Dot pt3Sub evalPlaneReal; grind
  have hGap : rr * hNorm ≤ pt3Dot n (pt3Sub q p) := by
    rw [hDotDiff]; dsimp only [rr, hNorm]; grind
  have hPosProd : (0 : CReal) < rr * hNorm := by
    have hP := (minkpSupportNorm_bounds (mk := 0) (hOk.2.2.2.2.2 i hi).1 (by omega) hOk.2.2.1).2.2.1
    dsimp only [rr, hNorm]; rw [← mp_ofRat_int_mul]
    exact (mp_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hP)
  have hGapSq : (rr * hNorm) * (rr * hNorm) ≤ pt3Dot n (pt3Sub q p) * pt3Dot n (pt3Sub q p) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hGap hPosProd.1)
      (CReal.mul_le_mul_of_nonneg_right hGap (CReal.le_trans hPosProd.1 hGap))
  have hCS := pt3_cauchy_schwarz n (pt3Sub q p)
  have hDistEq : pt3NormSq (pt3Sub q p) = distSq p q := by
    unfold pt3NormSq pt3Dot pt3Sub distSq; grind
  rw [hDistEq] at hCS
  have hNsqPos : (0 : CReal) < pt3NormSq n := by
    have hnz := (hOk.2.2.2.2.2 i hi).1.2.2.2.2.2.2.2.2
    have hSqNn : ∀ z : Int, 0 ≤ z * z := fun z =>
      (Int.le_total 0 z).elim (fun h => Int.mul_nonneg h h)
        (fun h => Int.mul_nonneg_of_nonpos_of_nonpos h h)
    have hSqPos : 0 < pl.a * pl.a + pl.b * pl.b + pl.c * pl.c := by
      have ha := hSqNn pl.a; have hb := hSqNn pl.b; have hc := hSqNn pl.c
      rcases hnz with h | h | h
      · have : 0 < pl.a * pl.a := by
          rcases Int.lt_or_gt_of_ne h with hl | hg
          · exact Int.mul_pos_of_neg_of_neg hl hl
          · exact Int.mul_pos hg hg
        omega
      · have : 0 < pl.b * pl.b := by
          rcases Int.lt_or_gt_of_ne h with hl | hg
          · exact Int.mul_pos_of_neg_of_neg hl hl
          · exact Int.mul_pos hg hg
        omega
      · have : 0 < pl.c * pl.c := by
          rcases Int.lt_or_gt_of_ne h with hl | hg
          · exact Int.mul_pos_of_neg_of_neg hl hl
          · exact Int.mul_pos hg hg
        omega
    have hLift :
        pt3NormSq n = CReal.ofRat ((pl.a * pl.a + pl.b * pl.b + pl.c * pl.c : Int) : Rat) := by
      dsimp only [n]; unfold pt3NormSq pt3Dot
      simp only [mp_ofRat_int_add, mp_ofRat_int_mul]
    rw [hLift]; exact (mp_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hSqPos)
  have hNormLe := linf_norm_sq_ge_euclid_sq pl
  have hRrSqNn : (0 : CReal) ≤ rr * rr := CReal.sq_nonneg rr
  have hStep : (rr * rr) * pt3NormSq n ≤ pt3NormSq n * distSq p q := by
    have h1 : (rr * rr) * pt3NormSq n ≤ (rr * rr) * (hNorm * hNorm) :=
      CReal.mul_le_mul_of_nonneg_left hNormLe hRrSqNn
    have h2 : (rr * rr) * (hNorm * hNorm) = (rr * hNorm) * (rr * hNorm) := by grind
    grind
  apply Classical.byContradiction
  intro hnot
  have hlt : distSq p q < rr * rr := by grind
  have hmul := mp_mul_lt_of_pos_left hlt hNsqPos
  grind

/-- **Batch Cavity Separation & Witness Soundness (`minkp_shell_cavity_sep_sound`):**
Lifts `MinkpShellCavitySepOk planes verts sp` (certified by `brep_minkp_check_shell_cavity_sep`)
directly to `CReal³` cavity membership, exact Euclidean `L2` wall-thickness clearance `r² ≤ distSq`
from every closed outer face (and from all non-interior points via `SuperpowersSet3.MinkErodeSet3`
when `openMask = 0`), plus a non-empty Slater cavity witness when `strict = 1`! -/
public theorem minkp_shell_cavity_sep_sound {planes : List Plane3D} {verts : List Bsp3DVertModel}
    {sp : MinkShellParamsModel} (hSep : MinkpShellCavitySepOk planes verts sp)
    (hLinf : sp.metricKind = 0) :
    let rC := CReal.ofRat (sp.radius : Rat)
    let eroded := minkpMaskedPlanes planes sp.radius 0 0 sp.openMask
    (∀ (j : Nat) (hj : j < verts.length),
      let vp := pt3OfInt (verts[j]'hj).pt
      HspaceClosedSet3 eroded vp ∧
      (∀ (i : Nat) (hi : i < planes.length), minkpIsOpenFace sp.openMask i = false →
        ∀ q : Pt3Real, (0 : CReal) ≤ evalPlaneReal q (planes[i]'hi) →
          rC * rC ≤ distSq vp q) ∧
      (sp.openMask = 0 →
        MinkErodeSet3 (HspaceClosedSet3 planes) rC vp ∧
        ∀ q : Pt3Real, ¬ Interior3 (HspaceClosedSet3 planes) q → rC * rC ≤ distSq vp q)) ∧
    (sp.strict = 1 → ∃ w : Pt3Real, HspaceOpenSet3 eroded w) := by
  have hOk : minkpOffsetPlanesOk planes sp.radius 0 0 sp.openMask := hLinf ▸ hSep.2.2.1
  have hrNn : (0 : CReal) ≤ CReal.ofRat (sp.radius : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by have := hOk.2.2.1.1; omega))
  dsimp only
  constructor
  · intro j hj
    have hPt := hSep.2.2.2.2 j hj
    have hInClosed : HspaceClosedSet3 (minkpMaskedPlanes planes sp.radius 0 0 sp.openMask)
        (pt3OfInt (verts[j]'hj).pt) := by
      intro pl hpl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
      have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
      rw [minkpMaskedPlanes_getElem planes sp.radius 0 0 sp.openMask i hi', evalPlaneReal_pt3OfInt]
      have hI := hPt.2.2.2 i hi'
      rw [hLinf] at hI
      have hLe : evalPlaneInt (verts[j]'hj).pt
          (minkpMaskedPlane (planes[i]'hi') sp.radius 0 0 sp.openMask i) ≤ 0 := by
        split at hI <;> omega
      exact (CReal.ofRat_le_iff _ 0).mpr (Rat.intCast_le_intCast.mpr hLe)
    refine ⟨hInClosed, ?_, ?_⟩
    · intro i hi hCl q hq
      exact minkp_shell_wall_thickness_linf hOk hInClosed hi hCl hq
    · intro hOm
      have hEroLinf : MinkErodeLinfSet3 (HspaceClosedSet3 planes) (CReal.ofRat (sp.radius : Rat))
          (pt3OfInt (verts[j]'hj).pt) := by
        have hr0 : 0 ≤ sp.radius := by have := hOk.2.2.1.1; omega
        exact (minkp_erode_linf_closed_exact planes hr0 _).mp (hOm ▸ hInClosed)
      have hEroEuc : MinkErodeSet3 (HspaceClosedSet3 planes) (CReal.ofRat (sp.radius : Rat))
          (pt3OfInt (verts[j]'hj).pt) :=
        minkp_erode_linf_sub_euclidean (HspaceClosedSet3 planes) hrNn _ hEroLinf
      exact ⟨hEroEuc, fun q hq => minkErodeSet3_clearance_from_non_interior hrNn hEroEuc hq⟩
  · intro hStr
    refine ⟨pt3OfInt (verts[0]'hSep.1).pt, ?_⟩
    intro pl hpl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpl
    have hi' : i < planes.length := by rwa [minkpMaskedPlanes_length] at hi
    rw [minkpMaskedPlanes_getElem planes sp.radius 0 0 sp.openMask i hi', evalPlaneReal_pt3OfInt]
    have hI := (hSep.2.2.2.2 0 hSep.1).2.2.2 i hi'
    simp only [hLinf, hStr, ↓reduceIte] at hI
    exact (mp_ofRat_lt_iff _ 0).mpr (Rat.intCast_lt_intCast.mpr hI)

/-! ## 7. `#assert_std3` Guards (`100%` of Public Theorems) -/

#assert_std3 minkpSupportNorm_bounds
#assert_std3 minkpEdgeChamfer_in_i64
#assert_std3 minkpCornerChamfer_in_i64
#assert_std3 minkpBoxDilate_in_i64
#assert_std3 minkpBuildHspaceNodes_wf
#assert_std3 flatToBspTree_buildHspace
#assert_std3 minkpHspaceTree_inOpenSet_iff
#assert_std3 minkpHspaceTree_allNonZero
#assert_std3 minkpHspaceTree_toSet3_sub_closed
#assert_std3 minkpHspaceTree_toSet3_exact
#assert_std3 minkpHspaceBoundsOk_slater
#assert_std3 minkp_hspace_bsp_toSet3
#assert_std3 minkp_erode_linf_closed_exact
#assert_std3 minkp_erode_l1_closed_exact
#assert_std3 minkp_erode_linf_set3_exact
#assert_std3 minkp_erode_l1_set3_exact
#assert_std3 euclid_ball_sub_linf_ball
#assert_std3 minkp_erode_linf_sub_euclidean
#assert_std3 minkpBox_hspaceClosed_eq_boxSet3
#assert_std3 minkpBox_slater_midpoint
#assert_std3 minkp_dilate_box_set3_exact
#assert_std3 minkp_dilate_conv_outer_set3
#assert_std3 minkp_edge_chamfer_eval
#assert_std3 minkp_edge_chamfer_removes_edge
#assert_std3 minkp_corner_chamfer_eval
#assert_std3 minkp_corner_chamfer_removes_corner
#assert_std3 minkp_chamfer_set3_exact
#assert_std3 minkpBuildShellNodes_wf
#assert_std3 flatToBspTree_buildShell
#assert_std3 minkp_eroded_slater_implies_base
#assert_std3 minkp_shell_set3_exact
#assert_std3 minkp_shell_wall_thickness_linf
#assert_std3 minkp_shell_cavity_sep_sound

end LeanQbe.T.Examples.BRep.Proofs
