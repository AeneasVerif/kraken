/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.PointInFace
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
import LeanQbe.T.Examples.BRep.Proofs.Set3Math

/-!
# Face-Side `±εn` Witness Checks & Mechanical `RaySamplesCoverSolids` Discharge Bridge
  (`BRep/Proofs/RaySamplesBridge.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0` ISA imports, `100%` `#assert_std3`, `audit_axioms
--strict-std3 bad=0`) point-set topology and polyhedral-cell bridge discharging
`MasterSoundness.RaySamplesCoverSolids` mechanically from certified `±εn` face-side interior
witnesses across all boundary sheets:

1. **Path-Connected Invariance Across Boundary-Free Components (`CReal` Dedekind Bisection):**
   - `continuousPath3_avoids_boundary_invariant`: if `γ : [0, 1] → ℝ³` is continuous
     (`ContinuousPath3`) and stays strictly disjoint from `Boundary S`, then `S (γ 0) ↔ S (γ 1)`!
   - `seg_avoids_boundary_invariant` & `plPath3_avoids_boundary_invariant`: specialization to
     straight segments and piecewise-linear paths `PLPathAvoids3`.
   - `pathConnectedIn3_refl`, `pathConnectedIn3_symm`, `pathConnectedIn3_trans`: proves
     `PathConnectedIn3` is an equivalence relation on any open/complement subset `U : Set3`.
   - `pathConnectedIn3_avoids_union_invariant`: simultaneous `(S_A, S_B, S_C)` membership
     invariance on every path-connected component of `ℝ³ \ (∂A ∪ ∂B ∪ ∂C)`.
2. **Face-Side `±εn` Witness Pairs & Mechanical `RaySamplesCoverSolids` Discharge:**
   - `FaceSideWitnessPair`, `FaceSideStrictTransition`, `ExteriorSampleWitness`, and
     `ComponentsReachFaceSideWitnesses`.
   - `faceSideStrictTransition_crosses_boundary`: strict sign flip `S_C p⁻ ∧ ¬ S_C p⁺` proves a
     genuine boundary crossing on `[p⁻, p⁺]` (non-phantom boundary sheet & outward orientation).
   - `face_side_witnesses_discharge_raySamplesCoverSolids_union` &
     `face_side_witnesses_discharge_raySamplesCoverSolids`: mechanically discharges
     `RaySamplesCoverSolids` from certified face-side `±εn` witnesses + exterior sample!
   - `setEq3_regOp_of_face_side_witnesses`: upgrades `RaySamplesCertOk` + face-side witnesses
     directly to global `SetEq3 S_C (RegOp op S_A S_B)` over `ℝ³` without even assuming
     `∂C ⊆ ∂A ∪ ∂B`!
3. **Concrete Planar `PointInFace` `±εn` & Polyhedral `Bsp3D` Cell Bridge:**
   - `planar_face_side_evalPlane_signs` & `planar_pointInFace_interior_witness_sides`: connects
     verified 2D UV `PointInFace.polyClassify2D = 1` + planar `±εn` normal perturbation directly
     to strict `PlanePosOpen`/`PlaneNegOpen` half-space separation.
   - `bsp3d_same_cell_segment_avoids_planes`, `bsp3d_same_cell_inOpenSet_iff`,
     `bsp3d_same_cell_toSet3_iff`, and `bsp3d_face_side_witnesses_discharge_setEq3`: proves every
     open BSP cell is convex and membership-invariant, discharging `RaySamplesCoverSolids` and
     `SetEq3` for polyhedral BSP solids.
4. **End-to-End `MasterSoundness` Corollaries:**
   - `brep_full_dual_partition_of_face_side_witnesses` and
     `brep_disjoint_boolean_of_face_side_witnesses`: chain
     `face_side_witnesses_discharge_raySamplesCoverSolids` directly into `MasterSoundness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs (evalPlaneReal_lipschitz)
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit (at_ball_mono at_ball_self at_ball_sub_ball
  at_ball_triangle_half at_distSq_nonneg at_div_mul_cancel at_exists_min_pos at_half_pos at_inv_pos
  at_mul_lt_of_pos_left at_mul_lt_of_pos_right bsp_distSq_self bsp_mul_div_cancel
  creal_div_pos creal_mul_pos rs_exists_twoPowInv_creal_lt rs_rat_abs_le_iff rs_twoPowInv_nonneg
  rs_twoPowInv_succ twoPowInv_zero_eq)
open LeanQbe.T.Examples.BRep.Proofs.Set3MathKit (at_closure_mono
  at_dense_agreement_uniqueness at_interior_mono at_interior_subset
  at_isClosed3_closure at_isRegularClosed_regularize at_not_closure_iff at_subset_closure
  emptyInterior3_union_closed_bsp isClosed3_union_bsp isRegularClosed_regOp_bsp
  mem_iff_interior_off_boundary rs_isClosed3_of_isRegularClosed)

/-! ## 0. Pure-Kernel `Rat` / `CReal` Micro-Kit -/

private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_inv2_nn : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
  Rat.le_of_lt (Rat.inv_pos.mpr (by decide))
private theorem r_half_add_half (a : Rat) : a * (2 : Rat)⁻¹ + a * (2 : Rat)⁻¹ = a := by
  have h2a : a + a = 2 * a := by rw [r_two_eq, Rat.add_mul, Rat.one_mul]
  rw [← Rat.add_mul, h2a]
  calc (2 : Rat) * a * (2 : Rat)⁻¹ = a * (2 * (2 : Rat)⁻¹) := by ac_rfl
    _ = a := by rw [Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
private theorem r_sub_eq_add_neg (a b : Rat) : a - b = a + -b := Rat.sub_eq_add_neg a b
private theorem r_sub_nn {a b : Rat} (h : a ≤ b) : (0 : Rat) ≤ b - a := by
  have h1 := (Rat.add_le_add_right (c := -a)).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have hneg : -c ≤ -d := by
    have t1 := (Rat.add_le_add_left (c := -d)).mpr h2
    rw [Rat.add_comm (-d) d, Rat.add_neg_cancel] at t1
    have t2 := (Rat.add_le_add_right (c := -c)).mpr t1
    rwa [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at t2
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 hneg
private theorem r_hi_sub_mid (a b : Rat) : b - (a + b) / 2 = (b - a) / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_mul, Rat.neg_add, Rat.neg_mul]
  conv => lhs; arg 1; rw [← r_half_add_half b]
  calc b * (2 : Rat)⁻¹ + b * (2 : Rat)⁻¹ + (-(a * (2 : Rat)⁻¹) + -(b * (2 : Rat)⁻¹))
      = (b * (2 : Rat)⁻¹ + -(b * (2 : Rat)⁻¹)) + (b * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹)) := by ac_rfl
    _ = b * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹) := by rw [Rat.add_neg_cancel, Rat.zero_add]
private theorem r_mid_sub_lo (a b : Rat) : (a + b) / 2 - a = (b - a) / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_mul, Rat.neg_mul]
  conv => lhs; arg 2; arg 1; rw [← r_half_add_half a]
  rw [Rat.neg_add]
  calc a * (2 : Rat)⁻¹ + b * (2 : Rat)⁻¹ + (-(a * (2 : Rat)⁻¹) + -(a * (2 : Rat)⁻¹))
      = (a * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹)) + (b * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹)) := by ac_rfl
    _ = b * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹) := by rw [Rat.add_neg_cancel, Rat.zero_add]
private theorem r_mid_sub_rad (a b : Rat) : (a + b) / 2 - (b - a) / 2 = a := by
  rw [Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_mul, Rat.add_mul, Rat.neg_add, Rat.neg_mul, Rat.neg_neg]
  calc a * (2 : Rat)⁻¹ + b * (2 : Rat)⁻¹ + (-(b * (2 : Rat)⁻¹) + a * (2 : Rat)⁻¹)
      = (b * (2 : Rat)⁻¹ + -(b * (2 : Rat)⁻¹)) + (a * (2 : Rat)⁻¹ + a * (2 : Rat)⁻¹) := by ac_rfl
    _ = a := by rw [Rat.add_neg_cancel, Rat.zero_add, r_half_add_half]
private theorem r_mid_add_rad (a b : Rat) : (a + b) / 2 + (b - a) / 2 = b := by
  rw [Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.add_mul, Rat.add_mul, Rat.neg_mul]
  calc a * (2 : Rat)⁻¹ + b * (2 : Rat)⁻¹ + (b * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹))
      = (a * (2 : Rat)⁻¹ + -(a * (2 : Rat)⁻¹)) + (b * (2 : Rat)⁻¹ + b * (2 : Rat)⁻¹) := by ac_rfl
    _ = b := by rw [Rat.add_neg_cancel, Rat.zero_add, r_half_add_half]
private theorem r_mid_bounds {a b : Rat} (h : a ≤ b) : a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  have hm := Rat.mul_le_mul_of_nonneg_right h r_inv2_nn
  rw [Rat.div_def, Rat.add_mul]
  refine ⟨?_, ?_⟩
  · have h1 := (Rat.add_le_add_left (c := a * (2 : Rat)⁻¹)).mpr hm; rwa [r_half_add_half] at h1
  · have h1 := (Rat.add_le_add_right (c := b * (2 : Rat)⁻¹)).mpr hm; rwa [r_half_add_half] at h1
private theorem r_div2_nn {x : Rat} (h : (0 : Rat) ≤ x) : (0 : Rat) ≤ x / 2 := by
  rw [Rat.div_def]; exact Rat.mul_nonneg h r_inv2_nn

private theorem c_two_eq : (2 : CReal) = 1 + 1 := by
  change CReal.ofRat (2 : Rat) = CReal.ofRat 1 + CReal.ofRat 1
  rw [← CReal.ofRat_add]
  exact congrArg CReal.ofRat (by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
private theorem c_two_pos : (0 : CReal) < 2 := cReal_ofRat_lt_iff.mpr (by decide)
private theorem c_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem c_sub_le {a b c d : CReal} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact c_add_le h1 (CReal.neg_le_neg h2)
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
private theorem c_add_lt_r {a b : CReal} (c : CReal) (h : a < b) : a + c < b + c :=
  ⟨CReal.add_le_add_right c h.1, fun heq => h.2 (by
    have h1 := congrArg (· + -c) heq
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1)⟩
private theorem c_add_lt_l {a b : CReal} (c : CReal) (h : a < b) : c + a < c + b := by
  rw [CReal.add_comm c a, CReal.add_comm c b]; exact c_add_lt_r c h
private theorem c_add_le_lt {a b c d : CReal} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  c_le_lt (CReal.add_le_add_right c h1) (c_add_lt_l b h2)
private theorem c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a := by
  have h1 := c_add_lt_r (-a) h
  rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1
private theorem c_neg_lt_neg {a b : CReal} (h : a < b) : -b < -a :=
  ⟨CReal.neg_le_neg h.1, fun heq => by
    have h1 := congrArg Neg.neg heq
    rw [CReal.neg_neg, CReal.neg_neg] at h1; exact h.2 h1.symm⟩
private theorem c_neg_nonpos {a : CReal} (h : (0 : CReal) ≤ a) : -a ≤ (0 : CReal) := by
  have := CReal.neg_le_neg h; rwa [CReal.neg_zero] at this
private theorem c_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm]
private theorem c_two_mul_half : (2 : CReal) * ((1 : CReal) / (2 : CReal)) = 1 :=
  bsp_mul_div_cancel c_two_pos.2.symm
private theorem c_half_add_half (a : CReal) : a / (2 : CReal) + a / (2 : CReal) = a := by
  calc a / (2 : CReal) + a / (2 : CReal)
      = a / (2 : CReal) * (1 + 1) := by rw [CReal.mul_add, CReal.mul_one]
    _ = a / (2 : CReal) * (2 : CReal) := by rw [← c_two_eq]
    _ = a := at_div_mul_cancel c_two_pos.2.symm
private theorem c_half_lt {r : CReal} (hr : (0 : CReal) < r) : r / (2 : CReal) < r := by
  have h := c_add_lt_l (r / (2 : CReal)) (at_half_pos hr)
  rwa [CReal.add_zero, c_half_add_half] at h
private theorem c_le_of_mul_two_le {a b : CReal} (h : a ≤ b / (2 : CReal)) :
    (2 : CReal) * a ≤ b := by
  have h1 := CReal.mul_le_mul_of_nonneg_left h c_two_pos.1
  rwa [bsp_mul_div_cancel c_two_pos.2.symm] at h1
private theorem c_lt_of_two_mul_lt {a b : CReal} (h : b / (2 : CReal) < a) :
    b < (2 : CReal) * a := by
  have h1 := at_mul_lt_of_pos_left h c_two_pos
  rwa [bsp_mul_div_cancel c_two_pos.2.symm] at h1
private theorem c_two_mul_sub_one (x : CReal) :
    (2 : CReal) * (x - (1 : CReal) / (2 : CReal)) = (2 : CReal) * x - 1 := by
  rw [CReal.mul_sub, c_two_mul_half]

private theorem rs_isClosed3_boundary (S : Set3) : IsClosed3 (Boundary S) := fun p hcl =>
  ⟨at_isClosed3_closure S p (at_closure_mono (fun _ h => h.1) hcl),
   at_isClosed3_closure (fun q => ¬ S q) p (at_closure_mono (fun _ h => h.2) hcl)⟩

private theorem rs_emptyInterior3_boundary_of_isClosed3 {S : Set3} (hS : IsClosed3 S) :
    EmptyInterior3 (Boundary S) := by
  intro p ⟨r, hr, hball⟩
  have hBp := hball p (at_ball_self hr)
  obtain ⟨q, hq, hnSq⟩ := hBp.2 r hr
  exact hnSq (hS q (hball q hq).1)

private theorem rs_regOp_off_boundary_iff {S_A S_B : Set3}
    (hA : IsRegularClosed S_A) (hB : IsRegularClosed S_B)
    {p : Pt3} (hnA : ¬ Boundary S_A p) (hnB : ¬ Boundary S_B p) (op : BoolOp) :
    RegOp op S_A S_B p ↔
      match op with
      | .union => S_A p ∨ S_B p
      | .inter => S_A p ∧ S_B p
      | .diff  => S_A p ∧ ¬ S_B p := by
  have hAc := rs_isClosed3_of_isRegularClosed hA
  have hBc := rs_isClosed3_of_isRegularClosed hB
  cases op with
  | union =>
    constructor
    · intro hp
      exact isClosed3_union_bsp hAc hBc p (at_closure_mono (fun _ h => at_interior_subset h) hp)
    · rintro (hAp | hBp)
      · exact at_subset_closure (at_interior_mono (fun _ h => Or.inl h)
          ((mem_iff_interior_off_boundary hnA).mp hAp))
      · exact at_subset_closure (at_interior_mono (fun _ h => Or.inr h)
          ((mem_iff_interior_off_boundary hnB).mp hBp))
  | inter =>
    constructor
    · intro hp
      exact ⟨hAc p (at_closure_mono (fun _ h => (at_interior_subset h).1) hp),
        hBc p (at_closure_mono (fun _ h => (at_interior_subset h).2) hp)⟩
    · rintro ⟨hAp, hBp⟩
      obtain ⟨r1, hr1, hb1⟩ := (mem_iff_interior_off_boundary hnA).mp hAp
      obtain ⟨r2, hr2, hb2⟩ := (mem_iff_interior_off_boundary hnB).mp hBp
      obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
      exact at_subset_closure ⟨r, hr, fun q hq =>
        ⟨hb1 q (at_ball_mono hr.1 hl1 hq), hb2 q (at_ball_mono hr.1 hl2 hq)⟩⟩
  | diff =>
    constructor
    · intro hp
      refine ⟨hAc p (at_closure_mono (fun _ h => (at_interior_subset h).1) hp), fun hBp => ?_⟩
      obtain ⟨r, hr, hbB⟩ := (mem_iff_interior_off_boundary hnB).mp hBp
      obtain ⟨q, hq, hInt⟩ := hp r hr
      exact (at_interior_subset hInt).2 (hbB q hq)
    · rintro ⟨hAp, hnBp⟩
      obtain ⟨r1, hr1, hb1⟩ := (mem_iff_interior_off_boundary hnA).mp hAp
      obtain ⟨r2, hr2, hb2⟩ := at_not_closure_iff.mp (fun hcl => hnBp (hBc p hcl))
      obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
      exact at_subset_closure ⟨r, hr, fun q hq =>
        ⟨hb1 q (at_ball_mono hr.1 hl1 hq), hb2 q (at_ball_mono hr.1 hl2 hq)⟩⟩

private theorem rs_regOp_of_bit_parity {S_A S_B S_C : Set3}
    (hA : IsRegularClosed S_A) (hB : IsRegularClosed S_B)
    {op : BoolOp} {p : Pt3} (hnA : ¬ Boundary S_A p) (hnB : ¬ Boundary S_B p)
    {inA inB inC : Nat}
    (hAbit : inA = 1 ↔ S_A p) (hBbit : inB = 1 ↔ S_B p) (hCbit : inC = 1 ↔ S_C p)
    (hPar : decide (inC = 1) = regOpBitBool (boolOpCode op) (decide (inA = 1)) (decide (inB = 1))) :
    S_C p ↔ RegOp op S_A S_B p := by
  rw [rs_regOp_off_boundary_iff hA hB hnA hnB op, ← hAbit, ← hBbit, ← hCbit]
  cases op <;> simp only [boolOpCode, regOpBitBool] at hPar <;>
    by_cases ha : inA = 1 <;> by_cases hb : inB = 1 <;> by_cases hc : inC = 1 <;>
    simp [ha, hb, hc] at hPar ⊢

/-! ### Private `CReal` Dedekind Bisection (`Quotient.mk RegSeq.setoid`, Zero Mathlib) -/

private noncomputable def rsBisectStep (P : CReal → Prop) (iv : Rat × Rat) : Rat × Rat :=
  let m := (iv.1 + iv.2) / 2
  open Classical in if P (CReal.ofRat m) then (m, iv.2) else (iv.1, m)

private noncomputable def rsBisectIter (P : CReal → Prop) : Nat → Rat × Rat
  | 0 => (0, 1)
  | n + 1 => rsBisectStep P (rsBisectIter P n)

private theorem rsBisectIter_width (P : CReal → Prop) (n : Nat) :
    (rsBisectIter P n).2 - (rsBisectIter P n).1 = twoPowInv n := by
  induction n with
  | zero =>
    simp only [rsBisectIter, twoPowInv_zero_eq]
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  | succ k ih =>
    simp only [rsBisectIter, rsBisectStep]; split
    · rw [r_hi_sub_mid, ih, rs_twoPowInv_succ]
    · rw [r_mid_sub_lo, ih, rs_twoPowInv_succ]

private theorem rsBisectIter_inv (P : CReal → Prop) (h0 : P 0) (h1 : ¬ P 1) (n : Nat) :
    (0 : Rat) ≤ (rsBisectIter P n).1 ∧ (rsBisectIter P n).1 ≤ (rsBisectIter P n).2 ∧
    (rsBisectIter P n).2 ≤ 1 ∧ P (CReal.ofRat (rsBisectIter P n).1) ∧
    ¬ P (CReal.ofRat (rsBisectIter P n).2) := by
  induction n with
  | zero => simp only [rsBisectIter]; exact ⟨by decide, by decide, by decide, h0, h1⟩
  | succ k ih =>
    have hm := r_mid_bounds ih.2.1
    simp only [rsBisectIter, rsBisectStep]; split
    · next h => exact ⟨Rat.le_trans ih.1 hm.1, hm.2, ih.2.2.1, h, ih.2.2.2.2⟩
    · next h => exact ⟨ih.1, hm.1, Rat.le_trans hm.2 ih.2.2.1, ih.2.2.2.1, h⟩

private theorem rsBisectIter_nested (P : CReal → Prop) {m n : Nat} (hmn : m ≤ n) :
    (rsBisectIter P m).1 ≤ (rsBisectIter P n).1 ∧
    (rsBisectIter P n).2 ≤ (rsBisectIter P m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k _ ih =>
    have hw : (0 : Rat) ≤ (rsBisectIter P k).2 - (rsBisectIter P k).1 := by
      rw [rsBisectIter_width]; exact rs_twoPowInv_nonneg k
    have hle : (rsBisectIter P k).1 ≤ (rsBisectIter P k).2 := by
      have h := (Rat.add_le_add_right (c := (rsBisectIter P k).1)).mpr hw
      rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-(rsBisectIter P k).1),
        Rat.add_neg_cancel, Rat.add_zero] at h
    have hm := r_mid_bounds hle
    simp only [rsBisectIter, rsBisectStep]; split
    · exact ⟨Rat.le_trans ih.1 hm.1, ih.2⟩
    · exact ⟨ih.1, Rat.le_trans hm.2 ih.2⟩

private theorem rs_bisect_unit_cut (P : CReal → Prop) (h0 : P 0) (h1 : ¬ P 1) :
    ∃ tStar : CReal, (0 : CReal) ≤ tStar ∧ tStar ≤ 1 ∧
      ∀ k : Nat,
        CReal.ofRat (rsBisectIter P k).1 ≤ tStar ∧
        tStar ≤ CReal.ofRat (rsBisectIter P k).2 ∧
        (0 : CReal) ≤ CReal.ofRat (rsBisectIter P k).1 ∧
        CReal.ofRat (rsBisectIter P k).2 ≤ 1 ∧
        P (CReal.ofRat (rsBisectIter P k).1) ∧
        ¬ P (CReal.ofRat (rsBisectIter P k).2) := by
  let seq : RegSeq := {
    approx := fun n => (rsBisectIter P n).1
    regular := fun m n => by
      have hpair : ∀ i j : Nat, i ≤ j →
          ((rsBisectIter P i).1 - (rsBisectIter P j).1).abs ≤
            twoPowInv i + twoPowInv j := fun i j hij => by
        have hn := rsBisectIter_nested P hij
        have hinv := rsBisectIter_inv P h0 h1 j
        have hwi := rsBisectIter_width P i
        have hwj := rs_twoPowInv_nonneg j
        rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (r_sub_nn hn.1)]
        have h1 : (rsBisectIter P j).1 - (rsBisectIter P i).1 ≤ twoPowInv i := by
          rw [← hwi]; exact r_sub_le (Rat.le_trans hinv.2.1 hn.2) Rat.le_refl
        have h2 := (Rat.add_le_add_left (c := twoPowInv i)).mpr hwj
        rw [Rat.add_zero] at h2
        exact Rat.le_trans h1 h2
      cases Nat.le_total m n with
      | inl h => exact hpair m n h
      | inr h => rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h }
  let tStar : CReal := Quotient.mk RegSeq.setoid seq
  have hbounds : ∀ k : Nat, CReal.ofRat (rsBisectIter P k).1 ≤ tStar ∧
      tStar ≤ CReal.ofRat (rsBisectIter P k).2 := fun k => by
    let lo := (rsBisectIter P k).1; let hi := (rsBisectIter P k).2
    have hinvk := rsBisectIter_inv P h0 h1 k
    let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, r_div2_nn (r_sub_nn hinvk.2.1)⟩
    have hball : CReal.inBall tStar bk := CReal.inBall_of_approx seq bk fun n => by
      dsimp only [bk, seq]
      have hwn := rs_twoPowInv_nonneg n
      have hbox_to_abs : ∀ {x : Rat}, lo - twoPowInv n ≤ x → x ≤ hi + twoPowInv n →
          (x - (lo + hi) / 2).abs ≤ (hi - lo) / 2 + twoPowInv n := fun {x} h1 h2 => by
        rw [rs_rat_abs_le_iff]
        refine ⟨?_, ?_⟩
        · have hs := r_sub_le h1 (Rat.le_refl (a := (lo + hi) / 2))
          have hlo_m : lo - (lo + hi) / 2 = -((hi - lo) / 2) := by
            rw [← r_mid_sub_lo lo hi, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              Rat.neg_add, Rat.neg_neg, Rat.add_comm]
          have hlhs : lo - twoPowInv n - (lo + hi) / 2 = -((hi - lo) / 2 + twoPowInv n) := by
            calc lo - twoPowInv n - (lo + hi) / 2
                = (lo - (lo + hi) / 2) + -twoPowInv n := by
                    simp only [Rat.sub_eq_add_neg]; ac_rfl
              _ = -((hi - lo) / 2) + -twoPowInv n := by rw [hlo_m]
              _ = -((hi - lo) / 2 + twoPowInv n) := by rw [Rat.neg_add]
          rwa [hlhs] at hs
        · have hs := r_sub_le h2 (Rat.le_refl (a := (lo + hi) / 2))
          have hrhs : hi + twoPowInv n - (lo + hi) / 2 = (hi - lo) / 2 + twoPowInv n := by
            calc hi + twoPowInv n - (lo + hi) / 2
                = (hi - (lo + hi) / 2) + twoPowInv n := by
                    simp only [Rat.sub_eq_add_neg]; ac_rfl
              _ = (hi - lo) / 2 + twoPowInv n := by rw [r_hi_sub_mid]
          rwa [hrhs] at hs
      cases Nat.le_total k n with
      | inl hle =>
        have hnst := rsBisectIter_nested P hle
        have hinvn := rsBisectIter_inv P h0 h1 n
        have hlo1 : lo - twoPowInv n ≤ (rsBisectIter P n).1 := by
          have h0' : lo - twoPowInv n ≤ lo := by
            have := r_sub_le (Rat.le_refl (a := lo)) hwn
            rwa [Rat.sub_eq_add_neg lo 0, Rat.neg_zero, Rat.add_zero] at this
          exact Rat.le_trans h0' hnst.1
        have hhi1 : (rsBisectIter P n).1 ≤ hi + twoPowInv n :=
          Rat.le_trans (Rat.le_trans hinvn.2.1 hnst.2)
            (by have := (Rat.add_le_add_left (c := hi)).mpr hwn; rwa [Rat.add_zero] at this)
        exact hbox_to_abs hlo1 hhi1
      | inr hle =>
        have hnst := rsBisectIter_nested P hle
        have hwn' := rsBisectIter_width P n
        have hlo1 : lo - twoPowInv n ≤ (rsBisectIter P n).1 := by
          have h1 : (rsBisectIter P n).2 - twoPowInv n = (rsBisectIter P n).1 := by
            rw [← hwn']
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            calc (rsBisectIter P n).2 + (-((rsBisectIter P n).2) + (rsBisectIter P n).1)
                = ((rsBisectIter P n).2 + -((rsBisectIter P n).2)) + (rsBisectIter P n).1 := by
                    ac_rfl
              _ = (rsBisectIter P n).1 := by rw [Rat.add_neg_cancel, Rat.zero_add]
          rw [← h1]
          exact r_sub_le (Rat.le_trans hinvk.2.1 hnst.2) Rat.le_refl
        have hhi1 : (rsBisectIter P n).1 ≤ hi + twoPowInv n :=
          Rat.le_trans (Rat.le_trans hnst.1 hinvk.2.1)
            (by have := (Rat.add_le_add_left (c := hi)).mpr hwn; rwa [Rat.add_zero] at this)
        exact hbox_to_abs hlo1 hhi1
    have hb1 := hball.1; have hb2 := hball.2
    rw [show bk.mid - bk.rad = lo from r_mid_sub_rad lo hi] at hb1
    rw [show bk.mid + bk.rad = hi from r_mid_add_rad lo hi] at hb2
    exact ⟨hb1, hb2⟩
  refine ⟨tStar, (hbounds 0).1, (hbounds 0).2, fun k => ?_⟩
  have hinvk := rsBisectIter_inv P h0 h1 k
  exact ⟨(hbounds k).1, (hbounds k).2,
    (CReal.ofRat_le_iff 0 _).mpr hinvk.1,
    (CReal.ofRat_le_iff _ 1).mpr hinvk.2.2.1,
    hinvk.2.2.2.1, hinvk.2.2.2.2⟩

/-! ## 1. `CReal³` Paths, Piecewise-Linear Segments, & Boundary-Free Path Invariance -/

/-- Exact 3D vector addition over `Pt3 = CReal³`. -/
@[expose] public noncomputable def rsPt3Add (a b : Pt3) : Pt3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Exact 3D vector subtraction over `Pt3 = CReal³`. -/
@[expose] public noncomputable def rsPt3Sub (a b : Pt3) : Pt3 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- Exact 3D scalar multiplication over `Pt3 = CReal³`. -/
@[expose] public noncomputable def rsPt3Scale (s : CReal) (v : Pt3) : Pt3 :=
  (s * v.1, s * v.2.1, s * v.2.2)

/-- Exact straight line segment `γ(t) = (1 - t) · p + t · q` over `CReal³`. -/
@[expose] public noncomputable def rsPt3Lerp (p q : Pt3) (t : CReal) : Pt3 :=
  rsPt3Add (rsPt3Scale (1 - t) p) (rsPt3Scale t q)

/-- Standard `ε`-`δ` continuity of a path `γ : [0, 1] → ℝ³` over `CReal³`. -/
@[expose] public def ContinuousPath3 (γ : CReal → Pt3) : Prop :=
  ∀ t : CReal, (0 : CReal) ≤ t → t ≤ 1 →
    ∀ r : CReal, (0 : CReal) < r →
      ∃ δ : CReal, (0 : CReal) < δ ∧
        ∀ s : CReal, (0 : CReal) ≤ s → s ≤ 1 →
          -δ ≤ s - t → s - t ≤ δ → Ball (γ t) r (γ s)

/-- A path `γ : [0, 1] → ℝ³` stays strictly disjoint from a forbidden set `K : Set3`. -/
@[expose] public def PathAvoids3 (K : Set3) (γ : CReal → Pt3) : Prop :=
  ∀ t : CReal, (0 : CReal) ≤ t → t ≤ 1 → ¬ K (γ t)

/-- Path-connectedness of `p` and `q` inside `U : Set3` via a continuous `CReal³` path. -/
@[expose] public def PathConnectedIn3 (U : Set3) (p q : Pt3) : Prop :=
  ∃ γ : CReal → Pt3,
    ContinuousPath3 γ ∧ γ 0 = p ∧ γ 1 = q ∧
    ∀ t : CReal, (0 : CReal) ≤ t → t ≤ 1 → U (γ t)

/-- Piecewise-linear polyline path from `p` through intermediate vertices `vs` to `q` whose
every closed segment avoids `K`. -/
@[expose] public def PLPathAvoids3 (K : Set3) : Pt3 → List Pt3 → Pt3 → Prop
  | p, [], q => PathAvoids3 K (rsPt3Lerp p q)
  | p, v :: rest, q => PathAvoids3 K (rsPt3Lerp p v) ∧ PLPathAvoids3 K v rest q

/-- Exact `rsPt3Lerp` endpoint identities at `t = 0` and `t = 1`. -/
public theorem rsPt3Lerp_zero (p q : Pt3) : rsPt3Lerp p q 0 = p := by
  unfold rsPt3Lerp rsPt3Add rsPt3Scale
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only [CReal.sub_zero, CReal.one_mul, CReal.zero_mul, CReal.add_zero]

public theorem rsPt3Lerp_one (p q : Pt3) : rsPt3Lerp p q 1 = q := by
  unfold rsPt3Lerp rsPt3Add rsPt3Scale
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only [CReal.sub_self, CReal.zero_mul, CReal.one_mul, CReal.zero_add]

/-- Every straight segment `rsPt3Lerp p q` is continuous on `[0, 1]`. -/
public theorem continuousPath3_lerp (p q : Pt3) : ContinuousPath3 (rsPt3Lerp p q) := by
  intro t _ _ r hr
  let D : CReal := distSq p q + 1
  have hDpos : (0 : CReal) < D := by
    have h := c_add_le_lt (at_distSq_nonneg p q) cReal_zero_lt_one
    rwa [CReal.zero_add] at h
  have h2D : (0 : CReal) < (2 : CReal) * D := creal_mul_pos c_two_pos hDpos
  obtain ⟨δ, hδpos, hδ1, hδB⟩ :=
    at_exists_min_pos (show (0 : CReal) < 1 from cReal_zero_lt_one) (creal_div_pos
      (creal_mul_pos hr hr) h2D)
  refine ⟨δ, hδpos, fun s _ _ hlo hhi => ?_⟩
  unfold Ball
  have hdist : distSq (rsPt3Lerp p q t) (rsPt3Lerp p q s) =
      (s - t) * (s - t) * distSq p q := by
    dsimp only [distSq, rsPt3Lerp, rsPt3Add, rsPt3Scale]
    have hcoord : ∀ a b : CReal,
        ((1 - t) * a + t * b) - ((1 - s) * a + s * b) = (s - t) * (a - b) := fun a b => by
      rw [CReal.sub_mul, CReal.one_mul, CReal.sub_mul, CReal.one_mul,
        CReal.sub_mul, CReal.mul_sub, CReal.mul_sub]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      calc a + -(t * a) + t * b + (-a + s * a + -(s * b))
          = (a + -a) + (s * a + -(s * b) + (-(t * a) + t * b)) := by ac_rfl
        _ = s * a + -(s * b) + (-(t * a) + t * b) := by rw [CReal.add_neg_cancel, CReal.zero_add]
    rw [hcoord p.1 q.1, hcoord p.2.1 q.2.1, hcoord p.2.2 q.2.2]
    simp only [CReal.mul_add]
    have hsq : ∀ z : CReal, (s - t) * z * ((s - t) * z) = (s - t) * (s - t) * (z * z) :=
      fun z => by ac_rfl
    rw [hsq, hsq, hsq]
  rw [hdist]
  have hstSq : (s - t) * (s - t) ≤ δ * δ := by
    have hnn := CReal.mul_nonneg (CReal.sub_nonneg_iff.mpr hhi)
      (by have h := CReal.add_le_add_left δ hlo; rwa [CReal.add_neg_cancel] at h)
    have hdiff_sq : ∀ u v : CReal, (u - v) * (u + v) = u * u - v * v := fun u v => by
      rw [CReal.sub_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm v u]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      calc u * u + u * v + (-(u * v) + -(v * v))
          = (u * v + -(u * v)) + (u * u + -(v * v)) := by ac_rfl
        _ = u * u + -(v * v) := by rw [CReal.add_neg_cancel, CReal.zero_add]
    exact CReal.sub_nonneg_iff.mp (hdiff_sq δ (s - t) ▸ hnn)
  have hδSq : δ * δ ≤ δ := by
    have hm := CReal.mul_le_mul_of_nonneg_left hδ1 hδpos.1
    rwa [CReal.mul_one] at hm
  have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans hstSq hδSq) (at_distSq_nonneg p q)
  have h2 : δ * distSq p q ≤ δ * D := by
    have hle : distSq p q ≤ D := by
      have := CReal.add_le_add_left (distSq p q) cReal_zero_lt_one.1
      rwa [CReal.add_zero] at this
    exact CReal.mul_le_mul_of_nonneg_left hle hδpos.1
  have h3 := CReal.mul_le_mul_of_nonneg_right hδB h2D.1
  rw [at_div_mul_cancel h2D.2.symm] at h3
  have hδDpos : (0 : CReal) < δ * D := creal_mul_pos hδpos hDpos
  have hlt : δ * D < δ * ((2 : CReal) * D) := by
    have h2' : δ * ((2 : CReal) * D) = δ * D + δ * D := by
      rw [c_two_eq, CReal.add_mul, CReal.one_mul, CReal.mul_add]
    rw [h2']
    have := c_add_lt_l (δ * D) hδDpos; rwa [CReal.add_zero] at this
  exact c_le_lt (CReal.le_trans h1 h2) (c_lt_le hlt h3)

/-- **Dedekind-Bisection Path-Connected Invariance (`continuousPath3_avoids_boundary_invariant`):**
If a continuous path `γ : [0, 1] → ℝ³` stays strictly disjoint from `Boundary S`, then `γ 0` and
`γ 1` have identical membership in `S`! -/
public theorem continuousPath3_avoids_boundary_invariant {S : Set3} {γ : CReal → Pt3}
    (hCont : ContinuousPath3 γ) (hAvoid : PathAvoids3 (Boundary S) γ) :
    S (γ 0) ↔ S (γ 1) := by
  have hdir : ∀ (P : Set3), PathAvoids3 (Boundary P) γ → P (γ 0) → P (γ 1) := by
    intro P hAv hP0
    apply Classical.byContradiction
    intro hnP1
    obtain ⟨tStar, ht0, ht1, hCut⟩ := rs_bisect_unit_cut (fun t => P (γ t)) hP0 hnP1
    apply hAv tStar ht0 ht1
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨δ, hδpos, hδBall⟩ := hCont tStar ht0 ht1 r hr
      obtain ⟨k, hk⟩ := rs_exists_twoPowInv_creal_lt hδpos
      obtain ⟨hLoLe, hLeHi, h0Lo, hHi1, hPLo, _⟩ := hCut k
      have hw := congrArg CReal.ofRat (rsBisectIter_width (fun t => P (γ t)) k)
      rw [CReal.ofRat_sub] at hw
      have hlo_sub : -δ ≤ CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).1 - tStar := by
        have h1 : tStar - CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).1 ≤ δ :=
          CReal.le_trans (c_sub_le hLeHi (CReal.le_refl _)) (hw ▸ hk.1)
        have h2 := CReal.neg_le_neg h1
        rwa [c_neg_sub] at h2
      have hlo_ub : CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).1 - tStar ≤ δ :=
        CReal.le_trans
          (by have := c_sub_le hLoLe (CReal.le_refl tStar); rwa [CReal.sub_self] at this)
          hδpos.1
      exact ⟨γ (CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).1),
        hδBall _ h0Lo (CReal.le_trans hLoLe ht1) hlo_sub hlo_ub, hPLo⟩
    · obtain ⟨δ, hδpos, hδBall⟩ := hCont tStar ht0 ht1 r hr
      obtain ⟨k, hk⟩ := rs_exists_twoPowInv_creal_lt hδpos
      obtain ⟨hLoLe, hLeHi, h0Lo, hHi1, _, hnPHi⟩ := hCut k
      have hw := congrArg CReal.ofRat (rsBisectIter_width (fun t => P (γ t)) k)
      rw [CReal.ofRat_sub] at hw
      have hhi_lb : -δ ≤ CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).2 - tStar :=
        CReal.le_trans (c_neg_nonpos hδpos.1) (CReal.sub_nonneg_iff.mpr hLeHi)
      have hhi_ub : CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).2 - tStar ≤ δ :=
        CReal.le_trans (c_sub_le (CReal.le_refl _) hLoLe) (hw ▸ hk.1)
      exact ⟨γ (CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).2),
        hδBall _ (CReal.le_trans ht0 hLeHi) hHi1 hhi_lb hhi_ub, hnPHi⟩
  constructor
  · exact hdir S hAvoid
  · intro hS1
    apply Classical.byContradiction
    intro hnS0
    have hAvNeg : PathAvoids3 (Boundary (fun p => ¬ S p)) γ := by
      intro t ht0 ht1 ⟨h1, h2⟩
      apply hAvoid t ht0 ht1
      refine ⟨at_closure_mono (fun q hq => Classical.byContradiction hq) h2, h1⟩
    exact hdir (fun p => ¬ S p) hAvNeg hnS0 hS1

/-- Straight-segment boundary-avoidance invariance. -/
public theorem seg_avoids_boundary_invariant {S : Set3} {p q : Pt3}
    (hAvoid : PathAvoids3 (Boundary S) (rsPt3Lerp p q)) : S p ↔ S q := by
  have h := continuousPath3_avoids_boundary_invariant (continuousPath3_lerp p q) hAvoid
  rwa [rsPt3Lerp_zero, rsPt3Lerp_one] at h

/-- Piecewise-linear polyline boundary-avoidance invariance. -/
public theorem plPath3_avoids_boundary_invariant {S : Set3} :
    ∀ {p q : Pt3} {vs : List Pt3}, PLPathAvoids3 (Boundary S) p vs q → (S p ↔ S q)
  | _, _, [], h => seg_avoids_boundary_invariant h
  | _, _, _ :: _, ⟨hSeg, hRest⟩ =>
      (seg_avoids_boundary_invariant hSeg).trans (plPath3_avoids_boundary_invariant hRest)

/-- `PathConnectedIn3 U` is reflexive on `U`. -/
public theorem pathConnectedIn3_refl {U : Set3} {p : Pt3} (hp : U p) :
    PathConnectedIn3 U p p := by
  refine ⟨fun _ => p, fun _ _ _ r hr => ⟨1, cReal_zero_lt_one, fun _ _ _ _ _ => at_ball_self hr⟩,
    rfl, rfl, fun _ _ _ => hp⟩

/-- `PathConnectedIn3 U` is symmetric. -/
public theorem pathConnectedIn3_symm {U : Set3} {p q : Pt3} (h : PathConnectedIn3 U p q) :
    PathConnectedIn3 U q p := by
  obtain ⟨γ, hCont, h0, h1, hIn⟩ := h
  have hflip0 : ∀ {x : CReal}, x ≤ 1 → (0 : CReal) ≤ 1 - x := fun h => CReal.sub_nonneg_iff.mpr h
  have hflip1 : ∀ {x : CReal}, (0 : CReal) ≤ x → 1 - x ≤ 1 := fun h => by
    have := c_sub_le (CReal.le_refl (1 : CReal)) h; rwa [CReal.sub_zero] at this
  have hsub_eq : ∀ s t : CReal, (1 - s) - (1 - t) = -(s - t) := fun s t => by
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    calc 1 + -s + (-1 + t) = (1 + -1) + (-s + t) := by ac_rfl
      _ = -s + t := by rw [CReal.add_neg_cancel, CReal.zero_add]
  refine ⟨fun t => γ (1 - t), ?_, by simpa [CReal.sub_zero] using h1,
    by simpa [CReal.sub_self] using h0, fun t ht0 ht1 => hIn (1 - t) (hflip0 ht1) (hflip1 ht0)⟩
  intro t ht0 ht1 r hr
  obtain ⟨δ, hδ, hBall⟩ := hCont (1 - t) (hflip0 ht1) (hflip1 ht0) r hr
  refine ⟨δ, hδ, fun s hs0 hs1 hlo hhi =>
    hBall (1 - s) (hflip0 hs1) (hflip1 hs0) ?_ ?_⟩
  · rw [hsub_eq]; exact CReal.neg_le_neg hhi
  · rw [hsub_eq]; have := CReal.neg_le_neg hlo; rwa [CReal.neg_neg] at this

/-- `PathConnectedIn3 U` is transitive via piecewise concatenation on `[0, 1/2] ∪ [1/2, 1]`. -/
public theorem pathConnectedIn3_trans {U : Set3} {p q z : Pt3}
    (h1 : PathConnectedIn3 U p q) (h2 : PathConnectedIn3 U q z) :
    PathConnectedIn3 U p z := by
  obtain ⟨γ1, hc1, h10, h11, hu1⟩ := h1
  obtain ⟨γ2, hc2, h20, h21, hu2⟩ := h2
  let half : CReal := (1 : CReal) / (2 : CReal)
  have hhalf_pos : (0 : CReal) < half := at_half_pos cReal_zero_lt_one
  have hhalf_lt1 : half < 1 := c_half_lt cReal_zero_lt_one
  let γ : CReal → Pt3 := fun t =>
    open Classical in if t ≤ half then γ1 ((2 : CReal) * t) else γ2 ((2 : CReal) * t - 1)
  have h2t_ub : ∀ {x : CReal}, x ≤ half → (2 : CReal) * x ≤ 1 := fun hx => c_le_of_mul_two_le hx
  have h2t_ge1 : ∀ {x : CReal}, ¬ x ≤ half → (0 : CReal) ≤ (2 : CReal) * x - 1 := fun hx =>
    CReal.sub_nonneg_iff.mpr (c_lt_of_two_mul_lt (c_lt_of_not_le hx)).1
  have h2m1 : (2 : CReal) - 1 = 1 := by
    rw [c_two_eq, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
  have h2t_le1 : ∀ {x : CReal}, x ≤ 1 → (2 : CReal) * x - 1 ≤ 1 := fun hx => by
    have h := CReal.mul_le_mul_of_nonneg_left hx c_two_pos.1
    rw [CReal.mul_one] at h
    have h' := c_sub_le h (CReal.le_refl (1 : CReal))
    rwa [h2m1] at h'
  have hγ0 : γ 0 = p := by
    dsimp only [γ]
    simp only [hhalf_pos.1, ↓reduceIte, CReal.mul_zero]; exact h10
  have hγ1 : γ 1 = z := by
    dsimp only [γ]
    simp only [c_not_le_of_lt hhalf_lt1, ↓reduceIte]
    have h21' : (2 : CReal) * 1 - 1 = 1 := by
      rw [CReal.mul_one, c_two_eq, CReal.sub_eq_add_neg, CReal.add_assoc,
        CReal.add_neg_cancel, CReal.add_zero]
    rw [h21']; exact h21
  have hγHalf : γ half = q := by
    dsimp only [γ]
    simp only [CReal.le_refl, ↓reduceIte, half, c_two_mul_half]; exact h11
  have hAtHalf : ∀ r : CReal, (0 : CReal) < r →
      ∃ δ : CReal, (0 : CReal) < δ ∧
        ∀ s : CReal, (0 : CReal) ≤ s → s ≤ 1 → -δ ≤ s - half → s - half ≤ δ →
          Ball (γ half) r (γ s) := fun r hr => by
    obtain ⟨δ1, hδ1, hb1⟩ := hc1 1 cReal_zero_lt_one.1 (CReal.le_refl 1) r hr
    obtain ⟨δ2, hδ2, hb2⟩ := hc2 0 (CReal.le_refl 0) cReal_zero_lt_one.1 r hr
    obtain ⟨δm, hδm, hml1, hml2⟩ := at_exists_min_pos hδ1 hδ2
    refine ⟨δm / (2 : CReal), at_half_pos hδm, fun s hs0 hs1 hlo hhi => ?_⟩
    have h2lo : -δm ≤ (2 : CReal) * s - 1 := by
      have h := CReal.mul_le_mul_of_nonneg_left hlo c_two_pos.1
      rw [CReal.mul_neg, bsp_mul_div_cancel c_two_pos.2.symm, c_two_mul_sub_one] at h
      exact h
    have h2hi : (2 : CReal) * s - 1 ≤ δm := by
      have h := CReal.mul_le_mul_of_nonneg_left hhi c_two_pos.1
      rwa [bsp_mul_div_cancel c_two_pos.2.symm, c_two_mul_sub_one] at h
    rw [hγHalf]; dsimp only [γ]
    split
    · next hsle =>
      rw [← h11]
      exact hb1 ((2 : CReal) * s) (CReal.mul_nonneg c_two_pos.1 hs0) (h2t_ub hsle)
        (CReal.le_trans (CReal.neg_le_neg hml1) h2lo) (CReal.le_trans h2hi hml1)
    · next hsnle =>
      rw [← h20]
      exact hb2 ((2 : CReal) * s - 1) (h2t_ge1 hsnle) (h2t_le1 hs1)
        (by rw [CReal.sub_zero]; exact CReal.le_trans (CReal.neg_le_neg hml2) h2lo)
        (by rw [CReal.sub_zero]; exact CReal.le_trans h2hi hml2)
  refine ⟨γ, ?_, hγ0, hγ1, fun t ht0 ht1 => ?_⟩
  · intro t ht0 ht1 r hr
    rcases CReal.le_total t half with hle | hge
    · by_cases heq : t = half
      · subst heq; exact hAtHalf r hr
      · have hlt : t < half := ⟨hle, heq⟩
        obtain ⟨δ1, hδ1, hb1⟩ :=
          hc1 ((2 : CReal) * t) (CReal.mul_nonneg c_two_pos.1 ht0) (h2t_ub hle) r hr
        obtain ⟨δ, hδ, hl1, hl2⟩ := at_exists_min_pos (at_half_pos hδ1) (c_sub_pos hlt)
        refine ⟨δ, hδ, fun s hs0 _ hlo hhi => ?_⟩
        have hsle : s ≤ half := by
          have h := CReal.add_le_add_right t (CReal.le_trans hhi hl2)
          rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
            CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h
        dsimp only [γ]; simp only [hle, hsle, ↓reduceIte]
        have h2d1 : -δ1 ≤ (2 : CReal) * s - (2 : CReal) * t := by
          have h := CReal.mul_le_mul_of_nonneg_left
            (CReal.le_trans (CReal.neg_le_neg hl1) hlo) c_two_pos.1
          rwa [CReal.mul_neg, bsp_mul_div_cancel c_two_pos.2.symm, CReal.mul_sub] at h
        have h2d2 : (2 : CReal) * s - (2 : CReal) * t ≤ δ1 := by
          have h := CReal.mul_le_mul_of_nonneg_left (CReal.le_trans hhi hl1) c_two_pos.1
          rwa [bsp_mul_div_cancel c_two_pos.2.symm, CReal.mul_sub] at h
        exact hb1 ((2 : CReal) * s) (CReal.mul_nonneg c_two_pos.1 hs0) (h2t_ub hsle) h2d1 h2d2
    · by_cases heq : t = half
      · subst heq; exact hAtHalf r hr
      · have hgt : half < t := ⟨hge, fun h => heq h.symm⟩
        have htnle : ¬ t ≤ half := c_not_le_of_lt hgt
        obtain ⟨δ2, hδ2, hb2⟩ := hc2 ((2 : CReal) * t - 1) (h2t_ge1 htnle) (h2t_le1 ht1) r hr
        obtain ⟨δ, hδ, hl1, hl2⟩ :=
          at_exists_min_pos (at_half_pos hδ2) (at_half_pos (c_sub_pos hgt))
        refine ⟨δ, hδ, fun s _ hs1 hlo hhi => ?_⟩
        have hsnle : ¬ s ≤ half := by
          have hltδ : δ < t - half := c_le_lt hl2 (c_half_lt (c_sub_pos hgt))
          have h1 : half < s := by
            have ha := c_add_lt_r t (c_neg_lt_neg hltδ)
            rw [c_neg_sub, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
              CReal.add_zero] at ha
            have hb := CReal.add_le_add_right t hlo
            rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at hb
            exact c_lt_le ha hb
          exact c_not_le_of_lt h1
        dsimp only [γ]; simp only [htnle, hsnle, ↓reduceIte]
        have hdiff : ((2 : CReal) * s - 1) - ((2 : CReal) * t - 1) = (2 : CReal) * (s - t) := by
          rw [CReal.mul_sub]
          simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
          calc (2 : CReal) * s + -1 + (-((2 : CReal) * t) + 1)
              = (-1 + 1) + ((2 : CReal) * s + -((2 : CReal) * t)) := by ac_rfl
            _ = (2 : CReal) * s + -((2 : CReal) * t) := by rw [CReal.neg_add_cancel, CReal.zero_add]
        have h2d1 : -δ2 ≤ ((2 : CReal) * s - 1) - ((2 : CReal) * t - 1) := by
          rw [hdiff]
          have h := CReal.mul_le_mul_of_nonneg_left
            (CReal.le_trans (CReal.neg_le_neg hl1) hlo) c_two_pos.1
          rwa [CReal.mul_neg, bsp_mul_div_cancel c_two_pos.2.symm] at h
        have h2d2 : ((2 : CReal) * s - 1) - ((2 : CReal) * t - 1) ≤ δ2 := by
          rw [hdiff]
          have h := CReal.mul_le_mul_of_nonneg_left (CReal.le_trans hhi hl1) c_two_pos.1
          rwa [bsp_mul_div_cancel c_two_pos.2.symm] at h
        exact hb2 ((2 : CReal) * s - 1) (h2t_ge1 hsnle) (h2t_le1 hs1) h2d1 h2d2
  · dsimp only [γ]; split
    · next hle => exact hu1 ((2 : CReal) * t) (CReal.mul_nonneg c_two_pos.1 ht0) (h2t_ub hle)
    · next hnle => exact hu2 ((2 : CReal) * t - 1) (h2t_ge1 hnle) (h2t_le1 ht1)

/-- Union of the topological boundaries `∂A ∪ ∂B ∪ ∂C` of three solids over `ℝ³`. -/
@[expose] public def UnionBoundary3 (S_A S_B S_C : Set3) : Set3 :=
  fun p => Boundary S_A p ∨ Boundary S_B p ∨ Boundary S_C p

/-- Simultaneous `(S_A, S_B, S_C)` membership invariance along any continuous path staying in
`ℝ³ \ (∂A ∪ ∂B ∪ ∂C)`. -/
public theorem pathConnectedIn3_avoids_union_invariant {S_A S_B S_C : Set3} {p q : Pt3}
    (hPath : PathConnectedIn3 (fun x => ¬ UnionBoundary3 S_A S_B S_C x) p q) :
    (S_A p ↔ S_A q) ∧ (S_B p ↔ S_B q) ∧ (S_C p ↔ S_C q) := by
  obtain ⟨γ, hCont, h0, h1, hAvoid⟩ := hPath
  have hA := continuousPath3_avoids_boundary_invariant hCont
    (fun t ht0 ht1 hb => hAvoid t ht0 ht1 (Or.inl hb))
  have hB := continuousPath3_avoids_boundary_invariant hCont
    (fun t ht0 ht1 hb => hAvoid t ht0 ht1 (Or.inr (Or.inl hb)))
  have hC := continuousPath3_avoids_boundary_invariant hCont
    (fun t ht0 ht1 hb => hAvoid t ht0 ht1 (Or.inr (Or.inr hb)))
  rw [h0, h1] at hA hB hC
  exact ⟨hA, hB, hC⟩

/-! ## 2. Face-Side `±εn` Witness Pairs & Mechanical `RaySamplesCoverSolids` Discharge -/

/-- Positive-side (`+εn`) normal perturbation of a face interior point `x`. -/
@[expose] public noncomputable def FaceSidePosPt (x n : Pt3) (eps : CReal) : Pt3 :=
  rsPt3Add x (rsPt3Scale eps n)

/-- Negative-side (`-εn`) normal perturbation of a face interior point `x`. -/
@[expose] public noncomputable def FaceSideNegPt (x n : Pt3) (eps : CReal) : Pt3 :=
  rsPt3Add x (rsPt3Scale (-eps) n)

/-- Exact semantic agreement between a verified `RaySampleModel` and `(S_A, S_B, S_C)` at `p`. -/
@[expose] public def SampleMatchesPoint (S_A S_B S_C : Set3) (p : Pt3) (s : RaySampleModel) :
    Prop :=
  (s.inA = 1 ↔ S_A p) ∧ (s.inB = 1 ↔ S_B p) ∧ (s.inC = 1 ↔ S_C p)

/-- Certified face-side `±εn` witness pair `(p⁺, p⁻)` attached to an interior point `basePt` of a
boundary face sheet, staying strictly off `∂A ∪ ∂B ∪ ∂C` and backed by `samples`. -/
public structure FaceSideWitnessPair (S_A S_B S_C : Set3) (samples : List RaySampleModel) where
  basePt    : Pt3
  normal    : Pt3
  eps       : CReal
  hEpsPos   : (0 : CReal) < eps
  hNormNz   : normal ≠ (0, 0, 0)
  hPosOff   : ¬ UnionBoundary3 S_A S_B S_C (FaceSidePosPt basePt normal eps)
  hNegOff   : ¬ UnionBoundary3 S_A S_B S_C (FaceSideNegPt basePt normal eps)
  sPos      : RaySampleModel
  sNeg      : RaySampleModel
  hsPosMem  : sPos ∈ samples
  hsNegMem  : sNeg ∈ samples
  hMatchPos : SampleMatchesPoint S_A S_B S_C (FaceSidePosPt basePt normal eps) sPos
  hMatchNeg : SampleMatchesPoint S_A S_B S_C (FaceSideNegPt basePt normal eps) sNeg

/-- Strict outward orientation & non-phantom-wall transition across a face of `S_C`:
`p⁻` lies strictly inside `S_C` while `p⁺` lies strictly outside `S_C`. -/
@[expose] public def FaceSideStrictTransition {S_A S_B S_C : Set3}
    {samples : List RaySampleModel} (w : FaceSideWitnessPair S_A S_B S_C samples) : Prop :=
  S_C (FaceSideNegPt w.basePt w.normal w.eps) ∧ ¬ S_C (FaceSidePosPt w.basePt w.normal w.eps)

/-- Strict sign transition across `±εn` proves `w.sNeg.inC = 1`, `w.sPos.inC ≠ 1`, AND that the
normal segment `[p⁻, p⁺]` genuinely crosses `Boundary S_C` (ruling out phantom internal walls!). -/
public theorem faceSideStrictTransition_crosses_boundary {S_A S_B S_C : Set3}
    {samples : List RaySampleModel} {w : FaceSideWitnessPair S_A S_B S_C samples}
    (hTr : FaceSideStrictTransition w) :
    w.sNeg.inC = 1 ∧ w.sPos.inC ≠ 1 ∧
    ∃ tStar : CReal, (0 : CReal) ≤ tStar ∧ tStar ≤ 1 ∧
      Boundary S_C
        (rsPt3Lerp (FaceSideNegPt w.basePt w.normal w.eps)
                   (FaceSidePosPt w.basePt w.normal w.eps) tStar) := by
  refine ⟨w.hMatchNeg.2.2.mpr hTr.1, fun h1 => hTr.2 (w.hMatchPos.2.2.mp h1), ?_⟩
  apply Classical.byContradiction
  intro hno
  have hAvoid : PathAvoids3 (Boundary S_C)
      (rsPt3Lerp (FaceSideNegPt w.basePt w.normal w.eps)
                 (FaceSidePosPt w.basePt w.normal w.eps)) :=
    fun t ht0 ht1 hb => hno ⟨t, ht0, ht1, hb⟩
  exact hTr.2 ((seg_avoids_boundary_invariant hAvoid).mp hTr.1)

/-- Certified unbounded-exterior sample witness for the exterior of `ℝ³ \ (∂A ∪ ∂B ∪ ∂C)`. -/
public structure ExteriorSampleWitness (S_A S_B S_C : Set3) (samples : List RaySampleModel) where
  extPt     : Pt3
  hExtOff   : ¬ UnionBoundary3 S_A S_B S_C extPt
  sExt      : RaySampleModel
  hsExtMem  : sExt ∈ samples
  hMatchExt : SampleMatchesPoint S_A S_B S_C extPt sExt

/-- Component-coverage hypothesis: every off-boundary point `p ∈ ℝ³ \ (∂A ∪ ∂B ∪ ∂C)` is
path-connected in `ℝ³ \ (∂A ∪ ∂B ∪ ∂C)` either to the exterior witness `ext.extPt` or to one side
(`p⁺` or `p⁻`) of some certified face-side witness `w ∈ wits`. -/
@[expose] public def ComponentsReachFaceSideWitnesses (S_A S_B S_C : Set3)
    (samples : List RaySampleModel)
    (ext : ExteriorSampleWitness S_A S_B S_C samples)
    (wits : List (FaceSideWitnessPair S_A S_B S_C samples)) : Prop :=
  ∀ p : Pt3, ¬ UnionBoundary3 S_A S_B S_C p →
    PathConnectedIn3 (fun q => ¬ UnionBoundary3 S_A S_B S_C q) p ext.extPt ∨
    ∃ w ∈ wits,
      PathConnectedIn3 (fun q => ¬ UnionBoundary3 S_A S_B S_C q) p
        (FaceSidePosPt w.basePt w.normal w.eps) ∨
      PathConnectedIn3 (fun q => ¬ UnionBoundary3 S_A S_B S_C q) p
        (FaceSideNegPt w.basePt w.normal w.eps)

/-- **Connected-Component Face-Side Coverage Theorem:**
Mechanically discharges `RaySamplesCoverSolids S_A S_B S_C (∂A ∪ ∂B ∪ ∂C) samples` across ALL
connected components of `ℝ³ \ (∂A ∪ ∂B ∪ ∂C)`! -/
public theorem face_side_witnesses_discharge_raySamplesCoverSolids_union
    {S_A S_B S_C : Set3} {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    RaySamplesCoverSolids S_A S_B S_C (UnionBoundary3 S_A S_B S_C) samples := by
  intro p hpOff
  rcases hReach p hpOff with hExt | ⟨w, _, hPos | hNeg⟩
  · have hInv := pathConnectedIn3_avoids_union_invariant hExt
    exact ⟨ext.sExt, ext.hsExtMem,
      ext.hMatchExt.1.trans hInv.1.symm,
      ext.hMatchExt.2.1.trans hInv.2.1.symm,
      ext.hMatchExt.2.2.trans hInv.2.2.symm⟩
  · have hInv := pathConnectedIn3_avoids_union_invariant hPos
    exact ⟨w.sPos, w.hsPosMem,
      w.hMatchPos.1.trans hInv.1.symm,
      w.hMatchPos.2.1.trans hInv.2.1.symm,
      w.hMatchPos.2.2.trans hInv.2.2.symm⟩
  · have hInv := pathConnectedIn3_avoids_union_invariant hNeg
    exact ⟨w.sNeg, w.hsNegMem,
      w.hMatchNeg.1.trans hInv.1.symm,
      w.hMatchNeg.2.1.trans hInv.2.1.symm,
      w.hMatchNeg.2.2.trans hInv.2.2.symm⟩

/-- **Exact Parametric `RaySamplesCoverSolids` Discharge:**
When `∂C ⊆ ∂A ∪ ∂B` (every output face lies on an input surface of `A` or `B`) and
`bndA = ∂A`, `bndB = ∂B`, certified face-side `±εn` witnesses discharge
`RaySamplesCoverSolids S_A S_B S_C (fun p => bndA p ∨ bndB p) samples` directly
(instantiating `MasterSoundness` at `bndA := GeomBoundary B_A`, `bndB := GeomBoundary B_B`)! -/
public theorem face_side_witnesses_discharge_raySamplesCoverSolids
    {bndA bndB S_A S_B S_C : Set3} {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    (hBndA : SetEq3 bndA (Boundary S_A))
    (hBndB : SetEq3 bndB (Boundary S_B))
    (hBndCSub : ∀ p : Pt3, Boundary S_C p → Boundary S_A p ∨ Boundary S_B p)
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    RaySamplesCoverSolids S_A S_B S_C (fun p => bndA p ∨ bndB p) samples := by
  have hCovU := face_side_witnesses_discharge_raySamplesCoverSolids_union hReach
  intro p hnAB
  have hnU : ¬ UnionBoundary3 S_A S_B S_C p := by
    rintro (hA | hB | hC)
    · exact hnAB (Or.inl ((hBndA p).mpr hA))
    · exact hnAB (Or.inr ((hBndB p).mpr hB))
    · rcases hBndCSub p hC with hA | hB
      · exact hnAB (Or.inl ((hBndA p).mpr hA))
      · exact hnAB (Or.inr ((hBndB p).mpr hB))
  exact hCovU p hnU

/-- **Direct Unconditional `SetEq3` Upgrade (`setEq3_regOp_of_face_side_witnesses`):**
Upgrades `RaySamplesCertOk op samples` + `ComponentsReachFaceSideWitnesses` directly to global
`SetEq3 S_C (RegOp op S_A S_B)` over `ℝ³` via `dense_agreement_uniqueness` on
`K = ∂A ∪ ∂B ∪ ∂C` (NOT even requiring `∂C ⊆ ∂A ∪ ∂B`)! -/
public theorem setEq3_regOp_of_face_side_witnesses
    {S_A S_B S_C : Set3} {op : BoolOp} {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hRaysOk : RaySamplesCertOk op samples)
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    SetEq3 S_C (RegOp op S_A S_B) := by
  have hCov := face_side_witnesses_discharge_raySamplesCoverSolids_union hReach
  have hAc := rs_isClosed3_boundary S_A
  have hBc := rs_isClosed3_boundary S_B
  have hCc := rs_isClosed3_boundary S_C
  have hAe := rs_emptyInterior3_boundary_of_isClosed3 (rs_isClosed3_of_isRegularClosed hRegA)
  have hBe := rs_emptyInterior3_boundary_of_isClosed3 (rs_isClosed3_of_isRegularClosed hRegB)
  have hCe := rs_emptyInterior3_boundary_of_isClosed3 (rs_isClosed3_of_isRegularClosed hRegC)
  refine at_dense_agreement_uniqueness hRegC (isRegularClosed_regOp_bsp op S_A S_B)
    (isClosed3_union_bsp hAc (isClosed3_union_bsp hBc hCc))
    (emptyInterior3_union_closed_bsp hAc hAe (emptyInterior3_union_closed_bsp hBc hBe hCe))
    fun p hnU => ?_
  have hnA : ¬ Boundary S_A p := fun h => hnU (Or.inl h)
  have hnB : ¬ Boundary S_B p := fun h => hnU (Or.inr (Or.inl h))
  obtain ⟨s, hsMem, hsA, hsB, hsC⟩ := hCov p hnU
  have hPar := (hRaysOk.2 s hsMem).2.2.2.2.2.2.2
  exact rs_regOp_of_bit_parity hRegA hRegB hnA hnB hsA hsB hsC hPar

/-! ## 3. Planar `PointInFace` `±εn` Crossing & Polyhedral `Bsp3D` Cell Bridge -/

/-- Exact affine planar surface evaluation `S(u, v) = orig + u·e1 + v·e2` over `CReal³`. -/
@[expose] public noncomputable def planarChartPt3 (orig e1 e2 : Pt3) (u v : CReal) : Pt3 :=
  rsPt3Add orig (rsPt3Add (rsPt3Scale u e1) (rsPt3Scale v e2))

/-- Exact `CReal³` normal vector `(a, b, c)` of an integer `Plane3D`. -/
@[expose] public noncomputable def planeNormalPt3 (pl : Plane3D) : Pt3 :=
  (CReal.ofRat (pl.a : Rat), CReal.ofRat (pl.b : Rat), CReal.ofRat (pl.c : Rat))

private theorem rs_ofInt_ne_zero {z : Int} (hz : z ≠ 0) : CReal.ofRat (z : Rat) ≠ 0 := by
  intro h
  have hq : (z : Rat) = (0 : Rat) := CReal.ofRat_inj.mp h
  have hnum : ((z : Rat).num) = ((0 : Rat).num) := congrArg Rat.num hq
  simp only [Rat.num_intCast, Rat.num_ofNat] at hnum
  exact hz hnum

/-- Squared Euclidean norm `a² + b² + c²` of any non-zero `Plane3D` normal is strictly positive. -/
public theorem planeNormal_normSq_pos {pl : Plane3D} (hNz : pl.NonZero) :
    (0 : CReal) <
      CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
      CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
      CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat) := by
  have ha := CReal.sq_nonneg (CReal.ofRat (pl.a : Rat))
  have hb := CReal.sq_nonneg (CReal.ofRat (pl.b : Rat))
  have hc := CReal.sq_nonneg (CReal.ofRat (pl.c : Rat))
  have sqPos : ∀ z : Int, z ≠ 0 →
      (0 : CReal) < CReal.ofRat (z : Rat) * CReal.ofRat (z : Rat) := fun z hz => by
    refine ⟨CReal.sq_nonneg _, fun h0 => ?_⟩
    exact rs_ofInt_ne_zero hz ((CReal.mul_eq_zero_iff.mp h0.symm).elim id id)
  rcases hNz with h | h | h
  · have h1 := c_add_le_lt (CReal.add_nonneg hb hc) (sqPos pl.a h)
    rw [CReal.zero_add] at h1
    have heq : CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat) +
        CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) =
        CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
        CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat) := by ac_rfl
    exact heq ▸ h1
  · have h1 := c_add_le_lt (CReal.add_nonneg ha hc) (sqPos pl.b h)
    rw [CReal.zero_add] at h1
    have heq : CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat) +
        CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) =
        CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
        CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat) := by ac_rfl
    exact heq ▸ h1
  · have h1 := c_add_le_lt (CReal.add_nonneg ha hb) (sqPos pl.c h)
    rwa [CReal.zero_add] at h1

/-- **Planar Face-Side `±εn` Half-Space Separation (`planar_face_side_evalPlane_signs`):**
Perturbing ANY point `x` on `PlaneZeroSet pl` along `±ε·n` with `ε > 0` lands strictly in
`PlanePosOpen pl` (`+εn`) and strictly in `PlaneNegOpen pl` (`-εn`)! -/
public theorem planar_face_side_evalPlane_signs {pl : Plane3D} (hNz : pl.NonZero)
    {x : Pt3} (hOn : PlaneZeroSet pl x) {eps : CReal} (hEps : (0 : CReal) < eps) :
    PlanePosOpen pl (FaceSidePosPt x (planeNormalPt3 pl) eps) ∧
    PlaneNegOpen pl (FaceSideNegPt x (planeNormalPt3 pl) eps) ∧
    planeNormalPt3 pl ≠ (0, 0, 0) := by
  have hN2 := planeNormal_normSq_pos hNz
  have hPosVal : evalPlaneReal (FaceSidePosPt x (planeNormalPt3 pl) eps) pl =
      evalPlaneReal x pl + eps * (
        CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
        CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat)) := by
    unfold evalPlaneReal FaceSidePosPt rsPt3Add rsPt3Scale planeNormalPt3
    simp only [CReal.mul_add]
    ac_rfl
  have hNegVal : evalPlaneReal (FaceSideNegPt x (planeNormalPt3 pl) eps) pl =
      evalPlaneReal x pl - eps * (
        CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
        CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat)) := by
    unfold evalPlaneReal FaceSideNegPt rsPt3Add rsPt3Scale planeNormalPt3
    simp only [CReal.mul_add, CReal.neg_mul, CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_add]
    ac_rfl
  have hProd := creal_mul_pos hEps hN2
  have hOn0 : evalPlaneReal x pl = 0 := hOn
  refine ⟨?_, ?_, ?_⟩
  · unfold PlanePosOpen; rw [hPosVal, hOn0, CReal.zero_add]; exact hProd
  · unfold PlaneNegOpen; rw [hNegVal, hOn0, CReal.zero_sub]
    have h := c_neg_lt_neg hProd; rwa [CReal.neg_zero] at h
  · intro heq
    have h1 : CReal.ofRat (pl.a : Rat) = 0 := congrArg Prod.fst heq
    have h2 : CReal.ofRat (pl.b : Rat) = 0 := congrArg (fun p => p.2.1) heq
    have h3 : CReal.ofRat (pl.c : Rat) = 0 := congrArg (fun p => p.2.2) heq
    rcases hNz with h | h | h
    · exact rs_ofInt_ne_zero h h1
    · exact rs_ofInt_ne_zero h h2
    · exact rs_ofInt_ne_zero h h3

/-- **Planar `PointInFace` Interior-Witness Bridge (`planar_pointInFace_interior_witness_sides`):**
Connects an exact integer `PointInFace.polyClassify2D px py xs ys = 1` witness mapped via a
planar chart `S(u, v) = orig + (px/D)·e1 + (py/D)·e2` onto `PlaneZeroSet pl` directly to strict
positive/negative half-space separation on `±εn`! -/
public theorem planar_pointInFace_interior_witness_sides
    {pl : Plane3D} (hNz : pl.NonZero)
    {orig e1 e2 : Pt3} {px py : Int} {denom : Nat} {xs ys : List Int}
    (_hDen : 0 < denom)
    (hInUv : polyClassify2D px py xs ys = 1)
    (hChartOn : ∀ u v : CReal, PlaneZeroSet pl (planarChartPt3 orig e1 e2 u v))
    {eps : CReal} (hEps : (0 : CReal) < eps) :
    let uq : CReal := CReal.ofRat (px : Rat) / CReal.ofRat (denom : Rat)
    let vq : CReal := CReal.ofRat (py : Rat) / CReal.ofRat (denom : Rat)
    let x  : Pt3   := planarChartPt3 orig e1 e2 uq vq
    polyOnBoundary2D px py xs ys = false ∧
    polyWinding2D px py xs ys ≠ 0 ∧
    PlanePosOpen pl (FaceSidePosPt x (planeNormalPt3 pl) eps) ∧
    PlaneNegOpen pl (FaceSideNegPt x (planeNormalPt3 pl) eps) := by
  dsimp only
  have hSides := planar_face_side_evalPlane_signs hNz
    (hChartOn (CReal.ofRat (px : Rat) / CReal.ofRat (denom : Rat))
              (CReal.ofRat (py : Rat) / CReal.ofRat (denom : Rat))) hEps
  unfold polyClassify2D at hInUv
  split at hInUv
  · exact absurd hInUv (by decide)
  · split at hInUv
    · exact absurd hInUv (by decide)
    · next hNotBnd =>
      split at hInUv
      · next hWind =>
        have hBndFalse : polyOnBoundary2D px py xs ys = false := by
          cases hb : polyOnBoundary2D px py xs ys
          · rfl
          · exact absurd hb hNotBnd
        have hWindNe : polyWinding2D px py xs ys ≠ 0 := by
          intro h0; rw [h0] at hWind; exact absurd hWind (by decide)
        exact ⟨hBndFalse, hWindNe, hSides.1, hSides.2.1⟩
      · exact absurd hInUv (by decide)

/-- Exact predicate asserting that `p` and `q` lie strictly on the same open side of EVERY
splitting plane in a `BspTree` (i.e. inside the same open convex polyhedral cell). -/
@[expose] public def BspSameOpenCell : BspTree → Pt3 → Pt3 → Prop
  | .leaf _, _, _ => True
  | .node pl neg pos, p, q =>
      ((PlaneNegOpen pl p ∧ PlaneNegOpen pl q) ∨ (PlanePosOpen pl p ∧ PlanePosOpen pl q)) ∧
      BspSameOpenCell neg p q ∧ BspSameOpenCell pos p q

private theorem evalPlaneReal_lerp (pl : Plane3D) (p q : Pt3) (t : CReal) :
    evalPlaneReal (rsPt3Lerp p q t) pl =
      (1 - t) * evalPlaneReal p pl + t * evalPlaneReal q pl := by
  unfold evalPlaneReal rsPt3Lerp rsPt3Add rsPt3Scale
  simp only [CReal.mul_add]
  have hd : (1 - t) * CReal.ofRat (pl.d : Rat) + t * CReal.ofRat (pl.d : Rat) =
      CReal.ofRat (pl.d : Rat) := by
    rw [← CReal.add_mul, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
      CReal.add_zero, CReal.one_mul]
  calc CReal.ofRat (pl.a : Rat) * ((1 - t) * p.1) + CReal.ofRat (pl.a : Rat) * (t * q.1) +
        (CReal.ofRat (pl.b : Rat) * ((1 - t) * p.2.1) + CReal.ofRat (pl.b : Rat) * (t * q.2.1)) +
        (CReal.ofRat (pl.c : Rat) * ((1 - t) * p.2.2) + CReal.ofRat (pl.c : Rat) * (t * q.2.2)) +
        CReal.ofRat (pl.d : Rat)
      = CReal.ofRat (pl.a : Rat) * ((1 - t) * p.1) + CReal.ofRat (pl.a : Rat) * (t * q.1) +
        (CReal.ofRat (pl.b : Rat) * ((1 - t) * p.2.1) + CReal.ofRat (pl.b : Rat) * (t * q.2.1)) +
        (CReal.ofRat (pl.c : Rat) * ((1 - t) * p.2.2) + CReal.ofRat (pl.c : Rat) * (t * q.2.2)) +
        ((1 - t) * CReal.ofRat (pl.d : Rat) + t * CReal.ofRat (pl.d : Rat)) := by rw [hd]
    _ = _ := by ac_rfl

private theorem convex_comb_neg {a b t : CReal} (ha : a < 0) (hb : b < 0)
    (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) : (1 - t) * a + t * b < 0 := by
  by_cases htz : t = 0
  · subst htz; rwa [CReal.sub_zero, CReal.one_mul, CReal.zero_mul, CReal.add_zero]
  · have htPos : (0 : CReal) < t := ⟨ht0, fun h => htz h.symm⟩
    have h1 := CReal.mul_le_mul_of_nonneg_left ha.1 (CReal.sub_nonneg_iff.mpr ht1)
    have h2 := at_mul_lt_of_pos_left hb htPos
    rw [CReal.mul_zero] at h1 h2
    have h3 := c_add_le_lt h1 h2; rwa [CReal.add_zero] at h3

private theorem convex_comb_pos {a b t : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b)
    (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) : (0 : CReal) < (1 - t) * a + t * b := by
  by_cases htz : t = 0
  · subst htz; rwa [CReal.sub_zero, CReal.one_mul, CReal.zero_mul, CReal.add_zero]
  · have htPos : (0 : CReal) < t := ⟨ht0, fun h => htz h.symm⟩
    have h1 := CReal.mul_le_mul_of_nonneg_left ha.1 (CReal.sub_nonneg_iff.mpr ht1)
    have h2 := at_mul_lt_of_pos_left hb htPos
    rw [CReal.mul_zero] at h1 h2
    have h3 := c_add_le_lt h1 h2; rwa [CReal.add_zero] at h3

/-- **Open BSP Cell Convexity (`bsp3d_same_cell_segment_avoids_planes`):**
Any two points `p, q` in the same open polyhedral cell of `t : BspTree` are connected by the
straight segment `rsPt3Lerp p q` staying strictly off EVERY splitting plane in `t.planesSet`! -/
public theorem bsp3d_same_cell_segment_avoids_planes :
    ∀ {t : BspTree} {p q : Pt3},
      BspSameOpenCell t p q → PathAvoids3 t.planesSet (rsPt3Lerp p q)
  | .leaf _, _, _, _ => fun _ _ _ h => False.elim h
  | .node pl neg pos, p, q, ⟨hSide, hNeg, hPos⟩ => by
      intro t ht0 ht1 hp
      rcases hp with hOn | hN | hP
      · unfold PlaneZeroSet at hOn
        rw [evalPlaneReal_lerp] at hOn
        rcases hSide with ⟨hnp, hnq⟩ | ⟨hpp, hpq⟩
        · have hlt := convex_comb_neg hnp hnq ht0 ht1
          exact hlt.2 hOn
        · have hgt := convex_comb_pos hpp hpq ht0 ht1
          exact hgt.2 hOn.symm
      · exact bsp3d_same_cell_segment_avoids_planes hNeg t ht0 ht1 hN
      · exact bsp3d_same_cell_segment_avoids_planes hPos t ht0 ht1 hP

/-- Exact open-set invariance inside any open convex BSP cell (`bsp3d_same_cell_inOpenSet_iff`). -/
public theorem bsp3d_same_cell_inOpenSet_iff :
    ∀ {t : BspTree} {p q : Pt3}, BspSameOpenCell t p q → (t.InOpenSet p ↔ t.InOpenSet q)
  | .leaf _, _, _, _ => Iff.rfl
  | .node pl neg pos, p, q, ⟨hSide, hNeg, hPos⟩ => by
      have ihn := bsp3d_same_cell_inOpenSet_iff hNeg
      have ihp := bsp3d_same_cell_inOpenSet_iff hPos
      unfold BspTree.InOpenSet
      rcases hSide with ⟨hnp, hnq⟩ | ⟨hpp, hpq⟩
      · unfold PlaneNegOpen at hnp hnq
        have hnp' : ¬ (0 : CReal) < evalPlaneReal p pl :=
          fun h => hnp.2 (CReal.le_antisymm hnp.1 h.1)
        have hnq' : ¬ (0 : CReal) < evalPlaneReal q pl :=
          fun h => hnq.2 (CReal.le_antisymm hnq.1 h.1)
        exact ⟨fun h => Or.inl ⟨hnq, ihn.mp (h.elim And.right fun hp => absurd hp.1 hnp')⟩,
               fun h => Or.inl ⟨hnp, ihn.mpr (h.elim And.right fun hq => absurd hq.1 hnq')⟩⟩
      · unfold PlanePosOpen at hpp hpq
        have hpp' : ¬ evalPlaneReal p pl < 0 := fun h => hpp.2 (CReal.le_antisymm hpp.1 h.1)
        have hpq' : ¬ evalPlaneReal q pl < 0 := fun h => hpq.2 (CReal.le_antisymm hpq.1 h.1)
        exact ⟨fun h => Or.inr ⟨hpq, ihp.mp (h.elim (fun hn => absurd hn.1 hpp') And.right)⟩,
               fun h => Or.inr ⟨hpp, ihp.mpr (h.elim (fun hn => absurd hn.1 hpq') And.right)⟩⟩

private theorem rs_planeNegOpen_open (pl : Plane3D) {p : Pt3} (hp : PlaneNegOpen pl p) :
    Interior (PlaneNegOpen pl) p := by
  let L : CReal := CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + 1
  have hLpos : (0 : CReal) < L := by
    have hnn : (0 : CReal) ≤
        CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) :=
      (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
    have h := c_add_le_lt hnn cReal_zero_lt_one; rwa [CReal.zero_add] at h
  have hneg : (0 : CReal) < -evalPlaneReal p pl := by
    have h := c_neg_lt_neg hp; rwa [CReal.neg_zero] at h
  let r : CReal := (-evalPlaneReal p pl) / L
  have hr := creal_div_pos hneg hLpos
  refine ⟨r, hr, fun q hq => ?_⟩
  have hlip := evalPlaneReal_lipschitz pl p q hr hq
  have hLr : L * r = -evalPlaneReal p pl := by
    dsimp only [r]; exact bsp_mul_div_cancel hLpos.2.symm
  have hlt1 : evalPlaneReal q pl - evalPlaneReal p pl < -evalPlaneReal p pl := by
    have h2 := hlip.2; dsimp only [L] at hLr; rwa [hLr] at h2
  unfold PlaneNegOpen
  have h2 := c_add_lt_r (evalPlaneReal p pl) hlt1
  rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h2

private theorem rs_planePosOpen_open (pl : Plane3D) {p : Pt3} (hp : PlanePosOpen pl p) :
    Interior (PlanePosOpen pl) p := by
  let L : CReal := CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + 1
  have hLpos : (0 : CReal) < L := by
    have hnn : (0 : CReal) ≤
        CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) :=
      (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
    have h := c_add_le_lt hnn cReal_zero_lt_one; rwa [CReal.zero_add] at h
  have hpos : (0 : CReal) < evalPlaneReal p pl := hp
  let r : CReal := evalPlaneReal p pl / L
  have hr := creal_div_pos hpos hLpos
  refine ⟨r, hr, fun q hq => ?_⟩
  have hlip := evalPlaneReal_lipschitz pl p q hr hq
  have hLr : L * r = evalPlaneReal p pl := by
    dsimp only [r]; exact bsp_mul_div_cancel hLpos.2.symm
  have hlt1 : -evalPlaneReal p pl < evalPlaneReal q pl - evalPlaneReal p pl := by
    have h1 := hlip.1; dsimp only [L] at hLr; rwa [hLr] at h1
  unfold PlanePosOpen
  have h2 := c_add_lt_r (evalPlaneReal p pl) hlt1
  rwa [CReal.neg_add_cancel, CReal.sub_eq_add_neg, CReal.add_assoc,
    CReal.neg_add_cancel, CReal.add_zero] at h2

private theorem rs_planeZeroSet_isClosed3 (pl : Plane3D) : IsClosed3 (PlaneZeroSet pl) := by
  intro p hcl
  apply Classical.byContradiction; intro hne
  rcases CReal.le_total (evalPlaneReal p pl) 0 with hle | hge
  · obtain ⟨r, hr, hb⟩ := rs_planeNegOpen_open pl ⟨hle, hne⟩
    obtain ⟨q, hq, h0⟩ := hcl r hr
    exact (hb q hq).2 h0
  · obtain ⟨r, hr, hb⟩ := rs_planePosOpen_open pl ⟨hge, fun h => hne h.symm⟩
    obtain ⟨q, hq, h0⟩ := hcl r hr
    exact (hb q hq).2 h0.symm

private theorem rs_planeZeroSet_emptyInterior3 {pl : Plane3D} (hNz : pl.NonZero) :
    EmptyInterior3 (PlaneZeroSet pl) := by
  intro p ⟨r, hr, hb⟩
  have hOn : PlaneZeroSet pl p := hb p (at_ball_self hr)
  let N2 : CReal :=
    CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
    CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
    CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat)
  have hN2pos : (0 : CReal) < N2 := planeNormal_normSq_pos hNz
  have hN2p1 : (0 : CReal) < N2 + 1 := by
    have h := c_add_le_lt hN2pos.1 cReal_zero_lt_one; rwa [CReal.zero_add] at h
  have h2N : (0 : CReal) < (2 : CReal) * (N2 + 1) := creal_mul_pos c_two_pos hN2p1
  obtain ⟨eps, hEpsPos, hEps1, hEpsB⟩ :=
    at_exists_min_pos (show (0 : CReal) < 1 from cReal_zero_lt_one)
      (creal_div_pos (creal_mul_pos hr hr) h2N)
  let q := FaceSidePosPt p (planeNormalPt3 pl) eps
  have hqBall : Ball p r q := by
    unfold Ball
    have hdist : distSq p q = eps * eps * N2 := by
      dsimp only [distSq, q, FaceSidePosPt, rsPt3Add, rsPt3Scale, planeNormalPt3, N2]
      have hsub : ∀ x y : CReal, x - (x + eps * y) = -(eps * y) := fun x y => by
        rw [CReal.sub_eq_add_neg, CReal.neg_add, ← CReal.add_assoc,
          CReal.add_neg_cancel, CReal.zero_add]
      rw [hsub, hsub, hsub]
      have hsq : ∀ y : CReal, (-(eps * y)) * (-(eps * y)) = eps * eps * (y * y) := fun y => by
        rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; ac_rfl
      rw [hsq, hsq, hsq, ← CReal.mul_add, ← CReal.mul_add]
    rw [hdist]
    have heSq : eps * eps ≤ eps := by
      have := CReal.mul_le_mul_of_nonneg_left hEps1 hEpsPos.1; rwa [CReal.mul_one] at this
    have h1 := CReal.mul_le_mul_of_nonneg_right heSq hN2pos.1
    have h2 : eps * N2 ≤ eps * (N2 + 1) := by
      have hle : N2 ≤ N2 + 1 := by
        have := CReal.add_le_add_left N2 cReal_zero_lt_one.1; rwa [CReal.add_zero] at this
      exact CReal.mul_le_mul_of_nonneg_left hle hEpsPos.1
    have h3 := CReal.mul_le_mul_of_nonneg_right hEpsB h2N.1
    rw [at_div_mul_cancel h2N.2.symm] at h3
    have hENpos := creal_mul_pos hEpsPos hN2p1
    have hlt : eps * (N2 + 1) < eps * ((2 : CReal) * (N2 + 1)) := by
      have h2e : eps * ((2 : CReal) * (N2 + 1)) = eps * (N2 + 1) + eps * (N2 + 1) := by
        rw [c_two_eq, CReal.add_mul, CReal.one_mul, CReal.mul_add]
      rw [h2e]
      have := c_add_lt_l (eps * (N2 + 1)) hENpos; rwa [CReal.add_zero] at this
    exact c_le_lt (CReal.le_trans h1 h2) (c_lt_le hlt h3)
  have hPos := (planar_face_side_evalPlane_signs hNz hOn hEpsPos).1
  exact hPos.2 (hb q hqBall).symm

private theorem rs_bspPlanesSet_isClosed3 : ∀ (t : BspTree), IsClosed3 t.planesSet
  | .leaf _ => fun p hcl => by
      obtain ⟨_, _, hF⟩ := hcl 1 cReal_zero_lt_one; exact hF
  | .node pl neg pos =>
      isClosed3_union_bsp (rs_planeZeroSet_isClosed3 pl)
        (isClosed3_union_bsp (rs_bspPlanesSet_isClosed3 neg) (rs_bspPlanesSet_isClosed3 pos))

private theorem rs_bspPlanesSet_emptyInterior3 :
    ∀ {t : BspTree}, t.AllNonZero → EmptyInterior3 t.planesSet
  | .leaf _, _ => fun p ⟨_, hr, hb⟩ => hb p (at_ball_self hr)
  | .node pl neg _, ⟨hNz, hN, hP⟩ =>
      emptyInterior3_union_closed_bsp (rs_planeZeroSet_isClosed3 pl)
        (rs_planeZeroSet_emptyInterior3 hNz)
        (emptyInterior3_union_closed_bsp (rs_bspPlanesSet_isClosed3 neg)
          (rs_bspPlanesSet_emptyInterior3 hN) (rs_bspPlanesSet_emptyInterior3 hP))

private theorem rs_bspInOpenSet_open :
    ∀ (t : BspTree) {p : Pt3}, t.InOpenSet p → Interior t.InOpenSet p
  | .leaf _, _, hp => ⟨1, cReal_zero_lt_one, fun _ _ => hp⟩
  | .node pl neg pos, p, hp => by
      rcases hp with ⟨hneg, hN⟩ | ⟨hpos, hP⟩
      · obtain ⟨r1, hr1, hb1⟩ := rs_planeNegOpen_open pl hneg
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_open neg hN
        obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
        exact ⟨r, hr, fun q hq => Or.inl
          ⟨hb1 q (at_ball_mono hr.1 hl1 hq), hb2 q (at_ball_mono hr.1 hl2 hq)⟩⟩
      · obtain ⟨r1, hr1, hb1⟩ := rs_planePosOpen_open pl hpos
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_open pos hP
        obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
        exact ⟨r, hr, fun q hq => Or.inr
          ⟨hb1 q (at_ball_mono hr.1 hl1 hq), hb2 q (at_ball_mono hr.1 hl2 hq)⟩⟩

private theorem rs_bspInOpenSet_neg_open :
    ∀ (t : BspTree) {p : Pt3}, ¬ t.planesSet p → ¬ t.InOpenSet p →
      Interior (fun q => ¬ t.InOpenSet q) p
  | .leaf b, p, _, hnp => ⟨1, cReal_zero_lt_one, fun _ _ => hnp⟩
  | .node pl neg pos, p, hOff, hnp => by
      have hne : evalPlaneReal p pl ≠ 0 := fun h0 => hOff (Or.inl h0)
      have hOffN : ¬ neg.planesSet p := fun h => hOff (Or.inr (Or.inl h))
      have hOffP : ¬ pos.planesSet p := fun h => hOff (Or.inr (Or.inr h))
      rcases CReal.le_total (evalPlaneReal p pl) 0 with hle | hge
      · have hneg : PlaneNegOpen pl p := ⟨hle, hne⟩
        have hnN : ¬ neg.InOpenSet p := fun h => hnp (Or.inl ⟨hneg, h⟩)
        obtain ⟨r1, hr1, hb1⟩ := rs_planeNegOpen_open pl hneg
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_neg_open neg hOffN hnN
        obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
        refine ⟨r, hr, fun q hq hIn => ?_⟩
        have hqn : PlaneNegOpen pl q := hb1 q (at_ball_mono hr.1 hl1 hq)
        rcases hIn with ⟨_, hqN⟩ | ⟨hqP, _⟩
        · exact hb2 q (at_ball_mono hr.1 hl2 hq) hqN
        · exact hqn.2 (CReal.le_antisymm hqn.1 hqP.1)
      · have hpos : PlanePosOpen pl p := ⟨hge, fun h => hne h.symm⟩
        have hnP : ¬ pos.InOpenSet p := fun h => hnp (Or.inr ⟨hpos, h⟩)
        obtain ⟨r1, hr1, hb1⟩ := rs_planePosOpen_open pl hpos
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_neg_open pos hOffP hnP
        obtain ⟨r, hr, hl1, hl2⟩ := at_exists_min_pos hr1 hr2
        refine ⟨r, hr, fun q hq hIn => ?_⟩
        have hqp : PlanePosOpen pl q := hb1 q (at_ball_mono hr.1 hl1 hq)
        rcases hIn with ⟨hqN, _⟩ | ⟨_, hqP⟩
        · exact hqp.2 (CReal.le_antisymm hqp.1 hqN.1)
        · exact hb2 q (at_ball_mono hr.1 hl2 hq) hqP

private theorem rs_bspToSet3_iff_inOpenSet_off_planes (t : BspTree) {p : Pt3}
    (hOff : ¬ t.planesSet p) : t.toSet3 p ↔ t.InOpenSet p := by
  constructor
  · intro hTo
    apply Classical.byContradiction; intro hn
    obtain ⟨r, hr, hb⟩ := rs_bspInOpenSet_neg_open t hOff hn
    obtain ⟨q, hq, hInt⟩ := hTo r hr
    exact hb q hq (at_interior_subset hInt)
  · intro hIn
    exact at_subset_closure (rs_bspInOpenSet_open t hIn)

private theorem rs_bspSameOpenCell_off_planes :
    ∀ {t : BspTree} {p q : Pt3}, BspSameOpenCell t p q → ¬ t.planesSet p ∧ ¬ t.planesSet q
  | .leaf _, _, _, _ => ⟨id, id⟩
  | .node pl neg pos, p, q, ⟨hSide, hNeg, hPos⟩ => by
      have ⟨hnp, hnq⟩ := rs_bspSameOpenCell_off_planes hNeg
      have ⟨hpp, hpq⟩ := rs_bspSameOpenCell_off_planes hPos
      rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => h.elim (fun h0 => h1.2 h0) (fun h => h.elim hnp hpp),
               fun h => h.elim (fun h0 => h2.2 h0) (fun h => h.elim hnq hpq)⟩
      · exact ⟨fun h => h.elim (fun h0 => h1.2 h0.symm) (fun h => h.elim hnp hpp),
               fun h => h.elim (fun h0 => h2.2 h0.symm) (fun h => h.elim hnq hpq)⟩

private theorem rs_bspBoundary_sub_planes (t : BspTree) {p : Pt3} (hOff : ¬ t.planesSet p) :
    ¬ Boundary t.toSet3 p := by
  intro ⟨hclIn, hclOut⟩
  by_cases hIn : t.InOpenSet p
  · obtain ⟨r, hr, hb⟩ := rs_bspInOpenSet_open t hIn
    obtain ⟨q, hq, hnTo⟩ := hclOut r hr
    exact hnTo (at_subset_closure (rs_bspInOpenSet_open t (hb q hq)))
  · obtain ⟨r, hr, hb⟩ := rs_bspInOpenSet_neg_open t hOff hIn
    obtain ⟨q, hq, hTo⟩ := hclIn r hr
    obtain ⟨δ, hδ, hsub⟩ := at_ball_sub_ball hr hq
    obtain ⟨z, hz, hInt⟩ := hTo δ hδ
    exact hb z (hsub z hz) (at_interior_subset hInt)

/-- **Regularized BSP Cell Invariance (`bsp3d_same_cell_toSet3_iff`):**
Any two points `p, q` in the same open polyhedral cell of `t : BspTree` have identical membership
in `t.toSet3 = Regularize t.InOpenSet`! -/
public theorem bsp3d_same_cell_toSet3_iff {t : BspTree} {p q : Pt3}
    (hCell : BspSameOpenCell t p q) : t.toSet3 p ↔ t.toSet3 q := by
  have ⟨hOffP, hOffQ⟩ := rs_bspSameOpenCell_off_planes hCell
  rw [rs_bspToSet3_iff_inOpenSet_off_planes t hOffP,
      rs_bspToSet3_iff_inOpenSet_off_planes t hOffQ]
  exact bsp3d_same_cell_inOpenSet_iff hCell

/-- **Polyhedral `Bsp3D` Cell-Witness Discharge (`bsp3d_face_side_witnesses_discharge_setEq3`):**
For any three polyhedral `BspTree` solids `tA, tB, tC` (`AllNonZero`), if every point off the
combined splitting planes `tA.planesSet ∪ tB.planesSet ∪ tC.planesSet` shares an open BSP cell
with a certified sample in `samples` passing `RaySamplesCertOk op samples`, then BOTH
`RaySamplesCoverSolids` AND exact regularized `SetEq3 tC.toSet3 (RegOp op tA.toSet3 tB.toSet3)`
hold unconditionally over all of `ℝ³`! -/
public theorem bsp3d_face_side_witnesses_discharge_setEq3
    {tA tB tC : BspTree} {op : BoolOp} {samples : List RaySampleModel}
    (hNzA : tA.AllNonZero) (hNzB : tB.AllNonZero) (hNzC : tC.AllNonZero)
    (hRaysOk : RaySamplesCertOk op samples)
    (hCellWits : ∀ p : Pt3, ¬ (tA.planesSet p ∨ tB.planesSet p ∨ tC.planesSet p) →
      ∃ (q : Pt3) (s : RaySampleModel),
        s ∈ samples ∧
        BspSameOpenCell tA p q ∧ BspSameOpenCell tB p q ∧ BspSameOpenCell tC p q ∧
        SampleMatchesPoint tA.toSet3 tB.toSet3 tC.toSet3 q s) :
    RaySamplesCoverSolids tA.toSet3 tB.toSet3 tC.toSet3
      (fun p => tA.planesSet p ∨ tB.planesSet p ∨ tC.planesSet p) samples ∧
    SetEq3 tC.toSet3 (RegOp op tA.toSet3 tB.toSet3) := by
  have hCov : RaySamplesCoverSolids tA.toSet3 tB.toSet3 tC.toSet3
      (fun p => tA.planesSet p ∨ tB.planesSet p ∨ tC.planesSet p) samples := by
    intro p hnP
    obtain ⟨q, s, hsMem, hCA, hCB, hCC, hMatch⟩ := hCellWits p hnP
    exact ⟨s, hsMem,
      hMatch.1.trans (bsp3d_same_cell_toSet3_iff hCA).symm,
      hMatch.2.1.trans (bsp3d_same_cell_toSet3_iff hCB).symm,
      hMatch.2.2.trans (bsp3d_same_cell_toSet3_iff hCC).symm⟩
  refine ⟨hCov, ?_⟩
  have hRegA : IsRegularClosed tA.toSet3 := at_isRegularClosed_regularize _
  have hRegB : IsRegularClosed tB.toSet3 := at_isRegularClosed_regularize _
  have hRegC : IsRegularClosed tC.toSet3 := at_isRegularClosed_regularize _
  have hKc := isClosed3_union_bsp (rs_bspPlanesSet_isClosed3 tA)
    (isClosed3_union_bsp (rs_bspPlanesSet_isClosed3 tB) (rs_bspPlanesSet_isClosed3 tC))
  have hKe := emptyInterior3_union_closed_bsp (rs_bspPlanesSet_isClosed3 tA)
    (rs_bspPlanesSet_emptyInterior3 hNzA)
    (emptyInterior3_union_closed_bsp (rs_bspPlanesSet_isClosed3 tB)
      (rs_bspPlanesSet_emptyInterior3 hNzB) (rs_bspPlanesSet_emptyInterior3 hNzC))
  refine at_dense_agreement_uniqueness hRegC (isRegularClosed_regOp_bsp op tA.toSet3 tB.toSet3)
    hKc hKe fun p hnP => ?_
  have hnA : ¬ Boundary tA.toSet3 p := rs_bspBoundary_sub_planes tA (fun h => hnP (Or.inl h))
  have hnB : ¬ Boundary tB.toSet3 p :=
    rs_bspBoundary_sub_planes tB (fun h => hnP (Or.inr (Or.inl h)))
  obtain ⟨s, hsMem, hsA, hsB, hsC⟩ := hCov p hnP
  have hPar := (hRaysOk.2 s hsMem).2.2.2.2.2.2.2
  exact rs_regOp_of_bit_parity hRegA hRegB hnA hnB hsA hsB hsC hPar

/-! ## 4. End-to-End Corollaries (`strict-std3` Parametric + Direct `MasterSoundness`) -/

/-- **Parametric Dual-Partition Boolean Soundness:**
`strict-std3` (`bad=0`) end-to-end composition of `UvFaceCoverCertOk`, `RaySamplesCertOk`, and
`ComponentsReachFaceSideWitnesses` into exact `SetEq3 S_C (RegOp op S_A S_B)` + UV loop coverage! -/
public theorem dual_partition_setEq3_of_face_side_witnesses
    {bndA bndB S_A S_B S_C : Set3} {op : BoolOp}
    {fmap : List FaceMapEntryModel} {nFacesC : Nat}
    {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 bndA (Boundary S_A)) (hBndB : SetEq3 bndB (Boundary S_B))
    (hBndCSub : ∀ p : Pt3, Boundary S_C p → Boundary S_A p ∨ Boundary S_B p)
    (hUvCover : UvFaceCoverCertOk op fmap nFacesC)
    (hRaysOk : RaySamplesCertOk op samples)
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    RaySamplesCoverSolids S_A S_B S_C (fun p => bndA p ∨ bndB p) samples ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < nFacesC) ∧
    (fmap.filter fun e => e.kept == 1).length = nFacesC ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) := by
  have hCov := face_side_witnesses_discharge_raySamplesCoverSolids hBndA hBndB hBndCSub hReach
  have hEq := setEq3_regOp_of_face_side_witnesses hRegA hRegB hRegC hRaysOk hReach
  have hLoops : ∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hE := hUvCover.2.2.2 j hj
    exact ⟨hE.2.2.2.2.1, hE.2.2.2.2.2.1⟩
  exact ⟨hCov, hEq, hUvCover.2.1, hUvCover.2.2.1, hLoops⟩

/-- **Parametric Disjoint-Boundary Boolean Soundness:**
`strict-std3` (`bad=0`) end-to-end composition of `DisjointSheetMapCertOk`, BVH root separation,
`RaySamplesCertOk`, and `ComponentsReachFaceSideWitnesses` into `SetDisjoint3` + `SetEq3`! -/
public theorem disjoint_boolean_setEq3_of_face_side_witnesses
    {bndA bndB S_A S_B S_C : Set3} {op : BoolOp}
    {nodesA nodesB : List BvhNodeModel}
    {sheetMap : List SheetMapEntryModel} {nSheetsA nSheetsB nSheetsC : Nat}
    {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 bndA (Boundary S_A)) (hBndB : SetEq3 bndB (Boundary S_B))
    (hBndCSub : ∀ p : Pt3, Boundary S_C p → Boundary S_A p ∨ Boundary S_B p)
    (hBvhRootDisj : ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet)
    (hRootEncA : ∀ (ha : 0 < nodesA.length) (p : Pt3), bndA p → (nodesA[0]'ha).pointSet p)
    (hRootEncB : ∀ (hb : 0 < nodesB.length) (p : Pt3), bndB p → (nodesB[0]'hb).pointSet p)
    (hSheetMap : DisjointSheetMapCertOk op sheetMap nSheetsA nSheetsB nSheetsC)
    (hRaysOk : RaySamplesCertOk op samples)
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    RaySamplesCoverSolids S_A S_B S_C (fun p => bndA p ∨ bndB p) samples ∧
    SetDisjoint3 bndA bndB ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < nSheetsC) ∧
    (sheetMap.filter fun e => e.kept == 1).length = nSheetsC := by
  obtain ⟨ha, hb, hDisj0⟩ := hBvhRootDisj
  exact ⟨face_side_witnesses_discharge_raySamplesCoverSolids hBndA hBndB hBndCSub hReach,
    fun p hpA hpB => hDisj0 p (hRootEncA ha p hpA) (hRootEncB hb p hpB),
    setEq3_regOp_of_face_side_witnesses hRegA hRegB hRegC hRaysOk hReach,
    hSheetMap.2.2.2.1, hSheetMap.2.2.2.2.2.1⟩

/-- **End-to-End Dual-Partition Boolean Soundness via Face-Side `±εn` Witnesses
(`brep_full_dual_partition_of_face_side_witnesses`):**
Chains `face_side_witnesses_discharge_raySamplesCoverSolids` directly into
`MasterSoundness.brep_full_dual_partition_cert_sound_set3`! -/
public theorem brep_full_dual_partition_of_face_side_witnesses
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {fmap : List FaceMapEntryModel} {nFacesC : Nat}
    {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    {l3Disj : List L3DisjointCertItem} {l3Coinc : List L3CoincidentCertItem}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hBndCSub : ∀ p : Pt3, Boundary S_C p → Boundary S_A p ∨ Boundary S_B p)
    (hTopoC : ∀ s ∈ B_C.sheets, s.IsWatertight)
    (hUvCover : UvFaceCoverCertOk op fmap nFacesC)
    (hRaysOk : RaySamplesCertOk op samples)
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    WatertightSheets B_C ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < nFacesC) ∧
    (fmap.filter fun e => e.kept == 1).length = nFacesC ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    (∀ item ∈ l3Disj, SetDisjoint3 item.S1 item.S2) ∧
    (∀ item ∈ l3Coinc, SetEq3 (ZeroLocusR3 item.G1) (ZeroLocusR3 item.G2)) :=
  brep_full_dual_partition_cert_sound_set3 hRegA hRegB hRegC hBndA hBndB hTopoC hUvCover hRaysOk
    (face_side_witnesses_discharge_raySamplesCoverSolids hBndA hBndB hBndCSub hReach)

/-- **End-to-End Disjoint-Boundary Boolean Soundness via Face-Side `±εn` Witnesses
(`brep_disjoint_boolean_of_face_side_witnesses`):**
Chains `face_side_witnesses_discharge_raySamplesCoverSolids` directly into
`MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem brep_disjoint_boolean_of_face_side_witnesses
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {nodesA nodesB : List BvhNodeModel}
    {sheetMap : List SheetMapEntryModel} {samples : List RaySampleModel}
    {ext : ExteriorSampleWitness S_A S_B S_C samples}
    {wits : List (FaceSideWitnessPair S_A S_B S_C samples)}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hBndCSub : ∀ p : Pt3, Boundary S_C p → Boundary S_A p ∨ Boundary S_B p)
    (hTopoC : ∀ s ∈ B_C.sheets, s.IsWatertight)
    (hBvhRootDisj : ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet)
    (hRootEncA : ∀ (ha : 0 < nodesA.length) (p : Pt3),
      GeomBoundary B_A p → (nodesA[0]'ha).pointSet p)
    (hRootEncB : ∀ (hb : 0 < nodesB.length) (p : Pt3),
      GeomBoundary B_B p → (nodesB[0]'hb).pointSet p)
    (hSheetMap : DisjointSheetMapCertOk op sheetMap
      B_A.sheets.length B_B.sheets.length B_C.sheets.length)
    (hRaysOk : RaySamplesCertOk op samples)
    (hReach : ComponentsReachFaceSideWitnesses S_A S_B S_C samples ext wits) :
    WatertightSheets B_C ∧
    SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B) ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < B_C.sheets.length) ∧
    (sheetMap.filter fun e => e.kept == 1).length = B_C.sheets.length ∧
    DisjointSheetMapCertOk op sheetMap
      B_A.sheets.length B_B.sheets.length B_C.sheets.length :=
  brep_disjoint_boolean_cert_sound_set3 hRegA hRegB hRegC hBndA hBndB hTopoC
    hBvhRootDisj hRootEncA hRootEncB hSheetMap hRaysOk
    (face_side_witnesses_discharge_raySamplesCoverSolids hBndA hBndB hBndCSub hReach)

/-! ## 5. `100%` `<= std3` Compile-Time Axiom Guards (Every Public Declaration) -/

#assert_std3 rsPt3Add
#assert_std3 rsPt3Sub
#assert_std3 rsPt3Scale
#assert_std3 rsPt3Lerp
#assert_std3 ContinuousPath3
#assert_std3 PathAvoids3
#assert_std3 PathConnectedIn3
#assert_std3 PLPathAvoids3
#assert_std3 rsPt3Lerp_zero
#assert_std3 rsPt3Lerp_one
#assert_std3 continuousPath3_lerp
#assert_std3 continuousPath3_avoids_boundary_invariant
#assert_std3 seg_avoids_boundary_invariant
#assert_std3 plPath3_avoids_boundary_invariant
#assert_std3 pathConnectedIn3_refl
#assert_std3 pathConnectedIn3_symm
#assert_std3 pathConnectedIn3_trans
#assert_std3 UnionBoundary3
#assert_std3 pathConnectedIn3_avoids_union_invariant
#assert_std3 FaceSidePosPt
#assert_std3 FaceSideNegPt
#assert_std3 SampleMatchesPoint
#assert_std3 FaceSideStrictTransition
#assert_std3 faceSideStrictTransition_crosses_boundary
#assert_std3 ComponentsReachFaceSideWitnesses
#assert_std3 face_side_witnesses_discharge_raySamplesCoverSolids_union
#assert_std3 face_side_witnesses_discharge_raySamplesCoverSolids
#assert_std3 setEq3_regOp_of_face_side_witnesses
#assert_std3 planarChartPt3
#assert_std3 planeNormalPt3
#assert_std3 planeNormal_normSq_pos
#assert_std3 planar_face_side_evalPlane_signs
#assert_std3 planar_pointInFace_interior_witness_sides
#assert_std3 BspSameOpenCell
#assert_std3 bsp3d_same_cell_segment_avoids_planes
#assert_std3 bsp3d_same_cell_inOpenSet_iff
#assert_std3 bsp3d_same_cell_toSet3_iff
#assert_std3 bsp3d_face_side_witnesses_discharge_setEq3
#assert_std3 dual_partition_setEq3_of_face_side_witnesses
#assert_std3 disjoint_boolean_setEq3_of_face_side_witnesses
#assert_std3 brep_full_dual_partition_of_face_side_witnesses
#assert_std3 brep_disjoint_boolean_of_face_side_witnesses

end LeanQbe.T.Examples.BRep.Proofs
