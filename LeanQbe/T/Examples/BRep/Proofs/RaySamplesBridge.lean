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
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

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

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `CReal.pow`) -/

private noncomputable def rsCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * rsCRealPowNC x n

private noncomputable def rsCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => rsCRealPowNC x n
  | .negSucc n => (rsCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨rsCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨rsCRealZPowNC⟩

private theorem rs_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem rs_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha
      rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h1 := CReal.mul_inv_cancel hne
    have h2 := congrArg (a * ·) h1
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2

private theorem rs_zpow_neg (a : CReal) (n : Int) :
    rsCRealZPowNC a (-n) = (rsCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact rs_inv_one.symm | succ _ => rfl
  | negSucc j => exact (rs_inv_inv (rsCRealPowNC a (j + 1))).symm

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
  pow_succ a n := CReal.mul_comm a (rsCRealPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (rsCRealPowNC a n)
  zpow_neg := rs_zpow_neg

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

private theorem rs_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem rs_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact rs_mul_lt_of_pos_left h hc

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one
  mul_lt_mul_of_pos_left := rs_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := rs_mul_lt_of_pos_right

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem rs_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := rs_mul_lt_of_pos_right ha hb; grind

private theorem rs_half_pos {r : CReal} (hr : (0 : CReal) < r) : (0 : CReal) < r / (2 : CReal) := by
  grind

private theorem rs_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ :=
  (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb

private theorem rs_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact rs_mul_pos ha (rs_inv_pos hb)

private theorem rs_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
    CReal.mul_inv_cancel hb, CReal.mul_one]

private theorem rs_mul_div_cancel {a b : CReal} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [CReal.mul_comm, rs_div_mul_cancel hb]

private theorem rs_ofRat_inv (q : Rat) : CReal.ofRat q⁻¹ = (CReal.ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq; rw [Rat.inv_zero, CReal.ofRat_zero, CReal.inv_zero]
  · have hne : CReal.ofRat q ≠ 0 := fun h => hq (CReal.ofRat_inj.mp h)
    have hmul : CReal.ofRat q * CReal.ofRat q⁻¹ = 1 := by
      rw [← CReal.ofRat_mul, Rat.mul_inv_cancel q hq]; rfl
    have h2 : CReal.ofRat q * (CReal.ofRat q⁻¹ - (CReal.ofRat q)⁻¹) = 0 := by
      rw [CReal.mul_sub, hmul, CReal.mul_inv_cancel hne, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp h2 with h0 | hsub
    · exact absurd h0 hne
    · exact CReal.sub_eq_zero_iff.mp hsub

private theorem rs_ofRat_div (p q : Rat) :
    CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  rw [Rat.div_def, CReal.ofRat_mul, rs_ofRat_inv, CReal.div_eq_mul_inv]

private theorem rs_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl a, h⟩
  · exact ⟨b, hb, h, CReal.le_refl b⟩

private theorem rs_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have := CReal.sq_nonneg (p.1 - q.1)
  have := CReal.sq_nonneg (p.2.1 - q.2.1)
  have := CReal.sq_nonneg (p.2.2 - q.2.2)
  grind

private theorem rs_distSq_self (p : Pt3) : distSq p p = 0 := by unfold distSq; grind

private theorem rs_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball; rw [rs_distSq_self]; exact rs_mul_pos hr hr

private theorem rs_ball_mono {p q : Pt3} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at h ⊢
  have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle))
  grind

private theorem rs_ball_triangle_half {p q z : Pt3} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball distSq at hpq hqz ⊢
  have := CReal.sq_nonneg ((p.1 - q.1) - (q.1 - z.1))
  have := CReal.sq_nonneg ((p.2.1 - q.2.1) - (q.2.1 - z.2.1))
  have := CReal.sq_nonneg ((p.2.2 - q.2.2) - (q.2.2 - z.2.2))
  grind

private theorem rs_ball_sub_ball {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ z : Pt3, Ball q δ z → Ball p r z := by
  unfold Ball at hq ⊢
  by_cases hd0 : distSq p q = 0
  · have hpq : p = q := by
      unfold distSq at hd0
      have := CReal.sq_nonneg (p.1 - q.1)
      have := CReal.sq_nonneg (p.2.1 - q.2.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2)
      have sq0 : ∀ x : CReal, x * x = 0 → x = 0 := fun x hx =>
        (CReal.mul_eq_zero_iff.mp hx).elim id id
      have h1 := sq0 (p.1 - q.1) (by grind)
      have h2 := sq0 (p.2.1 - q.2.1) (by grind)
      have h3 := sq0 (p.2.2 - q.2.2) (by grind)
      rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
      simp only at h1 h2 h3
      rw [show px = qx by grind, show py = qy by grind, show pz = qz by grind]
    subst hpq; exact ⟨r, hr, fun _ hz => hz⟩
  · have hdpos : (0 : CReal) < distSq p q := ⟨rs_distSq_nonneg p q, fun h => hd0 h.symm⟩
    let d := distSq p q; let gap := r * r - d
    have hgap : (0 : CReal) < gap := by dsimp only [gap, d]; grind
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := rs_mul_pos (by grind) hdpos
    have hlam : (0 : CReal) < lam := rs_div_pos hgap h2d
    let c2 := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 := by
      have := rs_div_pos cReal_zero_lt_one hlam; dsimp [c2]; grind
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := rs_div_pos (rs_half_pos hgap) hc2
    obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
      · exact ⟨1, cReal_zero_lt_one, by rwa [CReal.one_mul]⟩
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have hwt : ∀ a b : CReal,
        (a + b) * (a + b) ≤ (1 + lam) * (a * a) + c2 * (b * b) := fun a b => by
      have hinv := rs_inv_pos hlam
      have hnn := CReal.mul_nonneg (CReal.sq_nonneg (lam * a - b)) hinv.1
      have hcan : lam * lam⁻¹ = 1 := CReal.mul_inv_cancel hlam.2.symm
      dsimp only [c2]; rw [CReal.div_eq_mul_inv, CReal.one_mul]
      have hid : (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b) =
          (lam * a - b) * (lam * a - b) * lam⁻¹ := by
        calc
          (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b)
              = (lam * lam⁻¹) * (lam * (a * a)) - (2 : CReal) * (lam * lam⁻¹) * (a * b) +
                (b * b) * lam⁻¹ := by rw [hcan]; grind
          _ = (lam * a - b) * (lam * a - b) * lam⁻¹ := by grind
      grind
    have htri : distSq p z ≤ (1 + lam) * d + c2 * distSq q z := by
      dsimp only [d]; unfold distSq
      have hx := hwt (p.1 - q.1) (q.1 - z.1)
      have hy := hwt (p.2.1 - q.2.1) (q.2.1 - z.2.1)
      have hz' := hwt (p.2.2 - q.2.2) (q.2.2 - z.2.2)
      have h1 : p.1 - z.1 = (p.1 - q.1) + (q.1 - z.1) := by grind
      have h2 : p.2.1 - z.2.1 = (p.2.1 - q.2.1) + (q.2.1 - z.2.1) := by grind
      have h3 : p.2.2 - z.2.2 = (p.2.2 - q.2.2) + (q.2.2 - z.2.2) := by grind
      rw [h1, h2, h3]; grind
    have hlam_d : lam * d = gap / (2 : CReal) := by
      have hcan := rs_div_mul_cancel (a := gap) h2d.2.symm
      dsimp only [lam] at hcan ⊢; grind
    have hqlt : distSq q z < K := by grind
    have hmul : c2 * distSq q z < c2 * K := rs_mul_lt_of_pos_left hqlt hc2
    have hc2K : c2 * K = gap / (2 : CReal) := by
      dsimp only [K]; exact rs_mul_div_cancel hc2.2.symm
    rw [hc2K] at hmul
    dsimp only [gap] at hlam_d hmul ⊢
    grind

private theorem rs_interior_subset {S : Set3} {p : Pt3} (h : Interior S p) : S p := by
  obtain ⟨r, hr, hsub⟩ := h; exact hsub p (rs_ball_self hr)

private theorem rs_subset_closure {S : Set3} {p : Pt3} (h : S p) : Closure S p :=
  fun _ hr => ⟨p, rs_ball_self hr, h⟩

private theorem rs_interior_mono {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Interior S p) : Interior T p := by
  obtain ⟨r, hr, hb⟩ := h; exact ⟨r, hr, fun q hq => hsub q (hb q hq)⟩

private theorem rs_closure_mono {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Closure S p) : Closure T p := by
  intro r hr; obtain ⟨q, hq, hSq⟩ := h r hr; exact ⟨q, hq, hsub q hSq⟩

private theorem rs_isClosed3_closure (S : Set3) : IsClosed3 (Closure S) := by
  intro p hp r hr
  have hr2 := rs_half_pos hr
  obtain ⟨q, hq, hCq⟩ := hp (r / (2 : CReal)) hr2
  obtain ⟨z, hz, hSz⟩ := hCq (r / (2 : CReal)) hr2
  exact ⟨z, rs_ball_triangle_half hr hq hz, hSz⟩

private theorem rs_isClosed3_of_isRegularClosed {S : Set3} (hS : IsRegularClosed S) :
    IsClosed3 S := fun p hp =>
  (hS p).mpr (rs_isClosed3_closure (Interior S) p
    (rs_closure_mono (fun q hq => (hS q).mp hq) hp))

private theorem rs_not_closure_iff {K : Set3} {p : Pt3} :
    ¬ Closure K p ↔ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → ¬ K q := by
  constructor
  · intro hnc
    apply Classical.byContradiction; intro hno; apply hnc; intro r hr
    apply Classical.byContradiction; intro hnone; apply hno
    exact ⟨r, hr, fun q hq hKq => hnone ⟨q, hq, hKq⟩⟩
  · rintro ⟨r, hr, hout⟩ hc
    obtain ⟨q, hq, hKq⟩ := hc r hr; exact hout q hq hKq

private theorem rs_isClosed3_union {S T : Set3} (hS : IsClosed3 S) (hT : IsClosed3 T) :
    IsClosed3 (fun p => S p ∨ T p) := by
  intro p hcl
  apply Classical.byContradiction; intro hn
  obtain ⟨r1, hr1, h1⟩ := rs_not_closure_iff.mp (fun h => hn (Or.inl (hS p h)))
  obtain ⟨r2, hr2, h2⟩ := rs_not_closure_iff.mp (fun h => hn (Or.inr (hT p h)))
  obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
  obtain ⟨q, hq, hSTq⟩ := hcl r hr
  rcases hSTq with hSq | hTq
  · exact h1 q (rs_ball_mono hr.1 hl1 hq) hSq
  · exact h2 q (rs_ball_mono hr.1 hl2 hq) hTq

private theorem rs_isClosed3_boundary (S : Set3) : IsClosed3 (Boundary S) := fun p hcl =>
  ⟨rs_isClosed3_closure S p (rs_closure_mono (fun _ h => h.1) hcl),
   rs_isClosed3_closure (fun q => ¬ S q) p (rs_closure_mono (fun _ h => h.2) hcl)⟩

private theorem rs_emptyInterior3_boundary_of_isClosed3 {S : Set3} (hS : IsClosed3 S) :
    EmptyInterior3 (Boundary S) := by
  intro p ⟨r, hr, hball⟩
  have hBp := hball p (rs_ball_self hr)
  obtain ⟨q, hq, hnSq⟩ := hBp.2 r hr
  exact hnSq (hS q (hball q hq).1)

private theorem rs_emptyInterior3_union_closed {K1 K2 : Set3}
    (hK1c : IsClosed3 K1) (hK1e : EmptyInterior3 K1) (hK2e : EmptyInterior3 K2) :
    EmptyInterior3 (fun p => K1 p ∨ K2 p) := by
  intro p ⟨r, hr, hball⟩
  have hex : ∃ q : Pt3, Ball p r q ∧ ¬ K1 q := by
    apply Classical.byContradiction; intro hall; apply hK1e p
    exact ⟨r, hr, fun q hq => Classical.byContradiction fun hn => hall ⟨q, hq, hn⟩⟩
  obtain ⟨q, hq, hnK1q⟩ := hex
  obtain ⟨δ1, hδ1, hout1⟩ := rs_not_closure_iff.mp (fun hcl => hnK1q (hK1c q hcl))
  obtain ⟨δ2, hδ2, hsub2⟩ := rs_ball_sub_ball hr hq
  obtain ⟨δ, hδ, hl1, hl2⟩ := rs_min_pos hδ1 hδ2
  apply hK2e q
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h12 := hball w (hsub2 w (rs_ball_mono hδ.1 hl2 hw))
  have hn1 := hout1 w (rs_ball_mono hδ.1 hl1 hw)
  exact h12.elim (fun hk1 => absurd hk1 hn1) id

private theorem rs_dense_agreement_imp {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKc : IsClosed3 K) (hKe : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → S p → T p) :
    ∀ p : Pt3, S p → T p := by
  intro p hSp
  have hClIntS := (hS p).mp hSp
  apply (hT p).mpr
  intro r hr
  have hr2 := rs_half_pos hr
  obtain ⟨q, hpq, ⟨r1, hr1, hBallS⟩⟩ := hClIntS (r / (2 : CReal)) hr2
  obtain ⟨ρ, hρ, hρ2, hρ1⟩ := rs_min_pos hr2 hr1
  have hex : ∃ z : Pt3, Ball q ρ z ∧ ¬ K z := by
    apply Classical.byContradiction; intro hall; apply hKe q
    exact ⟨ρ, hρ, fun z hz => Classical.byContradiction fun hn => hall ⟨z, hz, hn⟩⟩
  obtain ⟨z, hqz, hnKz⟩ := hex
  have hpz := rs_ball_triangle_half hr hpq (rs_ball_mono hρ.1 hρ2 hqz)
  obtain ⟨δ1, hδ1, hsub1⟩ := rs_ball_sub_ball hρ hqz
  obtain ⟨δ2, hδ2, hout2⟩ := rs_not_closure_iff.mp (fun hcl => hnKz (hKc z hcl))
  obtain ⟨δ, hδ, hl1, hl2⟩ := rs_min_pos hδ1 hδ2
  refine ⟨z, hpz, ⟨δ, hδ, fun w hzw => ?_⟩⟩
  exact hAgree w (hout2 w (rs_ball_mono hδ.1 hl2 hzw))
    (hBallS w (rs_ball_mono hρ.1 hρ1 (hsub1 w (rs_ball_mono hδ.1 hl1 hzw))))

private theorem rs_dense_agreement_uniqueness {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKc : IsClosed3 K) (hKe : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → (S p ↔ T p)) :
    SetEq3 S T := fun p =>
  ⟨rs_dense_agreement_imp hS hT hKc hKe (fun q hq h => (hAgree q hq).mp h) p,
   rs_dense_agreement_imp hT hS hKc hKe (fun q hq h => (hAgree q hq).mpr h) p⟩

private theorem rs_interior_open {U : Set3} {p : Pt3} (h : Interior U p) :
    Interior (Interior U) p := by
  obtain ⟨r, hr, hb⟩ := h
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := rs_ball_sub_ball hr hq
  exact ⟨δ, hδ, fun z hz => hb z (hsub z hz)⟩

private theorem rs_isRegularClosed_regularize (U : Set3) : IsRegularClosed (Regularize U) := by
  intro p
  constructor
  · intro hp
    exact rs_closure_mono
      (fun q hq => rs_interior_mono (fun z hz => rs_subset_closure hz) (rs_interior_open hq)) hp
  · intro hp
    exact rs_isClosed3_closure (Interior U) p
      (rs_closure_mono (fun q hq => rs_interior_subset hq) hp)

private theorem rs_isRegularClosed_regOp (op : BoolOp) (S_A S_B : Set3) :
    IsRegularClosed (RegOp op S_A S_B) := by
  cases op <;> exact rs_isRegularClosed_regularize _

private theorem rs_mem_iff_interior_off_boundary {S : Set3} {p : Pt3} (hnb : ¬ Boundary S p) :
    S p ↔ Interior S p := by
  constructor
  · intro hSp
    obtain ⟨r, hr, hb⟩ := rs_not_closure_iff.mp (fun h => hnb ⟨rs_subset_closure hSp, h⟩)
    exact ⟨r, hr, fun q hq => Classical.byContradiction (hb q hq)⟩
  · exact rs_interior_subset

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
      exact rs_isClosed3_union hAc hBc p (rs_closure_mono (fun _ h => rs_interior_subset h) hp)
    · rintro (hAp | hBp)
      · exact rs_subset_closure (rs_interior_mono (fun _ h => Or.inl h)
          ((rs_mem_iff_interior_off_boundary hnA).mp hAp))
      · exact rs_subset_closure (rs_interior_mono (fun _ h => Or.inr h)
          ((rs_mem_iff_interior_off_boundary hnB).mp hBp))
  | inter =>
    constructor
    · intro hp
      exact ⟨hAc p (rs_closure_mono (fun _ h => (rs_interior_subset h).1) hp),
        hBc p (rs_closure_mono (fun _ h => (rs_interior_subset h).2) hp)⟩
    · rintro ⟨hAp, hBp⟩
      obtain ⟨r1, hr1, hb1⟩ := (rs_mem_iff_interior_off_boundary hnA).mp hAp
      obtain ⟨r2, hr2, hb2⟩ := (rs_mem_iff_interior_off_boundary hnB).mp hBp
      obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
      exact rs_subset_closure ⟨r, hr, fun q hq =>
        ⟨hb1 q (rs_ball_mono hr.1 hl1 hq), hb2 q (rs_ball_mono hr.1 hl2 hq)⟩⟩
  | diff =>
    constructor
    · intro hp
      refine ⟨hAc p (rs_closure_mono (fun _ h => (rs_interior_subset h).1) hp), fun hBp => ?_⟩
      obtain ⟨r, hr, hbB⟩ := (rs_mem_iff_interior_off_boundary hnB).mp hBp
      obtain ⟨q, hq, hInt⟩ := hp r hr
      exact (rs_interior_subset hInt).2 (hbB q hq)
    · rintro ⟨hAp, hnBp⟩
      obtain ⟨r1, hr1, hb1⟩ := (rs_mem_iff_interior_off_boundary hnA).mp hAp
      obtain ⟨r2, hr2, hb2⟩ := rs_not_closure_iff.mp (fun hcl => hnBp (hBc p hcl))
      obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
      exact rs_subset_closure ⟨r, hr, fun q hq =>
        ⟨hb1 q (rs_ball_mono hr.1 hl1 hq), hb2 q (rs_ball_mono hr.1 hl2 hq)⟩⟩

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

private theorem rs_twoPowInv_pos (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem rs_rat_abs_le_iff {a b : Rat} : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold Rat.abs; split <;> grind

private theorem rs_twoPowInv_nonneg (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (rs_twoPowInv_pos n)

private theorem rs_twoPowInv_zero : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]

private theorem rs_twoPowInv_succ (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ]; grind

private theorem rs_nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.pow_succ]; omega

private theorem rs_exists_twoPowInv_creal_lt {ε : CReal} (hε : (0 : CReal) < ε) :
    ∃ k : Nat, CReal.ofRat (twoPowInv k) < ε := by
  obtain ⟨N, hN⟩ := cReal_archimedean ((1 : CReal) / ε)
  refine ⟨N, ?_⟩
  have hltPow : (N : Rat) < (2 : Rat) ^ N := by
    simpa [Rat.natCast_pow] using Rat.natCast_lt_natCast.mpr (rs_nat_lt_two_pow N)
  have h2Pos : (0 : CReal) < CReal.ofRat ((2 : Rat) ^ N) :=
    cReal_ofRat_lt_iff.mpr (Rat.pow_pos (by decide))
  have h2 : (1 : CReal) < CReal.ofRat ((2 : Rat) ^ N) * ε := by
    have hlt : (1 : CReal) / ε < CReal.ofRat ((2 : Rat) ^ N) :=
      ⟨CReal.le_trans hN.1 (cReal_ofRat_lt_iff.mpr hltPow).1, fun heq =>
        (cReal_ofRat_lt_iff.mpr hltPow).2 (CReal.le_antisymm
          (cReal_ofRat_lt_iff.mpr hltPow).1 (heq ▸ hN.1))⟩
    have hm := rs_mul_lt_of_pos_right hlt hε
    rwa [rs_div_mul_cancel hε.2.symm] at hm
  have hm := rs_mul_lt_of_pos_left h2 (rs_inv_pos h2Pos)
  rw [← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat _), CReal.mul_inv_cancel h2Pos.2.symm,
    CReal.one_mul, CReal.mul_one] at hm
  unfold twoPowInv; rwa [rs_ofRat_div, CReal.ofRat_one, CReal.div_eq_mul_inv, CReal.one_mul]

private noncomputable def rsBisectStep (P : CReal → Prop) (iv : Rat × Rat) : Rat × Rat :=
  let m := (iv.1 + iv.2) / 2
  open Classical in if P (CReal.ofRat m) then (m, iv.2) else (iv.1, m)

private noncomputable def rsBisectIter (P : CReal → Prop) : Nat → Rat × Rat
  | 0 => (0, 1)
  | n + 1 => rsBisectStep P (rsBisectIter P n)

private theorem rsBisectIter_width (P : CReal → Prop) (n : Nat) :
    (rsBisectIter P n).2 - (rsBisectIter P n).1 = twoPowInv n := by
  induction n with
  | zero => simp [rsBisectIter, rs_twoPowInv_zero]; grind
  | succ k ih =>
    simp only [rsBisectIter, rsBisectStep]; split
    · have : (rsBisectIter P k).2 - ((rsBisectIter P k).1 + (rsBisectIter P k).2) / 2 =
          ((rsBisectIter P k).2 - (rsBisectIter P k).1) / 2 := by grind
      rw [this, ih, rs_twoPowInv_succ]
    · have : ((rsBisectIter P k).1 + (rsBisectIter P k).2) / 2 - (rsBisectIter P k).1 =
          ((rsBisectIter P k).2 - (rsBisectIter P k).1) / 2 := by grind
      rw [this, ih, rs_twoPowInv_succ]

private theorem rsBisectIter_inv (P : CReal → Prop) (h0 : P 0) (h1 : ¬ P 1) (n : Nat) :
    (0 : Rat) ≤ (rsBisectIter P n).1 ∧ (rsBisectIter P n).1 ≤ (rsBisectIter P n).2 ∧
    (rsBisectIter P n).2 ≤ 1 ∧ P (CReal.ofRat (rsBisectIter P n).1) ∧
    ¬ P (CReal.ofRat (rsBisectIter P n).2) := by
  induction n with
  | zero => simp only [rsBisectIter]; exact ⟨by decide, by decide, by decide, h0, h1⟩
  | succ k ih =>
    simp only [rsBisectIter, rsBisectStep]; split
    · next h => exact ⟨by grind, by grind, ih.2.2.1, h, ih.2.2.2.2⟩
    · next h => exact ⟨ih.1, by grind, by grind, ih.2.2.2.1, h⟩

private theorem rsBisectIter_nested (P : CReal → Prop) {m n : Nat} (hmn : m ≤ n) :
    (rsBisectIter P m).1 ≤ (rsBisectIter P n).1 ∧
    (rsBisectIter P n).2 ≤ (rsBisectIter P m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k _ ih =>
    have hw : (0 : Rat) ≤ (rsBisectIter P k).2 - (rsBisectIter P k).1 := by
      rw [rsBisectIter_width]; exact rs_twoPowInv_nonneg k
    simp only [rsBisectIter, rsBisectStep]; split
    · exact ⟨by grind, ih.2⟩
    · exact ⟨ih.1, by grind⟩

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
        have := rsBisectIter_nested P hij
        have := rsBisectIter_inv P h0 h1 j
        have := rsBisectIter_width P i
        have := rs_twoPowInv_nonneg j
        rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (by grind)]; grind
      cases Nat.le_total m n with
      | inl h => exact hpair m n h
      | inr h => rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h }
  let tStar : CReal := Quotient.mk RegSeq.setoid seq
  have hbounds : ∀ k : Nat, CReal.ofRat (rsBisectIter P k).1 ≤ tStar ∧
      tStar ≤ CReal.ofRat (rsBisectIter P k).2 := fun k => by
    let lo := (rsBisectIter P k).1; let hi := (rsBisectIter P k).2
    have hinvk := rsBisectIter_inv P h0 h1 k
    let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, by grind⟩
    have hball : CReal.inBall tStar bk := CReal.inBall_of_approx seq bk fun n => by
      dsimp only [bk, seq]
      have := rs_twoPowInv_nonneg n
      cases Nat.le_total k n with
      | inl hle =>
        have := rsBisectIter_nested P hle
        have := rsBisectIter_inv P h0 h1 n
        rw [rs_rat_abs_le_iff]; grind
      | inr hle =>
        have := rsBisectIter_nested P hle
        have := rsBisectIter_inv P h0 h1 n
        have := rsBisectIter_width P n
        rw [rs_rat_abs_le_iff]; grind
    have hb1 := hball.1; have hb2 := hball.2
    rw [show bk.mid - bk.rad = lo by dsimp [bk]; grind] at hb1
    rw [show bk.mid + bk.rad = hi by dsimp [bk]; grind] at hb2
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
  simp only [Prod.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

public theorem rsPt3Lerp_one (p q : Pt3) : rsPt3Lerp p q 1 = q := by
  unfold rsPt3Lerp rsPt3Add rsPt3Scale
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only [Prod.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

/-- Every straight segment `rsPt3Lerp p q` is continuous on `[0, 1]`. -/
public theorem continuousPath3_lerp (p q : Pt3) : ContinuousPath3 (rsPt3Lerp p q) := by
  intro t _ _ r hr
  let D : CReal := distSq p q + 1
  have hDpos : (0 : CReal) < D := by
    have := rs_distSq_nonneg p q; dsimp only [D]; grind
  have h2D : (0 : CReal) < (2 : CReal) * D := rs_mul_pos (by grind : (0 : CReal) < 2) hDpos
  obtain ⟨δ, hδpos, hδ1, hδB⟩ :=
    rs_min_pos (show (0 : CReal) < 1 from cReal_zero_lt_one) (rs_div_pos (rs_mul_pos hr hr) h2D)
  refine ⟨δ, hδpos, fun s _ _ hlo hhi => ?_⟩
  unfold Ball
  have hdist : distSq (rsPt3Lerp p q t) (rsPt3Lerp p q s) =
      (s - t) * (s - t) * distSq p q := by
    unfold distSq rsPt3Lerp rsPt3Add rsPt3Scale; simp only; grind
  rw [hdist]
  have hstSq : (s - t) * (s - t) ≤ δ * δ := by
    have hnn := CReal.mul_nonneg (show (0 : CReal) ≤ δ - (s - t) by grind)
      (show (0 : CReal) ≤ δ + (s - t) by grind)
    grind
  have hδSq : δ * δ ≤ δ := by
    have hm := CReal.mul_le_mul_of_nonneg_left hδ1 hδpos.1
    rwa [CReal.mul_one] at hm
  have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans hstSq hδSq) (rs_distSq_nonneg p q)
  have h2 : δ * distSq p q ≤ δ * D := by dsimp only [D]; grind
  have h3 := CReal.mul_le_mul_of_nonneg_right hδB h2D.1
  rw [rs_div_mul_cancel h2D.2.symm] at h3
  have hδDpos : (0 : CReal) < δ * D := rs_mul_pos hδpos hDpos
  grind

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
      exact ⟨γ (CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).1),
        hδBall _ h0Lo (by grind) (by grind) (by grind), hPLo⟩
    · obtain ⟨δ, hδpos, hδBall⟩ := hCont tStar ht0 ht1 r hr
      obtain ⟨k, hk⟩ := rs_exists_twoPowInv_creal_lt hδpos
      obtain ⟨hLoLe, hLeHi, h0Lo, hHi1, _, hnPHi⟩ := hCut k
      have hw := congrArg CReal.ofRat (rsBisectIter_width (fun t => P (γ t)) k)
      rw [CReal.ofRat_sub] at hw
      exact ⟨γ (CReal.ofRat (rsBisectIter (fun t => P (γ t)) k).2),
        hδBall _ (by grind) hHi1 (by grind) (by grind), hnPHi⟩
  constructor
  · exact hdir S hAvoid
  · intro hS1
    apply Classical.byContradiction
    intro hnS0
    have hAvNeg : PathAvoids3 (Boundary (fun p => ¬ S p)) γ := by
      intro t ht0 ht1 ⟨h1, h2⟩
      apply hAvoid t ht0 ht1
      refine ⟨rs_closure_mono (fun q hq => Classical.byContradiction hq) h2, h1⟩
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
  refine ⟨fun _ => p, fun _ _ _ r hr => ⟨1, cReal_zero_lt_one, fun _ _ _ _ _ => rs_ball_self hr⟩,
    rfl, rfl, fun _ _ _ => hp⟩

/-- `PathConnectedIn3 U` is symmetric. -/
public theorem pathConnectedIn3_symm {U : Set3} {p q : Pt3} (h : PathConnectedIn3 U p q) :
    PathConnectedIn3 U q p := by
  obtain ⟨γ, hCont, h0, h1, hIn⟩ := h
  refine ⟨fun t => γ (1 - t), ?_, by simpa [CReal.sub_zero] using h1,
    by simpa [CReal.sub_self] using h0, fun t ht0 ht1 => hIn (1 - t) (by grind) (by grind)⟩
  intro t ht0 ht1 r hr
  obtain ⟨δ, hδ, hBall⟩ := hCont (1 - t) (by grind) (by grind) r hr
  exact ⟨δ, hδ, fun s hs0 hs1 hlo hhi =>
    hBall (1 - s) (by grind) (by grind) (by grind) (by grind)⟩

/-- `PathConnectedIn3 U` is transitive via piecewise concatenation on `[0, 1/2] ∪ [1/2, 1]`. -/
public theorem pathConnectedIn3_trans {U : Set3} {p q z : Pt3}
    (h1 : PathConnectedIn3 U p q) (h2 : PathConnectedIn3 U q z) :
    PathConnectedIn3 U p z := by
  obtain ⟨γ1, hc1, h10, h11, hu1⟩ := h1
  obtain ⟨γ2, hc2, h20, h21, hu2⟩ := h2
  let half : CReal := (1 : CReal) / (2 : CReal)
  let γ : CReal → Pt3 := fun t =>
    open Classical in if t ≤ half then γ1 ((2 : CReal) * t) else γ2 ((2 : CReal) * t - 1)
  have hγ0 : γ 0 = p := by
    dsimp only [γ, half]
    have hle : (0 : CReal) ≤ (1 : CReal) / (2 : CReal) := by grind
    simp only [hle, ↓reduceIte, CReal.mul_zero]; exact h10
  have hγ1 : γ 1 = z := by
    dsimp only [γ, half]
    have hnle : ¬ (1 : CReal) ≤ (1 : CReal) / (2 : CReal) := by grind
    simp only [hnle, ↓reduceIte]
    have h21' : (2 : CReal) * 1 - 1 = 1 := by grind
    rw [h21']; exact h21
  have hγHalf : γ half = q := by
    dsimp only [γ, half]
    simp only [CReal.le_refl, ↓reduceIte]
    have h2h : (2 : CReal) * ((1 : CReal) / (2 : CReal)) = 1 := by grind
    rw [h2h]; exact h11
  refine ⟨γ, ?_, hγ0, hγ1, fun t ht0 ht1 => ?_⟩
  · intro t ht0 ht1 r hr
    rcases CReal.le_total t half with hle | hge
    · by_cases heq : t = half
      · subst heq
        obtain ⟨δ1, hδ1, hb1⟩ := hc1 1 cReal_zero_lt_one.1 (CReal.le_refl 1) r hr
        obtain ⟨δ2, hδ2, hb2⟩ := hc2 0 (CReal.le_refl 0) cReal_zero_lt_one.1 r hr
        obtain ⟨δm, hδm, hml1, hml2⟩ := rs_min_pos hδ1 hδ2
        refine ⟨δm / (2 : CReal), rs_half_pos hδm, fun s hs0 hs1 hlo hhi => ?_⟩
        rw [hγHalf]; dsimp only [γ]
        split
        · next hsle =>
          rw [← h11]; exact hb1 ((2 : CReal) * s) (by grind) (by dsimp [half] at hsle; grind)
            (by dsimp [half] at hlo hhi; grind) (by dsimp [half] at hlo hhi; grind)
        · next hsnle =>
          rw [← h20]; exact hb2 ((2 : CReal) * s - 1) (by dsimp [half] at hsnle; grind)
            (by grind) (by dsimp [half] at hlo hhi; grind) (by dsimp [half] at hlo hhi; grind)
      · have hlt : t < half := ⟨hle, heq⟩
        obtain ⟨δ1, hδ1, hb1⟩ :=
          hc1 ((2 : CReal) * t) (by grind) (by dsimp [half] at hle; grind) r hr
        obtain ⟨δ, hδ, hl1, hl2⟩ :=
          rs_min_pos (rs_half_pos hδ1) (show (0 : CReal) < half - t by grind)
        refine ⟨δ, hδ, fun s hs0 _ hlo hhi => ?_⟩
        have hsle : s ≤ half := by grind
        dsimp only [γ]; simp only [hle, hsle, ↓reduceIte]
        exact hb1 ((2 : CReal) * s) (by grind) (by dsimp [half] at hsle; grind)
          (by grind) (by grind)
    · by_cases heq : t = half
      · subst heq
        obtain ⟨δ1, hδ1, hb1⟩ := hc1 1 cReal_zero_lt_one.1 (CReal.le_refl 1) r hr
        obtain ⟨δ2, hδ2, hb2⟩ := hc2 0 (CReal.le_refl 0) cReal_zero_lt_one.1 r hr
        obtain ⟨δm, hδm, hml1, hml2⟩ := rs_min_pos hδ1 hδ2
        refine ⟨δm / (2 : CReal), rs_half_pos hδm, fun s hs0 hs1 hlo hhi => ?_⟩
        rw [hγHalf]; dsimp only [γ]
        split
        · next hsle =>
          rw [← h11]; exact hb1 ((2 : CReal) * s) (by grind) (by dsimp [half] at hsle; grind)
            (by dsimp [half] at hlo hhi; grind) (by dsimp [half] at hlo hhi; grind)
        · next hsnle =>
          rw [← h20]; exact hb2 ((2 : CReal) * s - 1) (by dsimp [half] at hsnle; grind)
            (by grind) (by dsimp [half] at hlo hhi; grind) (by dsimp [half] at hlo hhi; grind)
      · have hgt : half < t := ⟨hge, fun h => heq h.symm⟩
        obtain ⟨δ2, hδ2, hb2⟩ := hc2 ((2 : CReal) * t - 1) (by dsimp [half] at hge; grind)
          (by grind) r hr
        obtain ⟨δ, hδ, hl1, hl2⟩ := rs_min_pos (rs_half_pos hδ2)
          (rs_half_pos (show (0 : CReal) < t - half by grind))
        refine ⟨δ, hδ, fun s _ hs1 hlo hhi => ?_⟩
        have hsnle : ¬ s ≤ half := by grind
        have htnle : ¬ t ≤ half := by grind
        dsimp only [γ]; simp only [htnle, hsnle, ↓reduceIte]
        exact hb2 ((2 : CReal) * s - 1) (by dsimp [half] at hsnle; grind) (by grind)
          (by grind) (by grind)
  · dsimp only [γ]; split
    · next hle => exact hu1 ((2 : CReal) * t) (by grind) (by dsimp [half] at hle; grind)
    · next hnle => exact hu2 ((2 : CReal) * t - 1) (by dsimp [half] at hnle; grind) (by grind)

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
  refine rs_dense_agreement_uniqueness hRegC (rs_isRegularClosed_regOp op S_A S_B)
    (rs_isClosed3_union hAc (rs_isClosed3_union hBc hCc))
    (rs_emptyInterior3_union_closed hAc hAe (rs_emptyInterior3_union_closed hBc hBe hCe))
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
  · have := sqPos pl.a h; grind
  · have := sqPos pl.b h; grind
  · have := sqPos pl.c h; grind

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
    unfold evalPlaneReal FaceSidePosPt rsPt3Add rsPt3Scale planeNormalPt3; simp only; grind
  have hNegVal : evalPlaneReal (FaceSideNegPt x (planeNormalPt3 pl) eps) pl =
      evalPlaneReal x pl - eps * (
        CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
        CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
        CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat)) := by
    unfold evalPlaneReal FaceSideNegPt rsPt3Add rsPt3Scale planeNormalPt3; simp only; grind
  have hProd := rs_mul_pos hEps hN2
  have hOn0 : evalPlaneReal x pl = 0 := hOn
  refine ⟨?_, ?_, ?_⟩
  · unfold PlanePosOpen; rw [hPosVal, hOn0]; grind
  · unfold PlaneNegOpen; rw [hNegVal, hOn0]; grind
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
  · omega
  · split at hInUv
    · omega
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
      · omega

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
  unfold evalPlaneReal rsPt3Lerp rsPt3Add rsPt3Scale; simp only; grind

private theorem convex_comb_neg {a b t : CReal} (ha : a < 0) (hb : b < 0)
    (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) : (1 - t) * a + t * b < 0 := by
  by_cases htz : t = 0
  · subst htz; grind
  · have htPos : (0 : CReal) < t := ⟨ht0, fun h => htz h.symm⟩
    have h1 := CReal.mul_le_mul_of_nonneg_left ha.1 (show (0 : CReal) ≤ 1 - t by grind)
    have h2 := rs_mul_lt_of_pos_left hb htPos
    rw [CReal.mul_zero] at h1 h2; grind

private theorem convex_comb_pos {a b t : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b)
    (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ 1) : (0 : CReal) < (1 - t) * a + t * b := by
  by_cases htz : t = 0
  · subst htz; grind
  · have htPos : (0 : CReal) < t := ⟨ht0, fun h => htz h.symm⟩
    have h1 := CReal.mul_le_mul_of_nonneg_left ha.1 (show (0 : CReal) ≤ 1 - t by grind)
    have h2 := rs_mul_lt_of_pos_left hb htPos
    rw [CReal.mul_zero] at h1 h2; grind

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

private theorem rs_abs_le_of_sq_lt {x r : CReal} (hr : (0 : CReal) < r)
    (hsq : x * x < r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction; intro hlt
    have h1 : (0 : CReal) < -x - r := by grind
    have h2 : (0 : CReal) < -x + r := by grind
    have hm := rs_mul_pos h1 h2; grind
  · apply Classical.byContradiction; intro hlt
    have h1 : (0 : CReal) < x - r := by grind
    have h2 : (0 : CReal) < x + r := by grind
    have hm := rs_mul_pos h1 h2; grind

private theorem rs_evalPlaneReal_lipschitz (pl : Plane3D) (p q : Pt3) {r : CReal}
    (hr : (0 : CReal) < r) (hb : Ball p r q) :
    -((CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + (1 : CReal)) * r) <
      evalPlaneReal q pl - evalPlaneReal p pl ∧
    evalPlaneReal q pl - evalPlaneReal p pl <
      (CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) +
        (1 : CReal)) * r := by
  unfold Ball distSq at hb
  have h1 := CReal.sq_nonneg (p.1 - q.1)
  have h2 := CReal.sq_nonneg (p.2.1 - q.2.1)
  have h3 := CReal.sq_nonneg (p.2.2 - q.2.2)
  have hx := rs_abs_le_of_sq_lt hr (by grind : (q.1 - p.1) * (q.1 - p.1) < r * r)
  have hy := rs_abs_le_of_sq_lt hr (by grind : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < r * r)
  have hz := rs_abs_le_of_sq_lt hr (by grind : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) < r * r)
  have hTerm : ∀ (z : Int) (d : CReal), -r ≤ d ∧ d ≤ r →
      -(CReal.ofRat ((z.natAbs : Nat) : Rat) * r) ≤ CReal.ofRat (z : Rat) * d ∧
      CReal.ofRat (z : Rat) * d ≤ CReal.ofRat ((z.natAbs : Nat) : Rat) * r := fun z d hd => by
    have h1 : -((z.natAbs : Nat) : Rat) ≤ (z : Rat) := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; exact Rat.intCast_le_intCast.mpr (by omega)
    have h2 : (z : Rat) ≤ ((z.natAbs : Nat) : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega)
    have hza1 : -(CReal.ofRat ((z.natAbs : Nat) : Rat)) ≤ CReal.ofRat (z : Rat) := by
      rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr h1
    have hza2 : CReal.ofRat (z : Rat) ≤ CReal.ofRat ((z.natAbs : Nat) : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr h2
    rcases CReal.le_total (0 : CReal) (CReal.ofRat (z : Rat)) with hzp | hzn
    · have := CReal.mul_le_mul_of_nonneg_left hd.1 hzp
      have := CReal.mul_le_mul_of_nonneg_left hd.2 hzp
      have := CReal.mul_le_mul_of_nonneg_right hza2 hr.1; grind
    · have hneg : (0 : CReal) ≤ -CReal.ofRat (z : Rat) := by grind
      have := CReal.mul_le_mul_of_nonneg_left hd.1 hneg
      have := CReal.mul_le_mul_of_nonneg_left hd.2 hneg
      have := CReal.mul_le_mul_of_nonneg_right (show -CReal.ofRat (z : Rat) ≤
        CReal.ofRat ((z.natAbs : Nat) : Rat) by grind) hr.1; grind
  have htx := hTerm pl.a (q.1 - p.1) hx
  have hty := hTerm pl.b (q.2.1 - p.2.1) hy
  have htz := hTerm pl.c (q.2.2 - p.2.2) hz
  have hdiff : evalPlaneReal q pl - evalPlaneReal p pl =
      CReal.ofRat (pl.a : Rat) * (q.1 - p.1) +
      CReal.ofRat (pl.b : Rat) * (q.2.1 - p.2.1) +
      CReal.ofRat (pl.c : Rat) * (q.2.2 - p.2.2) := by unfold evalPlaneReal; grind
  have hL : CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + (1 : CReal) =
      CReal.ofRat ((pl.a.natAbs : Nat) : Rat) + CReal.ofRat ((pl.b.natAbs : Nat) : Rat) +
      CReal.ofRat ((pl.c.natAbs : Nat) : Rat) + (1 : CReal) := by
    rw [Rat.natCast_add, Rat.natCast_add, CReal.ofRat_add, CReal.ofRat_add]
  rw [hdiff, hL]; grind

private theorem rs_planeNegOpen_open (pl : Plane3D) {p : Pt3} (hp : PlaneNegOpen pl p) :
    Interior (PlaneNegOpen pl) p := by
  let L : CReal := CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + 1
  have hLpos : (0 : CReal) < L := by
    have : (0 : CReal) ≤ CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) :=
      (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
    dsimp only [L]; grind
  have hneg : (0 : CReal) < -evalPlaneReal p pl := by unfold PlaneNegOpen at hp; grind
  let r : CReal := (-evalPlaneReal p pl) / L
  have hr := rs_div_pos hneg hLpos
  refine ⟨r, hr, fun q hq => ?_⟩
  have hlip := rs_evalPlaneReal_lipschitz pl p q hr hq
  have hLr : L * r = -evalPlaneReal p pl := by
    dsimp only [r]; exact rs_mul_div_cancel hLpos.2.symm
  unfold PlaneNegOpen; dsimp only [L] at hLr; grind

private theorem rs_planePosOpen_open (pl : Plane3D) {p : Pt3} (hp : PlanePosOpen pl p) :
    Interior (PlanePosOpen pl) p := by
  let L : CReal := CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + 1
  have hLpos : (0 : CReal) < L := by
    have : (0 : CReal) ≤ CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) :=
      (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
    dsimp only [L]; grind
  have hpos : (0 : CReal) < evalPlaneReal p pl := hp
  let r : CReal := evalPlaneReal p pl / L
  have hr := rs_div_pos hpos hLpos
  refine ⟨r, hr, fun q hq => ?_⟩
  have hlip := rs_evalPlaneReal_lipschitz pl p q hr hq
  have hLr : L * r = evalPlaneReal p pl := by
    dsimp only [r]; exact rs_mul_div_cancel hLpos.2.symm
  unfold PlanePosOpen; dsimp only [L] at hLr; grind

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
  have hOn : PlaneZeroSet pl p := hb p (rs_ball_self hr)
  let N2 : CReal :=
    CReal.ofRat (pl.a : Rat) * CReal.ofRat (pl.a : Rat) +
    CReal.ofRat (pl.b : Rat) * CReal.ofRat (pl.b : Rat) +
    CReal.ofRat (pl.c : Rat) * CReal.ofRat (pl.c : Rat)
  have hN2pos : (0 : CReal) < N2 := planeNormal_normSq_pos hNz
  obtain ⟨eps, hEpsPos, hEps1, hEpsB⟩ :=
    rs_min_pos (show (0 : CReal) < 1 from cReal_zero_lt_one)
      (rs_div_pos (rs_mul_pos hr hr)
        (rs_mul_pos (by grind : (0 : CReal) < 2) (by grind : (0 : CReal) < N2 + 1)))
  let q := FaceSidePosPt p (planeNormalPt3 pl) eps
  have hqBall : Ball p r q := by
    unfold Ball
    have hdist : distSq p q = eps * eps * N2 := by
      unfold distSq q FaceSidePosPt rsPt3Add rsPt3Scale planeNormalPt3; dsimp only [N2]; grind
    rw [hdist]
    have heSq : eps * eps ≤ eps := by
      have := CReal.mul_le_mul_of_nonneg_left hEps1 hEpsPos.1; rwa [CReal.mul_one] at this
    have h1 := CReal.mul_le_mul_of_nonneg_right heSq hN2pos.1
    have h2 : eps * N2 ≤ eps * (N2 + 1) := by grind
    have h2N : (0 : CReal) < (2 : CReal) * (N2 + 1) := rs_mul_pos (by grind) (by grind)
    have h3 := CReal.mul_le_mul_of_nonneg_right hEpsB h2N.1
    rw [rs_div_mul_cancel h2N.2.symm] at h3
    have hENpos := rs_mul_pos hEpsPos (show (0 : CReal) < N2 + 1 by grind)
    grind
  have hPos := (planar_face_side_evalPlane_signs hNz hOn hEpsPos).1
  exact hPos.2 (hb q hqBall).symm

private theorem rs_bspPlanesSet_isClosed3 : ∀ (t : BspTree), IsClosed3 t.planesSet
  | .leaf _ => fun p hcl => by
      obtain ⟨_, _, hF⟩ := hcl 1 cReal_zero_lt_one; exact hF
  | .node pl neg pos =>
      rs_isClosed3_union (rs_planeZeroSet_isClosed3 pl)
        (rs_isClosed3_union (rs_bspPlanesSet_isClosed3 neg) (rs_bspPlanesSet_isClosed3 pos))

private theorem rs_bspPlanesSet_emptyInterior3 :
    ∀ {t : BspTree}, t.AllNonZero → EmptyInterior3 t.planesSet
  | .leaf _, _ => fun p ⟨_, hr, hb⟩ => hb p (rs_ball_self hr)
  | .node pl neg _, ⟨hNz, hN, hP⟩ =>
      rs_emptyInterior3_union_closed (rs_planeZeroSet_isClosed3 pl)
        (rs_planeZeroSet_emptyInterior3 hNz)
        (rs_emptyInterior3_union_closed (rs_bspPlanesSet_isClosed3 neg)
          (rs_bspPlanesSet_emptyInterior3 hN) (rs_bspPlanesSet_emptyInterior3 hP))

private theorem rs_bspInOpenSet_open :
    ∀ (t : BspTree) {p : Pt3}, t.InOpenSet p → Interior t.InOpenSet p
  | .leaf _, _, hp => ⟨1, cReal_zero_lt_one, fun _ _ => hp⟩
  | .node pl neg pos, p, hp => by
      rcases hp with ⟨hneg, hN⟩ | ⟨hpos, hP⟩
      · obtain ⟨r1, hr1, hb1⟩ := rs_planeNegOpen_open pl hneg
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_open neg hN
        obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
        exact ⟨r, hr, fun q hq => Or.inl
          ⟨hb1 q (rs_ball_mono hr.1 hl1 hq), hb2 q (rs_ball_mono hr.1 hl2 hq)⟩⟩
      · obtain ⟨r1, hr1, hb1⟩ := rs_planePosOpen_open pl hpos
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_open pos hP
        obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
        exact ⟨r, hr, fun q hq => Or.inr
          ⟨hb1 q (rs_ball_mono hr.1 hl1 hq), hb2 q (rs_ball_mono hr.1 hl2 hq)⟩⟩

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
        obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
        refine ⟨r, hr, fun q hq hIn => ?_⟩
        have hqn : PlaneNegOpen pl q := hb1 q (rs_ball_mono hr.1 hl1 hq)
        rcases hIn with ⟨_, hqN⟩ | ⟨hqP, _⟩
        · exact hb2 q (rs_ball_mono hr.1 hl2 hq) hqN
        · exact hqn.2 (CReal.le_antisymm hqn.1 hqP.1)
      · have hpos : PlanePosOpen pl p := ⟨hge, fun h => hne h.symm⟩
        have hnP : ¬ pos.InOpenSet p := fun h => hnp (Or.inr ⟨hpos, h⟩)
        obtain ⟨r1, hr1, hb1⟩ := rs_planePosOpen_open pl hpos
        obtain ⟨r2, hr2, hb2⟩ := rs_bspInOpenSet_neg_open pos hOffP hnP
        obtain ⟨r, hr, hl1, hl2⟩ := rs_min_pos hr1 hr2
        refine ⟨r, hr, fun q hq hIn => ?_⟩
        have hqp : PlanePosOpen pl q := hb1 q (rs_ball_mono hr.1 hl1 hq)
        rcases hIn with ⟨hqN, _⟩ | ⟨_, hqP⟩
        · exact hqp.2 (CReal.le_antisymm hqp.1 hqN.1)
        · exact hb2 q (rs_ball_mono hr.1 hl2 hq) hqP

private theorem rs_bspToSet3_iff_inOpenSet_off_planes (t : BspTree) {p : Pt3}
    (hOff : ¬ t.planesSet p) : t.toSet3 p ↔ t.InOpenSet p := by
  constructor
  · intro hTo
    apply Classical.byContradiction; intro hn
    obtain ⟨r, hr, hb⟩ := rs_bspInOpenSet_neg_open t hOff hn
    obtain ⟨q, hq, hInt⟩ := hTo r hr
    exact hb q hq (rs_interior_subset hInt)
  · intro hIn
    exact rs_subset_closure (rs_bspInOpenSet_open t hIn)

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
    exact hnTo (rs_subset_closure (rs_bspInOpenSet_open t (hb q hq)))
  · obtain ⟨r, hr, hb⟩ := rs_bspInOpenSet_neg_open t hOff hIn
    obtain ⟨q, hq, hTo⟩ := hclIn r hr
    obtain ⟨δ, hδ, hsub⟩ := rs_ball_sub_ball hr hq
    obtain ⟨z, hz, hInt⟩ := hTo δ hδ
    exact hb z (hsub z hz) (rs_interior_subset hInt)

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
  have hRegA : IsRegularClosed tA.toSet3 := rs_isRegularClosed_regularize _
  have hRegB : IsRegularClosed tB.toSet3 := rs_isRegularClosed_regularize _
  have hRegC : IsRegularClosed tC.toSet3 := rs_isRegularClosed_regularize _
  have hKc := rs_isClosed3_union (rs_bspPlanesSet_isClosed3 tA)
    (rs_isClosed3_union (rs_bspPlanesSet_isClosed3 tB) (rs_bspPlanesSet_isClosed3 tC))
  have hKe := rs_emptyInterior3_union_closed (rs_bspPlanesSet_isClosed3 tA)
    (rs_bspPlanesSet_emptyInterior3 hNzA)
    (rs_emptyInterior3_union_closed (rs_bspPlanesSet_isClosed3 tB)
      (rs_bspPlanesSet_emptyInterior3 hNzB) (rs_bspPlanesSet_emptyInterior3 hNzC))
  refine rs_dense_agreement_uniqueness hRegC (rs_isRegularClosed_regOp op tA.toSet3 tB.toSet3)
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
