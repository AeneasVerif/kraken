/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind
import Init.Omega

/-!
# Mathematical Soundness Proofs for Phase 5a Verified 3D Polyhedral BSP/Nef Booleans
  (`BRep/Proofs/Bsp3DMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `admit`, `100%` `#assert_std3`) mathematical foundation:
1. Exact `i64` overflow safety (`evalPlaneInt_in_i64`, `planeNormalDot_in_i64`) and `CReal³`
   plane continuity (`planeZeroSet_isClosed3`, `planeZeroSet_emptyInterior3`,
   `bspPlanesSet_isClosed3`, `bspPlanesSet_emptyInterior3`).
2. Total algebraic `BspTree` Boolean homomorphisms off splitting planes (`bspComplement_eval`,
   `bspUnion_eval`, `bspInter_eval`, `bspDiff_eval`, `bspApplyOp_eval`, `bspPrune_eval`) lifted
   via `Set3Math.dense_agreement_uniqueness` to literal full-`ℝ³` Requicha regularized `SetEq3`
   equalities (`bspComplement_toSet3`, `bspUnion_toSet3`, `bspInter_toSet3`, `bspDiff_toSet3`,
   `bspApplyOp_toSet3`, `bspPrune_toSet3`, `bspDiff_self_empty`, `bspUnion_self_idemp`,
   `bspInter_self_idemp`).
3. Exact flat-array topological-DAG semantics (`flatToBspTree_unfold`, `bspTreeEvalInt_sound`,
   `flatToBspTree_comp`, `flatToBspTree_graft_exact`), bottom-up plane-coincidence + leaf-pair
   pruning preservation (`bsp3dPruneNodes_wf`, `bsp3dPruneNodes_toSet3`), and end-to-end iterative
   merge equivalence (`bsp3dMerge_eval_exact`, `bsp3dMerge_toSet3_exact`).
4. Exact coplanar normal tie-breaking uniqueness (`bsp3d_coplanar_tiebreak_unique`), zero-`Cond4`
   internal wall flux cancellation (`bsp3d_boundary_flux_exact`, `bsp3d_internal_wall_flux_cancel`),
   and exact `CReal` Sutherland-Hodgman polygon splitting (`planeEdgeSplitPt_on_plane`,
   `planeEdgeSplitParam_unit`, `shSplitPoly_neg_in_halfspace`, `shSplitPoly_pos_in_halfspace`,
   `shSplitPoly_seam_flux_cancel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `CReal.pow`) -/

private noncomputable def bspCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * bspCRealPowNC x n

private noncomputable def bspCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => bspCRealPowNC x n
  | .negSucc n => (bspCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨bspCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨bspCRealZPowNC⟩

private theorem bsp_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem bsp_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha
      rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h1 := CReal.mul_inv_cancel hne
    have h2 := congrArg (a * ·) h1
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2

private theorem bsp_zpow_neg (a : CReal) (n : Int) :
    bspCRealZPowNC a (-n) = (bspCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact bsp_inv_one.symm | succ _ => rfl
  | negSucc j => exact (bsp_inv_inv (bspCRealPowNC a (j + 1))).symm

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
  pow_succ a n := CReal.mul_comm a (bspCRealPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (bspCRealPowNC a n)
  zpow_neg := bsp_zpow_neg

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

private theorem bsp_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem bsp_mul_lt_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact bsp_mul_lt_of_pos_left h hc

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one
  mul_lt_mul_of_pos_left := bsp_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := bsp_mul_lt_of_pos_right

private theorem bsp_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  rw [cReal_lt_iff, CReal.ofRat_le_iff, CReal.ofRat_le_iff, Rat.not_le]
  exact ⟨And.right, fun h => ⟨Rat.le_of_lt h, h⟩⟩

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem bsp_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := bsp_mul_lt_of_pos_right ha hb; grind

private theorem bsp_half_pos {r : CReal} (hr : (0 : CReal) < r) :
    (0 : CReal) < r / (2 : CReal) := by
  grind

private theorem bsp_inv_pos {b : CReal} (hb : (0 : CReal) < b) : (0 : CReal) < b⁻¹ :=
  (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb

private theorem bsp_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact bsp_mul_pos ha (bsp_inv_pos hb)

private theorem bsp_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹ b,
    CReal.mul_inv_cancel hb, CReal.mul_one]

private theorem bsp_mul_div_cancel {a b : CReal} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [CReal.mul_comm, bsp_div_mul_cancel hb]

private theorem bsp_distSq_nonneg (p q : Pt3) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have := CReal.sq_nonneg (p.1 - q.1)
  have := CReal.sq_nonneg (p.2.1 - q.2.1)
  have := CReal.sq_nonneg (p.2.2 - q.2.2)
  grind

private theorem bsp_distSq_self (p : Pt3) : distSq p p = 0 := by unfold distSq; grind

private theorem bsp_ball_self {p : Pt3} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball; rw [bsp_distSq_self]; exact bsp_mul_pos hr hr

private theorem bsp_ball_mono {p q : Pt3} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at h ⊢
  have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle))
  grind

private theorem bsp_ball_triangle_half {p q z : Pt3} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball distSq at hpq hqz ⊢
  have := CReal.sq_nonneg ((p.1 - q.1) - (q.1 - z.1))
  have := CReal.sq_nonneg ((p.2.1 - q.2.1) - (q.2.1 - z.2.1))
  have := CReal.sq_nonneg ((p.2.2 - q.2.2) - (q.2.2 - z.2.2))
  grind

private theorem bsp_ball_sub_ball {p q : Pt3} {r : CReal}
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
  · have hdpos : (0 : CReal) < distSq p q := ⟨bsp_distSq_nonneg p q, fun h => hd0 h.symm⟩
    let d := distSq p q; let gap := r * r - d
    have hgap : (0 : CReal) < gap := by dsimp only [gap, d]; grind
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := bsp_mul_pos (by grind) hdpos
    have hlam : (0 : CReal) < lam := bsp_div_pos hgap h2d
    let c2 : CReal := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 := by
      have h01 : (0 : CReal) < (1 : CReal) := cReal_zero_lt_one
      have := bsp_div_pos h01 hlam; dsimp [c2]; grind
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := bsp_div_pos (bsp_half_pos hgap) hc2
    obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
      · exact ⟨1, cReal_zero_lt_one, by rwa [CReal.one_mul]⟩
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have hwt : ∀ a b : CReal,
        (a + b) * (a + b) ≤ (1 + lam) * (a * a) + c2 * (b * b) := fun a b => by
      have hinv := bsp_inv_pos hlam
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
      have hcan := bsp_div_mul_cancel (a := gap) h2d.2.symm
      dsimp only [lam] at hcan ⊢; grind
    have hqlt : distSq q z < K := by grind
    have hmul : c2 * distSq q z < c2 * K := bsp_mul_lt_of_pos_left hqlt hc2
    have hc2K : c2 * K = gap / (2 : CReal) := by
      dsimp only [K]; exact bsp_mul_div_cancel hc2.2.symm
    rw [hc2K] at hmul
    dsimp only [gap] at hlam_d hmul ⊢
    grind

/-! ## 1. Exact `i64` Overflow Bounds & `CReal` Plane Continuity/Topology -/

private theorem int_mul_abs_bound {a x B : Int}
    (ha : -B ≤ a ∧ a ≤ B) (hx : -B ≤ x ∧ x ≤ B) :
    -(B * B) ≤ a * x ∧ a * x ≤ B * B := by
  have h1 : 0 ≤ (B - a) * (B - x) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B + a) * (B + x) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (B - a) * (B + x) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (B + a) * (B - x) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

/-- Exact signed `i64` overflow bound for `evalPlaneInt` and all intermediate partial sums
under `|a,b,c,x,y,z| ≤ 2^18` and `|d| ≤ 2^38`. -/
public theorem evalPlaneInt_in_i64 {p : Pt3Int} {pl : Plane3D}
    (hp : p.Bounded) (hpl : pl.Bounded) :
    -(2 ^ 39 : Int) ≤ evalPlaneInt p pl ∧ evalPlaneInt p pl ≤ 2 ^ 39 ∧
    -(2 ^ 63 : Int) ≤ pl.a * p.x ∧ pl.a * p.x < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl.b * p.y ∧ pl.b * p.y < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl.c * p.z ∧ pl.c * p.z < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl.a * p.x + pl.b * p.y ∧
    pl.a * p.x + pl.b * p.y < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl.a * p.x + pl.b * p.y + pl.c * p.z ∧
    pl.a * p.x + pl.b * p.y + pl.c * p.z < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ evalPlaneInt p pl ∧ evalPlaneInt p pl < 2 ^ 63 := by
  have hax := int_mul_abs_bound ⟨hpl.1, hpl.2.1⟩ ⟨hp.1, hp.2.1⟩
  have hby := int_mul_abs_bound ⟨hpl.2.2.1, hpl.2.2.2.1⟩ ⟨hp.2.2.1, hp.2.2.2.1⟩
  have hcz := int_mul_abs_bound ⟨hpl.2.2.2.2.1, hpl.2.2.2.2.2.1⟩ ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hd1 := hpl.2.2.2.2.2.2.1
  have hd2 := hpl.2.2.2.2.2.2.2.1
  unfold evalPlaneInt bsp3dCoordBound bsp3dPlaneDBound at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega⟩

/-- Exact signed `i64` overflow bound for 3D normal dot product `planeNormalDot`. -/
public theorem planeNormalDot_in_i64 {p q : Plane3D}
    (hp : p.Bounded) (hq : q.Bounded) :
    -(2 ^ 38 : Int) ≤ planeNormalDot p q ∧ planeNormalDot p q ≤ 2 ^ 38 ∧
    -(2 ^ 63 : Int) ≤ p.a * q.a ∧ p.a * q.a < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ p.b * q.b ∧ p.b * q.b < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ p.c * q.c ∧ p.c * q.c < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ p.a * q.a + p.b * q.b ∧ p.a * q.a + p.b * q.b < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ planeNormalDot p q ∧ planeNormalDot p q < 2 ^ 63 := by
  have hax := int_mul_abs_bound ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩
  have hby := int_mul_abs_bound ⟨hp.2.2.1, hp.2.2.2.1⟩ ⟨hq.2.2.1, hq.2.2.2.1⟩
  have hcz := int_mul_abs_bound ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ ⟨hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩
  unfold planeNormalDot bsp3dCoordBound at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact correspondence between integer `evalPlaneInt` and `CReal` `evalPlaneReal`. -/
public theorem evalPlaneReal_pt3OfInt (p : Pt3Int) (pl : Plane3D) :
    evalPlaneReal (pt3OfInt p) pl = CReal.ofRat (evalPlaneInt p pl : Rat) := by
  unfold evalPlaneReal pt3OfInt evalPlaneInt
  rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
      ← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add]
  congr 1
  simp only [Rat.intCast_add, Rat.intCast_mul]

private theorem cReal_not_pos_of_neg {x : CReal} (h : x < (0 : CReal)) : ¬ (0 : CReal) < x :=
  fun h2 => h.2 (CReal.le_antisymm h.1 h2.1)

private theorem cReal_not_neg_of_pos {x : CReal} (h : (0 : CReal) < x) : ¬ x < (0 : CReal) :=
  fun h2 => h.2 (CReal.le_antisymm h.1 h2.1)

private theorem cReal_neg_pos_of_neg {x : CReal} (h : x < (0 : CReal)) : (0 : CReal) < -x := by
  have hle : (0 : CReal) ≤ -x := by
    have h1 := CReal.add_le_add_right (-x) h.1
    rwa [CReal.add_neg_cancel, CReal.zero_add] at h1
  refine ⟨hle, fun heq => h.2 ?_⟩
  have h1 := congrArg (· + x) heq
  rwa [CReal.zero_add, CReal.add_comm (-x) x, CReal.add_neg_cancel] at h1

private theorem cReal_neg_neg_of_pos {x : CReal} (h : (0 : CReal) < x) : -x < (0 : CReal) := by
  have hle : -x ≤ (0 : CReal) := by
    have h1 := CReal.add_le_add_right (-x) h.1
    rwa [CReal.zero_add, CReal.add_neg_cancel] at h1
  refine ⟨hle, fun heq => h.2 ?_⟩
  have h1 := congrArg (· + x) heq
  rwa [CReal.zero_add, CReal.add_comm (-x) x, CReal.add_neg_cancel] at h1

private theorem cReal_neg_add_eq (a b : CReal) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = (0 : CReal) := by
    rw [CReal.add_assoc, ← CReal.add_assoc b (-a) (-b), CReal.add_comm b (-a),
        CReal.add_assoc (-a) b (-b), CReal.add_neg_cancel, CReal.add_zero, CReal.add_neg_cancel]
  have h1 := congrArg (-(a + b) + ·) h
  rw [← CReal.add_assoc, CReal.add_comm (-(a + b)) (a + b), CReal.add_neg_cancel,
      CReal.zero_add, CReal.add_zero] at h1
  exact h1.symm

private theorem cReal_neg_mul_eq (a b : CReal) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = (0 : CReal) := by
    rw [← CReal.add_mul, CReal.add_neg_cancel, CReal.zero_mul]
  have h1 := congrArg (-(a * b) + ·) h
  rw [← CReal.add_assoc, CReal.add_comm (-(a * b)) (a * b), CReal.add_neg_cancel,
      CReal.zero_add, CReal.add_zero] at h1
  exact h1

/-- Exact plane-negation identity over `CReal³`. -/
public theorem evalPlaneReal_negate (p : Pt3) (pl : Plane3D) :
    evalPlaneReal p pl.negate = -evalPlaneReal p pl := by
  unfold evalPlaneReal Plane3D.negate
  have hcast : ∀ z : Int, CReal.ofRat ((-z : Int) : Rat) = -CReal.ofRat (z : Rat) := by
    intro z
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  rw [hcast pl.a, hcast pl.b, hcast pl.c, hcast pl.d,
      cReal_neg_mul_eq, cReal_neg_mul_eq, cReal_neg_mul_eq,
      cReal_neg_add_eq, cReal_neg_add_eq, cReal_neg_add_eq]

/-- Exact plane-negation identity over `ℤ³`. -/
public theorem evalPlaneInt_negate (p : Pt3Int) (pl : Plane3D) :
    evalPlaneInt p pl.negate = -evalPlaneInt p pl := by
  unfold evalPlaneInt Plane3D.negate; grind

private theorem cReal_ofInt_eq_zero_iff (z : Int) :
    CReal.ofRat (z : Rat) = (0 : CReal) ↔ z = 0 := by
  constructor
  · intro h
    have hle1 : CReal.ofRat (z : Rat) ≤ CReal.ofRat (0 : Rat) := by
      rw [h]; exact CReal.le_refl _
    have hle2 : CReal.ofRat (0 : Rat) ≤ CReal.ofRat (z : Rat) := by
      rw [h]; exact CReal.le_refl _
    have hr1 : (z : Rat) ≤ (0 : Rat) := (CReal.ofRat_le_iff _ _).mp hle1
    have hr2 : (0 : Rat) ≤ (z : Rat) := (CReal.ofRat_le_iff _ _).mp hle2
    rw [Rat.le_iff] at hr1 hr2
    simp only [Rat.num_intCast, Rat.den_intCast, Rat.num_ofNat, Rat.den_ofNat] at hr1 hr2
    omega
  · intro h; subst h; rfl

private theorem cReal_abs_le_of_sq_lt {x r : CReal} (hr : (0 : CReal) < r)
    (hsq : x * x < r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction
    intro hlt
    have hx : x < -r := by grind
    have h1 : (0 : CReal) < -x - r := by grind
    have h2 : (0 : CReal) < -x + r := by grind
    have hmul := bsp_mul_pos h1 h2
    have hid : (-x - r) * (-x + r) = x * x - r * r := by grind
    grind
  · apply Classical.byContradiction
    intro hlt
    have hx : r < x := by grind
    have h1 : (0 : CReal) < x - r := by grind
    have h2 : (0 : CReal) < x + r := by grind
    have hmul := bsp_mul_pos h1 h2
    have hid : (x - r) * (x + r) = x * x - r * r := by grind
    grind

private theorem ball_coord_bounds {p q : Pt3} {r : CReal} (hr : (0 : CReal) < r)
    (hb : Ball p r q) :
    (-r ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ r) ∧
    (-r ≤ q.2.1 - p.2.1 ∧ q.2.1 - p.2.1 ≤ r) ∧
    (-r ≤ q.2.2 - p.2.2 ∧ q.2.2 - p.2.2 ≤ r) := by
  unfold Ball distSq at hb
  have h1 := CReal.sq_nonneg (p.1 - q.1)
  have h2 := CReal.sq_nonneg (p.2.1 - q.2.1)
  have h3 := CReal.sq_nonneg (p.2.2 - q.2.2)
  have hx : (q.1 - p.1) * (q.1 - p.1) < r * r := by
    have : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
    grind
  have hy : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < r * r := by
    have : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) = (p.2.1 - q.2.1) * (p.2.1 - q.2.1) := by grind
    grind
  have hz : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) < r * r := by
    have : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) = (p.2.2 - q.2.2) * (p.2.2 - q.2.2) := by grind
    grind
  exact ⟨cReal_abs_le_of_sq_lt hr hx, cReal_abs_le_of_sq_lt hr hy, cReal_abs_le_of_sq_lt hr hz⟩

private theorem evalPlaneReal_lipschitz (pl : Plane3D) (p q : Pt3) {r : CReal}
    (hr : (0 : CReal) < r) (hb : Ball p r q) :
    -((CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + (1 : CReal)) * r) <
      evalPlaneReal q pl - evalPlaneReal p pl ∧
    evalPlaneReal q pl - evalPlaneReal p pl <
      (CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) +
        (1 : CReal)) * r := by
  obtain ⟨hx, hy, hz⟩ := ball_coord_bounds hr hb
  have hAbs : ∀ z : Int,
      -(CReal.ofRat ((z.natAbs : Nat) : Rat)) ≤ CReal.ofRat (z : Rat) ∧
      CReal.ofRat (z : Rat) ≤ CReal.ofRat ((z.natAbs : Nat) : Rat) := by
    intro z
    have h1 : -((z.natAbs : Nat) : Rat) ≤ (z : Rat) := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_neg]
      exact Rat.intCast_le_intCast.mpr (by omega)
    have h2 : (z : Rat) ≤ ((z.natAbs : Nat) : Rat) := by
      rw [← Rat.intCast_natCast]
      exact Rat.intCast_le_intCast.mpr (by omega)
    exact ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr h1,
           (CReal.ofRat_le_iff _ _).mpr h2⟩
  have hTerm : ∀ (z : Int) (d : CReal), -r ≤ d ∧ d ≤ r →
      -(CReal.ofRat ((z.natAbs : Nat) : Rat) * r) ≤ CReal.ofRat (z : Rat) * d ∧
      CReal.ofRat (z : Rat) * d ≤ CReal.ofRat ((z.natAbs : Nat) : Rat) * r := by
    intro z d hd
    have hza := hAbs z
    rcases CReal.le_total (0 : CReal) (CReal.ofRat (z : Rat)) with hzp | hzn
    · have h1 := CReal.mul_le_mul_of_nonneg_left hd.1 hzp
      have h2 := CReal.mul_le_mul_of_nonneg_left hd.2 hzp
      have h3 := CReal.mul_le_mul_of_nonneg_right hza.2 hr.1
      grind
    · have hneg : (0 : CReal) ≤ -CReal.ofRat (z : Rat) := by grind
      have h1 := CReal.mul_le_mul_of_nonneg_left hd.1 hneg
      have h2 := CReal.mul_le_mul_of_nonneg_left hd.2 hneg
      have h3 : -CReal.ofRat (z : Rat) ≤ CReal.ofRat ((z.natAbs : Nat) : Rat) := by grind
      have h4 := CReal.mul_le_mul_of_nonneg_right h3 hr.1
      grind
  have htx := hTerm pl.a (q.1 - p.1) hx
  have hty := hTerm pl.b (q.2.1 - p.2.1) hy
  have htz := hTerm pl.c (q.2.2 - p.2.2) hz
  have hdiff : evalPlaneReal q pl - evalPlaneReal p pl =
      CReal.ofRat (pl.a : Rat) * (q.1 - p.1) +
      CReal.ofRat (pl.b : Rat) * (q.2.1 - p.2.1) +
      CReal.ofRat (pl.c : Rat) * (q.2.2 - p.2.2) := by
    unfold evalPlaneReal; grind
  have hL : CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + (1 : CReal) =
      CReal.ofRat ((pl.a.natAbs : Nat) : Rat) +
      CReal.ofRat ((pl.b.natAbs : Nat) : Rat) +
      CReal.ofRat ((pl.c.natAbs : Nat) : Rat) + (1 : CReal) := by
    rw [Rat.natCast_add, Rat.natCast_add, CReal.ofRat_add, CReal.ofRat_add]
  rw [hdiff, hL]
  grind

/-- The open negative half-space `PlaneNegOpen pl` is open in `CReal³`. -/
public theorem planeNegOpen_open (pl : Plane3D) {p : Pt3} (hp : PlaneNegOpen pl p) :
    Interior (PlaneNegOpen pl) p := by
  let L : CReal :=
    CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) + (1 : CReal)
  have hLpos : (0 : CReal) < L := by
    have hnn : (0 : CReal) ≤
        CReal.ofRat (((pl.a.natAbs + pl.b.natAbs + pl.c.natAbs : Nat) : Rat)) :=
      (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
    grind
  have hneg : (0 : CReal) < -evalPlaneReal p pl := by unfold PlaneNegOpen at hp; grind
  let r : CReal := (-evalPlaneReal p pl) / L
  have hr : (0 : CReal) < r := bsp_div_pos hneg hLpos
  refine ⟨r, hr, fun q hq => ?_⟩
  have hlip := evalPlaneReal_lipschitz pl p q hr hq
  have hLr : L * r = -evalPlaneReal p pl := by
    dsimp only [r]
    rw [CReal.div_eq_mul_inv, CReal.mul_comm, CReal.mul_assoc,
        CReal.mul_comm L⁻¹ L, CReal.mul_inv_cancel hLpos.2.symm, CReal.mul_one]
  unfold PlaneNegOpen
  dsimp only [L] at hLr
  grind

/-- The open positive half-space `PlanePosOpen pl` is open in `CReal³`. -/
public theorem planePosOpen_open (pl : Plane3D) {p : Pt3} (hp : PlanePosOpen pl p) :
    Interior (PlanePosOpen pl) p := by
  have hneg : PlaneNegOpen pl.negate p := by
    unfold PlaneNegOpen PlanePosOpen at *
    rw [evalPlaneReal_negate]; grind
  obtain ⟨r, hr, hb⟩ := planeNegOpen_open pl.negate hneg
  refine ⟨r, hr, fun q hq => ?_⟩
  have h := hb q hq
  unfold PlaneNegOpen PlanePosOpen at *
  rw [evalPlaneReal_negate] at h
  grind

/-- Every plane zero-set `PlaneZeroSet pl` is closed in `CReal³`. -/
public theorem planeZeroSet_isClosed3 (pl : Plane3D) : IsClosed3 (PlaneZeroSet pl) := by
  intro p hcl
  unfold PlaneZeroSet
  rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
  · apply Classical.byContradiction
    intro hne
    have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
    obtain ⟨r, hr, hball⟩ := planeNegOpen_open pl hlt
    obtain ⟨q, hq, hz⟩ := hcl r hr
    have hqlt : evalPlaneReal q pl < (0 : CReal) := hball q hq
    unfold PlaneZeroSet at hz
    grind
  · apply Classical.byContradiction
    intro hne
    have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
    obtain ⟨r, hr, hball⟩ := planePosOpen_open pl hgt
    obtain ⟨q, hq, hz⟩ := hcl r hr
    have hqgt : (0 : CReal) < evalPlaneReal q pl := hball q hq
    unfold PlaneZeroSet at hz
    grind

/-- Every non-degenerate plane zero-set `PlaneZeroSet pl` has empty interior in `CReal³`. -/
public theorem planeZeroSet_emptyInterior3 {pl : Plane3D} (hnz : pl.NonZero) :
    EmptyInterior3 (PlaneZeroSet pl) := by
  intro p ⟨r, hr, hball⟩
  have hp0 : evalPlaneReal p pl = 0 := hball p (bsp_ball_self hr)
  let h : CReal := r / (2 : CReal)
  have hhpos : (0 : CReal) < h := bsp_half_pos hr
  have hhsq : h * h < r * r := by
    have hlt : h < r := by dsimp only [h]; grind
    have h1 := bsp_mul_lt_of_pos_right hlt hhpos
    have h2 := bsp_mul_lt_of_pos_left hlt hr
    grind
  rcases hnz with ha | hb | hc
  · let q : Pt3 := (p.1 + h, p.2.1, p.2.2)
    have hq : Ball p r q := by
      unfold Ball distSq; dsimp only [q]
      have : (p.1 - (p.1 + h)) * (p.1 - (p.1 + h)) +
             (p.2.1 - p.2.1) * (p.2.1 - p.2.1) +
             (p.2.2 - p.2.2) * (p.2.2 - p.2.2) = h * h := by grind
      rw [this]; exact hhsq
    have hq0 : evalPlaneReal q pl = 0 := hball q hq
    have hmul : CReal.ofRat (pl.a : Rat) * h = 0 := by
      have : evalPlaneReal q pl - evalPlaneReal p pl = CReal.ofRat (pl.a : Rat) * h := by
        unfold evalPlaneReal; dsimp only [q]; grind
      grind
    rcases CReal.mul_eq_zero_iff.mp hmul with haz | hhz
    · exact ha ((cReal_ofInt_eq_zero_iff pl.a).mp haz)
    · exact hhpos.2 hhz.symm
  · let q : Pt3 := (p.1, p.2.1 + h, p.2.2)
    have hq : Ball p r q := by
      unfold Ball distSq; dsimp only [q]
      have : (p.1 - p.1) * (p.1 - p.1) +
             (p.2.1 - (p.2.1 + h)) * (p.2.1 - (p.2.1 + h)) +
             (p.2.2 - p.2.2) * (p.2.2 - p.2.2) = h * h := by grind
      rw [this]; exact hhsq
    have hq0 : evalPlaneReal q pl = 0 := hball q hq
    have hmul : CReal.ofRat (pl.b : Rat) * h = 0 := by
      have : evalPlaneReal q pl - evalPlaneReal p pl = CReal.ofRat (pl.b : Rat) * h := by
        unfold evalPlaneReal; dsimp only [q]; grind
      grind
    rcases CReal.mul_eq_zero_iff.mp hmul with hbz | hhz
    · exact hb ((cReal_ofInt_eq_zero_iff pl.b).mp hbz)
    · exact hhpos.2 hhz.symm
  · let q : Pt3 := (p.1, p.2.1, p.2.2 + h)
    have hq : Ball p r q := by
      unfold Ball distSq; dsimp only [q]
      have : (p.1 - p.1) * (p.1 - p.1) +
             (p.2.1 - p.2.1) * (p.2.1 - p.2.1) +
             (p.2.2 - (p.2.2 + h)) * (p.2.2 - (p.2.2 + h)) = h * h := by grind
      rw [this]; exact hhsq
    have hq0 : evalPlaneReal q pl = 0 := hball q hq
    have hmul : CReal.ofRat (pl.c : Rat) * h = 0 := by
      have : evalPlaneReal q pl - evalPlaneReal p pl = CReal.ofRat (pl.c : Rat) * h := by
        unfold evalPlaneReal; dsimp only [q]; grind
      grind
    rcases CReal.mul_eq_zero_iff.mp hmul with hcz | hhz
    · exact hc ((cReal_ofInt_eq_zero_iff pl.c).mp hcz)
    · exact hhpos.2 hhz.symm

private theorem isClosed3_false : IsClosed3 (fun _ : Pt3 => False) := by
  intro p hcl
  obtain ⟨_, _, hf⟩ := hcl (1 : CReal) cReal_zero_lt_one
  exact hf

private theorem emptyInterior3_false : EmptyInterior3 (fun _ : Pt3 => False) := by
  intro p ⟨r, hr, hb⟩
  exact hb p (bsp_ball_self hr)

private theorem not_closure_iff_bsp {K : Set3} {p : Pt3} :
    ¬ Closure K p ↔ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → ¬ K q := by
  constructor
  · intro hnc
    apply Classical.byContradiction
    intro hno
    apply hnc
    intro r hr
    apply Classical.byContradiction
    intro hnone
    apply hno
    exact ⟨r, hr, fun q hq hKq => hnone ⟨q, hq, hKq⟩⟩
  · rintro ⟨r, hr, hout⟩ hc
    obtain ⟨q, hq, hKq⟩ := hc r hr
    exact hout q hq hKq

private theorem exists_min_pos_bsp {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl a, h⟩
  · exact ⟨b, hb, h, CReal.le_refl b⟩

private theorem emptyInterior3_union_closed_bsp {K1 K2 : Set3}
    (hK1c : IsClosed3 K1) (hK1e : EmptyInterior3 K1) (hK2e : EmptyInterior3 K2) :
    EmptyInterior3 (fun p => K1 p ∨ K2 p) := by
  intro p ⟨r, hr, hball⟩
  have hex : ∃ q : Pt3, Ball p r q ∧ ¬ K1 q := by
    apply Classical.byContradiction
    intro hall
    apply hK1e p
    refine ⟨r, hr, fun q hq => Classical.byContradiction fun hn => hall ⟨q, hq, hn⟩⟩
  obtain ⟨q, hq, hnK1q⟩ := hex
  obtain ⟨δ1, hδ1, hout1⟩ := not_closure_iff_bsp.mp (fun hcl => hnK1q (hK1c q hcl))
  obtain ⟨δ2, hδ2, hsub2⟩ := bsp_ball_sub_ball hr hq
  obtain ⟨δ, hδ, hle1, hle2⟩ := exists_min_pos_bsp hδ1 hδ2
  apply hK2e q
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h12 := hball w (hsub2 w (bsp_ball_mono hδ.1 hle2 hw))
  have hn1 := hout1 w (bsp_ball_mono hδ.1 hle1 hw)
  exact h12.elim (fun hk1 => absurd hk1 hn1) id

private theorem isClosed3_closure_bsp (S : Set3) : IsClosed3 (Closure S) := by
  intro p hp r hr
  have hr2 : (0 : CReal) < r / (2 : CReal) := bsp_half_pos hr
  obtain ⟨q, hq, hCq⟩ := hp (r / (2 : CReal)) hr2
  obtain ⟨z, hz, hSz⟩ := hCq (r / (2 : CReal)) hr2
  exact ⟨z, bsp_ball_triangle_half hr hq hz, hSz⟩

private theorem isClosed3_union_bsp {S T : Set3} (hS : IsClosed3 S) (hT : IsClosed3 T) :
    IsClosed3 (fun p => S p ∨ T p) := by
  intro p hcl
  apply Classical.byContradiction
  intro hneither
  have hnS : ¬ S p := fun h => hneither (Or.inl h)
  have hnT : ¬ T p := fun h => hneither (Or.inr h)
  obtain ⟨r1, hr1, h1⟩ := not_closure_iff_bsp.mp (fun h => hnS (hS p h))
  obtain ⟨r2, hr2, h2⟩ := not_closure_iff_bsp.mp (fun h => hnT (hT p h))
  obtain ⟨r, hrpos, hr_le1, hr_le2⟩ := exists_min_pos_bsp hr1 hr2
  obtain ⟨q, hq, hSTq⟩ := hcl r hrpos
  rcases hSTq with hSq | hTq
  · exact h1 q (bsp_ball_mono hrpos.1 hr_le1 hq) hSq
  · exact h2 q (bsp_ball_mono hrpos.1 hr_le2 hq) hTq

private theorem dense_agreement_imp_bsp {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → S p → T p) :
    ∀ p : Pt3, S p → T p := by
  intro p hSp
  have hClIntS : Closure (Interior S) p := (hS p).mp hSp
  apply (hT p).mpr
  intro r hr
  have hr2 : (0 : CReal) < r / (2 : CReal) := bsp_half_pos hr
  obtain ⟨q, hpq, hIntSq⟩ := hClIntS (r / (2 : CReal)) hr2
  obtain ⟨r1, hr1, hBallS⟩ := hIntSq
  obtain ⟨ρ, hρpos, hρ_le_r2, hρ_le_r1⟩ := exists_min_pos_bsp hr2 hr1
  have hex_z : ∃ z : Pt3, Ball q ρ z ∧ ¬ K z := by
    apply Classical.byContradiction
    intro hall
    apply hKemp q
    refine ⟨ρ, hρpos, fun z hz => ?_⟩
    apply Classical.byContradiction
    intro hnKz
    exact hall ⟨z, hz, hnKz⟩
  obtain ⟨z, hqz, hnKz⟩ := hex_z
  have hpz : Ball p r z :=
    bsp_ball_triangle_half hr hpq (bsp_ball_mono hρpos.1 hρ_le_r2 hqz)
  obtain ⟨δ1, hδ1pos, hδ1sub⟩ := bsp_ball_sub_ball hρpos hqz
  obtain ⟨δ2, hδ2pos, hδ2out⟩ := not_closure_iff_bsp.mp (fun hcl => hnKz (hKclosed z hcl))
  obtain ⟨δ, hδpos, hδ_le1, hδ_le2⟩ := exists_min_pos_bsp hδ1pos hδ2pos
  refine ⟨z, hpz, ⟨δ, hδpos, fun w hzw => ?_⟩⟩
  have hqw : Ball q ρ w := hδ1sub w (bsp_ball_mono hδpos.1 hδ_le1 hzw)
  have hSw : S w := hBallS w (bsp_ball_mono hρpos.1 hρ_le_r1 hqw)
  have hnKw : ¬ K w := hδ2out w (bsp_ball_mono hδpos.1 hδ_le2 hzw)
  exact hAgree w hnKw hSw

private theorem dense_agreement_uniqueness_bsp {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3, ¬ K p → (S p ↔ T p)) :
    SetEq3 S T := fun p =>
  ⟨dense_agreement_imp_bsp hS hT hKclosed hKemp (fun q hq h => (hAgree q hq).mp h) p,
   dense_agreement_imp_bsp hT hS hKclosed hKemp (fun q hq h => (hAgree q hq).mpr h) p⟩

private theorem isRegularClosed_regularize_bsp (U : Set3) : IsRegularClosed (Regularize U) := by
  intro p
  constructor
  · intro hp r hr
    obtain ⟨q, hq, ⟨rq, hrq, hqb⟩⟩ := hp r hr
    refine ⟨q, hq, ⟨rq, hrq, fun z hz r2 hr2 => ?_⟩⟩
    obtain ⟨δ, hδ, hsub⟩ := bsp_ball_sub_ball hrq hz
    exact ⟨z, bsp_ball_self hr2, ⟨δ, hδ, fun w hw => hqb w (hsub w hw)⟩⟩
  · intro hp
    apply isClosed3_closure_bsp (Interior U) p
    intro r hr
    obtain ⟨q, hq, ⟨rq, hrq, hqb⟩⟩ := hp r hr
    exact ⟨q, hq, hqb q (bsp_ball_self hrq)⟩

private theorem isRegularClosed_regOp_bsp (op : BoolOp) (S_A S_B : Set3) :
    IsRegularClosed (RegOp op S_A S_B) := by
  cases op <;> exact isRegularClosed_regularize_bsp _

/-- The union of all splitting planes in any `BspTree` is closed in `CReal³`. -/
public theorem bspPlanesSet_isClosed3 : ∀ (t : BspTree), IsClosed3 t.planesSet
  | .leaf _ => isClosed3_false
  | .node pl neg pos =>
      isClosed3_union_bsp (planeZeroSet_isClosed3 pl)
        (isClosed3_union_bsp (bspPlanesSet_isClosed3 neg) (bspPlanesSet_isClosed3 pos))

/-- The union of all splitting planes in any non-degenerate `BspTree` has empty interior. -/
public theorem bspPlanesSet_emptyInterior3 :
    ∀ {t : BspTree}, t.AllNonZero → EmptyInterior3 t.planesSet
  | .leaf _, _ => emptyInterior3_false
  | .node pl neg _, ⟨hpl, hneg, hpos⟩ =>
      emptyInterior3_union_closed_bsp (planeZeroSet_isClosed3 pl) (planeZeroSet_emptyInterior3 hpl)
        (emptyInterior3_union_closed_bsp (bspPlanesSet_isClosed3 neg)
          (bspPlanesSet_emptyInterior3 hneg) (bspPlanesSet_emptyInterior3 hpos))

/-! ## 2. Total Algebraic `BspTree` Boolean Homomorphisms & Exact `Set3` Lifting -/

private theorem interior_inter_bsp {S T : Set3} {p : Pt3}
    (hS : Interior S p) (hT : Interior T p) : Interior (fun q => S q ∧ T q) p := by
  obtain ⟨r1, hr1, hb1⟩ := hS
  obtain ⟨r2, hr2, hb2⟩ := hT
  obtain ⟨r, hr, hle1, hle2⟩ := exists_min_pos_bsp hr1 hr2
  exact ⟨r, hr, fun q hq =>
    ⟨hb1 q (bsp_ball_mono hr.1 hle1 hq), hb2 q (bsp_ball_mono hr.1 hle2 hq)⟩⟩

private theorem interior_mono_bsp {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3}
    (h : Interior S p) : Interior T p := by
  obtain ⟨r, hr, hb⟩ := h
  exact ⟨r, hr, fun q hq => hsub q (hb q hq)⟩

/-- `t.InOpenSet` is an open set in `CReal³`. -/
public theorem bspInOpenSet_open : ∀ (t : BspTree) {p : Pt3},
    t.InOpenSet p → Interior t.InOpenSet p
  | .leaf b, p, hp => ⟨(1 : CReal), cReal_zero_lt_one, fun _ _ => hp⟩
  | .node pl neg pos, p, hp => by
      rcases hp with ⟨hlt, hneg⟩ | ⟨hgt, hpos⟩
      · have h1 := planeNegOpen_open pl hlt
        have h2 := bspInOpenSet_open neg hneg
        exact interior_mono_bsp (fun _ h => Or.inl h) (interior_inter_bsp h1 h2)
      · have h1 := planePosOpen_open pl hgt
        have h2 := bspInOpenSet_open pos hpos
        exact interior_mono_bsp (fun _ h => Or.inr h) (interior_inter_bsp h1 h2)

/-- Outside `t.planesSet`, the complement of `t.InOpenSet` is also open around `p`. -/
public theorem bspInOpenSet_neg_open : ∀ (t : BspTree) {p : Pt3},
    ¬ t.planesSet p → ¬ t.InOpenSet p → Interior (fun q => ¬ t.InOpenSet q) p
  | .leaf b, p, _, hout => ⟨(1 : CReal), cReal_zero_lt_one, fun _ _ => hout⟩
  | .node pl neg pos, p, hoff, hout => by
      have hne : evalPlaneReal p pl ≠ 0 := fun hz => hoff (Or.inl hz)
      have hoffNeg : ¬ neg.planesSet p := fun h => hoff (Or.inr (Or.inl h))
      have hoffPos : ¬ pos.planesSet p := fun h => hoff (Or.inr (Or.inr h))
      rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
      · have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
        have hnNeg : ¬ neg.InOpenSet p := fun h => hout (Or.inl ⟨hlt, h⟩)
        have h1 := planeNegOpen_open pl hlt
        have h2 := bspInOpenSet_neg_open neg hoffNeg hnNeg
        exact interior_mono_bsp (fun q ⟨hqlt, hqn⟩ hmem => by
          rcases hmem with ⟨_, hmemN⟩ | ⟨hqgt, _⟩
          · exact hqn hmemN
          · unfold PlaneNegOpen at hqlt; grind) (interior_inter_bsp h1 h2)
      · have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
        have hnPos : ¬ pos.InOpenSet p := fun h => hout (Or.inr ⟨hgt, h⟩)
        have h1 := planePosOpen_open pl hgt
        have h2 := bspInOpenSet_neg_open pos hoffPos hnPos
        exact interior_mono_bsp (fun q ⟨hqgt, hqp⟩ hmem => by
          rcases hmem with ⟨hqlt, _⟩ | ⟨_, hmemP⟩
          · unfold PlanePosOpen at hqgt; grind
          · exact hqp hmemP) (interior_inter_bsp h1 h2)

/-- Every `BspTree.toSet3` is regular closed in `CReal³`. -/
public theorem bspToSet3_isRegularClosed (t : BspTree) : IsRegularClosed t.toSet3 :=
  isRegularClosed_regularize_bsp t.InOpenSet

/-- Outside `t.planesSet`, `t.toSet3` agrees identically with `t.InOpenSet`. -/
public theorem bspToSet3_iff_inOpenSet_off_planes (t : BspTree) {p : Pt3}
    (hoff : ¬ t.planesSet p) : t.toSet3 p ↔ t.InOpenSet p := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hout
    obtain ⟨r, hr, hball⟩ := bspInOpenSet_neg_open t hoff hout
    obtain ⟨q, hq, hint⟩ := hp r hr
    obtain ⟨rq, hrq, hqball⟩ := hint
    exact hball q hq (hqball q (bsp_ball_self hrq))
  · intro hp r hr
    exact ⟨p, bsp_ball_self hr, bspInOpenSet_open t hp⟩

/-- `bspComplement` preserves `AllNonZero`. -/
public theorem bspComplement_allNonZero : ∀ {t : BspTree}, t.AllNonZero →
    (bspComplement t).AllNonZero
  | .leaf _, _ => trivial
  | .node _ _ _, ⟨hpl, hn, hp⟩ =>
      ⟨hpl, bspComplement_allNonZero hn, bspComplement_allNonZero hp⟩

/-- `bspUnion` preserves `AllNonZero`. -/
public theorem bspUnion_allNonZero : ∀ {a b : BspTree}, a.AllNonZero → b.AllNonZero →
    (bspUnion a b).AllNonZero
  | .leaf true, _, _, _ => trivial
  | .leaf false, _, _, hb => hb
  | .node _ _ _, _, ⟨hpl, hn, hp⟩, hb =>
      ⟨hpl, bspUnion_allNonZero hn hb, bspUnion_allNonZero hp hb⟩

/-- `bspInter` preserves `AllNonZero`. -/
public theorem bspInter_allNonZero : ∀ {a b : BspTree}, a.AllNonZero → b.AllNonZero →
    (bspInter a b).AllNonZero
  | .leaf true, _, _, hb => hb
  | .leaf false, _, _, _ => trivial
  | .node _ _ _, _, ⟨hpl, hn, hp⟩, hb =>
      ⟨hpl, bspInter_allNonZero hn hb, bspInter_allNonZero hp hb⟩

/-- `bspDiff` preserves `AllNonZero`. -/
public theorem bspDiff_allNonZero : ∀ {a b : BspTree}, a.AllNonZero → b.AllNonZero →
    (bspDiff a b).AllNonZero
  | .leaf true, _, _, hb => bspComplement_allNonZero hb
  | .leaf false, _, _, _ => trivial
  | .node _ _ _, _, ⟨hpl, hn, hp⟩, hb =>
      ⟨hpl, bspDiff_allNonZero hn hb, bspDiff_allNonZero hp hb⟩

/-- `bspApplyOp` preserves `AllNonZero`. -/
public theorem bspApplyOp_allNonZero (op : BoolOp) {a b : BspTree}
    (ha : a.AllNonZero) (hb : b.AllNonZero) : (bspApplyOp op a b).AllNonZero := by
  cases op
  · exact bspUnion_allNonZero ha hb
  · exact bspInter_allNonZero ha hb
  · exact bspDiff_allNonZero ha hb

/-- `bspPrune` preserves `AllNonZero`. -/
public theorem bspPrune_allNonZero : ∀ {t : BspTree}, t.AllNonZero → (bspPrune t).AllNonZero
  | .leaf _, _ => trivial
  | .node pl neg pos, ⟨hpl, hn, hp⟩ => by
      have hn' := bspPrune_allNonZero hn
      have hp' := bspPrune_allNonZero hp
      unfold bspPrune
      cases h1 : bspPrune neg <;> cases h2 : bspPrune pos
      · simp only; split
        · trivial
        · exact ⟨hpl, trivial, trivial⟩
      · exact ⟨hpl, h1 ▸ hn', h2 ▸ hp'⟩
      · exact ⟨hpl, h1 ▸ hn', h2 ▸ hp'⟩
      · exact ⟨hpl, h1 ▸ hn', h2 ▸ hp'⟩

/-- Exact off-plane evaluation homomorphism for `bspComplement`. -/
public theorem bspComplement_eval : ∀ (t : BspTree) {p : Pt3},
    ¬ t.planesSet p → ((bspComplement t).InOpenSet p ↔ ¬ t.InOpenSet p)
  | .leaf b, _, _ => by cases b <;> simp [bspComplement, BspTree.InOpenSet]
  | .node pl neg pos, p, hoff => by
      have hne : evalPlaneReal p pl ≠ 0 := fun hz => hoff (Or.inl hz)
      have hNeg := bspComplement_eval neg (p := p) (fun h => hoff (Or.inr (Or.inl h)))
      have hPos := bspComplement_eval pos (p := p) (fun h => hoff (Or.inr (Or.inr h)))
      simp only [bspComplement, BspTree.InOpenSet]
      rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
      · have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
        have hngt := cReal_not_pos_of_neg hlt
        simp [hlt, hngt, hNeg]
      · have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
        have hnlt := cReal_not_neg_of_pos hgt
        simp [hgt, hnlt, hPos]

/-- Exact off-plane evaluation homomorphism for `bspUnion`. -/
public theorem bspUnion_eval : ∀ (a b : BspTree) {p : Pt3},
    ¬ a.planesSet p → ¬ b.planesSet p →
    ((bspUnion a b).InOpenSet p ↔ a.InOpenSet p ∨ b.InOpenSet p)
  | .leaf true, _, _, _, _ => by simp [bspUnion, BspTree.InOpenSet]
  | .leaf false, _, _, _, _ => by simp [bspUnion, BspTree.InOpenSet]
  | .node pl neg pos, b, p, hoffA, hoffB => by
      have hne : evalPlaneReal p pl ≠ 0 := fun hz => hoffA (Or.inl hz)
      have hNeg := bspUnion_eval neg b (p := p) (fun h => hoffA (Or.inr (Or.inl h))) hoffB
      have hPos := bspUnion_eval pos b (p := p) (fun h => hoffA (Or.inr (Or.inr h))) hoffB
      simp only [bspUnion, BspTree.InOpenSet]
      rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
      · have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
        have hngt := cReal_not_pos_of_neg hlt
        simp [hlt, hngt, hNeg]
      · have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
        have hnlt := cReal_not_neg_of_pos hgt
        simp [hgt, hnlt, hPos]

/-- Exact off-plane evaluation homomorphism for `bspInter`. -/
public theorem bspInter_eval : ∀ (a b : BspTree) {p : Pt3},
    ¬ a.planesSet p → ¬ b.planesSet p →
    ((bspInter a b).InOpenSet p ↔ a.InOpenSet p ∧ b.InOpenSet p)
  | .leaf true, _, _, _, _ => by simp [bspInter, BspTree.InOpenSet]
  | .leaf false, _, _, _, _ => by simp [bspInter, BspTree.InOpenSet]
  | .node pl neg pos, b, p, hoffA, hoffB => by
      have hne : evalPlaneReal p pl ≠ 0 := fun hz => hoffA (Or.inl hz)
      have hNeg := bspInter_eval neg b (p := p) (fun h => hoffA (Or.inr (Or.inl h))) hoffB
      have hPos := bspInter_eval pos b (p := p) (fun h => hoffA (Or.inr (Or.inr h))) hoffB
      simp only [bspInter, BspTree.InOpenSet]
      rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
      · have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
        have hngt := cReal_not_pos_of_neg hlt
        simp [hlt, hngt, hNeg]
      · have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
        have hnlt := cReal_not_neg_of_pos hgt
        simp [hgt, hnlt, hPos]

/-- Exact off-plane evaluation homomorphism for `bspDiff`. -/
public theorem bspDiff_eval : ∀ (a b : BspTree) {p : Pt3},
    ¬ a.planesSet p → ¬ b.planesSet p →
    ((bspDiff a b).InOpenSet p ↔ a.InOpenSet p ∧ ¬ b.InOpenSet p)
  | .leaf true, b, p, _, hoffB => by
      simp only [bspDiff, BspTree.InOpenSet, true_and]
      exact bspComplement_eval b hoffB
  | .leaf false, _, _, _, _ => by simp [bspDiff, BspTree.InOpenSet]
  | .node pl neg pos, b, p, hoffA, hoffB => by
      have hne : evalPlaneReal p pl ≠ 0 := fun hz => hoffA (Or.inl hz)
      have hNeg := bspDiff_eval neg b (p := p) (fun h => hoffA (Or.inr (Or.inl h))) hoffB
      have hPos := bspDiff_eval pos b (p := p) (fun h => hoffA (Or.inr (Or.inr h))) hoffB
      simp only [bspDiff, BspTree.InOpenSet]
      rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
      · have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
        have hngt := cReal_not_pos_of_neg hlt
        simp [hlt, hngt, hNeg]
      · have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
        have hnlt := cReal_not_neg_of_pos hgt
        simp [hgt, hnlt, hPos]

/-- Unified exact off-plane evaluation homomorphism for `bspApplyOp`. -/
public theorem bspApplyOp_eval (op : BoolOp) (a b : BspTree) {p : Pt3}
    (hoffA : ¬ a.planesSet p) (hoffB : ¬ b.planesSet p) :
    (bspApplyOp op a b).InOpenSet p ↔
      match op with
      | .union => a.InOpenSet p ∨ b.InOpenSet p
      | .inter => a.InOpenSet p ∧ b.InOpenSet p
      | .diff  => a.InOpenSet p ∧ ¬ b.InOpenSet p := by
  cases op
  · exact bspUnion_eval a b hoffA hoffB
  · exact bspInter_eval a b hoffA hoffB
  · exact bspDiff_eval a b hoffA hoffB

/-- Exact off-plane evaluation preservation for `bspPrune`. -/
public theorem bspPrune_eval : ∀ (t : BspTree) {p : Pt3},
    ¬ t.planesSet p → ((bspPrune t).InOpenSet p ↔ t.InOpenSet p)
  | .leaf _, _, _ => Iff.rfl
  | .node pl neg pos, p, hoff => by
      have hne : evalPlaneReal p pl ≠ 0 := fun hz => hoff (Or.inl hz)
      have hNeg := bspPrune_eval neg (p := p) (fun h => hoff (Or.inr (Or.inl h)))
      have hPos := bspPrune_eval pos (p := p) (fun h => hoff (Or.inr (Or.inr h)))
      have hNode : (BspTree.node pl (bspPrune neg) (bspPrune pos)).InOpenSet p ↔
          (BspTree.node pl neg pos).InOpenSet p := by
        simp only [BspTree.InOpenSet, hNeg, hPos]
      unfold bspPrune
      cases h1 : bspPrune neg <;> cases h2 : bspPrune pos
      · simp only
        split
        · rename_i heq
          have hb : _ = _ := beq_iff_eq.mp heq
          subst hb
          rw [← hNode, h1, h2]
          simp only [BspTree.InOpenSet]
          rcases CReal.le_total (evalPlaneReal p pl) (0 : CReal) with hle | hge
          · have hlt : evalPlaneReal p pl < (0 : CReal) := ⟨hle, hne⟩
            have hngt := cReal_not_pos_of_neg hlt
            simp [hlt, hngt]
          · have hgt : (0 : CReal) < evalPlaneReal p pl := ⟨hge, fun h => hne h.symm⟩
            have hnlt := cReal_not_neg_of_pos hgt
            simp [hgt, hnlt]
        · rw [← hNode, h1, h2]
      · rw [← hNode, h1, h2]
      · rw [← hNode, h1, h2]
      · rw [← hNode, h1, h2]

private theorem bspComplement_planesSet : ∀ (t : BspTree) (p : Pt3),
    (bspComplement t).planesSet p ↔ t.planesSet p
  | .leaf _, _ => Iff.rfl
  | .node _ neg pos, p => by
      simp only [bspComplement, BspTree.planesSet, bspComplement_planesSet neg p,
        bspComplement_planesSet pos p]

private theorem bspUnion_planesSet_sub : ∀ (a b : BspTree) (p : Pt3),
    (bspUnion a b).planesSet p → a.planesSet p ∨ b.planesSet p
  | .leaf true, _, _, h => False.elim h
  | .leaf false, _, _, h => Or.inr h
  | .node _ neg pos, b, p, h => by
      rcases h with hpl | hn | hp
      · exact Or.inl (Or.inl hpl)
      · exact (bspUnion_planesSet_sub neg b p hn).imp (fun x => Or.inr (Or.inl x)) id
      · exact (bspUnion_planesSet_sub pos b p hp).imp (fun x => Or.inr (Or.inr x)) id

private theorem bspInter_planesSet_sub : ∀ (a b : BspTree) (p : Pt3),
    (bspInter a b).planesSet p → a.planesSet p ∨ b.planesSet p
  | .leaf true, _, _, h => Or.inr h
  | .leaf false, _, _, h => False.elim h
  | .node _ neg pos, b, p, h => by
      rcases h with hpl | hn | hp
      · exact Or.inl (Or.inl hpl)
      · exact (bspInter_planesSet_sub neg b p hn).imp (fun x => Or.inr (Or.inl x)) id
      · exact (bspInter_planesSet_sub pos b p hp).imp (fun x => Or.inr (Or.inr x)) id

private theorem bspDiff_planesSet_sub : ∀ (a b : BspTree) (p : Pt3),
    (bspDiff a b).planesSet p → a.planesSet p ∨ b.planesSet p
  | .leaf true, b, p, h => Or.inr ((bspComplement_planesSet b p).mp h)
  | .leaf false, _, _, h => False.elim h
  | .node _ neg pos, b, p, h => by
      rcases h with hpl | hn | hp
      · exact Or.inl (Or.inl hpl)
      · exact (bspDiff_planesSet_sub neg b p hn).imp (fun x => Or.inr (Or.inl x)) id
      · exact (bspDiff_planesSet_sub pos b p hp).imp (fun x => Or.inr (Or.inr x)) id

private theorem bspPrune_planesSet_sub : ∀ (t : BspTree) (p : Pt3),
    (bspPrune t).planesSet p → t.planesSet p
  | .leaf _, _, h => h
  | .node pl neg pos, p, h => by
      unfold bspPrune at h
      cases h1 : bspPrune neg <;> cases h2 : bspPrune pos <;> rw [h1, h2] at h
      · dsimp only at h
        split at h
        · exact False.elim h
        · rcases h with hpl | hn | hp
          · exact Or.inl hpl
          · exact False.elim hn
          · exact False.elim hp
      · rcases h with hpl | hn | hp
        · exact Or.inl hpl
        · exact False.elim hn
        · exact Or.inr (Or.inr (bspPrune_planesSet_sub pos p (h2 ▸ hp)))
      · rcases h with hpl | hn | hp
        · exact Or.inl hpl
        · exact Or.inr (Or.inl (bspPrune_planesSet_sub neg p (h1 ▸ hn)))
        · exact False.elim hp
      · rcases h with hpl | hn | hp
        · exact Or.inl hpl
        · exact Or.inr (Or.inl (bspPrune_planesSet_sub neg p (h1 ▸ hn)))
        · exact Or.inr (Or.inr (bspPrune_planesSet_sub pos p (h2 ▸ hp)))

private theorem regularize_iff_of_open_local {U : Set3} {p : Pt3}
    (hopen : Interior U p) : Regularize U p :=
  fun _ hr => ⟨p, bsp_ball_self hr, hopen⟩

private theorem not_regularize_of_open_comp {U : Set3} {p : Pt3}
    (hopen : Interior (fun q => ¬ U q) p) : ¬ Regularize U p := by
  intro hreg
  obtain ⟨r, hr, hball⟩ := hopen
  obtain ⟨q, hq, hint⟩ := hreg r hr
  obtain ⟨rq, hrq, hqball⟩ := hint
  exact hball q hq (hqball q (bsp_ball_self hrq))

private theorem regOp_iff_off_planes (op : BoolOp) (a b : BspTree) {p : Pt3}
    (hoffA : ¬ a.planesSet p) (hoffB : ¬ b.planesSet p) :
    RegOp op a.toSet3 b.toSet3 p ↔
      match op with
      | .union => a.InOpenSet p ∨ b.InOpenSet p
      | .inter => a.InOpenSet p ∧ b.InOpenSet p
      | .diff  => a.InOpenSet p ∧ ¬ b.InOpenSet p := by
  have hA_iff := bspToSet3_iff_inOpenSet_off_planes a hoffA
  have hB_iff := bspToSet3_iff_inOpenSet_off_planes b hoffB
  have hInA_open : a.InOpenSet p → Interior a.toSet3 p := fun h =>
    interior_mono_bsp (fun q hq => fun _ hr => ⟨q, bsp_ball_self hr, bspInOpenSet_open a hq⟩)
      (bspInOpenSet_open a h)
  have hOutA_open : ¬ a.InOpenSet p → Interior (fun q => ¬ a.toSet3 q) p := fun h => by
    obtain ⟨r, hr, hb⟩ := bspInOpenSet_neg_open a hoffA h
    refine ⟨r, hr, fun q hq hAq => ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := bsp_ball_sub_ball hr hq
    obtain ⟨z, hz, hint⟩ := hAq δ hδ
    obtain ⟨rz, hrz, hzb⟩ := hint
    exact hb z (hsub z hz) (hzb z (bsp_ball_self hrz))
  have hInB_open : b.InOpenSet p → Interior b.toSet3 p := fun h =>
    interior_mono_bsp (fun q hq => fun _ hr => ⟨q, bsp_ball_self hr, bspInOpenSet_open b hq⟩)
      (bspInOpenSet_open b h)
  have hOutB_open : ¬ b.InOpenSet p → Interior (fun q => ¬ b.toSet3 q) p := fun h => by
    obtain ⟨r, hr, hb⟩ := bspInOpenSet_neg_open b hoffB h
    refine ⟨r, hr, fun q hq hBq => ?_⟩
    obtain ⟨δ, hδ, hsub⟩ := bsp_ball_sub_ball hr hq
    obtain ⟨z, hz, hint⟩ := hBq δ hδ
    obtain ⟨rz, hrz, hzb⟩ := hint
    exact hb z (hsub z hz) (hzb z (bsp_ball_self hrz))
  cases op
  · simp only [RegOp, RegUnion]
    by_cases hA : a.InOpenSet p
    · exact ⟨fun _ => Or.inl hA, fun _ =>
        regularize_iff_of_open_local (interior_mono_bsp (fun _ h => Or.inl h) (hInA_open hA))⟩
    · by_cases hB : b.InOpenSet p
      · exact ⟨fun _ => Or.inr hB, fun _ =>
          regularize_iff_of_open_local (interior_mono_bsp (fun _ h => Or.inr h) (hInB_open hB))⟩
      · have hboth : Interior (fun q => ¬ (a.toSet3 q ∨ b.toSet3 q)) p :=
          interior_mono_bsp (fun _ ⟨hna, hnb⟩ h => h.elim hna hnb)
            (interior_inter_bsp (hOutA_open hA) (hOutB_open hB))
        exact ⟨fun hr => False.elim (not_regularize_of_open_comp hboth hr),
               fun h => h.elim (fun x => False.elim (hA x)) (fun x => False.elim (hB x))⟩
  · simp only [RegOp, RegInter]
    by_cases hA : a.InOpenSet p
    · by_cases hB : b.InOpenSet p
      · exact ⟨fun _ => ⟨hA, hB⟩, fun _ =>
          regularize_iff_of_open_local (interior_inter_bsp (hInA_open hA) (hInB_open hB))⟩
      · have hnot : Interior (fun q => ¬ (a.toSet3 q ∧ b.toSet3 q)) p :=
          interior_mono_bsp (fun _ hnb ⟨_, hb⟩ => hnb hb) (hOutB_open hB)
        exact ⟨fun hr => False.elim (not_regularize_of_open_comp hnot hr),
               fun ⟨_, hb⟩ => False.elim (hB hb)⟩
    · have hnot : Interior (fun q => ¬ (a.toSet3 q ∧ b.toSet3 q)) p :=
        interior_mono_bsp (fun _ hna ⟨ha, _⟩ => hna ha) (hOutA_open hA)
      exact ⟨fun hr => False.elim (not_regularize_of_open_comp hnot hr),
             fun ⟨ha, _⟩ => False.elim (hA ha)⟩
  · simp only [RegOp, RegDiff]
    by_cases hA : a.InOpenSet p
    · by_cases hB : b.InOpenSet p
      · have hnot : Interior (fun q => ¬ (a.toSet3 q ∧ ¬ b.toSet3 q)) p :=
          interior_mono_bsp (fun _ hb ⟨_, hnb⟩ => hnb hb) (hInB_open hB)
        exact ⟨fun hr => False.elim (not_regularize_of_open_comp hnot hr),
               fun ⟨_, hnb⟩ => False.elim (hnb hB)⟩
      · exact ⟨fun _ => ⟨hA, hB⟩, fun _ =>
          regularize_iff_of_open_local (interior_inter_bsp (hInA_open hA) (hOutB_open hB))⟩
    · have hnot : Interior (fun q => ¬ (a.toSet3 q ∧ ¬ b.toSet3 q)) p :=
        interior_mono_bsp (fun _ hna ⟨ha, _⟩ => hna ha) (hOutA_open hA)
      exact ⟨fun hr => False.elim (not_regularize_of_open_comp hnot hr),
             fun ⟨ha, _⟩ => False.elim (hA ha)⟩

/-- **Exact Full-`ℝ³` Regularized `Set3` Complement Homomorphism.** -/
public theorem bspComplement_toSet3 {t : BspTree} (ht : t.AllNonZero) :
    SetEq3 (bspComplement t).toSet3 (Regularize (fun p => ¬ t.toSet3 p)) := by
  refine dense_agreement_uniqueness_bsp
    (bspToSet3_isRegularClosed (bspComplement t))
    (isRegularClosed_regularize_bsp _)
    (bspPlanesSet_isClosed3 t)
    (bspPlanesSet_emptyInterior3 ht) ?_
  intro p hoff
  have hoffC : ¬ (bspComplement t).planesSet p := fun h =>
    hoff ((bspComplement_planesSet t p).mp h)
  rw [bspToSet3_iff_inOpenSet_off_planes (bspComplement t) hoffC, bspComplement_eval t hoff]
  by_cases hIn : t.InOpenSet p
  · have hInOpen : Interior t.toSet3 p :=
      interior_mono_bsp (fun q hq => fun _ hr => ⟨q, bsp_ball_self hr, bspInOpenSet_open t hq⟩)
        (bspInOpenSet_open t hIn)
    have hNot : ¬ Regularize (fun q => ¬ t.toSet3 q) p :=
      not_regularize_of_open_comp (interior_mono_bsp (fun _ h hn => hn h) hInOpen)
    exact ⟨fun h => False.elim (h hIn), fun hr => False.elim (hNot hr)⟩
  · have hOutOpen : Interior (fun q => ¬ t.toSet3 q) p := by
      obtain ⟨r, hr, hb⟩ := bspInOpenSet_neg_open t hoff hIn
      refine ⟨r, hr, fun q hq hTq => ?_⟩
      obtain ⟨δ, hδ, hsub⟩ := bsp_ball_sub_ball hr hq
      obtain ⟨z, hz, hint⟩ := hTq δ hδ
      obtain ⟨rz, hrz, hzb⟩ := hint
      exact hb z (hsub z hz) (hzb z (bsp_ball_self hrz))
    exact ⟨fun _ => regularize_iff_of_open_local hOutOpen, fun _ => hIn⟩

/-- **Exact Full-`ℝ³` Regularized `Set3` Boolean Homomorphism (`bspApplyOp`).**
For ALL non-degenerate `A, B : BspTree` (including identical/coplanar planes, flipped normals,
touching faces/edges/vertices, nested cavities, and empty/universal solids), `bspApplyOp op A B`
denotes LITERALLY `RegOp op A.toSet3 B.toSet3` at every point of `ℝ³`! -/
public theorem bspApplyOp_toSet3 (op : BoolOp) {a b : BspTree}
    (ha : a.AllNonZero) (hb : b.AllNonZero) :
    SetEq3 (bspApplyOp op a b).toSet3 (RegOp op a.toSet3 b.toSet3) := by
  let K : Set3 := fun p => a.planesSet p ∨ b.planesSet p
  refine dense_agreement_uniqueness_bsp
    (bspToSet3_isRegularClosed (bspApplyOp op a b))
    (isRegularClosed_regOp_bsp op a.toSet3 b.toSet3)
    (isClosed3_union_bsp (bspPlanesSet_isClosed3 a) (bspPlanesSet_isClosed3 b))
    (emptyInterior3_union_closed_bsp (bspPlanesSet_isClosed3 a)
      (bspPlanesSet_emptyInterior3 ha) (bspPlanesSet_emptyInterior3 hb)) ?_
  intro p hoffK
  have hoffA : ¬ a.planesSet p := fun h => hoffK (Or.inl h)
  have hoffB : ¬ b.planesSet p := fun h => hoffK (Or.inr h)
  have hoffOp : ¬ (bspApplyOp op a b).planesSet p := fun h => by
    cases op
    · exact hoffK (bspUnion_planesSet_sub a b p h)
    · exact hoffK (bspInter_planesSet_sub a b p h)
    · exact hoffK (bspDiff_planesSet_sub a b p h)
  rw [bspToSet3_iff_inOpenSet_off_planes (bspApplyOp op a b) hoffOp,
      bspApplyOp_eval op a b hoffA hoffB,
      regOp_iff_off_planes op a b hoffA hoffB]

/-- **Exact Full-`ℝ³` Regularized `Set3` Union Homomorphism.** -/
public theorem bspUnion_toSet3 {a b : BspTree} (ha : a.AllNonZero) (hb : b.AllNonZero) :
    SetEq3 (bspUnion a b).toSet3 (RegUnion a.toSet3 b.toSet3) :=
  bspApplyOp_toSet3 .union ha hb

/-- **Exact Full-`ℝ³` Regularized `Set3` Intersection Homomorphism.** -/
public theorem bspInter_toSet3 {a b : BspTree} (ha : a.AllNonZero) (hb : b.AllNonZero) :
    SetEq3 (bspInter a b).toSet3 (RegInter a.toSet3 b.toSet3) :=
  bspApplyOp_toSet3 .inter ha hb

/-- **Exact Full-`ℝ³` Regularized `Set3` Difference Homomorphism.** -/
public theorem bspDiff_toSet3 {a b : BspTree} (ha : a.AllNonZero) (hb : b.AllNonZero) :
    SetEq3 (bspDiff a b).toSet3 (RegDiff a.toSet3 b.toSet3) :=
  bspApplyOp_toSet3 .diff ha hb

/-- **Exact Full-`ℝ³` Regularized `Set3` Pruning Equivalence.** -/
public theorem bspPrune_toSet3 {t : BspTree} (ht : t.AllNonZero) :
    SetEq3 (bspPrune t).toSet3 t.toSet3 := by
  refine dense_agreement_uniqueness_bsp
    (bspToSet3_isRegularClosed (bspPrune t))
    (bspToSet3_isRegularClosed t)
    (bspPlanesSet_isClosed3 t)
    (bspPlanesSet_emptyInterior3 ht) ?_
  intro p hoff
  have hoffP : ¬ (bspPrune t).planesSet p := fun h => hoff (bspPrune_planesSet_sub t p h)
  rw [bspToSet3_iff_inOpenSet_off_planes (bspPrune t) hoffP,
      bspToSet3_iff_inOpenSet_off_planes t hoff,
      bspPrune_eval t hoff]

/-- Algebraic `Set3` identity: `A \ A = ∅` for every non-degenerate BSP solid `A`. -/
public theorem bspDiff_self_empty {a : BspTree} (ha : a.AllNonZero) :
    SetEq3 (bspDiff a a).toSet3 (fun _ => False) := by
  have h1 := bspDiff_toSet3 ha ha
  intro p
  rw [h1 p]
  constructor
  · intro hr
    obtain ⟨q, _, ⟨rq, hrq, hqb⟩⟩ := hr (1 : CReal) cReal_zero_lt_one
    have ⟨hA, hnA⟩ := hqb q (bsp_ball_self hrq)
    exact hnA hA
  · intro hf; exact False.elim hf

/-- Algebraic `Set3` identity: `A ∪ A = A` for every non-degenerate BSP solid `A`. -/
public theorem bspUnion_self_idemp {a : BspTree} (ha : a.AllNonZero) :
    SetEq3 (bspUnion a a).toSet3 a.toSet3 := by
  refine dense_agreement_uniqueness_bsp
    (bspToSet3_isRegularClosed (bspUnion a a))
    (bspToSet3_isRegularClosed a)
    (bspPlanesSet_isClosed3 a)
    (bspPlanesSet_emptyInterior3 ha) ?_
  intro p hoff
  have hoffU : ¬ (bspUnion a a).planesSet p := fun h =>
    (bspUnion_planesSet_sub a a p h).elim hoff hoff
  rw [bspToSet3_iff_inOpenSet_off_planes (bspUnion a a) hoffU,
      bspToSet3_iff_inOpenSet_off_planes a hoff,
      bspUnion_eval a a hoff hoff]
  exact ⟨fun h => h.elim id id, Or.inl⟩

/-- Algebraic `Set3` identity: `A ∩ A = A` for every non-degenerate BSP solid `A`. -/
public theorem bspInter_self_idemp {a : BspTree} (ha : a.AllNonZero) :
    SetEq3 (bspInter a a).toSet3 a.toSet3 := by
  refine dense_agreement_uniqueness_bsp
    (bspToSet3_isRegularClosed (bspInter a a))
    (bspToSet3_isRegularClosed a)
    (bspPlanesSet_isClosed3 a)
    (bspPlanesSet_emptyInterior3 ha) ?_
  intro p hoff
  have hoffI : ¬ (bspInter a a).planesSet p := fun h =>
    (bspInter_planesSet_sub a a p h).elim hoff hoff
  rw [bspToSet3_iff_inOpenSet_off_planes (bspInter a a) hoffI,
      bspToSet3_iff_inOpenSet_off_planes a hoff,
      bspInter_eval a a hoff hoff]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-! ## 3. Flat Topological-DAG Decoding, Point-in-Tree, Graft & Bottom-Up Prune Equivalence -/

private theorem getD_node_eq (nodes : List Bsp3DNodeModel) {i : Nat} (hi : i < nodes.length) :
    nodes.getD i default = nodes[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Fuel independence of `flatToBspTreeAux` on well-formed topological DAGs (`child > idx`). -/
public theorem flatToBspTreeAux_fuel_indep {nodes : List Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf nodes) :
    ∀ (d idx f1 f2 : Nat),
      idx < nodes.length → nodes.length - idx ≤ d → d ≤ f1 → d ≤ f2 →
      flatToBspTreeAux nodes f1 idx = flatToBspTreeAux nodes f2 idx
  | 0, idx, _, _, hi, hd, _, _ => by omega
  | d + 1, idx, f1, f2, hi, hd, hf1, hf2 => by
      obtain ⟨k1, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨k2, rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
      simp only [flatToBspTreeAux, getD_node_eq nodes hi]
      rcases hwf.2.2 idx hi with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · simp [hL]
      · simp only [hL, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        congr 1
        · exact flatToBspTreeAux_fuel_indep hwf d _ k1 k2 hcnLt (by omega) (by omega) (by omega)
        · exact flatToBspTreeAux_fuel_indep hwf d _ k1 k2 hcpLt (by omega) (by omega) (by omega)

/-- Exact unfolding of `flatToBspTree nodes idx` for any node `idx < nodes.length`. -/
public theorem flatToBspTree_unfold {nodes : List Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf nodes) {idx : Nat} (hi : idx < nodes.length) :
    let nd := nodes[idx]'hi
    flatToBspTree nodes idx =
      if nd.isLeaf = 1 then .leaf (nd.solid == 1)
      else .node nd.plane (flatToBspTree nodes nd.childNeg) (flatToBspTree nodes nd.childPos) := by
  dsimp only
  unfold flatToBspTree
  have hpos : 0 < nodes.length := hwf.1
  obtain ⟨k, hk⟩ : ∃ k, nodes.length = k + 1 := ⟨nodes.length - 1, by omega⟩
  have hUnf : flatToBspTreeAux nodes nodes.length idx =
      flatToBspTreeAux nodes (k + 1) idx := by rw [hk]
  rw [hUnf]
  simp only [flatToBspTreeAux, getD_node_eq nodes hi]
  rcases hwf.2.2 idx hi with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
  · simp [hL]
  · simp only [hL, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    congr 1
    · exact flatToBspTreeAux_fuel_indep hwf (nodes.length - (nodes[idx]'hi).childNeg) _ k
        nodes.length hcnLt (Nat.le_refl _) (by omega) (by omega)
    · exact flatToBspTreeAux_fuel_indep hwf (nodes.length - (nodes[idx]'hi).childPos) _ k
        nodes.length hcpLt (Nat.le_refl _) (by omega) (by omega)

private theorem flatToBspTree_allNonZero_aux {nodes : List Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf nodes) :
    ∀ (d idx : Nat), idx < nodes.length → nodes.length - idx ≤ d →
      (flatToBspTree nodes idx).AllNonZero
  | 0, idx, hi, hd => by omega
  | d + 1, idx, hi, hd => by
      rw [flatToBspTree_unfold hwf hi]
      rcases hwf.2.2 idx hi with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, hBnd⟩
      · simp [hL, BspTree.AllNonZero]
      · simp only [hL, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.AllNonZero]
        exact ⟨hBnd.2.2.2.2.2.2.2.2,
          flatToBspTree_allNonZero_aux hwf d _ hcnLt (by omega),
          flatToBspTree_allNonZero_aux hwf d _ hcpLt (by omega)⟩

/-- Every well-formed flat topological DAG decodes to a non-degenerate `BspTree`. -/
public theorem flatToBspTree_allNonZero {nodes : List Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf nodes) {idx : Nat} (hi : idx < nodes.length) :
    (flatToBspTree nodes idx).AllNonZero :=
  flatToBspTree_allNonZero_aux hwf (nodes.length - idx) idx hi (Nat.le_refl _)

/-- **Soundness of deterministic integer point-in-tree classification (`bspTreeEvalInt`):**
* `1` certifies strict interior `Interior t.toSet3 (pt3OfInt p)`,
* `0` certifies strict exterior `¬ t.toSet3 (pt3OfInt p)`,
* `2` certifies on-plane witness `t.planesSet (pt3OfInt p)`. -/
public theorem bspTreeEvalInt_sound : ∀ (t : BspTree) (p : Pt3Int),
    (bspTreeEvalInt t p = 1 → t.InOpenSet (pt3OfInt p) ∧ Interior t.toSet3 (pt3OfInt p)) ∧
    (bspTreeEvalInt t p = 0 → ¬ t.InOpenSet (pt3OfInt p) ∧ ¬ t.toSet3 (pt3OfInt p)) ∧
    (bspTreeEvalInt t p = 2 → t.planesSet (pt3OfInt p)) ∧
    (bspTreeEvalInt t p = 0 ∨ bspTreeEvalInt t p = 1 ∨ bspTreeEvalInt t p = 2)
  | .leaf b, p => by
      cases b
      · refine ⟨fun h => by simp [bspTreeEvalInt] at h, fun _ => ?_,
                fun h => by simp [bspTreeEvalInt] at h, Or.inl rfl⟩
        refine ⟨by simp [BspTree.InOpenSet], fun hr => ?_⟩
        obtain ⟨q, _, ⟨rq, hrq, hqb⟩⟩ := hr (1 : CReal) cReal_zero_lt_one
        have h := hqb q (bsp_ball_self hrq)
        simp [BspTree.InOpenSet] at h
      · refine ⟨fun _ => ?_, fun h => by simp [bspTreeEvalInt] at h,
                fun h => by simp [bspTreeEvalInt] at h, Or.inr (Or.inl rfl)⟩
        refine ⟨by simp [BspTree.InOpenSet],
                ⟨(1 : CReal), cReal_zero_lt_one, fun q _ _ hr =>
                  ⟨q, bsp_ball_self hr, (1 : CReal), cReal_zero_lt_one, fun _ _ => rfl⟩⟩⟩
  | .node pl neg pos, p => by
      have hEval := evalPlaneReal_pt3OfInt p pl
      have hNeg := bspTreeEvalInt_sound neg p
      have hPos := bspTreeEvalInt_sound pos p
      unfold bspTreeEvalInt
      by_cases hlt : evalPlaneInt p pl < 0
      · have hltR : evalPlaneReal (pt3OfInt p) pl < (0 : CReal) := by
          rw [hEval]
          exact (bsp_ofRat_lt_iff _ 0).mpr (by exact Rat.intCast_lt_intCast.mpr hlt)
        have hngtR : ¬ (0 : CReal) < evalPlaneReal (pt3OfInt p) pl := by grind
        simp only [hlt, ↓reduceIte]
        refine ⟨fun h1 => ?_, fun h0 => ?_, fun h2 => Or.inr (Or.inl (hNeg.2.2.1 h2)), hNeg.2.2.2⟩
        · obtain ⟨hIn, hInt⟩ := hNeg.1 h1
          have hOpen : (BspTree.node pl neg pos).InOpenSet (pt3OfInt p) := Or.inl ⟨hltR, hIn⟩
          refine ⟨hOpen, ?_⟩
          exact interior_mono_bsp
            (fun q hq _ hr => ⟨q, bsp_ball_self hr, bspInOpenSet_open _ hq⟩)
            (bspInOpenSet_open _ hOpen)
        · obtain ⟨hOut, hNotSet⟩ := hNeg.2.1 h0
          refine ⟨fun hm => hm.elim (fun ⟨_, h⟩ => hOut h) (fun ⟨hgt, _⟩ => hngtR hgt), ?_⟩
          intro hSet
          obtain ⟨r1, hr1, hb1⟩ := planeNegOpen_open pl hltR
          apply hNotSet
          intro r hr
          obtain ⟨ρ, hρ, hle1, hle2⟩ := exists_min_pos_bsp hr1 hr
          obtain ⟨q, hq, ⟨rq, hrq, hqb⟩⟩ := hSet ρ hρ
          obtain ⟨δ, hδ, hsub⟩ := bsp_ball_sub_ball hρ hq
          obtain ⟨ε, hε, hleδ, hlerq⟩ := exists_min_pos_bsp hδ hrq
          refine ⟨q, bsp_ball_mono hρ.1 hle2 hq, ⟨ε, hε, fun z hz => ?_⟩⟩
          have hzNeg : evalPlaneReal z pl < (0 : CReal) :=
            hb1 z (bsp_ball_mono hρ.1 hle1 (hsub z (bsp_ball_mono hε.1 hleδ hz)))
          have hzIn := hqb z (bsp_ball_mono hε.1 hlerq hz)
          rcases hzIn with ⟨_, hzN⟩ | ⟨hzGt, _⟩
          · exact hzN
          · grind
      · by_cases hgt : 0 < evalPlaneInt p pl
        · have hgtR : (0 : CReal) < evalPlaneReal (pt3OfInt p) pl := by
            rw [hEval]
            exact (bsp_ofRat_lt_iff 0 _).mpr (by exact Rat.intCast_lt_intCast.mpr hgt)
          have hnltR : ¬ evalPlaneReal (pt3OfInt p) pl < (0 : CReal) := by grind
          simp only [hlt, hgt, ↓reduceIte]
          refine ⟨fun h1 => ?_, fun h0 => ?_,
                  fun h2 => Or.inr (Or.inr (hPos.2.2.1 h2)), hPos.2.2.2⟩
          · obtain ⟨hIn, _⟩ := hPos.1 h1
            have hOpen : (BspTree.node pl neg pos).InOpenSet (pt3OfInt p) := Or.inr ⟨hgtR, hIn⟩
            refine ⟨hOpen, ?_⟩
            exact interior_mono_bsp
              (fun q hq _ hr => ⟨q, bsp_ball_self hr, bspInOpenSet_open _ hq⟩)
              (bspInOpenSet_open _ hOpen)
          · obtain ⟨hOut, hNotSet⟩ := hPos.2.1 h0
            refine ⟨fun hm => hm.elim (fun ⟨hlt', _⟩ => hnltR hlt') (fun ⟨_, h⟩ => hOut h), ?_⟩
            intro hSet
            obtain ⟨r1, hr1, hb1⟩ := planePosOpen_open pl hgtR
            apply hNotSet
            intro r hr
            obtain ⟨ρ, hρ, hle1, hle2⟩ := exists_min_pos_bsp hr1 hr
            obtain ⟨q, hq, ⟨rq, hrq, hqb⟩⟩ := hSet ρ hρ
            obtain ⟨δ, hδ, hsub⟩ := bsp_ball_sub_ball hρ hq
            obtain ⟨ε, hε, hleδ, hlerq⟩ := exists_min_pos_bsp hδ hrq
            refine ⟨q, bsp_ball_mono hρ.1 hle2 hq, ⟨ε, hε, fun z hz => ?_⟩⟩
            have hzPos : (0 : CReal) < evalPlaneReal z pl :=
              hb1 z (bsp_ball_mono hρ.1 hle1 (hsub z (bsp_ball_mono hε.1 hleδ hz)))
            have hzIn := hqb z (bsp_ball_mono hε.1 hlerq hz)
            rcases hzIn with ⟨hzLt, _⟩ | ⟨_, hzP⟩
            · grind
            · exact hzP
        · have hz : evalPlaneInt p pl = 0 := by omega
          simp only [hlt, hgt, ↓reduceIte]
          refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
                  Or.inr (Or.inr trivial)⟩
          exact Or.inl (by unfold PlaneZeroSet; rw [hEval, hz]; rfl)

/-- Flat complement preserves `Bsp3DFlatWf`. -/
public theorem bsp3dCompNodes_wf {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes) :
    Bsp3DFlatWf (bsp3dCompNodes nodes) := by
  refine ⟨by simp [bsp3dCompNodes, hwf.1], by simp [bsp3dCompNodes, hwf.2.1], ?_⟩
  intro i hi
  have hi' : i < nodes.length := by simpa [bsp3dCompNodes] using hi
  simp only [bsp3dCompNodes, List.length_map, List.getElem_map, bsp3dCompNode]
  rcases hwf.2.2 i hi' with ⟨hL, hS, hcn, hcp⟩ | ⟨hL, hS, hcnGt, hcnLt, hcpGt, hcpLt, hBnd⟩
  · left; simp only [hL, beq_self_eq_true, ↓reduceIte]; exact ⟨trivial, by omega, hcn, hcp⟩
  · right; simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hS, hcnGt, hcnLt, hcpGt, hcpLt, hBnd⟩

private theorem flatToBspTree_comp_aux {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes) :
    ∀ (d idx : Nat), idx < nodes.length → nodes.length - idx ≤ d →
      flatToBspTree (bsp3dCompNodes nodes) idx = bspComplement (flatToBspTree nodes idx)
  | 0, idx, hi, hd => by omega
  | d + 1, idx, hi, hd => by
      have hwfC := bsp3dCompNodes_wf hwf
      have hiC : idx < (bsp3dCompNodes nodes).length := by simpa [bsp3dCompNodes] using hi
      rw [flatToBspTree_unfold hwfC hiC, flatToBspTree_unfold hwf hi]
      simp only [bsp3dCompNodes, List.getElem_map, bsp3dCompNode]
      rcases hwf.2.2 idx hi with ⟨hL, hS, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · simp only [hL, beq_self_eq_true, ↓reduceIte, bspComplement]
        have hEq : (1 - (nodes[idx]'hi).solid == 1) = !((nodes[idx]'hi).solid == 1) := by
          cases h : (nodes[idx]'hi).solid with
          | zero => decide
          | succ n =>
            have : n = 0 := by omega
            subst this; decide
        rw [hEq]
      · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
                   show (0 : Nat) ≠ 1 by decide, ↓reduceIte, bspComplement]
        congr 1
        · exact flatToBspTree_comp_aux hwf d _ hcnLt (by omega)
        · exact flatToBspTree_comp_aux hwf d _ hcpLt (by omega)

/-- Exact flat-array complement correspondence. -/
public theorem flatToBspTree_comp {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes)
    {idx : Nat} (hi : idx < nodes.length) :
    flatToBspTree (bsp3dCompNodes nodes) idx = bspComplement (flatToBspTree nodes idx) :=
  flatToBspTree_comp_aux hwf (nodes.length - idx) idx hi (Nat.le_refl _)

/-- Linear-space topological-DAG grafting preserves `Bsp3DFlatWf`. -/
public theorem bsp3dGraftNodes_wf {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (_hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    Bsp3DFlatWf (bsp3dGraftNodes a b op) := by
  have hlen : (bsp3dGraftNodes a b op).length = a.length + b.length := by
    simp [bsp3dGraftNodes]
  have ha0 : 0 < a.length := ha.1
  refine ⟨by omega, by omega, ?_⟩
  intro i hi
  rw [hlen]
  have hb0 : 0 < b.length := hb.1
  by_cases hia : i < a.length
  · have hElem : (bsp3dGraftNodes a b op)[i]'hi =
        let nd := a[i]'hia
        if nd.isLeaf == 1 && bsp3dShouldGraftB op nd.solid then
          bsp3dShiftNodeB a.length op (b[0]'hb0)
        else nd := by
      simp only [bsp3dGraftNodes, List.getElem_append_left (show i < (List.map _ a).length by
        simp [hia]), List.getElem_map, getD_node_eq b hb0]
    rw [hElem]
    dsimp only
    rcases ha.2.2 i hia with ⟨hL, hS, hcn, hcp⟩ | ⟨hL, hS, hcnGt, hcnLt, hcpGt, hcpLt, hBnd⟩
    · split
      · unfold bsp3dShiftNodeB
        rcases hb.2.2 0 hb0 with ⟨hLb, hSb, _, _⟩ | ⟨hLb, hSb, hcnGtb, hcnLtb, hcpGtb, hcpLtb, hBb⟩
        · left; simp only [hLb, beq_self_eq_true, ↓reduceIte]
          exact ⟨trivial, by split <;> omega, trivial, trivial⟩
        · right; simp only [hLb, show ((0 : Nat) == 1) = false by decide,
                            Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hSb, by omega, by omega, by omega, by omega, hBb⟩
      · left; exact ⟨hL, hS, hcn, hcp⟩
    · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_and,
                 Bool.false_eq_true, ↓reduceIte]
      right; exact ⟨hL, hS, hcnGt, by omega, hcpGt, by omega, hBnd⟩
  · have hjb : i - a.length < b.length := by omega
    have hElem : (bsp3dGraftNodes a b op)[i]'hi =
        bsp3dShiftNodeB a.length op (b[i - a.length]'hjb) := by
      simp only [bsp3dGraftNodes, List.getElem_append_right (show (List.map _ a).length ≤ i by
        simp; omega), List.length_map, List.getElem_map]
    rw [hElem]
    unfold bsp3dShiftNodeB
    rcases hb.2.2 (i - a.length) hjb with ⟨hLb, hSb, _, _⟩ |
        ⟨hLb, hSb, hcnGt, hcnLt, hcpGt, hcpLt, hBnd⟩
    · left; simp only [hLb, beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, by split <;> omega, trivial, trivial⟩
    · right; simp only [hLb, show ((0 : Nat) == 1) = false by decide,
                        Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hSb, by omega, by omega, by omega, by omega, hBnd⟩

private theorem flatToBspTree_graft_partB {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    ∀ (d j : Nat), j < b.length → b.length - j ≤ d →
      flatToBspTree (bsp3dGraftNodes a b op) (a.length + j) =
        if op = 2 then bspComplement (flatToBspTree b j) else flatToBspTree b j
  | 0, j, hj, hd => by omega
  | d + 1, j, hj, hd => by
      have hwfG := bsp3dGraftNodes_wf ha hb hop hsum
      have hlenG : (bsp3dGraftNodes a b op).length = a.length + b.length := by
        simp [bsp3dGraftNodes]
      have hij : a.length + j < (bsp3dGraftNodes a b op).length := by omega
      rw [flatToBspTree_unfold hwfG hij, flatToBspTree_unfold hb hj]
      have hElem : (bsp3dGraftNodes a b op)[a.length + j]'hij =
          bsp3dShiftNodeB a.length op (b[j]'hj) := by
        simp only [bsp3dGraftNodes, List.getElem_append_right
          (show (List.map _ a).length ≤ a.length + j by simp),
          List.length_map, List.getElem_map, Nat.add_sub_cancel_left]
      rw [hElem]
      unfold bsp3dShiftNodeB
      rcases hb.2.2 j hj with ⟨hL, hS, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · simp only [hL, beq_self_eq_true, ↓reduceIte]
        by_cases hop2 : op = 2
        · subst hop2
          simp only [beq_self_eq_true, ↓reduceIte, bspComplement]
          have hEq : (1 - (b[j]'hj).solid == 1) = !((b[j]'hj).solid == 1) := by
            cases h : (b[j]'hj).solid with
            | zero => decide
            | succ n =>
              have hn0 : n = 0 := by omega
              subst hn0; decide
          rw [hEq]
        · have hne2 : (op == 2) = false := beq_false_of_ne hop2
          simp only [hop2, hne2, Bool.false_eq_true, ↓reduceIte]
      · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
                   show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hN := flatToBspTree_graft_partB ha hb hop hsum d _ hcnLt (by omega)
        have hP := flatToBspTree_graft_partB ha hb hop hsum d _ hcpLt (by omega)
        rw [hN, hP]
        by_cases hop2 : op = 2
        · simp [hop2, bspComplement, Bsp3DNodeModel.plane]
        · simp [hop2, Bsp3DNodeModel.plane]

private theorem flatToBspTree_graft_partA {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    ∀ (d i : Nat), i < a.length → a.length - i ≤ d →
      flatToBspTree (bsp3dGraftNodes a b op) i =
        bspApplyOp (bsp3dOpOfNat op) (flatToBspTree a i) (flatToBspTree b 0)
  | 0, i, hi, hd => by omega
  | d + 1, i, hi, hd => by
      have hwfG := bsp3dGraftNodes_wf ha hb hop hsum
      have hlenG : (bsp3dGraftNodes a b op).length = a.length + b.length := by
        simp [bsp3dGraftNodes]
      have hiG : i < (bsp3dGraftNodes a b op).length := by omega
      have hb0 : 0 < b.length := hb.1
      rw [flatToBspTree_unfold hwfG hiG, flatToBspTree_unfold ha hi]
      have hElem : (bsp3dGraftNodes a b op)[i]'hiG =
          let nd := a[i]'hi
          if nd.isLeaf == 1 && bsp3dShouldGraftB op nd.solid then
            bsp3dShiftNodeB a.length op (b[0]'hb0)
          else nd := by
        simp only [bsp3dGraftNodes, List.getElem_append_left
          (show i < (List.map _ a).length by simp [hi]),
          List.getElem_map, getD_node_eq b hb0]
      rw [hElem]
      dsimp only
      rcases ha.2.2 i hi with ⟨hL, hS, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · have hGraftB0 :
            (let nd := bsp3dShiftNodeB a.length op (b[0]'hb0)
             if nd.isLeaf = 1 then BspTree.leaf (nd.solid == 1)
             else BspTree.node nd.plane
               (flatToBspTree (bsp3dGraftNodes a b op) nd.childNeg)
               (flatToBspTree (bsp3dGraftNodes a b op) nd.childPos)) =
            if op = 2 then bspComplement (flatToBspTree b 0) else flatToBspTree b 0 := by
          have hB0 := flatToBspTree_graft_partB ha hb hop hsum b.length 0 hb0 (by omega)
          have h0G : a.length + 0 < (bsp3dGraftNodes a b op).length := by omega
          rw [flatToBspTree_unfold hwfG h0G] at hB0
          have hE0 : (bsp3dGraftNodes a b op)[a.length + 0]'h0G =
              bsp3dShiftNodeB a.length op (b[0]'hb0) := by
            simp only [bsp3dGraftNodes, List.getElem_append_right
              (show (List.map _ a).length ≤ a.length + 0 by simp),
              List.length_map, List.getElem_map, Nat.add_sub_cancel_left]
          rw [hE0] at hB0
          exact hB0
        have hsCases : (a[i]'hi).solid = 0 ∨ (a[i]'hi).solid = 1 := by omega
        have hopCases : op = 0 ∨ op = 1 ∨ op = 2 := by omega
        rcases hopCases with rfl | rfl | rfl <;> rcases hsCases with hsol | hsol
        · simp only [hL, hsol, bsp3dShouldGraftB, beq_self_eq_true, Bool.and_self,
                     show ((0 : Nat) == 1) = false by decide, ↓reduceIte,
                     bsp3dOpOfNat, bspApplyOp, bspUnion]
          simpa using hGraftB0
        · simp [hL, hsol, bsp3dShouldGraftB, bsp3dOpOfNat, bspApplyOp, bspUnion]
        · simp [hL, hsol, bsp3dShouldGraftB, bsp3dOpOfNat, bspApplyOp, bspInter]
        · simp only [hL, hsol, bsp3dShouldGraftB, beq_self_eq_true, ↓reduceIte,
                     bsp3dOpOfNat, bspApplyOp, bspInter]
          simpa using hGraftB0
        · simp [hL, hsol, bsp3dShouldGraftB, bsp3dOpOfNat, bspApplyOp, bspDiff]
        · simp only [hL, hsol, bsp3dShouldGraftB, beq_self_eq_true, ↓reduceIte,
                     bsp3dOpOfNat, bspApplyOp, bspDiff]
          simpa using hGraftB0
      · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_and,
                   Bool.false_eq_true, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hN := flatToBspTree_graft_partA ha hb hop hsum d _ hcnLt (by omega)
        have hP := flatToBspTree_graft_partA ha hb hop hsum d _ hcpLt (by omega)
        rw [hN, hP]
        cases hop3 : bsp3dOpOfNat op <;> rfl

/-- **Exact Linear-Space DAG Graft Correspondence:**
`flatToBspTree (bsp3dGraftNodes a b op) 0` is LITERALLY equal as an algebraic `BspTree`
to `bspApplyOp (bsp3dOpOfNat op) (flatToBspTree a 0) (flatToBspTree b 0)`! -/
public theorem flatToBspTree_graft_exact {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    flatToBspTree (bsp3dGraftNodes a b op) 0 =
      bspApplyOp (bsp3dOpOfNat op) (flatToBspTree a 0) (flatToBspTree b 0) :=
  flatToBspTree_graft_partA ha hb hop hsum a.length 0 ha.1 (by omega)

private def bsp3dPruneChildNeg (nodes : List Bsp3DNodeModel) (nd : Bsp3DNodeModel) : Nat :=
  let nNeg := nodes.getD nd.childNeg default
  if nNeg.isLeaf == 0 then
    if planeSame nNeg.plane nd.plane then nNeg.childNeg
    else if planeOpp nNeg.plane nd.plane then nNeg.childPos
    else nd.childNeg
  else nd.childNeg

private def bsp3dPruneChildPos (nodes : List Bsp3DNodeModel) (nd : Bsp3DNodeModel) : Nat :=
  let nPos := nodes.getD nd.childPos default
  if nPos.isLeaf == 0 then
    if planeSame nPos.plane nd.plane then nPos.childPos
    else if planeOpp nPos.plane nd.plane then nPos.childNeg
    else nd.childPos
  else nd.childPos

private def bsp3dPrunedNode (nodes : List Bsp3DNodeModel) (nd : Bsp3DNodeModel) : Bsp3DNodeModel :=
  let cneg1 := bsp3dPruneChildNeg nodes nd
  let cpos1 := bsp3dPruneChildPos nodes nd
  let finNeg := nodes.getD cneg1 default
  let finPos := nodes.getD cpos1 default
  if finNeg.isLeaf == 1 && finPos.isLeaf == 1 && finNeg.solid == finPos.solid then
    { a := 0, b := 0, c := 0, d := 0, isLeaf := 1, solid := finNeg.solid,
      childNeg := 0, childPos := 0 }
  else
    { nd with childNeg := cneg1, childPos := cpos1 }

private theorem bsp3dPruneStep_eq_set_of_internal {nodes : List Bsp3DNodeModel} {idx : Nat}
    (hi : idx < nodes.length) (hL : (nodes[idx]'hi).isLeaf = 0) :
    bsp3dPruneStep nodes idx = nodes.set idx (bsp3dPrunedNode nodes (nodes[idx]'hi)) := by
  unfold bsp3dPruneStep bsp3dPrunedNode bsp3dPruneChildNeg bsp3dPruneChildPos
  rw [getD_node_eq nodes hi]
  simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]

private theorem bsp3dPruneStep_eq_self_of_leaf {nodes : List Bsp3DNodeModel} {idx : Nat}
    (hi : idx < nodes.length) (hL : (nodes[idx]'hi).isLeaf = 1) :
    bsp3dPruneStep nodes idx = nodes := by
  unfold bsp3dPruneStep
  rw [getD_node_eq nodes hi]
  simp only [hL, beq_self_eq_true, ↓reduceIte]

private theorem bsp3dPruneChildNeg_bounds {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes)
    {idx : Nat} (hi : idx < nodes.length)
    (hcnGt : idx < (nodes[idx]'hi).childNeg) (hcnLt : (nodes[idx]'hi).childNeg < nodes.length) :
    idx < bsp3dPruneChildNeg nodes (nodes[idx]'hi) ∧
    bsp3dPruneChildNeg nodes (nodes[idx]'hi) < nodes.length := by
  unfold bsp3dPruneChildNeg
  dsimp only
  rw [getD_node_eq nodes hcnLt]
  rcases hwf.2.2 (nodes[idx]'hi).childNeg hcnLt with ⟨hLn, _, _, _⟩ |
      ⟨hLn, _, hnnGt, hnnLt, hnpGt, hnpLt, _⟩
  · simp only [hLn, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hcnGt, hcnLt⟩
  · simp only [hLn, beq_self_eq_true, ↓reduceIte]
    split
    · exact ⟨by omega, hnnLt⟩
    · split
      · exact ⟨by omega, hnpLt⟩
      · exact ⟨hcnGt, hcnLt⟩

private theorem bsp3dPruneChildPos_bounds {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes)
    {idx : Nat} (hi : idx < nodes.length)
    (hcpGt : idx < (nodes[idx]'hi).childPos) (hcpLt : (nodes[idx]'hi).childPos < nodes.length) :
    idx < bsp3dPruneChildPos nodes (nodes[idx]'hi) ∧
    bsp3dPruneChildPos nodes (nodes[idx]'hi) < nodes.length := by
  unfold bsp3dPruneChildPos
  dsimp only
  rw [getD_node_eq nodes hcpLt]
  rcases hwf.2.2 (nodes[idx]'hi).childPos hcpLt with ⟨hLp, _, _, _⟩ |
      ⟨hLp, _, hpnGt, hpnLt, hppGt, hppLt, _⟩
  · simp only [hLp, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hcpGt, hcpLt⟩
  · simp only [hLp, beq_self_eq_true, ↓reduceIte]
    split
    · exact ⟨by omega, hppLt⟩
    · split
      · exact ⟨by omega, hpnLt⟩
      · exact ⟨hcpGt, hcpLt⟩

/-- Bottom-up pruning step preserves `length` and `Bsp3DFlatWf`. -/
public theorem bsp3dPruneStep_wf {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes)
    (idx : Nat) :
    (bsp3dPruneStep nodes idx).length = nodes.length ∧ Bsp3DFlatWf (bsp3dPruneStep nodes idx) := by
  by_cases hi : idx < nodes.length
  · rcases hwf.2.2 idx hi with ⟨hL, _, _, _⟩ | ⟨hL, hS, hcnGt, hcnLt, hcpGt, hcpLt, hBnd⟩
    · rw [bsp3dPruneStep_eq_self_of_leaf hi hL]; exact ⟨rfl, hwf⟩
    · rw [bsp3dPruneStep_eq_set_of_internal hi hL]
      have hcn1 := bsp3dPruneChildNeg_bounds hwf hi hcnGt hcnLt
      have hcp1 := bsp3dPruneChildPos_bounds hwf hi hcpGt hcpLt
      have hnd'Wf : Bsp3DNodeWf nodes.length idx (bsp3dPrunedNode nodes (nodes[idx]'hi)) := by
        unfold bsp3dPrunedNode; dsimp only
        split
        · rename_i hcond
          have hfnL :
              (nodes.getD (bsp3dPruneChildNeg nodes (nodes[idx]'hi)) default).isLeaf = 1 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1
          rw [getD_node_eq nodes hcn1.2] at hfnL ⊢
          have hfnSol : (nodes[bsp3dPruneChildNeg nodes (nodes[idx]'hi)]'hcn1.2).solid ≤ 1 := by
            rcases hwf.2.2 _ hcn1.2 with ⟨_, hsol, _, _⟩ | ⟨h0, _⟩
            · exact hsol
            · omega
          left; exact ⟨rfl, hfnSol, rfl, rfl⟩
        · right; exact ⟨hL, hS, hcn1.1, hcn1.2, hcp1.1, hcp1.2, hBnd⟩
      refine ⟨List.length_set, by simp [hwf.1], by simp [hwf.2.1], ?_⟩
      intro k hk
      rw [List.length_set] at hk ⊢
      by_cases hki : k = idx
      · subst hki; rw [List.getElem_set_self]; exact hnd'Wf
      · rw [List.getElem_set_ne (Ne.symm hki)]; exact hwf.2.2 k hk
  · unfold bsp3dPruneStep
    have hD : nodes.getD idx default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hSet : ∀ x, nodes.set idx x = nodes := fun x => List.set_eq_of_length_le (by omega)
    simp only [hD, hSet]
    split <;> exact ⟨rfl, hwf⟩

private theorem planeSame_eq {p q : Plane3D} (h : planeSame p q = true) : p = q := by
  unfold planeSame at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases p; cases q; simp only [Plane3D.mk.injEq] at h ⊢
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem planeOpp_eq {p q : Plane3D} (h : planeOpp p q = true) : p = q.negate := by
  unfold planeOpp at h
  unfold Plane3D.negate
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases p; cases q; simp only [Plane3D.mk.injEq] at h ⊢
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem flatToBspTree_set_above {nodes : List Bsp3DNodeModel} {idx : Nat}
    {nd' : Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf nodes) (hwf' : Bsp3DFlatWf (nodes.set idx nd')) :
    ∀ (d k : Nat), idx < k → k < nodes.length → nodes.length - k ≤ d →
      flatToBspTree (nodes.set idx nd') k = flatToBspTree nodes k
  | 0, k, _, hk, hd => by omega
  | d + 1, k, hgt, hk, hd => by
      have hk' : k < (nodes.set idx nd').length := by rw [List.length_set]; exact hk
      rw [flatToBspTree_unfold hwf' hk', flatToBspTree_unfold hwf hk]
      rw [List.getElem_set_ne (by omega)]
      rcases hwf.2.2 k hk with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · simp [hL]
      · simp only [hL, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        congr 1
        · exact flatToBspTree_set_above hwf hwf' d _ (by omega) hcnLt (by omega)
        · exact flatToBspTree_set_above hwf hwf' d _ (by omega) hcpLt (by omega)

private theorem bsp3dPruneChildNeg_sem {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes)
    {k : Nat} (hk : k < nodes.length)
    (_hcnGt : k < (nodes[k]'hk).childNeg) (hcnLt : (nodes[k]'hk).childNeg < nodes.length) :
    let cneg1 := bsp3dPruneChildNeg nodes (nodes[k]'hk)
    (∀ p, (flatToBspTree nodes cneg1).planesSet p →
      (flatToBspTree nodes (nodes[k]'hk).childNeg).planesSet p) ∧
    (∀ p, evalPlaneReal p (nodes[k]'hk).plane < 0 →
      ((flatToBspTree nodes cneg1).InOpenSet p ↔
       (flatToBspTree nodes (nodes[k]'hk).childNeg).InOpenSet p)) := by
  dsimp only
  unfold bsp3dPruneChildNeg; dsimp only
  rw [getD_node_eq nodes hcnLt]
  rcases hwf.2.2 (nodes[k]'hk).childNeg hcnLt with ⟨hLn, _, _, _⟩ |
      ⟨hLn, _, hnnGt, hnnLt, hnpGt, hnpLt, _⟩
  · simp only [hLn, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ h => h, fun _ _ => trivial⟩
  · simp only [hLn, beq_self_eq_true, ↓reduceIte]
    by_cases hSame : planeSame (nodes[(nodes[k]'hk).childNeg]'hcnLt).plane
        (nodes[k]'hk).plane = true
    · simp only [hSame, ↓reduceIte]
      have hPeq := planeSame_eq hSame
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [flatToBspTree_unfold hwf hcnLt]
        simp only [hLn, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.planesSet]
        exact Or.inr (Or.inl hp)
      · intro p hlt
        rw [flatToBspTree_unfold hwf hcnLt]
        simp only [hLn, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.InOpenSet, hPeq]
        have hngt := cReal_not_pos_of_neg hlt
        simp [hlt, hngt]
    · simp only [hSame]
      by_cases hOpp : planeOpp (nodes[(nodes[k]'hk).childNeg]'hcnLt).plane
          (nodes[k]'hk).plane = true
      · simp only [hOpp, ↓reduceIte]
        have hPeq := planeOpp_eq hOpp
        refine ⟨?_, ?_⟩
        · intro p hp
          rw [flatToBspTree_unfold hwf hcnLt]
          simp only [hLn, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.planesSet]
          exact Or.inr (Or.inr hp)
        · intro p hlt
          rw [flatToBspTree_unfold hwf hcnLt]
          simp only [hLn, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                     BspTree.InOpenSet, hPeq, evalPlaneReal_negate]
          have hgt := cReal_neg_pos_of_neg hlt
          have hnlt := cReal_not_neg_of_pos hgt
          simp [hgt, hnlt]
      · simp only [hOpp]
        exact ⟨fun _ h => h, fun _ _ => Iff.rfl⟩

private theorem bsp3dPruneChildPos_sem {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes)
    {k : Nat} (hk : k < nodes.length)
    (_hcpGt : k < (nodes[k]'hk).childPos) (hcpLt : (nodes[k]'hk).childPos < nodes.length) :
    let cpos1 := bsp3dPruneChildPos nodes (nodes[k]'hk)
    (∀ p, (flatToBspTree nodes cpos1).planesSet p →
      (flatToBspTree nodes (nodes[k]'hk).childPos).planesSet p) ∧
    (∀ p, 0 < evalPlaneReal p (nodes[k]'hk).plane →
      ((flatToBspTree nodes cpos1).InOpenSet p ↔
       (flatToBspTree nodes (nodes[k]'hk).childPos).InOpenSet p)) := by
  dsimp only
  unfold bsp3dPruneChildPos; dsimp only
  rw [getD_node_eq nodes hcpLt]
  rcases hwf.2.2 (nodes[k]'hk).childPos hcpLt with ⟨hLp, _, _, _⟩ |
      ⟨hLp, _, hpnGt, hpnLt, hppGt, hppLt, _⟩
  · simp only [hLp, show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ h => h, fun _ _ => trivial⟩
  · simp only [hLp, beq_self_eq_true, ↓reduceIte]
    by_cases hSame : planeSame (nodes[(nodes[k]'hk).childPos]'hcpLt).plane
        (nodes[k]'hk).plane = true
    · simp only [hSame, ↓reduceIte]
      have hPeq := planeSame_eq hSame
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [flatToBspTree_unfold hwf hcpLt]
        simp only [hLp, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.planesSet]
        exact Or.inr (Or.inr hp)
      · intro p hgt
        rw [flatToBspTree_unfold hwf hcpLt]
        simp only [hLp, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.InOpenSet, hPeq]
        have hnlt := cReal_not_neg_of_pos hgt
        simp [hgt, hnlt]
    · simp only [hSame]
      by_cases hOpp : planeOpp (nodes[(nodes[k]'hk).childPos]'hcpLt).plane
          (nodes[k]'hk).plane = true
      · simp only [hOpp, ↓reduceIte]
        have hPeq := planeOpp_eq hOpp
        refine ⟨?_, ?_⟩
        · intro p hp
          rw [flatToBspTree_unfold hwf hcpLt]
          simp only [hLp, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, BspTree.planesSet]
          exact Or.inr (Or.inl hp)
        · intro p hgt
          rw [flatToBspTree_unfold hwf hcpLt]
          simp only [hLp, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                     BspTree.InOpenSet, hPeq, evalPlaneReal_negate]
          have hlt := cReal_neg_neg_of_pos hgt
          have hngt := cReal_not_pos_of_neg hlt
          simp [hlt, hngt]
      · simp only [hOpp]
        exact ⟨fun _ h => h, fun _ _ => Iff.rfl⟩

private theorem bsp3dPruneStep_eval_equiv_aux {nodes : List Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf nodes) (idx : Nat) :
    ∀ (d k : Nat), k < nodes.length → nodes.length - k ≤ d →
      (∀ p, (flatToBspTree (bsp3dPruneStep nodes idx) k).planesSet p →
        (flatToBspTree nodes k).planesSet p) ∧
      (∀ p, ¬ (flatToBspTree nodes k).planesSet p →
        ((flatToBspTree (bsp3dPruneStep nodes idx) k).InOpenSet p ↔
         (flatToBspTree nodes k).InOpenSet p)) := by
  have ⟨hlen', hwf'⟩ := bsp3dPruneStep_wf hwf idx
  intro d
  induction d with
  | zero => intro k hk hd; omega
  | succ d ih =>
    intro k hk hd
    by_cases hi : idx < nodes.length
    · rcases hwf.2.2 idx hi with ⟨hLi, _, _, _⟩ | ⟨hLi, _, hcnGtI, hcnLtI, hcpGtI, hcpLtI, _⟩
      · rw [bsp3dPruneStep_eq_self_of_leaf hi hLi]; exact ⟨fun _ h => h, fun _ _ => Iff.rfl⟩
      · have hStepEq := bsp3dPruneStep_eq_set_of_internal hi hLi
        have hwfSet : Bsp3DFlatWf (nodes.set idx (bsp3dPrunedNode nodes (nodes[idx]'hi))) :=
          hStepEq ▸ hwf'
        rw [hStepEq]
        by_cases hgt : idx < k
        · rw [flatToBspTree_set_above hwf hwfSet (d + 1) k hgt hk hd]
          exact ⟨fun _ h => h, fun _ _ => Iff.rfl⟩
        · by_cases hki : k = idx
          · subst hki
            have hcnB := bsp3dPruneChildNeg_bounds hwf hk hcnGtI hcnLtI
            have hcpB := bsp3dPruneChildPos_bounds hwf hk hcpGtI hcpLtI
            have hcnS := bsp3dPruneChildNeg_sem hwf hk hcnGtI hcnLtI
            have hcpS := bsp3dPruneChildPos_sem hwf hk hcpGtI hcpLtI
            have hkSet : k < (nodes.set k (bsp3dPrunedNode nodes (nodes[k]'hk))).length := by
              rw [List.length_set]; exact hk
            rw [flatToBspTree_unfold hwfSet hkSet, flatToBspTree_unfold hwf hk]
            rw [List.getElem_set_self]
            simp only [hLi, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
            by_cases hCol :
                ((nodes.getD (bsp3dPruneChildNeg nodes (nodes[k]'hk)) default).isLeaf == 1 &&
                 (nodes.getD (bsp3dPruneChildPos nodes (nodes[k]'hk)) default).isLeaf == 1 &&
                 (nodes.getD (bsp3dPruneChildNeg nodes (nodes[k]'hk)) default).solid ==
                   (nodes.getD (bsp3dPruneChildPos nodes (nodes[k]'hk)) default).solid) = true
            · have hPrEq : bsp3dPrunedNode nodes (nodes[k]'hk) =
                  { a := 0, b := 0, c := 0, d := 0, isLeaf := 1,
                    solid := (nodes.getD (bsp3dPruneChildNeg nodes (nodes[k]'hk)) default).solid,
                    childNeg := 0, childPos := 0 } := by
                unfold bsp3dPrunedNode; simp only [hCol, ↓reduceIte]
              rw [hPrEq]
              simp only [↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hCol
              obtain ⟨⟨hfnL, hfpL⟩, hSolEq⟩ := hCol
              rw [getD_node_eq nodes hcnB.2] at hfnL hSolEq ⊢
              rw [getD_node_eq nodes hcpB.2] at hfpL hSolEq
              have hTreeNeg :
                  flatToBspTree nodes (bsp3dPruneChildNeg nodes (nodes[k]'hk)) =
                    .leaf ((nodes[bsp3dPruneChildNeg nodes (nodes[k]'hk)]'hcnB.2).solid == 1) := by
                rw [flatToBspTree_unfold hwf hcnB.2]; simp only [hfnL, ↓reduceIte]
              have hTreePos :
                  flatToBspTree nodes (bsp3dPruneChildPos nodes (nodes[k]'hk)) =
                    .leaf ((nodes[bsp3dPruneChildNeg nodes (nodes[k]'hk)]'hcnB.2).solid == 1) := by
                rw [flatToBspTree_unfold hwf hcpB.2]; simp only [hfpL, ↓reduceIte, ← hSolEq]
              refine ⟨fun _ h => False.elim h, ?_⟩
              intro p hoff
              have hne : evalPlaneReal p (nodes[k]'hk).plane ≠ 0 := fun hz => hoff (Or.inl hz)
              simp only [BspTree.InOpenSet]
              rcases CReal.le_total (evalPlaneReal p (nodes[k]'hk).plane) (0 : CReal) with hle | hge
              · have hlt : evalPlaneReal p (nodes[k]'hk).plane < (0 : CReal) := ⟨hle, hne⟩
                have hngt := cReal_not_pos_of_neg hlt
                simp only [hlt, hngt, true_and, false_and, or_false]
                rw [← hcnS.2 p hlt, hTreeNeg]; rfl
              · have hgt' : (0 : CReal) < evalPlaneReal p (nodes[k]'hk).plane :=
                  ⟨hge, fun h => hne h.symm⟩
                have hnlt := cReal_not_neg_of_pos hgt'
                simp only [hgt', hnlt, true_and, false_and, false_or]
                rw [← hcpS.2 p hgt', hTreePos]; rfl
            · have hAbvN := flatToBspTree_set_above hwf hwfSet
                (nodes.length - bsp3dPruneChildNeg nodes (nodes[k]'hk)) _ hcnB.1 hcnB.2
                (Nat.le_refl _)
              have hAbvP := flatToBspTree_set_above hwf hwfSet
                (nodes.length - bsp3dPruneChildPos nodes (nodes[k]'hk)) _ hcpB.1 hcpB.2
                (Nat.le_refl _)
              have hPrEq : bsp3dPrunedNode nodes (nodes[k]'hk) =
                  { nodes[k]'hk with
                    childNeg := bsp3dPruneChildNeg nodes (nodes[k]'hk),
                    childPos := bsp3dPruneChildPos nodes (nodes[k]'hk) } := by
                unfold bsp3dPrunedNode; simp only [hCol, Bool.false_eq_true, ↓reduceIte]
              have hPplane : (bsp3dPrunedNode nodes (nodes[k]'hk)).plane = (nodes[k]'hk).plane := by
                rw [hPrEq]; rfl
              have hPisL : (bsp3dPrunedNode nodes (nodes[k]'hk)).isLeaf = 0 := by
                rw [hPrEq]; exact hLi
              have hPcn : (bsp3dPrunedNode nodes (nodes[k]'hk)).childNeg =
                  bsp3dPruneChildNeg nodes (nodes[k]'hk) := by rw [hPrEq]
              have hPcp : (bsp3dPrunedNode nodes (nodes[k]'hk)).childPos =
                  bsp3dPruneChildPos nodes (nodes[k]'hk) := by rw [hPrEq]
              simp only [hPisL, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, hPplane, hPcn, hPcp]
              rw [hAbvN, hAbvP]
              refine ⟨fun p hp => ?_, fun p _ => ?_⟩
              · rcases hp with hpl | hn | hp'
                · exact Or.inl hpl
                · exact Or.inr (Or.inl (hcnS.1 p hn))
                · exact Or.inr (Or.inr (hcpS.1 p hp'))
              · simp only [BspTree.InOpenSet]
                constructor
                · rintro (⟨hlt, hn⟩ | ⟨hgt', hp'⟩)
                  · exact Or.inl ⟨hlt, (hcnS.2 p hlt).mp hn⟩
                  · exact Or.inr ⟨hgt', (hcpS.2 p hgt').mp hp'⟩
                · rintro (⟨hlt, hn⟩ | ⟨hgt', hp'⟩)
                  · exact Or.inl ⟨hlt, (hcnS.2 p hlt).mpr hn⟩
                  · exact Or.inr ⟨hgt', (hcpS.2 p hgt').mpr hp'⟩
          · have hklt : k < idx := by omega
            have hk' : k < (nodes.set idx (bsp3dPrunedNode nodes (nodes[idx]'hi))).length := by
              rw [List.length_set]; exact hk
            rw [flatToBspTree_unfold hwfSet hk', flatToBspTree_unfold hwf hk]
            rw [List.getElem_set_ne (by omega)]
            rcases hwf.2.2 k hk with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
            · simp only [hL, ↓reduceIte]; exact ⟨fun _ h => h, fun _ _ => trivial⟩
            · simp only [hL, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
              have ihN := ih _ hcnLt (by omega)
              have ihP := ih _ hcpLt (by omega)
              rw [hStepEq] at ihN ihP
              refine ⟨fun p hp => ?_, fun p hoff => ?_⟩
              · rcases hp with hpl | hn | hp'
                · exact Or.inl hpl
                · exact Or.inr (Or.inl (ihN.1 p hn))
                · exact Or.inr (Or.inr (ihP.1 p hp'))
              · have hoffN : ¬ (flatToBspTree nodes (nodes[k]'hk).childNeg).planesSet p :=
                  fun h => hoff (Or.inr (Or.inl h))
                have hoffP : ¬ (flatToBspTree nodes (nodes[k]'hk).childPos).planesSet p :=
                  fun h => hoff (Or.inr (Or.inr h))
                simp only [BspTree.InOpenSet, ihN.2 p hoffN, ihP.2 p hoffP]
    · have hSame : bsp3dPruneStep nodes idx = nodes := by
        unfold bsp3dPruneStep
        have hD : nodes.getD idx default = default := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have hSet : ∀ x, nodes.set idx x = nodes := fun x => List.set_eq_of_length_le (by omega)
        simp only [hD, hSet]
        split <;> rfl
      rw [hSame]; exact ⟨fun _ h => h, fun _ _ => Iff.rfl⟩

private theorem bsp3dPruneDown_sound : ∀ (rem : Nat) (nodes : List Bsp3DNodeModel),
    Bsp3DFlatWf nodes →
    (bsp3dPruneDown nodes rem).length = nodes.length ∧
    Bsp3DFlatWf (bsp3dPruneDown nodes rem) ∧
    (∀ p, (flatToBspTree (bsp3dPruneDown nodes rem) 0).planesSet p →
          (flatToBspTree nodes 0).planesSet p) ∧
    (∀ p, ¬ (flatToBspTree nodes 0).planesSet p →
          ((flatToBspTree (bsp3dPruneDown nodes rem) 0).InOpenSet p ↔
           (flatToBspTree nodes 0).InOpenSet p))
  | 0, nodes, hwf => ⟨rfl, hwf, fun _ h => h, fun _ _ => Iff.rfl⟩
  | rem + 1, nodes, hwf => by
      have ⟨hlen1, hwf1⟩ := bsp3dPruneStep_wf hwf rem
      have hEval1 := bsp3dPruneStep_eval_equiv_aux hwf rem nodes.length 0 hwf.1 (by omega)
      have ⟨hlen2, hwf2, hPl2, hEv2⟩ := bsp3dPruneDown_sound rem (bsp3dPruneStep nodes rem) hwf1
      unfold bsp3dPruneDown
      refine ⟨hlen2.trans hlen1, hwf2, fun p hp => hEval1.1 p (hPl2 p hp), fun p hoff => ?_⟩
      have hoff1 : ¬ (flatToBspTree (bsp3dPruneStep nodes rem) 0).planesSet p :=
        fun h => hoff (hEval1.1 p h)
      exact (hEv2 p hoff1).trans (hEval1.2 p hoff)

private theorem bsp3dPruneDown_wf :
    ∀ (rem : Nat) (nodes : List Bsp3DNodeModel), Bsp3DFlatWf nodes →
      (bsp3dPruneDown nodes rem).length = nodes.length ∧
      Bsp3DFlatWf (bsp3dPruneDown nodes rem)
  | 0, _, hwf => ⟨rfl, hwf⟩
  | rem + 1, nodes, hwf => by
      have ⟨hlen1, hwf1⟩ := bsp3dPruneStep_wf hwf rem
      have ⟨hlen2, hwf2⟩ := bsp3dPruneDown_wf rem (bsp3dPruneStep nodes rem) hwf1
      exact ⟨hlen2.trans hlen1, hwf2⟩

/-- Full bottom-up pruner preserves `Bsp3DFlatWf`. -/
public theorem bsp3dPruneNodes_wf {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes) :
    Bsp3DFlatWf (bsp3dPruneNodes nodes) :=
  (bsp3dPruneDown_wf nodes.length nodes hwf).2

/-- Full bottom-up pruner preserves exact regularized `Set3` solid semantics. -/
public theorem bsp3dPruneNodes_toSet3 {nodes : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf nodes) :
    SetEq3 (flatToBspTree (bsp3dPruneNodes nodes) 0).toSet3 (flatToBspTree nodes 0).toSet3 := by
  have ⟨_, hwfP, hPl, hEv⟩ := bsp3dPruneDown_sound nodes.length nodes hwf
  refine dense_agreement_uniqueness_bsp
    (bspToSet3_isRegularClosed _)
    (bspToSet3_isRegularClosed _)
    (bspPlanesSet_isClosed3 (flatToBspTree nodes 0))
    (bspPlanesSet_emptyInterior3 (flatToBspTree_allNonZero hwf hwf.1)) ?_
  intro p hoff
  have hoffP : ¬ (flatToBspTree (bsp3dPruneNodes nodes) 0).planesSet p :=
    fun h => hoff (hPl p h)
  rw [bspToSet3_iff_inOpenSet_off_planes _ hoffP,
      bspToSet3_iff_inOpenSet_off_planes _ hoff]
  exact hEv p hoff

private theorem flatToBspTree_take1_leaf {pr : List Bsp3DNodeModel}
    (hwf : Bsp3DFlatWf pr) (hL : (pr[0]'hwf.1).isLeaf = 1) :
    Bsp3DFlatWf (pr.take 1) ∧ flatToBspTree (pr.take 1) 0 = flatToBspTree pr 0 := by
  have h0 : 0 < pr.length := hwf.1
  have hLen1 : (pr.take 1).length = 1 := by simp [List.length_take]; omega
  have hwfT : Bsp3DFlatWf (pr.take 1) := by
    refine ⟨by omega, by unfold bsp3dMaxCount; omega, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [List.getElem_take]
    rcases hwf.2.2 0 h0 with ⟨hL0, hS0, hcn0, hcp0⟩ | ⟨hL0, _⟩
    · left; exact ⟨hL0, hS0, hcn0, hcp0⟩
    · omega
  refine ⟨hwfT, ?_⟩
  rw [flatToBspTree_unfold hwfT hwfT.1, flatToBspTree_unfold hwf h0]
  simp [List.getElem_take, hL]

/-- Full flat iterative merge (`bsp3dMergeNodes`) preserves `Bsp3DFlatWf`. -/
public theorem bsp3dMergeNodes_wf {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    Bsp3DFlatWf (bsp3dMergeNodes a b op) := by
  have hwfP := bsp3dPruneNodes_wf (bsp3dGraftNodes_wf ha hb hop hsum)
  unfold bsp3dMergeNodes
  dsimp only
  by_cases hLeaf : ((bsp3dPruneNodes (bsp3dGraftNodes a b op)).getD 0 default).isLeaf = 1
  · have hEq : (((bsp3dPruneNodes (bsp3dGraftNodes a b op)).getD 0 default).isLeaf == 1) = true :=
      beq_iff_eq.mpr hLeaf
    simp only [hEq, ↓reduceIte]
    rw [getD_node_eq _ hwfP.1] at hLeaf
    exact (flatToBspTree_take1_leaf hwfP hLeaf).1
  · have hEq : (((bsp3dPruneNodes (bsp3dGraftNodes a b op)).getD 0 default).isLeaf == 1) = false :=
      beq_false_of_ne hLeaf
    simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    exact hwfP

private theorem flatToBspTree_mergeNodes_eq_prune {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    flatToBspTree (bsp3dMergeNodes a b op) 0 =
      flatToBspTree (bsp3dPruneNodes (bsp3dGraftNodes a b op)) 0 := by
  have hwfP := bsp3dPruneNodes_wf (bsp3dGraftNodes_wf ha hb hop hsum)
  unfold bsp3dMergeNodes; dsimp only
  by_cases hLeaf : ((bsp3dPruneNodes (bsp3dGraftNodes a b op)).getD 0 default).isLeaf = 1
  · have hEq : (((bsp3dPruneNodes (bsp3dGraftNodes a b op)).getD 0 default).isLeaf == 1) = true :=
      beq_iff_eq.mpr hLeaf
    simp only [hEq, ↓reduceIte]
    rw [getD_node_eq _ hwfP.1] at hLeaf
    exact (flatToBspTree_take1_leaf hwfP hLeaf).2
  · have hEq : (((bsp3dPruneNodes (bsp3dGraftNodes a b op)).getD 0 default).isLeaf == 1) = false :=
      beq_false_of_ne hLeaf
    simp only [hEq, Bool.false_eq_true, ↓reduceIte]

/-- **Exact Off-Plane Flat Iterative Merge Evaluation Equivalence (`bsp3dMerge_eval_exact`):**
For ANY well-formed flat DAGs `a, b`, ANY `op ≤ 2`, and ANY point `p` off splitting planes,
the flat-array iterative producer `bsp3dMergeNodes a b op` evaluates to the EXACT Boolean
combination of `flatToBspTree a 0` and `flatToBspTree b 0`! -/
public theorem bsp3dMerge_eval_exact {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) {p : Pt3}
    (hoffA : ¬ (flatToBspTree a 0).planesSet p)
    (hoffB : ¬ (flatToBspTree b 0).planesSet p) :
    (flatToBspTree (bsp3dMergeNodes a b op) 0).InOpenSet p ↔
      match bsp3dOpOfNat op with
      | .union => (flatToBspTree a 0).InOpenSet p ∨ (flatToBspTree b 0).InOpenSet p
      | .inter => (flatToBspTree a 0).InOpenSet p ∧ (flatToBspTree b 0).InOpenSet p
      | .diff  => (flatToBspTree a 0).InOpenSet p ∧ ¬ (flatToBspTree b 0).InOpenSet p := by
  have hwfG := bsp3dGraftNodes_wf ha hb hop hsum
  have hGraft := flatToBspTree_graft_exact ha hb hop hsum
  have ⟨_, _, _, hEvP⟩ := bsp3dPruneDown_sound (bsp3dGraftNodes a b op).length
    (bsp3dGraftNodes a b op) hwfG
  have hoffG : ¬ (flatToBspTree (bsp3dGraftNodes a b op) 0).planesSet p := by
    rw [hGraft]
    intro h
    cases hOp : bsp3dOpOfNat op <;> rw [hOp] at h
    · exact (bspUnion_planesSet_sub _ _ p h).elim hoffA hoffB
    · exact (bspInter_planesSet_sub _ _ p h).elim hoffA hoffB
    · exact (bspDiff_planesSet_sub _ _ p h).elim hoffA hoffB
  rw [flatToBspTree_mergeNodes_eq_prune ha hb hop hsum]
  unfold bsp3dPruneNodes
  rw [hEvP p hoffG, hGraft]
  exact bspApplyOp_eval (bsp3dOpOfNat op) (flatToBspTree a 0) (flatToBspTree b 0) hoffA hoffB

/-- **End-to-End Regularized `Set3` Theorem for the Flat-Array Iterative Producer:**
`bsp3dMergeNodes a b op` produces a well-formed flat DAG whose regularized `Set3` denotation
equals `RegOp (bsp3dOpOfNat op) (flatToBspTree a 0).toSet3 (flatToBspTree b 0).toSet3` at EVERY
point of `ℝ³`! -/
public theorem bsp3dMerge_toSet3_exact {a b : List Bsp3DNodeModel} {op : Nat}
    (ha : Bsp3DFlatWf a) (hb : Bsp3DFlatWf b) (hop : op ≤ 2)
    (hsum : a.length + b.length ≤ bsp3dMaxCount) :
    SetEq3 (flatToBspTree (bsp3dMergeNodes a b op) 0).toSet3
      (RegOp (bsp3dOpOfNat op) (flatToBspTree a 0).toSet3 (flatToBspTree b 0).toSet3) := by
  have hwfG := bsp3dGraftNodes_wf ha hb hop hsum
  have hGraft := flatToBspTree_graft_exact ha hb hop hsum
  have hPrune := bsp3dPruneNodes_toSet3 hwfG
  have hOp := bspApplyOp_toSet3 (bsp3dOpOfNat op)
    (flatToBspTree_allNonZero ha ha.1) (flatToBspTree_allNonZero hb hb.1)
  rw [flatToBspTree_mergeNodes_eq_prune ha hb hop hsum]
  exact fun p => (hPrune p).trans (by rw [hGraft]; exact hOp p)

/-! ## 4. Exact Coplanar Tie-Breaking, Zero-`Cond4` Flux Cancellation, & Sutherland-Hodgman -/

/-- **Exact 2-Chain Boundary Flux Conservation Across All 48 `(op, aNeg, aPos, bNeg, bPos)` Cases:**
The sum of oriented boundary faces surviving `coplanarFilterRule` from solid `A` and solid `B`
(with `-1` orientation flip on `B` for `DIFF`) equals the EXACT oriented boundary flux of
`boolOp op A B`! -/
public theorem bsp3d_boundary_flux_exact (op : BoolOp) (aNeg aPos bNeg bPos : Bool) :
    bspFluxContribA op aNeg aPos bNeg bPos + bspFluxContribB op aNeg aPos bNeg bPos =
      bspBoundaryFlux (bspBoolOp op aNeg bNeg) (bspBoolOp op aPos bPos) := by
  cases op <;> cases aNeg <;> cases aPos <;> cases bNeg <;> cases bPos <;> decide

/-- **Coplanar Tie-Breaking Uniqueness (Zero Duplicate Overlapping Walls):**
NEVER do both `A` and `B` emit a surviving face at the same coplanar patch! -/
public theorem bsp3d_coplanar_tiebreak_unique (op : BoolOp) (aNeg aPos bNeg bPos : Bool) :
    ¬ (bspFluxContribA op aNeg aPos bNeg bPos ≠ 0 ∧
       bspFluxContribB op aNeg aPos bNeg bPos ≠ 0) := by
  cases op <;> cases aNeg <;> cases aPos <;> cases bNeg <;> cases bPos <;> decide

/-- **Zero-`Cond4` Internal Wall Flux Cancellation:**
Whenever the resulting solid `C = op(A, B)` has identical membership on both sides of a wall
(`cNeg = cPos` — e.g., shared flush wall in `A ∪ B`, identical face in `A \ A`, zero-volume
contact in `A ∩ B`), BOTH `A` and `B` emit ZERO flux (exact internal wall cancellation)! -/
public theorem bsp3d_internal_wall_flux_cancel (op : BoolOp) (aNeg aPos bNeg bPos : Bool)
    (hSame : bspBoolOp op aNeg bNeg = bspBoolOp op aPos bPos) :
    bspFluxContribA op aNeg aPos bNeg bPos = 0 ∧ bspFluxContribB op aNeg aPos bNeg bPos = 0 := by
  cases op <;> cases aNeg <;> cases aPos <;> cases bNeg <;> cases bPos <;>
    simp [bspBoolOp, bspFluxContribA, bspFluxContribB, bsp3dKeepPolyA, bsp3dKeepPolyB] at hSame ⊢

/-- Exact Sutherland-Hodgman edge-plane split point lies literally ON `PlaneZeroSet pl`. -/
public theorem planeEdgeSplitPt_on_plane (pl : Plane3D) (p q : Pt3)
    (hne : evalPlaneReal p pl ≠ evalPlaneReal q pl) :
    PlaneZeroSet pl (planeEdgeSplitPt pl p q) := by
  unfold PlaneZeroSet planeEdgeSplitPt planeEdgeSplitParam evalPlaneReal at *
  let dp := CReal.ofRat (pl.a : Rat) * p.1 + CReal.ofRat (pl.b : Rat) * p.2.1 +
            CReal.ofRat (pl.c : Rat) * p.2.2 + CReal.ofRat (pl.d : Rat)
  let dq := CReal.ofRat (pl.a : Rat) * q.1 + CReal.ofRat (pl.b : Rat) * q.2.1 +
            CReal.ofRat (pl.c : Rat) * q.2.2 + CReal.ofRat (pl.d : Rat)
  have hden : dp - dq ≠ (0 : CReal) := fun h => hne (by dsimp only [dp, dq] at h; grind)
  have hcan : (dp / (dp - dq)) * (dp - dq) = dp := by
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm (dp - dq)⁻¹ (dp - dq),
        CReal.mul_inv_cancel hden, CReal.mul_one]
  have hlin : CReal.ofRat (pl.a : Rat) * (p.1 + dp / (dp - dq) * (q.1 - p.1)) +
      CReal.ofRat (pl.b : Rat) * (p.2.1 + dp / (dp - dq) * (q.2.1 - p.2.1)) +
      CReal.ofRat (pl.c : Rat) * (p.2.2 + dp / (dp - dq) * (q.2.2 - p.2.2)) +
      CReal.ofRat (pl.d : Rat) = dp - (dp / (dp - dq)) * (dp - dq) := by
    dsimp only [dp, dq]; grind
  change CReal.ofRat (pl.a : Rat) * (p.1 + dp / (dp - dq) * (q.1 - p.1)) +
      CReal.ofRat (pl.b : Rat) * (p.2.1 + dp / (dp - dq) * (q.2.1 - p.2.1)) +
      CReal.ofRat (pl.c : Rat) * (p.2.2 + dp / (dp - dq) * (q.2.2 - p.2.2)) +
      CReal.ofRat (pl.d : Rat) = 0
  rw [hlin, hcan]; grind

/-- Opposite-side endpoints yield a strict interior segment split parameter `0 < t < 1`. -/
public theorem planeEdgeSplitParam_unit (pl : Plane3D) (p q : Pt3)
    (hcross : (evalPlaneReal p pl < 0 ∧ 0 < evalPlaneReal q pl) ∨
              (0 < evalPlaneReal p pl ∧ evalPlaneReal q pl < 0)) :
    (0 : CReal) < planeEdgeSplitParam pl p q ∧ planeEdgeSplitParam pl p q < (1 : CReal) := by
  unfold planeEdgeSplitParam
  let dp := evalPlaneReal p pl
  let dq := evalPlaneReal q pl
  change (0 : CReal) < dp / (dp - dq) ∧ dp / (dp - dq) < (1 : CReal)
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hnum : (0 : CReal) < -dp := by dsimp only [dp]; grind
    have hden : (0 : CReal) < dq - dp := by dsimp only [dp, dq]; grind
    have heq : dp / (dp - dq) = (-dp) / (dq - dp) := by
      have hne1 : dp - dq ≠ 0 := by dsimp only [dp, dq]; grind
      have hne2 : dq - dp ≠ 0 := by dsimp only [dp, dq]; grind
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      have hinv : (dp - dq)⁻¹ = -(dq - dp)⁻¹ := by
        have h1' : (dp - dq) * (-(dq - dp)⁻¹) = (1 : CReal) := by
          have : dp - dq = -(dq - dp) := by grind
          rw [this]
          have := CReal.mul_inv_cancel hne2
          grind
        have := congrArg ((dp - dq)⁻¹ * ·) h1'
        rw [← CReal.mul_assoc, CReal.mul_comm (dp - dq)⁻¹ (dp - dq),
            CReal.mul_inv_cancel hne1, CReal.one_mul, CReal.mul_one] at this
        exact this.symm
      rw [hinv]; grind
    rw [heq]
    refine ⟨bsp_div_pos hnum hden, ?_⟩
    have hlt : -dp < dq - dp := by dsimp only [dp, dq]; grind
    have hinv : (0 : CReal) < (dq - dp)⁻¹ :=
      (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := dq - dp)).mpr hden
    have hm := bsp_mul_lt_of_pos_right hlt hinv
    rw [CReal.mul_inv_cancel hden.2.symm, ← CReal.div_eq_mul_inv] at hm
    exact hm
  · have hden : (0 : CReal) < dp - dq := by dsimp only [dp, dq]; grind
    refine ⟨bsp_div_pos h1 hden, ?_⟩
    have hlt : dp < dp - dq := by dsimp only [dp, dq]; grind
    have hinv : (0 : CReal) < (dp - dq)⁻¹ :=
      (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := dp - dq)).mpr hden
    have hm := bsp_mul_lt_of_pos_right hlt hinv
    rw [CReal.mul_inv_cancel hden.2.symm, ← CReal.div_eq_mul_inv] at hm
    exact hm

/-- Every vertex of the negative Sutherland-Hodgman half-polygon lies in `{x | pl(x) ≤ 0}`. -/
public theorem shSplitPoly_neg_in_halfspace (pl : Plane3D) (pts : List Pt3) :
    ∀ v ∈ (shSplitPoly pl pts).1, evalPlaneReal v pl ≤ (0 : CReal) := by
  intro v hv
  unfold shSplitPoly at hv
  simp only [List.mem_flatMap] at hv
  obtain ⟨⟨p, q⟩, _, hmem⟩ := hv
  unfold shClipEdgeNeg at hmem
  dsimp only at hmem
  by_cases hp : evalPlaneReal p pl ≤ (0 : CReal)
  · by_cases hq : evalPlaneReal q pl ≤ (0 : CReal)
    · simp only [hp, hq, ↓reduceIte, List.mem_singleton] at hmem
      rw [hmem]; exact hq
    · simp only [hp, hq, ↓reduceIte, List.mem_singleton] at hmem
      rw [hmem]
      have hne : evalPlaneReal p pl ≠ evalPlaneReal q pl := fun heq => hq (heq ▸ hp)
      rw [planeEdgeSplitPt_on_plane pl p q hne]; exact CReal.le_refl 0
  · by_cases hq : evalPlaneReal q pl ≤ (0 : CReal)
    · simp only [hp, hq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hvEq | hvEq
      · rw [hvEq]
        have hne : evalPlaneReal p pl ≠ evalPlaneReal q pl := fun heq => hp (heq ▸ hq)
        rw [planeEdgeSplitPt_on_plane pl p q hne]; exact CReal.le_refl 0
      · rw [hvEq]; exact hq
    · simp only [hp, hq, ↓reduceIte, List.not_mem_nil] at hmem

/-- Every vertex of the positive Sutherland-Hodgman half-polygon lies in `{x | 0 ≤ pl(x)}`. -/
public theorem shSplitPoly_pos_in_halfspace (pl : Plane3D) (pts : List Pt3) :
    ∀ v ∈ (shSplitPoly pl pts).2, (0 : CReal) ≤ evalPlaneReal v pl := by
  intro v hv
  unfold shSplitPoly at hv
  simp only [List.mem_flatMap] at hv
  obtain ⟨⟨p, q⟩, _, hmem⟩ := hv
  unfold shClipEdgePos at hmem
  dsimp only at hmem
  by_cases hp : (0 : CReal) ≤ evalPlaneReal p pl
  · by_cases hq : (0 : CReal) ≤ evalPlaneReal q pl
    · simp only [hp, hq, ↓reduceIte, List.mem_singleton] at hmem
      rw [hmem]; exact hq
    · simp only [hp, hq, ↓reduceIte, List.mem_singleton] at hmem
      rw [hmem]
      have hne : evalPlaneReal p pl ≠ evalPlaneReal q pl := fun heq => hq (heq ▸ hp)
      rw [planeEdgeSplitPt_on_plane pl p q hne]; exact CReal.le_refl 0
  · by_cases hq : (0 : CReal) ≤ evalPlaneReal q pl
    · simp only [hp, hq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hvEq | hvEq
      · rw [hvEq]
        have hne : evalPlaneReal p pl ≠ evalPlaneReal q pl := fun heq => hp (heq ▸ hq)
        rw [planeEdgeSplitPt_on_plane pl p q hne]; exact CReal.le_refl 0
      · rw [hvEq]; exact hq
    · simp only [hp, hq, ↓reduceIte, List.not_mem_nil] at hmem

/-- Exact 1-chain splitting seam flux cancellation: opposite cut edges `(s1, s2)` and `(s2, s1)`
cancel identically to `0`. -/
public theorem shSplitPoly_seam_flux_cancel {α : Type} [DecidableEq α] (s1 s2 a b : α) :
    shDirectedEdgeFlux s1 s2 a b + shDirectedEdgeFlux s2 s1 a b = 0 := by
  unfold shDirectedEdgeFlux
  by_cases h1 : s1 = a ∧ s2 = b <;> by_cases h2 : s1 = b ∧ s2 = a <;>
    simp only [h1, h2, And.comm, ↓reduceIte] <;> omega

/-! ## 5. `#assert_std3` Guards (`100%` of Public Theorems) -/

#assert_std3 evalPlaneInt_in_i64
#assert_std3 planeNormalDot_in_i64
#assert_std3 evalPlaneReal_pt3OfInt
#assert_std3 evalPlaneReal_negate
#assert_std3 evalPlaneInt_negate
#assert_std3 planeNegOpen_open
#assert_std3 planePosOpen_open
#assert_std3 planeZeroSet_isClosed3
#assert_std3 planeZeroSet_emptyInterior3
#assert_std3 bspPlanesSet_isClosed3
#assert_std3 bspPlanesSet_emptyInterior3
#assert_std3 bspInOpenSet_open
#assert_std3 bspInOpenSet_neg_open
#assert_std3 bspToSet3_isRegularClosed
#assert_std3 bspToSet3_iff_inOpenSet_off_planes
#assert_std3 bspComplement_allNonZero
#assert_std3 bspUnion_allNonZero
#assert_std3 bspInter_allNonZero
#assert_std3 bspDiff_allNonZero
#assert_std3 bspApplyOp_allNonZero
#assert_std3 bspPrune_allNonZero
#assert_std3 bspComplement_eval
#assert_std3 bspUnion_eval
#assert_std3 bspInter_eval
#assert_std3 bspDiff_eval
#assert_std3 bspApplyOp_eval
#assert_std3 bspPrune_eval
#assert_std3 bspComplement_toSet3
#assert_std3 bspApplyOp_toSet3
#assert_std3 bspUnion_toSet3
#assert_std3 bspInter_toSet3
#assert_std3 bspDiff_toSet3
#assert_std3 bspPrune_toSet3
#assert_std3 bspDiff_self_empty
#assert_std3 bspUnion_self_idemp
#assert_std3 bspInter_self_idemp
#assert_std3 flatToBspTreeAux_fuel_indep
#assert_std3 flatToBspTree_unfold
#assert_std3 flatToBspTree_allNonZero
#assert_std3 bspTreeEvalInt_sound
#assert_std3 bsp3dCompNodes_wf
#assert_std3 flatToBspTree_comp
#assert_std3 bsp3dGraftNodes_wf
#assert_std3 flatToBspTree_graft_exact
#assert_std3 bsp3dPruneStep_wf
#assert_std3 bsp3dPruneNodes_wf
#assert_std3 bsp3dPruneNodes_toSet3
#assert_std3 bsp3dMergeNodes_wf
#assert_std3 bsp3dMerge_eval_exact
#assert_std3 bsp3dMerge_toSet3_exact
#assert_std3 bsp3d_boundary_flux_exact
#assert_std3 bsp3d_coplanar_tiebreak_unique
#assert_std3 bsp3d_internal_wall_flux_cancel
#assert_std3 planeEdgeSplitPt_on_plane
#assert_std3 planeEdgeSplitParam_unit
#assert_std3 shSplitPoly_neg_in_halfspace
#assert_std3 shSplitPoly_pos_in_halfspace
#assert_std3 shSplitPoly_seam_flux_cancel

end LeanQbe.T.Examples.BRep.Proofs
