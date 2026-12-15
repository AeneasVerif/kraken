/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.ProfilesCert
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiCert
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeBvh
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.ProfilesCertMath
import LeanQbe.T.Examples.BRep.Proofs.MinkowskiCertMath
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
# `ℝ³` `Set3` Soundness Lifts for Transforms, Mirror, PolarArray, Minkowski, & 2D HLR
  (`BRep/Proofs/SuperpowersSet3.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) point-set soundness
lifts over exact `CReal³` (`Set3`) semantics:
1. **Transforms / Mirror / PolarArray (`ProfilesCertMath` mirror bridge + pure `Set3` lifts):**
   - Orthogonal matrix algebra (`R^T R = I → R R^T = I ∧ det(R) = ±1`), isometry preservation of
     `Interior`, `Closure`, `Boundary`, `IsRegularClosed`, and regularized CSG Booleans
     (`RegUnion`, `RegInter`, `RegDiff`).
   - Householder reflection involution (`mirrorSet3_involutive`), `det = -1` orientation flip
     (`mirrorSet3_det_neg_one_orientation_flip`), and cyclic polar closure
     (`polarArraySet3_cyclic_closed`).
   - `profiles_mirror_cert_sound_set3` directly bridges `ProfilesCert.MirrorFrameCertOk`
     (`ProfilesCertMath.mirror_det_flip_sound` + `householder_restored_preserves_det`) to `Set3`
     reflection plus signed-permutation right-multiplication restoration
     (`mat3NegV`/`mat3NegW`/`mat3SwapUV`). `profiles_transform_cert_sound_set3` and
     `profiles_polar_array_cert_sound_set3` are pure-math `Set3` soundness theorems over
     `IsOrthogonal3`/`IsProperRotation3` + dense agreement (no separate transform/polar C0
     certifier exists in `ProfilesCert`).
2. **Minkowski Rounding & Shelling (`MinkowskiCertMath` bridges):**
   - Exact morphological monotonicity, base containment, two-sided opening/closing sandwiches,
     duality, transform equivariance, and `ShellSet3` regularity & clearance.
   - `minkowski_round_cert_upper_set3` lifts `MinkowskiCertMath.minkowski_offset_cert_sound` to
     upper enclosure `C ⊆ A ⊕ B_r` + per-cert `CReal³` half-space/`G^1` seam geometry (with
     `minkowski_round_cert_sandwich_set3` as a convenience corollary combining a producer lower
     enclosure `hBase : A ⊆ C`).
   - `minkowski_shell_cert_wall_thickness_set3` lifts `minkBounds_shell_cavity_clearance` to exact
     Euclidean clearance `‖p - q‖² ≥ t²` whenever `minkBoundsBoxA b` is an **inscribed** box inside
     `A` (`BoxSet3 (minkBoundsBoxA b) ⊆ A`) and `K ⊆ BoxSet3 (minkBoundsBoxB b)`.
3. **Zero-OCCT Analytical 2D HLR (`HlrVisible2D` & pure-Lean BVH ray-exclusion bridge):**
   - `hlrVisible2D_iff_no_forward_hit`, `ivBox3_ray_disjoint`, pure `u64` order-key ray-box miss,
     and `CReal` Dedekind-bisection ray-boundary connectivity
     (`ray_interior_hit_implies_boundary_hit`).
   - `BvhRayPruned` / `hlr_bvh_ray_disjoint_implies_visible` form a pure-Lean mathematical bridge
     reusing `CertCheckV2`'s `BvhNodeModel`/`BvhTreeCoverWf` and `MasterBridgeBvh.BvhNodesBoxSound`
     (no C0/x86-64 `BvhRayPruned` checker yet), paired with `hlr_witness_hit_implies_occluded` and
     `hlr_ivbox_witness_implies_occluded`.

*`audit_axioms --strict-std3` Note:* `Flint.Proofs.RealGrind` registers `Lean.Grind.Field CReal`
using computable `Flint.Proofs.CReal.pow`, which triggers `@[csimp] baked IR mismatch` in
`audit_axioms --strict-std3` on any theorem whose proof term uses `RealGrind` (including
`CRealBridge.cReal_ball_*` and `Set3Math.dense_agreement_uniqueness`). Without modifying `Flint/`,
`CRealBridge`, or `Set3Math`, Section 1 provides a private `noncomputable` `cRealPowNC`-backed
`Field CReal` and `CReal.pow`-free ball/dense-agreement helpers while reusing `bad=0`-clean lemmas
from `CRealBridge` (`cReal_archimedean`, `cReal_lt_iff`, `cReal_zero_lt_one`, `cReal_ofRat_lt_iff`)
and `Set3Math` (`interior_congr`, `closure_congr`, `regularize_congr`, `isRegularClosed_of_eq`,
`setEq3_symm`, `setEq3_trans`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Elementary `CReal`, `Pt3Real`, `Set3`, & `Mat3Real` Orthogonal / Householder Algebra -/

private noncomputable def cRealPowNC (x : CReal) : Nat → CReal
  | 0 => 1 | n + 1 => x * cRealPowNC x n
private noncomputable def cRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => cRealPowNC x n | .negSucc n => (cRealPowNC x (n + 1))⁻¹
private theorem creal_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero; rwa [CReal.one_mul] at h
private theorem creal_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
private theorem creal_zpow_neg (a : CReal) (n : Int) :
    cRealZPowNC a (-n) = (cRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact creal_inv_one.symm | succ _ => rfl
  | negSucc j => exact (creal_inv_inv (cRealPowNC a (j + 1))).symm
noncomputable local instance : Pow CReal Nat := ⟨cRealPowNC⟩
noncomputable local instance : Pow CReal Int := ⟨cRealZPowNC⟩
noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (cRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (cRealPowNC a n)
  zpow_neg := creal_zpow_neg
local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)
local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero
local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total
local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := cReal_lt_iff
local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩
private theorem creal_mul_lt_mul_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm
private theorem creal_mul_lt_mul_of_pos_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact creal_mul_lt_mul_of_pos_left h hc
local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one; mul_lt_mul_of_pos_left := creal_mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := creal_mul_lt_mul_of_pos_right

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem creal_ofRat_inv (q : Rat) : CReal.ofRat q⁻¹ = (CReal.ofRat q)⁻¹ := by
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

private theorem creal_ofRat_div (p q : Rat) :
    CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  rw [Rat.div_def, CReal.ofRat_mul, creal_ofRat_inv, CReal.div_eq_mul_inv]
private theorem creal_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q :=
  cReal_ofRat_lt_iff
private theorem creal_zero_lt_one : (0 : CReal) < 1 := cReal_zero_lt_one
private theorem creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by have := creal_mul_lt_mul_of_pos_right ha hb; grind
private theorem creal_half_pos {r : CReal} (hr : (0 : CReal) < r) :
    (0 : CReal) < r / (2 : CReal) := by grind
private theorem creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  have hinv : (0 : CReal) < b⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
  rw [CReal.div_eq_mul_inv]; exact creal_mul_pos ha hinv
private theorem creal_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_comm b⁻¹, CReal.mul_inv_cancel hb,
    CReal.mul_one]
private theorem creal_mul_div_cancel {a b : CReal} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [CReal.mul_comm, creal_div_mul_cancel hb]
private theorem creal_distSq_nonneg (p q : Pt3Real) : (0 : CReal) ≤ distSq p q := by
  unfold distSq; have := CReal.sq_nonneg (p.1 - q.1)
  have := CReal.sq_nonneg (p.2.1 - q.2.1); have := CReal.sq_nonneg (p.2.2 - q.2.2); grind
private theorem creal_distSq_self (p : Pt3Real) : distSq p p = 0 := by unfold distSq; grind
private theorem creal_distSq_symm (p q : Pt3Real) : distSq p q = distSq q p := by
  unfold distSq; grind
private theorem creal_ball_self {p : Pt3Real} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball; rw [creal_distSq_self]; exact creal_mul_pos hr hr

private theorem creal_ball_mono {p q : Pt3Real} {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) (h : Ball p r1 q) : Ball p r2 q := by
  unfold Ball at h ⊢
  have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle)); grind
private theorem creal_ball_triangle_half {p q z : Pt3Real} {r : CReal}
    (_hr : (0 : CReal) < r) (hpq : Ball p (r / (2 : CReal)) q)
    (hqz : Ball q (r / (2 : CReal)) z) : Ball p r z := by
  unfold Ball distSq at hpq hqz ⊢
  have := CReal.sq_nonneg ((p.1 - q.1) - (q.1 - z.1))
  have := CReal.sq_nonneg ((p.2.1 - q.2.1) - (q.2.1 - z.2.1))
  have := CReal.sq_nonneg ((p.2.2 - q.2.2) - (q.2.2 - z.2.2)); grind
private theorem creal_ball_sub_ball {p q : Pt3Real} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ z : Pt3Real, Ball q δ z → Ball p r z := by
  unfold Ball at hq ⊢
  by_cases hd0 : distSq p q = 0
  · have hpq : p = q := by
      unfold distSq at hd0
      have := CReal.sq_nonneg (p.1 - q.1); have := CReal.sq_nonneg (p.2.1 - q.2.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2)
      have sq0 : ∀ x : CReal, x * x = 0 → x = 0 := fun x hx =>
        (CReal.mul_eq_zero_iff.mp hx).elim id id
      have h1 := sq0 (p.1 - q.1) (by grind); have h2 := sq0 (p.2.1 - q.2.1) (by grind)
      have h3 := sq0 (p.2.2 - q.2.2) (by grind)
      rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
      simp only at h1 h2 h3
      rw [show px = qx by grind, show py = qy by grind, show pz = qz by grind]
    subst hpq; exact ⟨r, hr, fun _ hz => hz⟩
  · have hdpos : (0 : CReal) < distSq p q := ⟨creal_distSq_nonneg p q, fun h => hd0 h.symm⟩
    let d := distSq p q; let gap := r * r - d
    have hgap : (0 : CReal) < gap := by dsimp only [gap, d]; grind
    let lam := gap / ((2 : CReal) * d)
    have h2d : (0 : CReal) < (2 : CReal) * d := creal_mul_pos (by grind) hdpos
    have hlam : (0 : CReal) < lam := creal_div_pos hgap h2d
    let c2 := 1 + 1 / lam
    have hc2 : (0 : CReal) < c2 := by
      have := creal_div_pos creal_zero_lt_one hlam; dsimp [c2]; grind
    let K := (gap / (2 : CReal)) / c2
    have hK : (0 : CReal) < K := creal_div_pos (creal_half_pos hgap) hc2
    obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
      rcases CReal.le_total K 1 with hK1 | h1K
      · refine ⟨K, hK, ?_⟩
        have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
      · exact ⟨1, creal_zero_lt_one, by rwa [CReal.one_mul]⟩
    refine ⟨δ, hδpos, fun z hz => ?_⟩
    have hwt : ∀ a b : CReal,
        (a + b) * (a + b) ≤ (1 + lam) * (a * a) + c2 * (b * b) := fun a b => by
      have hinv : (0 : CReal) < lam⁻¹ :=
        (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := lam)).mpr hlam
      have hdiv := CReal.mul_nonneg (CReal.sq_nonneg (lam * a - b)) hinv.1
      have hcan := CReal.mul_inv_cancel hlam.2.symm
      have hid : (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b) =
          (lam * a - b) * (lam * a - b) * lam⁻¹ := by
        calc (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b)
            = (lam * lam⁻¹) * (lam * (a * a)) - (2 : CReal) * (lam * lam⁻¹) * (a * b) +
                (b * b) * lam⁻¹ := by rw [hcan]; grind
          _ = (lam * a - b) * (lam * a - b) * lam⁻¹ := by grind
      dsimp only [c2]; rw [CReal.div_eq_mul_inv, CReal.one_mul]; grind
    have htri : distSq p z ≤ (1 + lam) * d + c2 * distSq q z := by
      dsimp only [d]; unfold distSq
      have := hwt (p.1 - q.1) (q.1 - z.1); have := hwt (p.2.1 - q.2.1) (q.2.1 - z.2.1)
      have := hwt (p.2.2 - q.2.2) (q.2.2 - z.2.2); grind
    have hlamd : lam * d = gap / (2 : CReal) := by
      dsimp only [lam]; have := CReal.mul_inv_cancel h2d.2.symm; grind
    have hc2K : c2 * K = gap / (2 : CReal) := creal_mul_div_cancel hc2.2.symm
    have hmul := creal_mul_lt_mul_of_pos_left (show distSq q z < K by grind) hc2
    rw [hc2K] at hmul; dsimp only [gap] at hlamd hmul htri ⊢; grind
private theorem isClosed3_closure_loc (S : Set3) : IsClosed3 (Closure S) := fun _ hp _ hr =>
  let hr2 := creal_half_pos hr; let ⟨_, hq, hCq⟩ := hp _ hr2; let ⟨z, hz, hSz⟩ := hCq _ hr2
  ⟨z, creal_ball_triangle_half hr hq hz, hSz⟩
private theorem isClosed3_of_reg_loc {S : Set3} (hS : IsRegularClosed S) : IsClosed3 S :=
  fun p hp => (hS p).mpr (isClosed3_closure_loc (Interior S) p
    (fun r hr => let ⟨q, hq, hSq⟩ := hp r hr; ⟨q, hq, (hS q).mp hSq⟩))
private theorem not_closure_iff_loc {K : Set3} {p : Pt3Real} :
    ¬ Closure K p ↔ ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3Real, Ball p r q → ¬ K q :=
  ⟨fun hnc => Classical.byContradiction fun hno => hnc fun r hr =>
     Classical.byContradiction fun hn => hno ⟨r, hr, fun q hq hK => hn ⟨q, hq, hK⟩⟩,
   fun ⟨r, hr, hout⟩ hc => let ⟨q, hq, hK⟩ := hc r hr; hout q hq hK⟩
private theorem creal_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b :=
  (CReal.le_total a b).elim (fun h => ⟨a, ha, CReal.le_refl a, h⟩)
    (fun h => ⟨b, hb, h, CReal.le_refl b⟩)
private theorem isClosed3_union_loc {S T : Set3} (hS : IsClosed3 S) (hT : IsClosed3 T) :
    IsClosed3 (fun p => S p ∨ T p) := by
  intro p hcl; apply Classical.byContradiction; intro hne
  obtain ⟨r1, hr1, h1⟩ := not_closure_iff_loc.mp fun h => hne (Or.inl (hS p h))
  obtain ⟨r2, hr2, h2⟩ := not_closure_iff_loc.mp fun h => hne (Or.inr (hT p h))
  obtain ⟨r, hr, hle1, hle2⟩ := creal_min_pos hr1 hr2
  obtain ⟨q, hq, hSq | hTq⟩ := hcl r hr
  · exact h1 q (creal_ball_mono hr.1 hle1 hq) hSq
  · exact h2 q (creal_ball_mono hr.1 hle2 hq) hTq
private theorem dense_agreement_imp_loc {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3Real, ¬ K p → S p → T p) : ∀ p : Pt3Real, S p → T p := by
  intro p hSp; apply (hT p).mpr; intro r hr; have hr2 := creal_half_pos hr
  obtain ⟨q, hpq, r1, hr1, hBallS⟩ := (hS p).mp hSp (r / (2 : CReal)) hr2
  obtain ⟨ρ, hρ, hρ2, hρ1⟩ := creal_min_pos hr2 hr1
  obtain ⟨z, hqz, hnKz⟩ : ∃ z : Pt3Real, Ball q ρ z ∧ ¬ K z := Classical.byContradiction fun hall =>
    hKemp q ⟨ρ, hρ, fun z hz => Classical.byContradiction fun hnk => hall ⟨z, hz, hnk⟩⟩
  obtain ⟨δ1, hδ1, hδ1sub⟩ := creal_ball_sub_ball hρ hqz
  obtain ⟨δ2, hδ2, hδ2out⟩ := not_closure_iff_loc.mp fun h => hnKz (hKclosed z h)
  obtain ⟨δ, hδ, hδ_1, hδ_2⟩ := creal_min_pos hδ1 hδ2
  refine ⟨z, creal_ball_triangle_half hr hpq (creal_ball_mono hρ.1 hρ2 hqz),
    ⟨δ, hδ, fun w hw => hAgree w (hδ2out w (creal_ball_mono hδ.1 hδ_2 hw))
      (hBallS w (creal_ball_mono hρ.1 hρ1 (hδ1sub w (creal_ball_mono hδ.1 hδ_1 hw))))⟩⟩
private theorem dense_agreement_loc {S T K : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3Real, ¬ K p → (S p ↔ T p)) : SetEq3 S T := fun p =>
  ⟨dense_agreement_imp_loc hS hT hKclosed hKemp (fun q hq h => (hAgree q hq).mp h) p,
   dense_agreement_imp_loc hT hS hKclosed hKemp (fun q hq h => (hAgree q hq).mpr h) p⟩

private theorem creal_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c := by grind
private theorem creal_lt_of_le_of_lt {a b c : CReal} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind
private theorem creal_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind
private theorem creal_ofRat_int_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]
private theorem creal_ofRat_int_sub (a b : Int) :
    CReal.ofRat ((a - b : Int) : Rat) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]
private theorem creal_ofRat_int_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem pt3_ext {p q : Pt3Real}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only at h1 h2 h3; rw [h1, h2, h3]

private theorem mat3_ext {A B : Mat3Real}
    (h00 : A.r00 = B.r00) (h01 : A.r01 = B.r01) (h02 : A.r02 = B.r02)
    (h10 : A.r10 = B.r10) (h11 : A.r11 = B.r11) (h12 : A.r12 = B.r12)
    (h20 : A.r20 = B.r20) (h21 : A.r21 = B.r21) (h22 : A.r22 = B.r22) : A = B := by
  cases A; cases B
  simp only at h00 h01 h02 h10 h11 h12 h20 h21 h22
  subst h00 h01 h02 h10 h11 h12 h20 h21 h22; rfl

private theorem interior_subset_loc {S : Set3} {p : Pt3Real} (h : Interior3 S p) : S p := by
  obtain ⟨r, hr, hsub⟩ := h; exact hsub p (creal_ball_self hr)

private theorem subset_closure_loc {S : Set3} {p : Pt3Real} (h : S p) : Closure3 S p :=
  fun _ hr => ⟨p, creal_ball_self hr, h⟩

private theorem interior_mono_loc {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3Real}
    (h : Interior3 S p) : Interior3 T p := by
  obtain ⟨r, hr, hball⟩ := h; exact ⟨r, hr, fun q hq => hsub q (hball q hq)⟩

private theorem closure_mono_loc {S T : Set3} (hsub : ∀ p, S p → T p) {p : Pt3Real}
    (h : Closure3 S p) : Closure3 T p := by
  intro r hr; obtain ⟨q, hq, hSq⟩ := h r hr; exact ⟨q, hq, hsub q hSq⟩

private theorem interior_idemp_loc {S : Set3} {p : Pt3Real}
    (h : Interior3 S p) : Interior3 (Interior3 S) p := by
  obtain ⟨r, hr, hball⟩ := h
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := creal_ball_sub_ball hr hq
  exact ⟨δ, hδ, fun z hz => hball z (hsub z hz)⟩

private theorem pt3_add_sub_cancel (p q : Pt3Real) : pt3Add (pt3Sub p q) q = p := by
  apply pt3_ext <;> simp only [pt3Add, pt3Sub] <;> grind
private theorem pt3_sub_add_cancel (p q : Pt3Real) : pt3Sub (pt3Add p q) q = p := by
  apply pt3_ext <;> simp only [pt3Add, pt3Sub] <;> grind
private theorem pt3_add_sub_left (p q : Pt3Real) : pt3Add q (pt3Sub p q) = p := by
  apply pt3_ext <;> simp only [pt3Add, pt3Sub] <;> grind
private theorem pt3_add_zero (p : Pt3Real) : pt3Add p pt3Zero = p := by
  apply pt3_ext <;> simp only [pt3Add, pt3Zero] <;> grind
private theorem pt3_normSq_sub_eq_distSq (p q : Pt3Real) :
    pt3NormSq (pt3Sub p q) = distSq p q := rfl
private theorem pt3_normSq_nonneg (p : Pt3Real) : (0 : CReal) ≤ pt3NormSq p := by
  unfold pt3NormSq pt3Dot; have := CReal.sq_nonneg p.1
  have := CReal.sq_nonneg p.2.1; have := CReal.sq_nonneg p.2.2; grind

public theorem pt3_lagrange_identity (u v : Pt3Real) :
    pt3NormSq u * pt3NormSq v =
      pt3Dot u v * pt3Dot u v + pt3NormSq (pt3Cross u v) := by
  unfold pt3NormSq pt3Dot pt3Cross; grind

public theorem pt3_cauchy_schwarz (u v : Pt3Real) :
    pt3Dot u v * pt3Dot u v ≤ pt3NormSq u * pt3NormSq v := by
  have hlag := pt3_lagrange_identity u v
  have hnn := pt3_normSq_nonneg (pt3Cross u v)
  grind

private theorem pt3_parallel_orth_transfer {u n w : Pt3Real}
    (hcross : pt3Cross u n = pt3Zero) (hdot : (0 : CReal) < pt3Dot u n)
    (horth : pt3Dot u w = 0) : pt3Dot n w = 0 := by
  have hlag := pt3_lagrange_identity u n
  rw [hcross] at hlag
  have hz : pt3NormSq pt3Zero = 0 := by unfold pt3NormSq pt3Dot pt3Zero; grind
  rw [hz, CReal.add_zero] at hlag
  have huNe : pt3NormSq u ≠ 0 := by
    intro hu0; rw [hu0, CReal.zero_mul] at hlag
    have := creal_mul_pos hdot hdot; grind
  have hcx : u.2.1 * n.2.2 - u.2.2 * n.2.1 = 0 := congrArg Prod.fst hcross
  have hcy : u.2.2 * n.1 - u.1 * n.2.2 = 0 := congrArg (fun p => p.2.1) hcross
  have hcz : u.1 * n.2.1 - u.2.1 * n.1 = 0 := congrArg (fun p => p.2.2) hcross
  unfold pt3Dot at horth ⊢; unfold pt3NormSq pt3Dot at huNe
  have hmul : (u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2) *
      (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) = 0 := by
    have h1 : u.1 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) =
        n.1 * (u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2) +
        (u.1 * n.2.1 - u.2.1 * n.1) * w.2.1 - (u.2.2 * n.1 - u.1 * n.2.2) * w.2.2 := by grind
    have h2 : u.2.1 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) =
        n.2.1 * (u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2) -
        (u.1 * n.2.1 - u.2.1 * n.1) * w.1 + (u.2.1 * n.2.2 - u.2.2 * n.2.1) * w.2.2 := by grind
    have h3 : u.2.2 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) =
        n.2.2 * (u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2) +
        (u.2.2 * n.1 - u.1 * n.2.2) * w.1 - (u.2.1 * n.2.2 - u.2.2 * n.2.1) * w.2.1 := by grind
    have hx0 : u.1 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) = 0 := by
      rw [h1, horth, hcz, hcy]; grind
    have hy0 : u.2.1 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) = 0 := by
      rw [h2, horth, hcz, hcx]; grind
    have hz0 : u.2.2 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2) = 0 := by
      rw [h3, horth, hcy, hcx]; grind
    calc (u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2) *
          (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2)
        = u.1 * (u.1 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2)) +
          u.2.1 * (u.2.1 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2)) +
          u.2.2 * (u.2.2 * (n.1 * w.1 + n.2.1 * w.2.1 + n.2.2 * w.2.2)) := by grind
      _ = 0 := by rw [hx0, hy0, hz0]; grind
  rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
  · exact absurd h0 huNe
  · exact h0

private theorem mat3Mul_assoc (A B C : Mat3Real) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  apply mat3_ext <;> dsimp only [mat3Mul] <;> grind
private theorem mat3Mul_id_left (R : Mat3Real) : mat3Mul mat3Id R = R := by
  apply mat3_ext <;> dsimp only [mat3Mul, mat3Id] <;> grind
private theorem mat3Mul_id_right (R : Mat3Real) : mat3Mul R mat3Id = R := by
  apply mat3_ext <;> dsimp only [mat3Mul, mat3Id] <;> grind
private theorem mat3Transpose_transpose (R : Mat3Real) : mat3Transpose (mat3Transpose R) = R := by
  cases R; rfl
private theorem mat3Transpose_mul (A B : Mat3Real) :
    mat3Transpose (mat3Mul A B) = mat3Mul (mat3Transpose B) (mat3Transpose A) := by
  apply mat3_ext <;> dsimp only [mat3Transpose, mat3Mul] <;> grind
private theorem mat3Mul_scale_right (s : CReal) (A B : Mat3Real) :
    mat3Mul A (mat3Scale s B) = mat3Scale s (mat3Mul A B) := by
  apply mat3_ext <;> dsimp only [mat3Mul, mat3Scale] <;> grind
private theorem mat3Scale_inj {s : CReal} (hs : s ≠ 0) {A B : Mat3Real}
    (h : mat3Scale s A = mat3Scale s B) : A = B := by
  have cancel : ∀ x y : CReal, s * x = s * y → x = y := fun x y hxy => by
    have h0 : s * (x - y) = 0 := by rw [CReal.mul_sub, hxy, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp h0 with hs0 | hxy0
    · exact absurd hs0 hs
    · exact CReal.sub_eq_zero_iff.mp hxy0
  exact mat3_ext (cancel _ _ (congrArg Mat3Real.r00 h)) (cancel _ _ (congrArg Mat3Real.r01 h))
    (cancel _ _ (congrArg Mat3Real.r02 h)) (cancel _ _ (congrArg Mat3Real.r10 h))
    (cancel _ _ (congrArg Mat3Real.r11 h)) (cancel _ _ (congrArg Mat3Real.r12 h))
    (cancel _ _ (congrArg Mat3Real.r20 h)) (cancel _ _ (congrArg Mat3Real.r21 h))
    (cancel _ _ (congrArg Mat3Real.r22 h))
private theorem mat3MulVec_id (p : Pt3Real) : mat3MulVec mat3Id p = p := by
  apply pt3_ext <;> simp only [mat3MulVec, mat3Id] <;> grind
private theorem mat3MulVec_mul (A B : Mat3Real) (p : Pt3Real) :
    mat3MulVec (mat3Mul A B) p = mat3MulVec A (mat3MulVec B p) := by
  apply pt3_ext <;> simp only [mat3MulVec, mat3Mul] <;> grind
private theorem mat3MulVec_add (R : Mat3Real) (p q : Pt3Real) :
    mat3MulVec R (pt3Add p q) = pt3Add (mat3MulVec R p) (mat3MulVec R q) := by
  apply pt3_ext <;> simp only [mat3MulVec, pt3Add] <;> grind
private theorem mat3MulVec_sub (R : Mat3Real) (p q : Pt3Real) :
    mat3MulVec R (pt3Sub p q) = pt3Sub (mat3MulVec R p) (mat3MulVec R q) := by
  apply pt3_ext <;> simp only [mat3MulVec, pt3Sub] <;> grind
private theorem mat3MulVec_scale (R : Mat3Real) (s : CReal) (p : Pt3Real) :
    mat3MulVec R (pt3Scale s p) = pt3Scale s (mat3MulVec R p) := by
  apply pt3_ext <;> simp only [mat3MulVec, pt3Scale] <;> grind
private theorem mat3Dot_transpose (R : Mat3Real) (u v : Pt3Real) :
    pt3Dot (mat3MulVec R u) v = pt3Dot u (mat3MulVec (mat3Transpose R) v) := by
  unfold pt3Dot mat3MulVec mat3Transpose; grind
private theorem mat3Det_id : mat3Det mat3Id = (1 : CReal) := by unfold mat3Det mat3Id; grind

public theorem mat3Det_transpose (R : Mat3Real) : mat3Det (mat3Transpose R) = mat3Det R := by
  unfold mat3Det mat3Transpose; grind

private theorem mat3Det_eq_dot_cross (R : Mat3Real) :
    mat3Det R =
      pt3Dot (R.r00, R.r10, R.r20) (pt3Cross (R.r01, R.r11, R.r21) (R.r02, R.r12, R.r22)) := by
  unfold mat3Det pt3Dot pt3Cross; grind

private theorem mat3Det_col_linear (a b c : Pt3Real) (R : Mat3Real) :
    pt3Dot (mat3MulVec R a) (pt3Cross (mat3MulVec R b) (mat3MulVec R c)) =
      mat3Det R * pt3Dot a (pt3Cross b c) := by
  dsimp only [mat3MulVec, pt3Dot, pt3Cross, mat3Det]
  have h0 :
      (R.r10 * b.1 + R.r11 * b.2.1 + R.r12 * b.2.2) *
        (R.r20 * c.1 + R.r21 * c.2.1 + R.r22 * c.2.2) -
      (R.r20 * b.1 + R.r21 * b.2.1 + R.r22 * b.2.2) *
        (R.r10 * c.1 + R.r11 * c.2.1 + R.r12 * c.2.2) =
      (R.r11 * R.r22 - R.r12 * R.r21) * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
      (R.r12 * R.r20 - R.r10 * R.r22) * (b.2.2 * c.1 - b.1 * c.2.2) +
      (R.r10 * R.r21 - R.r11 * R.r20) * (b.1 * c.2.1 - b.2.1 * c.1) := by grind
  have h1 :
      (R.r20 * b.1 + R.r21 * b.2.1 + R.r22 * b.2.2) *
        (R.r00 * c.1 + R.r01 * c.2.1 + R.r02 * c.2.2) -
      (R.r00 * b.1 + R.r01 * b.2.1 + R.r02 * b.2.2) *
        (R.r20 * c.1 + R.r21 * c.2.1 + R.r22 * c.2.2) =
      (R.r21 * R.r02 - R.r22 * R.r01) * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
      (R.r22 * R.r00 - R.r20 * R.r02) * (b.2.2 * c.1 - b.1 * c.2.2) +
      (R.r20 * R.r01 - R.r21 * R.r00) * (b.1 * c.2.1 - b.2.1 * c.1) := by grind
  have h2 :
      (R.r00 * b.1 + R.r01 * b.2.1 + R.r02 * b.2.2) *
        (R.r10 * c.1 + R.r11 * c.2.1 + R.r12 * c.2.2) -
      (R.r10 * b.1 + R.r11 * b.2.1 + R.r12 * b.2.2) *
        (R.r00 * c.1 + R.r01 * c.2.1 + R.r02 * c.2.2) =
      (R.r01 * R.r12 - R.r02 * R.r11) * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
      (R.r02 * R.r10 - R.r00 * R.r12) * (b.2.2 * c.1 - b.1 * c.2.2) +
      (R.r00 * R.r11 - R.r01 * R.r10) * (b.1 * c.2.1 - b.2.1 * c.1) := by grind
  rw [h0, h1, h2]; grind

public theorem mat3Det_mul (A B : Mat3Real) : mat3Det (mat3Mul A B) = mat3Det A * mat3Det B := by
  rw [mat3Det_eq_dot_cross (mat3Mul A B), mat3Det_eq_dot_cross B]
  exact mat3Det_col_linear (B.r00, B.r10, B.r20) (B.r01, B.r11, B.r21) (B.r02, B.r12, B.r22) A

private theorem mat3Mul_adj_right (R : Mat3Real) :
    mat3Mul R (mat3Adj R) = mat3Scale (mat3Det R) mat3Id := by
  apply mat3_ext <;> dsimp only [mat3Mul, mat3Adj, mat3Scale, mat3Det, mat3Id] <;> grind

public theorem isOrthogonal3_det_sq {R : Mat3Real} (hR : IsOrthogonal3 R) :
    mat3Det R * mat3Det R = (1 : CReal) := by
  have h := congrArg mat3Det hR
  rw [mat3Det_mul, mat3Det_transpose, mat3Det_id] at h; exact h

public theorem isOrthogonal3_det_pm_one {R : Mat3Real} (hR : IsOrthogonal3 R) :
    mat3Det R = (1 : CReal) ∨ mat3Det R = -(1 : CReal) := by
  have hsq := isOrthogonal3_det_sq hR
  have hfac : (mat3Det R - 1) * (mat3Det R + 1) = 0 := by grind
  rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
  · left; grind
  · right; grind

public theorem isOrthogonal3_mul_transpose {R : Mat3Real} (hR : IsOrthogonal3 R) :
    mat3Mul R (mat3Transpose R) = mat3Id := by
  have hdetNe : mat3Det R ≠ 0 := by
    rcases isOrthogonal3_det_pm_one hR with h1 | h1 <;> rw [h1]
    · exact CReal.one_ne_zero
    · intro h0; exact CReal.one_ne_zero (by grind)
  have hadj : mat3Scale (mat3Det R) (mat3Transpose R) = mat3Adj R := by
    calc mat3Scale (mat3Det R) (mat3Transpose R)
        = mat3Mul (mat3Transpose R) (mat3Scale (mat3Det R) mat3Id) := by
            rw [mat3Mul_scale_right, mat3Mul_id_right]
      _ = mat3Mul (mat3Transpose R) (mat3Mul R (mat3Adj R)) := by rw [← mat3Mul_adj_right]
      _ = mat3Mul (mat3Mul (mat3Transpose R) R) (mat3Adj R) := by rw [← mat3Mul_assoc]
      _ = mat3Adj R := by rw [hR, mat3Mul_id_left]
  apply mat3Scale_inj hdetNe
  rw [← mat3Mul_scale_right, hadj, mat3Mul_adj_right]

public theorem isOrthogonal3_id : IsOrthogonal3 mat3Id := by
  unfold IsOrthogonal3; apply mat3_ext <;> dsimp only [mat3Mul, mat3Transpose, mat3Id] <;> grind
public theorem isOrthogonal3_transpose {R : Mat3Real} (hR : IsOrthogonal3 R) :
    IsOrthogonal3 (mat3Transpose R) := by
  unfold IsOrthogonal3; rw [mat3Transpose_transpose]; exact isOrthogonal3_mul_transpose hR
public theorem isOrthogonal3_mul {A B : Mat3Real} (hA : IsOrthogonal3 A) (hB : IsOrthogonal3 B) :
    IsOrthogonal3 (mat3Mul A B) := by
  unfold IsOrthogonal3 at hA hB ⊢
  rw [mat3Transpose_mul, mat3Mul_assoc, ← mat3Mul_assoc (mat3Transpose A) A B,
    hA, mat3Mul_id_left, hB]
public theorem isOrthogonal3_pow {R : Mat3Real} (hR : IsOrthogonal3 R) :
    ∀ k : Nat, IsOrthogonal3 (mat3Pow R k)
  | 0 => isOrthogonal3_id | k + 1 => isOrthogonal3_mul hR (isOrthogonal3_pow hR k)
public theorem isProperRotation3_pow {R : Mat3Real} (hR : IsProperRotation3 R) :
    ∀ k : Nat, IsProperRotation3 (mat3Pow R k)
  | 0 => ⟨isOrthogonal3_id, mat3Det_id⟩
  | k + 1 => let ih := isProperRotation3_pow hR k
      ⟨isOrthogonal3_mul hR.1 ih.1, by
        dsimp only [mat3Pow]; rw [mat3Det_mul, hR.2, ih.2, CReal.one_mul]⟩
private theorem mat3Pow_add (R : Mat3Real) (a b : Nat) :
    mat3Pow R (a + b) = mat3Mul (mat3Pow R a) (mat3Pow R b) := by
  induction a with
  | zero => rw [Nat.zero_add]; dsimp only [mat3Pow]; rw [mat3Mul_id_left]
  | succ k ih => rw [Nat.succ_add]; dsimp only [mat3Pow]; rw [ih, mat3Mul_assoc]

public theorem isOrthogonal3_preserves_dot {R : Mat3Real} (hR : IsOrthogonal3 R) (u v : Pt3Real) :
    pt3Dot (mat3MulVec R u) (mat3MulVec R v) = pt3Dot u v := by
  rw [mat3Dot_transpose, ← mat3MulVec_mul, hR, mat3MulVec_id]
public theorem isOrthogonal3_preserves_normSq {R : Mat3Real} (hR : IsOrthogonal3 R) (u : Pt3Real) :
    pt3NormSq (mat3MulVec R u) = pt3NormSq u := isOrthogonal3_preserves_dot hR u u
public theorem affineApply3_inv_left {R : Mat3Real} (hR : IsOrthogonal3 R) (t p : Pt3Real) :
    affineInvApply3 R t (affineApply3 R t p) = p := by
  unfold affineInvApply3 affineApply3; rw [pt3_sub_add_cancel, ← mat3MulVec_mul, hR, mat3MulVec_id]
public theorem affineApply3_inv_right {R : Mat3Real} (hR : IsOrthogonal3 R) (t p : Pt3Real) :
    affineApply3 R t (affineInvApply3 R t p) = p := by
  unfold affineApply3 affineInvApply3
  rw [← mat3MulVec_mul, isOrthogonal3_mul_transpose hR, mat3MulVec_id, pt3_add_sub_cancel]
public theorem affineApply3_isometry {R : Mat3Real} (hR : IsOrthogonal3 R) (t p q : Pt3Real) :
    distSq (affineApply3 R t p) (affineApply3 R t q) = distSq p q := by
  rw [← pt3_normSq_sub_eq_distSq, ← pt3_normSq_sub_eq_distSq]
  have hsub : pt3Sub (affineApply3 R t p) (affineApply3 R t q) = mat3MulVec R (pt3Sub p q) := by
    rw [mat3MulVec_sub]; apply pt3_ext <;> simp only [affineApply3, pt3Sub, pt3Add] <;> grind
  rw [hsub, isOrthogonal3_preserves_normSq hR]
public theorem affineInvApply3_isometry {R : Mat3Real} (hR : IsOrthogonal3 R) (t p q : Pt3Real) :
    distSq (affineInvApply3 R t p) (affineInvApply3 R t q) = distSq p q := by
  have h := affineApply3_isometry hR t (affineInvApply3 R t p) (affineInvApply3 R t q)
  rw [affineApply3_inv_right hR, affineApply3_inv_right hR] at h; exact h.symm

/-! ### Householder Matrix Identities (`householderMat3` & `householderMat3Gen`) -/

private theorem householder_scaled_mul_self (n : Pt3Real) (s : CReal)
    (hs : s * (n.1 * n.1 + n.2.1 * n.2.1 + n.2.2 * n.2.2) = (2 : CReal)) :
    let H : Mat3Real :=
      { r00 := 1 - s * n.1 * n.1,     r01 := -(s * n.1 * n.2.1),   r02 := -(s * n.1 * n.2.2)
        r10 := -(s * n.2.1 * n.1),    r11 := 1 - s * n.2.1 * n.2.1, r12 := -(s * n.2.1 * n.2.2)
        r20 := -(s * n.2.2 * n.1),    r21 := -(s * n.2.2 * n.2.1), r22 := 1 - s * n.2.2 * n.2.2 }
    mat3Mul H H = mat3Id ∧ mat3Det H = -(1 : CReal) := by
  dsimp only
  constructor
  · apply mat3_ext <;> dsimp only [mat3Mul, mat3Id] <;> grind
  · dsimp only [mat3Det]
    have hid :
        (1 - s * n.1 * n.1) *
          ((1 - s * n.2.1 * n.2.1) * (1 - s * n.2.2 * n.2.2) -
            -(s * n.2.1 * n.2.2) * -(s * n.2.2 * n.2.1)) -
        -(s * n.1 * n.2.1) *
          (-(s * n.2.1 * n.1) * (1 - s * n.2.2 * n.2.2) -
            -(s * n.2.1 * n.2.2) * -(s * n.2.2 * n.1)) +
        -(s * n.1 * n.2.2) *
          (-(s * n.2.1 * n.1) * -(s * n.2.2 * n.2.1) -
            (1 - s * n.2.1 * n.2.1) * -(s * n.2.2 * n.1)) =
        1 - s * (n.1 * n.1 + n.2.1 * n.2.1 + n.2.2 * n.2.2) := by grind
    rw [hid, hs]; grind

private theorem householder_s_mul_norm {n : Pt3Real} (hn : pt3NormSq n ≠ 0) :
    ((2 : CReal) / pt3NormSq n) * (n.1 * n.1 + n.2.1 * n.2.1 + n.2.2 * n.2.2) = (2 : CReal) :=
  creal_div_mul_cancel hn
public theorem householderMat3Gen_transpose (n : Pt3Real) :
    mat3Transpose (householderMat3Gen n) = householderMat3Gen n := by
  apply mat3_ext <;> dsimp only [mat3Transpose, householderMat3Gen] <;> grind
public theorem householderMat3Gen_mul_self {n : Pt3Real} (hn : pt3NormSq n ≠ 0) :
    mat3Mul (householderMat3Gen n) (householderMat3Gen n) = mat3Id :=
  (householder_scaled_mul_self n ((2 : CReal) / pt3NormSq n) (householder_s_mul_norm hn)).1
public theorem householderMat3Gen_orthogonal {n : Pt3Real} (hn : pt3NormSq n ≠ 0) :
    IsOrthogonal3 (householderMat3Gen n) := by
  unfold IsOrthogonal3; rw [householderMat3Gen_transpose]; exact householderMat3Gen_mul_self hn
public theorem householderMat3Gen_det {n : Pt3Real} (hn : pt3NormSq n ≠ 0) :
    mat3Det (householderMat3Gen n) = -(1 : CReal) :=
  (householder_scaled_mul_self n ((2 : CReal) / pt3NormSq n) (householder_s_mul_norm hn)).2
public theorem householderMat3_eq_gen {n : Pt3Real} (hn : pt3NormSq n = 1) :
    householderMat3 n = householderMat3Gen n := by
  have h2 : (2 : CReal) / pt3NormSq n = (2 : CReal) := by
    rw [hn, CReal.div_eq_mul_inv, creal_inv_one, CReal.mul_one]
  unfold householderMat3 householderMat3Gen; rw [h2]
public theorem householderMat3_orthogonal {n : Pt3Real} (hn : pt3NormSq n = 1) :
    IsOrthogonal3 (householderMat3 n) := by
  rw [householderMat3_eq_gen hn]
  exact householderMat3Gen_orthogonal (by rw [hn]; exact CReal.one_ne_zero)
public theorem householderMat3_det {n : Pt3Real} (hn : pt3NormSq n = 1) :
    mat3Det (householderMat3 n) = -(1 : CReal) := by
  rw [householderMat3_eq_gen hn]; exact householderMat3Gen_det (by rw [hn]; exact CReal.one_ne_zero)
private theorem householderMat3Gen_mulVec_self {n : Pt3Real} (hn : pt3NormSq n ≠ 0) :
    mat3MulVec (householderMat3Gen n) n = pt3Neg n := by
  have := householder_s_mul_norm hn
  apply pt3_ext <;> simp only [mat3MulVec, householderMat3Gen, pt3Neg] <;> grind
public theorem mirrorPt3Gen_involutive {n : Pt3Real} (hn : pt3NormSq n ≠ 0)
    (d : CReal) (p : Pt3Real) : mirrorPt3Gen n d (mirrorPt3Gen n d p) = p := by
  unfold mirrorPt3Gen affineApply3
  rw [mat3MulVec_add, ← mat3MulVec_mul, householderMat3Gen_mul_self hn, mat3MulVec_id,
    mat3MulVec_scale, householderMat3Gen_mulVec_self hn]
  apply pt3_ext <;> simp only [pt3Add, pt3Scale, pt3Neg] <;> grind
public theorem mirrorPt3_involutive {n : Pt3Real} (hn : pt3NormSq n = 1)
    (d : CReal) (p : Pt3Real) : mirrorPt3 n d (mirrorPt3 n d p) = p := by
  have hEq : mirrorPt3 n d = mirrorPt3Gen n d := by
    funext q; unfold mirrorPt3 mirrorPt3Gen
    rw [householderMat3_eq_gen hn, hn, CReal.div_eq_mul_inv, creal_inv_one, CReal.mul_one]
  rw [hEq]; exact mirrorPt3Gen_involutive (by rw [hn]; exact CReal.one_ne_zero) d p

/-! ## 2. `Set3` Transforms, Mirror, PolarArray, & `ProfilesCertMath` Bridges -/

public theorem transformSet3_iff_pullback {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (S : Set3) (p : Pt3Real) :
    TransformSet3 R t S p ↔ S (affineInvApply3 R t p) :=
  ⟨fun ⟨_, hSq, heq⟩ => heq ▸ (affineApply3_inv_left hR t _).symm ▸ hSq,
   fun hS => ⟨affineInvApply3 R t p, hS, affineApply3_inv_right hR t p⟩⟩
public theorem transformSet3_apply_iff {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (S : Set3) (q : Pt3Real) :
    TransformSet3 R t S (affineApply3 R t q) ↔ S q := by
  rw [transformSet3_iff_pullback hR, affineApply3_inv_left hR]
public theorem transformSet3_congr (R : Mat3Real) (t : Pt3Real) {S T : Set3} (h : SetEq3 S T) :
    SetEq3 (TransformSet3 R t S) (TransformSet3 R t T) := fun _ =>
  ⟨fun ⟨q, hSq, heq⟩ => ⟨q, (h q).mp hSq, heq⟩, fun ⟨q, hTq, heq⟩ => ⟨q, (h q).mpr hTq, heq⟩⟩
public theorem transformSet3_id (S : Set3) : SetEq3 (TransformSet3 mat3Id pt3Zero S) S := by
  intro p; constructor
  · rintro ⟨q, hSq, rfl⟩; unfold affineApply3; rwa [mat3MulVec_id, pt3_add_zero]
  · intro hSp; refine ⟨p, hSp, ?_⟩; unfold affineApply3; rw [mat3MulVec_id, pt3_add_zero]
public theorem transformSet3_comp (R1 R2 : Mat3Real) (t1 t2 : Pt3Real) (S : Set3) :
    SetEq3 (TransformSet3 R2 t2 (TransformSet3 R1 t1 S))
      (TransformSet3 (mat3Mul R2 R1) (pt3Add (mat3MulVec R2 t1) t2) S) := by
  have hApp : ∀ q : Pt3Real, affineApply3 R2 t2 (affineApply3 R1 t1 q) =
      affineApply3 (mat3Mul R2 R1) (pt3Add (mat3MulVec R2 t1) t2) q := fun q => by
    unfold affineApply3; rw [mat3MulVec_add, mat3MulVec_mul]
    apply pt3_ext <;> simp only [pt3Add] <;> grind
  exact fun _ => ⟨fun ⟨_, ⟨q, hSq, h1⟩, h2⟩ => ⟨q, hSq, (hApp q).symm.trans (h1 ▸ h2)⟩,
    fun ⟨q, hSq, h1⟩ => ⟨affineApply3 R1 t1 q, ⟨q, hSq, rfl⟩, (hApp q).trans h1⟩⟩

public theorem transformSet3_preserves_interior {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (S : Set3) :
    SetEq3 (Interior3 (TransformSet3 R t S)) (TransformSet3 R t (Interior3 S)) := by
  intro p; rw [transformSet3_iff_pullback hR]; constructor
  · rintro ⟨r, hr, hball⟩
    refine ⟨r, hr, fun q hq => ?_⟩
    have hb : Ball p r (affineApply3 R t q) := by
      unfold Ball at hq ⊢
      have hiso := affineApply3_isometry hR t (affineInvApply3 R t p) q
      rw [affineApply3_inv_right hR] at hiso; rwa [hiso]
    exact (transformSet3_apply_iff hR t S q).mp (hball (affineApply3 R t q) hb)
  · rintro ⟨r, hr, hball⟩
    refine ⟨r, hr, fun q hq => ?_⟩
    have hb : Ball (affineInvApply3 R t p) r (affineInvApply3 R t q) := by
      unfold Ball at hq ⊢; rwa [affineInvApply3_isometry hR]
    exact (transformSet3_iff_pullback hR t S q).mpr (hball (affineInvApply3 R t q) hb)

public theorem transformSet3_preserves_closure {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (S : Set3) :
    SetEq3 (Closure3 (TransformSet3 R t S)) (TransformSet3 R t (Closure3 S)) := by
  intro p; rw [transformSet3_iff_pullback hR]; constructor
  · intro hcl r hr
    obtain ⟨q, hq, hTq⟩ := hcl r hr
    refine ⟨affineInvApply3 R t q, ?_, (transformSet3_iff_pullback hR t S q).mp hTq⟩
    unfold Ball at hq ⊢; rwa [affineInvApply3_isometry hR]
  · intro hcl r hr
    obtain ⟨q, hq, hSq⟩ := hcl r hr
    refine ⟨affineApply3 R t q, ?_, (transformSet3_apply_iff hR t S q).mpr hSq⟩
    unfold Ball at hq ⊢
    have hiso := affineApply3_isometry hR t (affineInvApply3 R t p) q
    rw [affineApply3_inv_right hR] at hiso; rwa [hiso]

public theorem transformSet3_preserves_boundary {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (S : Set3) :
    SetEq3 (Boundary3 (TransformSet3 R t S)) (TransformSet3 R t (Boundary3 S)) := by
  have hCompl : SetEq3 (fun q => ¬ TransformSet3 R t S q) (TransformSet3 R t (fun q => ¬ S q)) := by
    intro q; dsimp only; rw [transformSet3_iff_pullback hR, transformSet3_iff_pullback hR]
  intro p; unfold Boundary3 Boundary
  have h1 := transformSet3_preserves_closure hR t S p
  have h2 := (closure_congr hCompl p).trans
    (transformSet3_preserves_closure hR t (fun q => ¬ S q) p)
  rw [transformSet3_iff_pullback hR] at h1 h2 ⊢
  exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩

public theorem transformSet3_preserves_regularize {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (S : Set3) :
    SetEq3 (Regularize (TransformSet3 R t S)) (TransformSet3 R t (Regularize S)) := by
  unfold Regularize
  exact setEq3_trans (closure_congr (transformSet3_preserves_interior hR t S))
    (transformSet3_preserves_closure hR t (Interior S))

public theorem transformSet3_preserves_regular {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) {S : Set3} (hS : IsRegularClosed S) :
    IsRegularClosed (TransformSet3 R t S) := by
  intro p
  have h1 := transformSet3_preserves_regularize hR t S p
  rw [transformSet3_iff_pullback hR] at h1 ⊢
  exact (hS (affineInvApply3 R t p)).trans h1.symm

public theorem transformSet3_commutes_union {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (A B : Set3) :
    SetEq3 (TransformSet3 R t (RegUnion A B))
      (RegUnion (TransformSet3 R t A) (TransformSet3 R t B)) :=
  setEq3_trans (setEq3_symm (transformSet3_preserves_regularize hR t (fun q => A q ∨ B q)))
    (regularize_congr fun _ => by
      rw [transformSet3_iff_pullback hR, transformSet3_iff_pullback hR,
        transformSet3_iff_pullback hR])
public theorem transformSet3_commutes_inter {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (A B : Set3) :
    SetEq3 (TransformSet3 R t (RegInter A B))
      (RegInter (TransformSet3 R t A) (TransformSet3 R t B)) :=
  setEq3_trans (setEq3_symm (transformSet3_preserves_regularize hR t (fun q => A q ∧ B q)))
    (regularize_congr fun _ => by
      rw [transformSet3_iff_pullback hR, transformSet3_iff_pullback hR,
        transformSet3_iff_pullback hR])
public theorem transformSet3_commutes_diff {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (A B : Set3) :
    SetEq3 (TransformSet3 R t (RegDiff A B))
      (RegDiff (TransformSet3 R t A) (TransformSet3 R t B)) :=
  setEq3_trans (setEq3_symm (transformSet3_preserves_regularize hR t (fun q => A q ∧ ¬ B q)))
    (regularize_congr fun _ => by
      rw [transformSet3_iff_pullback hR, transformSet3_iff_pullback hR,
        transformSet3_iff_pullback hR])
public theorem transformSet3_commutes_regOp {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (op : BoolOp) (A B : Set3) :
    SetEq3 (TransformSet3 R t (RegOp op A B))
      (RegOp op (TransformSet3 R t A) (TransformSet3 R t B)) := by
  cases op with
  | union => exact transformSet3_commutes_union hR t A B
  | inter => exact transformSet3_commutes_inter hR t A B
  | diff => exact transformSet3_commutes_diff hR t A B

/-! ### Mirror & PolarArray Theorems -/

public theorem mirrorSet3Gen_involutive {n : Pt3Real} (hn : pt3NormSq n ≠ 0)
    (d : CReal) (S : Set3) :
    SetEq3 (MirrorSet3Gen n d (MirrorSet3Gen n d S)) S := by
  intro p; constructor
  · rintro ⟨w, ⟨q, hSq, rfl⟩, rfl⟩
    have hinv := mirrorPt3Gen_involutive hn d q
    unfold mirrorPt3Gen at hinv
    rwa [hinv]
  · intro hSp
    exact ⟨mirrorPt3Gen n d p, ⟨p, hSp, rfl⟩, mirrorPt3Gen_involutive hn d p⟩

public theorem mirrorSet3_involutive {n : Pt3Real} (hn : pt3NormSq n = 1)
    (d : CReal) (S : Set3) :
    SetEq3 (MirrorSet3 n d (MirrorSet3 n d S)) S := by
  have hEq : ∀ X : Set3, SetEq3 (MirrorSet3 n d X) (MirrorSet3Gen n d X) := by
    intro X p; unfold MirrorSet3 MirrorSet3Gen
    rw [householderMat3_eq_gen hn, hn, CReal.div_eq_mul_inv, creal_inv_one, CReal.mul_one]
  exact setEq3_trans (setEq3_trans (hEq _) (transformSet3_congr _ _ (hEq S)))
    (mirrorSet3Gen_involutive (by rw [hn]; exact CReal.one_ne_zero) d S)

public theorem mirrorSet3_det_neg_one_orientation_flip {n : Pt3Real} (hn : pt3NormSq n = 1)
    (d : CReal) (S : Set3) :
    IsOrthogonal3 (householderMat3 n) ∧
    mat3Det (householderMat3 n) = -(1 : CReal) ∧
    (∀ B : Mat3Real, mat3Det (mat3Mul (householderMat3 n) B) = -mat3Det B) ∧
    (IsRegularClosed S → IsRegularClosed (MirrorSet3 n d S)) := by
  have hOrth := householderMat3_orthogonal hn
  have hDet := householderMat3_det hn
  refine ⟨hOrth, hDet, fun B => ?_, fun hS => transformSet3_preserves_regular hOrth _ hS⟩
  rw [mat3Det_mul, hDet]; grind

private theorem polarStep_comp_pt (c : Pt3Real) (Rstep : Mat3Real) (a b : Nat) (q : Pt3Real) :
    affineApply3 (mat3Pow Rstep a) (polarStepOffset c Rstep a)
      (affineApply3 (mat3Pow Rstep b) (polarStepOffset c Rstep b) q) =
    affineApply3 (mat3Pow Rstep (a + b)) (polarStepOffset c Rstep (a + b)) q := by
  unfold affineApply3 polarStepOffset
  rw [mat3Pow_add, mat3MulVec_add, mat3MulVec_sub, ← mat3MulVec_mul, ← mat3MulVec_mul]
  apply pt3_ext <;> simp only [pt3Add, pt3Sub] <;> grind

public theorem polarStepSet3_comp (c : Pt3Real) (Rstep : Mat3Real) (a b : Nat) (S : Set3) :
    SetEq3 (polarStepSet3 c Rstep a (polarStepSet3 c Rstep b S))
      (polarStepSet3 c Rstep (a + b) S) := fun _ =>
  ⟨fun ⟨_, ⟨q, hSq, h1⟩, h2⟩ => ⟨q, hSq, (polarStep_comp_pt c Rstep a b q).symm.trans (h1 ▸ h2)⟩,
   fun ⟨q, hSq, h1⟩ =>
     ⟨affineApply3 (mat3Pow Rstep b) (polarStepOffset c Rstep b) q, ⟨q, hSq, rfl⟩,
       (polarStep_comp_pt c Rstep a b q).trans h1⟩⟩

public theorem polarStepSet3_fixes_axis {Rstep : Mat3Real} {axis : Pt3Real}
    (hFix : mat3MulVec Rstep axis = axis) (c : Pt3Real) (s : CReal) :
    ∀ j : Nat,
      affineApply3 (mat3Pow Rstep j) (polarStepOffset c Rstep j) (pt3Add c (pt3Scale s axis)) =
        pt3Add c (pt3Scale s axis) := by
  have hPowFix : ∀ j : Nat, mat3MulVec (mat3Pow Rstep j) axis = axis := fun j => by
    induction j with
    | zero => exact mat3MulVec_id axis
    | succ k ih => dsimp only [mat3Pow]; rw [mat3MulVec_mul, ih, hFix]
  intro j; unfold affineApply3 polarStepOffset
  rw [mat3MulVec_add, mat3MulVec_scale, hPowFix j]
  apply pt3_ext <;> simp only [pt3Add, pt3Sub] <;> grind

private theorem isRegularClosed_empty_loc : IsRegularClosed (fun _ => False) := by
  intro p; constructor
  · exact False.elim
  · intro hcl; obtain ⟨_, _, hInt⟩ := hcl 1 creal_zero_lt_one; exact interior_subset_loc hInt

private theorem isRegularClosed_union_loc {S T : Set3}
    (hS : IsRegularClosed S) (hT : IsRegularClosed T) :
    IsRegularClosed (fun p => S p ∨ T p) := by
  intro p; constructor
  · rintro (hSp | hTp)
    · exact closure_mono_loc (fun _ hq => interior_mono_loc (fun _ hz => Or.inl hz) hq)
        ((hS p).mp hSp)
    · exact closure_mono_loc (fun _ hq => interior_mono_loc (fun _ hz => Or.inr hz) hq)
        ((hT p).mp hTp)
  · intro hp
    exact isClosed3_union_loc (isClosed3_of_reg_loc hS) (isClosed3_of_reg_loc hT) p
      (closure_mono_loc (fun _ hq => interior_subset_loc hq) hp)

public theorem polarArraySet3_isRegularClosed (c : Pt3Real) (k : Nat) {Rstep : Mat3Real}
    (hR : IsOrthogonal3 Rstep) {S : Set3} (hS : IsRegularClosed S) :
    IsRegularClosed (PolarArraySet3 c k Rstep S) := by
  induction k with
  | zero =>
    exact isRegularClosed_of_eq
      (fun _ => ⟨False.elim, fun ⟨_, hj, _⟩ => by omega⟩) isRegularClosed_empty_loc
  | succ m ih =>
    have hUn := isRegularClosed_union_loc ih
      (transformSet3_preserves_regular (isOrthogonal3_pow hR m) (polarStepOffset c Rstep m) hS)
    refine isRegularClosed_of_eq (fun p => ⟨?_, ?_⟩) hUn
    · rintro (⟨j, hj, hp⟩ | hp)
      · exact ⟨j, by omega, hp⟩
      · exact ⟨m, by omega, hp⟩
    · rintro ⟨j, hj, hp⟩
      by_cases hjm : j < m
      · exact Or.inl ⟨j, hjm, hp⟩
      · have he : j = m := by omega
        subst he; exact Or.inr hp

public theorem polarArraySet3_eq_regUnion (c : Pt3Real) (k : Nat) {Rstep : Mat3Real}
    (hR : IsOrthogonal3 Rstep) {S : Set3} (hS : IsRegularClosed S) :
    SetEq3 (PolarArraySet3 c k Rstep S) (polarArrayRegUnion c Rstep S k) := by
  induction k with
  | zero => exact fun _ => ⟨fun ⟨_, hj, _⟩ => by omega, False.elim⟩
  | succ m ih =>
    have hRegM := isRegularClosed_of_eq ih (polarArraySet3_isRegularClosed c m hR hS)
    have hStep :=
      transformSet3_preserves_regular (isOrthogonal3_pow hR m) (polarStepOffset c Rstep m) hS
    intro p; dsimp only [polarArrayRegUnion]
    have hUn := (isRegularClosed_union_loc hRegM hStep p).symm
    dsimp only at hUn
    rw [show RegUnion (polarArrayRegUnion c Rstep S m) (polarStepSet3 c Rstep m S) p ↔
        polarArrayRegUnion c Rstep S m p ∨ polarStepSet3 c Rstep m S p from hUn, ← ih p]
    constructor
    · rintro ⟨j, hj, hp⟩
      by_cases hjm : j < m
      · exact Or.inl ⟨j, hjm, hp⟩
      · have he : j = m := by omega
        subst he; exact Or.inr hp
    · rintro (⟨j, hj, hp⟩ | hp)
      · exact ⟨j, by omega, hp⟩
      · exact ⟨m, by omega, hp⟩

public theorem polarArraySet3_cyclic_closed (c : Pt3Real) {k : Nat} (hk : 0 < k)
    {Rstep : Mat3Real} (_hR : IsOrthogonal3 Rstep) (hCyc : mat3Pow Rstep k = mat3Id) (S : Set3) :
    SetEq3 (polarStepSet3 c Rstep 1 (PolarArraySet3 c k Rstep S))
      (PolarArraySet3 c k Rstep S) := by
  have hZero : polarStepSet3 c Rstep k S = polarStepSet3 c Rstep 0 S := by
    unfold polarStepSet3 polarStepOffset; rw [hCyc]; rfl
  intro p; constructor
  · rintro ⟨w, ⟨j, hj, ⟨q, hSq, rfl⟩⟩, rfl⟩
    have hpt := polarStep_comp_pt c Rstep 1 j q
    by_cases hlt : j + 1 < k
    · refine ⟨j + 1, hlt, ⟨q, hSq, ?_⟩⟩; rw [Nat.add_comm] at hpt; exact hpt.symm
    · rw [show 1 + j = k by omega] at hpt
      refine ⟨0, hk, ?_⟩; rw [← hZero]; exact ⟨q, hSq, hpt.symm⟩
  · rintro ⟨j, hj, ⟨q, hSq, rfl⟩⟩
    cases j with
    | zero =>
      refine ⟨affineApply3 (mat3Pow Rstep (k - 1)) (polarStepOffset c Rstep (k - 1)) q,
        ⟨k - 1, by omega, ⟨q, hSq, rfl⟩⟩, ?_⟩
      have hpt := polarStep_comp_pt c Rstep 1 (k - 1) q
      rw [show 1 + (k - 1) = k by omega] at hpt; rw [hpt]
      unfold affineApply3 polarStepOffset; rw [hCyc]; rfl
    | succ m =>
      refine ⟨affineApply3 (mat3Pow Rstep m) (polarStepOffset c Rstep m) q,
        ⟨m, by omega, ⟨q, hSq, rfl⟩⟩, ?_⟩
      have hpt := polarStep_comp_pt c Rstep 1 m q
      rw [show 1 + m = m + 1 by omega] at hpt; exact hpt

/-! ### `ProfilesCertMath` Mirror Bridge & Pure-Math Transform / PolarArray Lifts -/

private theorem profBasis3Det_lift_mat3 (b : ProfBasis3) :
    mat3Det (mat3OfBasisCols b) = CReal.ofRat (profBasis3Det b : Rat) := by
  unfold mat3Det mat3OfBasisCols profBasis3Det
  simp only [creal_ofRat_int_add, creal_ofRat_int_sub, creal_ofRat_int_mul]
  grind

private theorem profVec3HouseholderEq_lift {n v r : ProfVec3}
    (hnPos : 0 < profVec3NormSq n) (hEq : profVec3HouseholderEq n v r) :
    mat3MulVec (householderMat3Gen (pt3OfProfVec3 n)) (pt3OfProfVec3 v) = pt3OfProfVec3 r := by
  let nr := pt3OfProfVec3 n
  let vr := pt3OfProfVec3 v
  have hn2Real : pt3NormSq nr = CReal.ofRat (profVec3NormSq n : Rat) := by
    dsimp only [nr]; unfold pt3NormSq pt3Dot pt3OfProfVec3 profVec3NormSq profVec3Dot
    simp only [creal_ofRat_int_add, creal_ofRat_int_mul]
  have hn2Pos : (0 : CReal) < pt3NormSq nr := by
    rw [hn2Real]; exact (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hnPos)
  have hn2Ne : pt3NormSq nr ≠ 0 := hn2Pos.2.symm
  have hcan : pt3NormSq nr * ((2 : CReal) / pt3NormSq nr) = (2 : CReal) :=
    creal_mul_div_cancel hn2Ne
  have hdot : pt3Dot nr vr = CReal.ofRat (profVec3Dot n v : Rat) := by
    dsimp only [nr, vr]; unfold pt3Dot pt3OfProfVec3 profVec3Dot
    simp only [creal_ofRat_int_add, creal_ofRat_int_mul]
  have hScaled : ∀ (rc vc nc : Int),
      profVec3NormSq n * rc = profVec3NormSq n * vc - 2 * profVec3Dot n v * nc →
      pt3NormSq nr * CReal.ofRat (rc : Rat) =
        pt3NormSq nr * CReal.ofRat (vc : Rat) -
          (2 : CReal) * pt3Dot nr vr * CReal.ofRat (nc : Rat) := by
    intro rc vc nc h
    rw [hn2Real, hdot, ← creal_ofRat_int_mul, h]
    simp only [creal_ofRat_int_sub, creal_ofRat_int_mul]; rfl
  have hx := hScaled r.x v.x n.x (congrArg ProfVec3.x hEq)
  have hy := hScaled r.y v.y n.y (congrArg ProfVec3.y hEq)
  have hz := hScaled r.z v.z n.z (congrArg ProfVec3.z hEq)
  have cancel : ∀ a b : CReal, pt3NormSq nr * a = pt3NormSq nr * b → a = b := fun a b hab => by
    have h0 : pt3NormSq nr * (a - b) = 0 := by rw [CReal.mul_sub, hab, CReal.sub_self]
    rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
    · exact absurd h1 hn2Ne
    · exact CReal.sub_eq_zero_iff.mp h2
  have hVec : ∀ a b c : CReal,
      pt3NormSq nr * (mat3MulVec (householderMat3Gen nr) (a, b, c)).1 =
        pt3NormSq nr * a - (2 : CReal) * pt3Dot nr (a, b, c) * nr.1 ∧
      pt3NormSq nr * (mat3MulVec (householderMat3Gen nr) (a, b, c)).2.1 =
        pt3NormSq nr * b - (2 : CReal) * pt3Dot nr (a, b, c) * nr.2.1 ∧
      pt3NormSq nr * (mat3MulVec (householderMat3Gen nr) (a, b, c)).2.2 =
        pt3NormSq nr * c - (2 : CReal) * pt3Dot nr (a, b, c) * nr.2.2 := by
    intro a b c
    dsimp only [mat3MulVec, householderMat3Gen, pt3Dot]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  have hv := hVec vr.1 vr.2.1 vr.2.2
  apply pt3_ext
  · exact cancel _ _ (hv.1.trans hx.symm)
  · exact cancel _ _ (hv.2.1.trans hy.symm)
  · exact cancel _ _ (hv.2.2.trans hz.symm)

private theorem profBasis3HouseholderEq_lift_mat3 {n : ProfVec3} {inB rawB : ProfBasis3}
    (hnPos : 0 < profVec3NormSq n) (hEq : profBasis3HouseholderEq n inB rawB) :
    mat3Mul (householderMat3Gen (pt3OfProfVec3 n)) (mat3OfBasisCols inB) =
      mat3OfBasisCols rawB := by
  have hu := profVec3HouseholderEq_lift hnPos hEq.1
  have hv := profVec3HouseholderEq_lift hnPos hEq.2.1
  have hw := profVec3HouseholderEq_lift hnPos hEq.2.2
  exact mat3_ext (congrArg Prod.fst hu) (congrArg Prod.fst hv) (congrArg Prod.fst hw)
    (congrArg (fun p => p.2.1) hu) (congrArg (fun p => p.2.1) hv) (congrArg (fun p => p.2.1) hw)
    (congrArg (fun p => p.2.2) hu) (congrArg (fun p => p.2.2) hv) (congrArg (fun p => p.2.2) hw)

private theorem profBasis3RestoredFrom_lift_mat3 {rawB outB : ProfBasis3}
    (hRest : profBasis3RestoredFrom rawB outB) :
    ∃ P : Mat3Real, (P = mat3NegV ∨ P = mat3NegW ∨ P = mat3SwapUV) ∧
      IsOrthogonal3 P ∧ mat3Det P = -(1 : CReal) ∧
      mat3OfBasisCols outB = mat3Mul (mat3OfBasisCols rawB) P := by
  rcases hRest with rfl | rfl | rfl
  · refine ⟨mat3NegV, Or.inl rfl, ?_, by unfold mat3Det mat3NegV; grind, ?_⟩
    · unfold IsOrthogonal3
      apply mat3_ext <;> dsimp only [mat3Mul, mat3Transpose, mat3NegV, mat3Id] <;> grind
    · apply mat3_ext <;>
        dsimp only [mat3OfBasisCols, profBasis3NegV, profVec3Neg, mat3Mul, mat3NegV] <;>
        (try simp only [Rat.intCast_neg, CReal.ofRat_neg]) <;> grind
  · refine ⟨mat3NegW, Or.inr (Or.inl rfl), ?_, by unfold mat3Det mat3NegW; grind, ?_⟩
    · unfold IsOrthogonal3
      apply mat3_ext <;> dsimp only [mat3Mul, mat3Transpose, mat3NegW, mat3Id] <;> grind
    · apply mat3_ext <;>
        dsimp only [mat3OfBasisCols, profBasis3NegW, profVec3Neg, mat3Mul, mat3NegW] <;>
        (try simp only [Rat.intCast_neg, CReal.ofRat_neg]) <;> grind
  · refine ⟨mat3SwapUV, Or.inr (Or.inr rfl), ?_, by unfold mat3Det mat3SwapUV; grind, ?_⟩
    · unfold IsOrthogonal3
      apply mat3_ext <;> dsimp only [mat3Mul, mat3Transpose, mat3SwapUV, mat3Id] <;> grind
    · apply mat3_ext <;>
        dsimp only [mat3OfBasisCols, profBasis3SwapUV, mat3Mul, mat3SwapUV] <;> grind

/-- **Pure-Math Rigid Transform `Set3` Soundness (`profiles_transform_cert_sound_set3`):**
Pure-math `Set3` lift (no separate C0 transform checker in `ProfilesCert`): any orthogonal rigid
transform (`R^T R = I`, automatically implying `R R^T = I` and `det(R) = ±1`) combined with
off-boundary producer agreement `hAgree` between regular closed solids `S` and `C` certifies
literal `SetEq3 C (TransformSet3 R t S)` at every point of `ℝ³`. -/
public theorem profiles_transform_cert_sound_set3
    (R : Mat3Real) (t : Pt3Real) (S C K : Set3)
    (hOrth : IsOrthogonal3 R)
    (hS : IsRegularClosed S) (hC : IsRegularClosed C)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3Real, ¬ K p → (C p ↔ TransformSet3 R t S p)) :
    (mat3Det R = (1 : CReal) ∨ mat3Det R = -(1 : CReal)) ∧
    mat3Mul R (mat3Transpose R) = mat3Id ∧
    IsRegularClosed (TransformSet3 R t S) ∧
    SetEq3 C (TransformSet3 R t S) := by
  have hReg := transformSet3_preserves_regular hOrth t hS
  exact ⟨isOrthogonal3_det_pm_one hOrth, isOrthogonal3_mul_transpose hOrth, hReg,
    dense_agreement_loc hC hReg hKclosed hKemp hAgree⟩

/-- **Mirror `Set3` Certificate Soundness (`profiles_mirror_cert_sound_set3`):**
Directly bridges `ProfilesCert.MirrorFrameCertOk m` (`ProfilesCertMath.mirror_det_flip_sound` +
`householder_restored_preserves_det`) to exact `ℝ³` Householder reflection (`H * [inBasis] =
[rawBasis]`), signed-permutation restoration `[outBasis] = [rawBasis] * P` (`P ∈ {mat3NegV,
mat3NegW, mat3SwapUV}`), and `SetEq3 C (MirrorSet3Gen n d S)` under off-boundary producer agreement
`hAgree`. -/
public theorem profiles_mirror_cert_sound_set3
    (m : MirrorFrameCertModel) (d : CReal) (S C K : Set3)
    (hCert : MirrorFrameCertOk m)
    (hS : IsRegularClosed S) (hC : IsRegularClosed C)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3Real, ¬ K p → (C p ↔ MirrorSet3Gen (pt3OfProfVec3 m.normal) d S p)) :
    let n := pt3OfProfVec3 m.normal
    let H := householderMat3Gen n
    (0 : CReal) < pt3NormSq n ∧
    IsOrthogonal3 H ∧
    mat3Det H = -(1 : CReal) ∧
    mat3Mul H (mat3OfBasisCols m.inBasis) = mat3OfBasisCols m.rawBasis ∧
    (∃ P : Mat3Real, (P = mat3NegV ∨ P = mat3NegW ∨ P = mat3SwapUV) ∧
      IsOrthogonal3 P ∧ mat3Det P = -(1 : CReal) ∧
      mat3OfBasisCols m.outBasis = mat3Mul (mat3OfBasisCols m.rawBasis) P) ∧
    mat3Det (mat3OfBasisCols m.rawBasis) = -mat3Det (mat3OfBasisCols m.inBasis) ∧
    mat3Det (mat3OfBasisCols m.outBasis) = mat3Det (mat3OfBasisCols m.inBasis) ∧
    (0 : CReal) < mat3Det (mat3OfBasisCols m.outBasis) ∧
    m.loopReversed = 1 ∧
    SetEq3 C (MirrorSet3Gen n d S) ∧
    (pt3NormSq n = 1 → SetEq3 C (MirrorSet3 n d S)) := by
  obtain ⟨_, hnPos, hHouse, hRest, _, _, hRawDet, _, hOutPos, _, hLoop⟩ :=
    mirror_det_flip_sound hCert
  have hOutEq := householder_restored_preserves_det hnPos hHouse hRest
  dsimp only
  have hn2Real : pt3NormSq (pt3OfProfVec3 m.normal) =
      CReal.ofRat (profVec3NormSq m.normal : Rat) := by
    unfold pt3NormSq pt3Dot pt3OfProfVec3 profVec3NormSq profVec3Dot
    simp only [creal_ofRat_int_add, creal_ofRat_int_mul]
  have hn2Pos : (0 : CReal) < pt3NormSq (pt3OfProfVec3 m.normal) := by
    rw [hn2Real]; exact (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hnPos)
  have hn2Ne : pt3NormSq (pt3OfProfVec3 m.normal) ≠ 0 := hn2Pos.2.symm
  have hOrth := householderMat3Gen_orthogonal hn2Ne
  have hSetEq := dense_agreement_loc hC (transformSet3_preserves_regular hOrth _ hS)
    hKclosed hKemp hAgree
  refine ⟨hn2Pos, hOrth, householderMat3Gen_det hn2Ne,
    profBasis3HouseholderEq_lift_mat3 hnPos hHouse, profBasis3RestoredFrom_lift_mat3 hRest,
    ?_, ?_, ?_, hLoop, hSetEq, fun hUnit p => ?_⟩
  · rw [profBasis3Det_lift_mat3, profBasis3Det_lift_mat3, hRawDet, Rat.intCast_neg, CReal.ofRat_neg]
  · rw [profBasis3Det_lift_mat3, profBasis3Det_lift_mat3, hOutEq]
  · rw [profBasis3Det_lift_mat3]; exact (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hOutPos)
  · refine (hSetEq p).trans ?_
    unfold MirrorSet3
    rw [householderMat3_eq_gen hUnit, hUnit, CReal.div_eq_mul_inv, creal_inv_one, CReal.mul_one]

/-- **Pure-Math PolarArray `Set3` Soundness (`profiles_polar_array_cert_sound_set3`):**
Pure-math `Set3` lift (no separate C0 polar-array checker in `ProfilesCert`): given a proper
`k`-fold rotation step fixing non-zero `axis` about `c` plus off-boundary producer agreement
`hAgree`, certifies `SetEq3 C (PolarArraySet3 c k Rstep S)`, equivalence with iterated `RegUnion`,
per-copy orientation preservation, axis-line invariance, and cyclic closure under `Rstep`. -/
public theorem profiles_polar_array_cert_sound_set3
    (axis c : Pt3Real) (k : Nat) (Rstep : Mat3Real) (S C K : Set3)
    (hk : 0 < k) (hRot : IsProperRotation3 Rstep)
    (hAxisNz : axis ≠ pt3Zero)
    (hAxis : mat3MulVec Rstep axis = axis)
    (hCyc : mat3Pow Rstep k = mat3Id)
    (hS : IsRegularClosed S) (hC : IsRegularClosed C)
    (hKclosed : IsClosed3 K) (hKemp : EmptyInterior3 K)
    (hAgree : ∀ p : Pt3Real, ¬ K p → (C p ↔ PolarArraySet3 c k Rstep S p)) :
    axis ≠ pt3Zero ∧
    (∀ j : Nat, IsProperRotation3 (mat3Pow Rstep j)) ∧
    (∀ (j : Nat) (s : CReal),
      affineApply3 (mat3Pow Rstep j) (polarStepOffset c Rstep j) (pt3Add c (pt3Scale s axis)) =
        pt3Add c (pt3Scale s axis)) ∧
    IsRegularClosed (PolarArraySet3 c k Rstep S) ∧
    SetEq3 C (PolarArraySet3 c k Rstep S) ∧
    SetEq3 C (polarArrayRegUnion c Rstep S k) ∧
    SetEq3 (polarStepSet3 c Rstep 1 C) C := by
  have hRegP := polarArraySet3_isRegularClosed c k hRot.1 hS
  have hEq := dense_agreement_loc hC hRegP hKclosed hKemp hAgree
  have hCycC := setEq3_trans (setEq3_trans (transformSet3_congr _ _ hEq)
    (polarArraySet3_cyclic_closed c hk hRot.1 hCyc S)) (setEq3_symm hEq)
  exact ⟨hAxisNz, isProperRotation3_pow hRot, fun j s => polarStepSet3_fixes_axis hAxis c s j,
    hRegP, hEq, setEq3_trans hEq (polarArraySet3_eq_regUnion c k hRot.1 hS), hCycC⟩

/-! ## 3. Minkowski Dilation, Erosion, Rounding, & Shelling (`MinkowskiCertMath` Bridges) -/

public theorem minkDilateSet3_mono {A B : Set3} (hsub : ∀ p, A p → B p) (r : CReal) :
    ∀ p : Pt3Real, MinkDilateSet3 A r p → MinkDilateSet3 B r p :=
  fun _ ⟨q, hAq, hd⟩ => ⟨q, hsub q hAq, hd⟩
public theorem minkDilateSet3_mono_radius (A : Set3) {r1 r2 : CReal}
    (hr1 : (0 : CReal) ≤ r1) (hle : r1 ≤ r2) :
    ∀ p : Pt3Real, MinkDilateSet3 A r1 p → MinkDilateSet3 A r2 p := by
  have hsq : r1 * r1 ≤ r2 * r2 :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr1)
      (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr1 hle))
  exact fun _ ⟨q, hAq, hd⟩ => ⟨q, hAq, CReal.le_trans hd hsq⟩
public theorem minkErodeSet3_mono {A B : Set3} (hsub : ∀ p, A p → B p) (r : CReal) :
    ∀ p : Pt3Real, MinkErodeSet3 A r p → MinkErodeSet3 B r p := fun _ hp v hv => hsub _ (hp v hv)
public theorem minkDilateSet3_contains_base (A : Set3) {r : CReal} (_hr : (0 : CReal) ≤ r) :
    ∀ p : Pt3Real, A p → MinkDilateSet3 A r p :=
  fun p hAp => ⟨p, hAp, by rw [creal_distSq_self]; exact CReal.sq_nonneg r⟩
public theorem minkErodeSet3_contained_in_base (A : Set3) (r : CReal) :
    ∀ p : Pt3Real, MinkErodeSet3 A r p → A p := fun p hp => by
  have h := hp pt3Zero (by
    rw [show pt3NormSq pt3Zero = 0 by unfold pt3NormSq pt3Dot pt3Zero; grind]
    exact CReal.sq_nonneg r)
  rwa [pt3_add_zero] at h
public theorem mink_opening_sandwich (A : Set3) {r : CReal} (hr : (0 : CReal) ≤ r) :
    (∀ p : Pt3Real, MinkErodeSet3 A r p → MinkOpenSet3 A r p) ∧
    (∀ p : Pt3Real, MinkOpenSet3 A r p → A p) :=
  ⟨minkDilateSet3_contains_base (MinkErodeSet3 A r) hr, fun p ⟨q, hEq, hd⟩ => by
    have h := hEq (pt3Sub p q) (by rwa [pt3_normSq_sub_eq_distSq]); rwa [pt3_add_sub_left] at h⟩

/-- Two-sided morphological closing sandwich: `A ⊆ (A ⊕ B_r) ⊖ B_r ⊆ A ⊕ B_r`. -/
public theorem mink_closing_sandwich (A : Set3) (r : CReal) :
    (∀ p : Pt3Real, A p → MinkCloseSet3 A r p) ∧
    (∀ p : Pt3Real, MinkCloseSet3 A r p → MinkDilateSet3 A r p) := by
  refine ⟨fun p hAp v hv => ⟨p, hAp, ?_⟩, minkErodeSet3_contained_in_base (MinkDilateSet3 A r) r⟩
  have hd : distSq (pt3Add p v) p = pt3NormSq v := by
    rw [← pt3_normSq_sub_eq_distSq]
    have h : pt3Sub (pt3Add p v) p = v := by
      apply pt3_ext <;> simp only [pt3Sub, pt3Add] <;> grind
    rw [h]
  rwa [hd]

public theorem mink_duality_erode_complement (A : Set3) (r : CReal) :
    SetEq3 (MinkErodeSet3 A r) (fun p => ¬ MinkDilateSet3 (fun q => ¬ A q) r p) := by
  intro p; constructor
  · intro hp ⟨q, hnAq, hd⟩
    have hv : pt3NormSq (pt3Sub q p) ≤ r * r := by
      rw [pt3_normSq_sub_eq_distSq, creal_distSq_symm]; exact hd
    have hAq := hp (pt3Sub q p) hv; rw [pt3_add_sub_left] at hAq; exact hnAq hAq
  · intro hnot v hv
    apply Classical.byContradiction; intro hnA; apply hnot
    refine ⟨pt3Add p v, hnA, ?_⟩
    rw [← pt3_normSq_sub_eq_distSq]
    have h : pt3Sub p (pt3Add p v) = pt3Neg v := by
      apply pt3_ext <;> simp only [pt3Sub, pt3Add, pt3Neg] <;> grind
    have hn : pt3NormSq (pt3Neg v) = pt3NormSq v := by unfold pt3NormSq pt3Dot pt3Neg; grind
    rw [h, hn]; exact hv

public theorem minkDilateSet3_commutes_transform {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t : Pt3Real) (A : Set3) (r : CReal) :
    SetEq3 (TransformSet3 R t (MinkDilateSet3 A r))
      (MinkDilateSet3 (TransformSet3 R t A) r) := by
  intro p; rw [transformSet3_iff_pullback hR]; constructor
  · rintro ⟨q, hAq, hd⟩
    refine ⟨affineApply3 R t q, (transformSet3_apply_iff hR t A q).mpr hAq, ?_⟩
    have hiso := affineApply3_isometry hR t (affineInvApply3 R t p) q
    rw [affineApply3_inv_right hR] at hiso; rwa [hiso]
  · rintro ⟨q, hTq, hd⟩
    exact ⟨affineInvApply3 R t q, (transformSet3_iff_pullback hR t A q).mp hTq,
      by rwa [affineInvApply3_isometry hR]⟩

public theorem regularize_isRegularClosed (S : Set3) : IsRegularClosed (Regularize S) := fun p =>
  ⟨closure_mono_loc fun _ hq =>
      interior_mono_loc (fun _ hz => subset_closure_loc hz) (interior_idemp_loc hq),
   fun hcl => isClosed3_closure_loc (Interior S) p
      (closure_mono_loc (fun _ hq => interior_subset_loc hq) hcl)⟩
public theorem shellSet3_isRegularClosed (S : Set3) (t : CReal) :
    IsRegularClosed (ShellSet3 S t) := regularize_isRegularClosed _
public theorem shellSet3_subset_base {S : Set3} (hClosed : IsClosed3 S) (t : CReal) :
    ∀ p : Pt3Real, ShellSet3 S t p → S p :=
  fun p hp => hClosed p (closure_mono_loc (fun _ hq => (interior_subset_loc hq).1) hp)

/-- **Exact Euclidean Clearance of Minkowski Erosion**: every point `p ∈ S ⊖ B_t` (`t ≥ 0`) has
squared Euclidean distance `≥ t²` from every point `q ∉ Int(S)` (and all of `∂S`). -/
public theorem minkErodeSet3_clearance_from_non_interior {S : Set3} {t : CReal}
    (ht : (0 : CReal) ≤ t) {p : Pt3Real} (hp : MinkErodeSet3 S t p)
    {q : Pt3Real} (hq : ¬ Interior3 S q) :
    t * t ≤ distSq p q := by
  apply Classical.byContradiction; intro hnot
  have hlt : distSq p q < t * t := by grind
  have hdnn := creal_distSq_nonneg p q
  have htpos : (0 : CReal) < t := ⟨ht, fun h0 => by rw [← h0, CReal.zero_mul] at hlt; grind⟩
  obtain ⟨δ, hδ, hsub⟩ := creal_ball_sub_ball htpos hlt
  apply hq; refine ⟨δ, hδ, fun z hz => ?_⟩
  have hbz : distSq p z < t * t := hsub z hz
  have hv : pt3NormSq (pt3Sub z p) ≤ t * t := by
    rw [pt3_normSq_sub_eq_distSq, creal_distSq_symm]; exact hbz.1
  have hSz := hp (pt3Sub z p) hv; rwa [pt3_add_sub_left] at hSz

public theorem shellSet3_disjoint_interior_erode (S : Set3) (t : CReal) :
    SetDisjoint3 (Interior3 (MinkErodeSet3 S t)) (ShellSet3 S t) := by
  rintro p ⟨r, hr, hball⟩ hSh
  obtain ⟨q, hq, hInt⟩ := hSh r hr
  exact (interior_subset_loc hInt).2 (hball q hq)

/-! ### Exact `MinkowskiCertMath` → `CReal³` Lifts -/

private theorem creal_sq_le_implies_abs_le {x r : CReal} (hr : (0 : CReal) ≤ r)
    (hsq : x * x ≤ r * r) : -r ≤ x ∧ x ≤ r := by
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt : r < -x := by grind
    have hmul : r * r < (-x) * (-x) :=
      creal_lt_of_le_of_lt (CReal.mul_le_mul_of_nonneg_left hlt.1 hr)
        (creal_mul_lt_mul_of_pos_right hlt (by grind))
    grind
  · apply Classical.byContradiction; intro hnot
    have hlt : r < x := by grind
    have hmul : r * r < x * x :=
      creal_lt_of_le_of_lt (CReal.mul_le_mul_of_nonneg_left hlt.1 hr)
        (creal_mul_lt_mul_of_pos_right hlt (by grind))
    grind

private theorem pt3_normSq_le_coords {v : Pt3Real} {r : CReal}
    (hr : (0 : CReal) ≤ r) (hv : pt3NormSq v ≤ r * r) :
    (-r ≤ v.1 ∧ v.1 ≤ r) ∧ (-r ≤ v.2.1 ∧ v.2.1 ≤ r) ∧ (-r ≤ v.2.2 ∧ v.2.2 ≤ r) := by
  unfold pt3NormSq pt3Dot at hv
  have h1 := CReal.sq_nonneg v.1; have h2 := CReal.sq_nonneg v.2.1; have h3 := CReal.sq_nonneg v.2.2
  exact ⟨creal_sq_le_implies_abs_le hr (by grind), creal_sq_le_implies_abs_le hr (by grind),
    creal_sq_le_implies_abs_le hr (by grind)⟩

private theorem minkVec3Z_normSq_lift (v : Vec3Z) :
    pt3NormSq (pt3OfVec3Z v) = CReal.ofRat (vec3NormSq v : Rat) := by
  unfold pt3NormSq pt3Dot pt3OfVec3Z vec3NormSq vec3Dot
  simp only [creal_ofRat_int_add, creal_ofRat_int_mul]

private theorem minkVec3Z_dot_lift (u v : Vec3Z) :
    pt3Dot (pt3OfVec3Z u) (pt3OfVec3Z v) = CReal.ofRat (vec3Dot u v : Rat) := by
  unfold pt3Dot pt3OfVec3Z vec3Dot
  simp only [creal_ofRat_int_add, creal_ofRat_int_mul]

private theorem minkVec3Z_sub_lift (u v : Vec3Z) :
    pt3Sub (pt3OfVec3Z u) (pt3OfVec3Z v) = pt3OfVec3Z (vec3Sub u v) := by
  apply pt3_ext <;> simp only [pt3Sub, pt3OfVec3Z, vec3Sub, creal_ofRat_int_sub]

private theorem minkVec3Z_cross_lift (u v : Vec3Z) :
    pt3Cross (pt3OfVec3Z u) (pt3OfVec3Z v) = pt3OfVec3Z (vec3Cross u v) := by
  apply pt3_ext <;>
    simp only [pt3Cross, pt3OfVec3Z, vec3Cross, creal_ofRat_int_sub, creal_ofRat_int_mul]

private theorem offsetPlane_dist_eq_creal {c : MinkOffsetCertModel} (h : OffsetPlaneGeom c) :
    let n := pt3OfVec3Z c.n
    let d0 := CReal.ofRat (c.d0 : Rat)
    let d1 := CReal.ofRat (c.d1 : Rat)
    let r := minkCertRadiusReal c
    (0 : CReal) < r ∧ (0 : CReal) < pt3NormSq n ∧ (0 : CReal) < d1 - d0 ∧
    (d1 - d0) * (d1 - d0) = r * r * pt3NormSq n := by
  obtain ⟨hrRatPos, hDistRat⟩ := offsetPlaneGeom_rat_distance h
  rcases h with ⟨_, _, hn2Pos, hd01, _⟩
  dsimp only
  have hrPos : (0 : CReal) < minkCertRadiusReal c := (creal_ofRat_lt_iff 0 _).mpr hrRatPos
  have hn2RealPos : (0 : CReal) < pt3NormSq (pt3OfVec3Z c.n) := by
    rw [minkVec3Z_normSq_lift]; exact (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hn2Pos)
  have hDiffPos : (0 : CReal) < CReal.ofRat (c.d1 : Rat) - CReal.ofRat (c.d0 : Rat) := by
    have := (creal_ofRat_lt_iff (c.d0 : Rat) (c.d1 : Rat)).mpr (Rat.intCast_lt_intCast.mpr hd01)
    grind
  refine ⟨hrPos, hn2RealPos, hDiffPos, ?_⟩
  have hLift := congrArg CReal.ofRat hDistRat
  rw [minkVec3Z_normSq_lift]; unfold minkCertRadiusReal
  rw [creal_ofRat_div, CReal.ofRat_mul, CReal.ofRat_mul, creal_ofRat_int_sub] at hLift
  have hne : CReal.ofRat (vec3NormSq c.n : Rat) ≠ 0 := by
    rw [← minkVec3Z_normSq_lift]; exact hn2RealPos.2.symm
  have hm := congrArg (· * CReal.ofRat (vec3NormSq c.n : Rat)) hLift
  rwa [creal_div_mul_cancel hne] at hm

private theorem planeFootProj3_props {n p : Pt3Real} {d0 d1 r : CReal}
    (hn2Pos : (0 : CReal) < pt3NormSq n) (hDiffPos : (0 : CReal) < d1 - d0)
    (hDistEq : (d1 - d0) * (d1 - d0) = r * r * pt3NormSq n)
    (hLo : d0 ≤ pt3Dot n p) (hHi : pt3Dot n p ≤ d1) :
    pt3Dot n (planeFootProj3 n d0 p) = d0 ∧ distSq p (planeFootProj3 n d0 p) ≤ r * r := by
  have hcan : pt3NormSq n * ((pt3Dot n p - d0) / pt3NormSq n) = pt3Dot n p - d0 :=
    creal_mul_div_cancel hn2Pos.2.symm
  constructor
  · unfold planeFootProj3
    have h1 : pt3Dot n (pt3Sub p (pt3Scale ((pt3Dot n p - d0) / pt3NormSq n) n)) =
        pt3Dot n p - pt3NormSq n * ((pt3Dot n p - d0) / pt3NormSq n) := by
      unfold pt3NormSq pt3Dot pt3Sub pt3Scale; grind
    rw [h1, hcan]; grind
  · have hdist : distSq p (planeFootProj3 n d0 p) * pt3NormSq n =
        (pt3Dot n p - d0) * (pt3Dot n p - d0) := by
      rw [← pt3_normSq_sub_eq_distSq]
      have hsub : pt3Sub p (planeFootProj3 n d0 p) =
          pt3Scale ((pt3Dot n p - d0) / pt3NormSq n) n := by
        unfold planeFootProj3; apply pt3_ext <;> simp only [pt3Sub, pt3Scale] <;> grind
      rw [hsub]
      have hns : pt3NormSq (pt3Scale ((pt3Dot n p - d0) / pt3NormSq n) n) =
          (((pt3Dot n p - d0) / pt3NormSq n) * ((pt3Dot n p - d0) / pt3NormSq n)) *
            pt3NormSq n := by unfold pt3NormSq pt3Dot pt3Scale; grind
      rw [hns]
      calc (((pt3Dot n p - d0) / pt3NormSq n) * ((pt3Dot n p - d0) / pt3NormSq n)) *
            pt3NormSq n * pt3NormSq n
          = (pt3NormSq n * ((pt3Dot n p - d0) / pt3NormSq n)) *
            (pt3NormSq n * ((pt3Dot n p - d0) / pt3NormSq n)) := by grind
        _ = (pt3Dot n p - d0) * (pt3Dot n p - d0) := by rw [hcan]
    have hsqLe : (pt3Dot n p - d0) * (pt3Dot n p - d0) ≤ r * r * pt3NormSq n := by
      rw [← hDistEq]
      exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left (by grind) (by grind))
        (CReal.mul_le_mul_of_nonneg_right (by grind) hDiffPos.1)
    apply Classical.byContradiction; intro hnot
    have hmul := creal_mul_lt_mul_of_pos_right
      (show r * r < distSq p (planeFootProj3 n d0 p) by grind) hn2Pos
    rw [hdist] at hmul; grind

/-- **Exact `CReal³` Half-Space Dilation Soundness (`offsetPlaneGeom_dilate_halfSpace_setEq3`):**
For any certified outward offset plane `OffsetPlaneGeom c` with radius `r = rNum / rDen`,
`MinkDilateSet3 (HalfSpace3 N d0) r` is literally `SetEq3` to `HalfSpace3 N d1`, and every point
on `N · p = d1` has distance `≥ r` from every point of `N · q ≤ d0`. -/
public theorem offsetPlaneGeom_dilate_halfSpace_setEq3 {c : MinkOffsetCertModel}
    (h : OffsetPlaneGeom c) :
    let n := pt3OfVec3Z c.n
    let d0 := CReal.ofRat (c.d0 : Rat)
    let d1 := CReal.ofRat (c.d1 : Rat)
    let r := minkCertRadiusReal c
    (0 : CReal) < r ∧
    SetEq3 (MinkDilateSet3 (HalfSpace3 n d0) r) (HalfSpace3 n d1) ∧
    (∀ p q : Pt3Real, Plane3 n d1 p → HalfSpace3 n d0 q → r * r ≤ distSq p q) := by
  obtain ⟨hrPos, hn2RealPos, hDiffPos, hDistEq⟩ := offsetPlane_dist_eq_creal h
  dsimp only
  refine ⟨hrPos, ?_, ?_⟩
  · intro p; constructor
    · rintro ⟨q, hq, hd⟩; unfold HalfSpace3 at hq ⊢
      have hdotSub : pt3Dot (pt3OfVec3Z c.n) (pt3Sub p q) =
          pt3Dot (pt3OfVec3Z c.n) p - pt3Dot (pt3OfVec3Z c.n) q := by unfold pt3Dot pt3Sub; grind
      have hcs := pt3_cauchy_schwarz (pt3OfVec3Z c.n) (pt3Sub p q)
      rw [hdotSub, pt3_normSq_sub_eq_distSq] at hcs
      have hmul := CReal.mul_le_mul_of_nonneg_left hd hn2RealPos.1
      have hsq : (pt3Dot (pt3OfVec3Z c.n) p - pt3Dot (pt3OfVec3Z c.n) q) *
          (pt3Dot (pt3OfVec3Z c.n) p - pt3Dot (pt3OfVec3Z c.n) q) ≤
          (CReal.ofRat (c.d1 : Rat) - CReal.ofRat (c.d0 : Rat)) *
          (CReal.ofRat (c.d1 : Rat) - CReal.ofRat (c.d0 : Rat)) := by rw [hDistEq]; grind
      have hle := (creal_sq_le_implies_abs_le hDiffPos.1 hsq).2; grind
    · intro hp; unfold HalfSpace3 at hp
      by_cases hle0 : pt3Dot (pt3OfVec3Z c.n) p ≤ CReal.ofRat (c.d0 : Rat)
      · exact ⟨p, hle0, by rw [creal_distSq_self]; exact CReal.sq_nonneg _⟩
      · have hproj := planeFootProj3_props hn2RealPos hDiffPos hDistEq (by grind) hp
        exact ⟨planeFootProj3 (pt3OfVec3Z c.n) (CReal.ofRat (c.d0 : Rat)) p,
          by unfold HalfSpace3; rw [hproj.1]; exact CReal.le_refl _, hproj.2⟩
  · intro p q hp hq; unfold Plane3 at hp; unfold HalfSpace3 at hq
    have hdotSub : pt3Dot (pt3OfVec3Z c.n) (pt3Sub p q) =
        pt3Dot (pt3OfVec3Z c.n) p - pt3Dot (pt3OfVec3Z c.n) q := by unfold pt3Dot pt3Sub; grind
    have hcs := pt3_cauchy_schwarz (pt3OfVec3Z c.n) (pt3Sub p q)
    rw [hdotSub, hp, pt3_normSq_sub_eq_distSq] at hcs
    have hgapGe : CReal.ofRat (c.d1 : Rat) - CReal.ofRat (c.d0 : Rat) ≤
        CReal.ofRat (c.d1 : Rat) - pt3Dot (pt3OfVec3Z c.n) q := by grind
    have hsqGe := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hgapGe hDiffPos.1)
      (CReal.mul_le_mul_of_nonneg_right hgapGe (CReal.le_trans hDiffPos.1 hgapGe))
    have hprod : minkCertRadiusReal c * minkCertRadiusReal c * pt3NormSq (pt3OfVec3Z c.n) ≤
        distSq p q * pt3NormSq (pt3OfVec3Z c.n) := by rw [← hDistEq]; grind
    apply Classical.byContradiction; intro hnot
    have hmul := creal_mul_lt_mul_of_pos_right
      (show distSq p q < minkCertRadiusReal c * minkCertRadiusReal c by grind) hn2RealPos
    grind

/-- **Exact `CReal³` Cylinder-Edge Seam & `G^1` Tangency Soundness (`cylEdgeGeom_set3_sound`):**
Lifts `MinkowskiCertMath.cylEdgeGeom_rat_radius` and `cylEdgeGeom_normal_orth_axis` to `CReal³`. -/
public theorem cylEdgeGeom_set3_sound {c : MinkOffsetCertModel} (h : CylEdgeGeom c) :
    let P := pt3OfVec3Z c.p
    let A := pt3OfVec3Z c.a
    let D := pt3OfVec3Z c.d
    let N := pt3OfVec3Z c.n
    let r := minkCertRadiusReal c
    (0 : CReal) < r ∧
    distSq P A = r * r ∧
    pt3Dot N D = (0 : CReal) ∧
    pt3Cross (pt3Sub P A) N = pt3Zero ∧
    (0 : CReal) < pt3Dot (pt3Sub P A) N ∧
    (∀ t : CReal, r * r ≤ distSq P (pt3Add A (pt3Scale t D))) := by
  obtain ⟨hrRat, hRadRat⟩ := cylEdgeGeom_rat_radius h
  have hOrthZ := cylEdgeGeom_normal_orth_axis h
  rcases h with ⟨_, _, _, _, hDotD, _, hCross, hDotN⟩
  dsimp only
  have hrPos : (0 : CReal) < minkCertRadiusReal c := (creal_ofRat_lt_iff 0 _).mpr hrRat
  have hDistEq : distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a) =
      minkCertRadiusReal c * minkCertRadiusReal c := by
    rw [← pt3_normSq_sub_eq_distSq, minkVec3Z_sub_lift, minkVec3Z_normSq_lift]
    have hLift := congrArg CReal.ofRat hRadRat
    unfold minkCertRadiusReal; rw [CReal.ofRat_mul] at hLift; exact hLift
  have hND : pt3Dot (pt3OfVec3Z c.n) (pt3OfVec3Z c.d) = 0 := by
    rw [minkVec3Z_dot_lift, hOrthZ]; rfl
  have hCr : pt3Cross (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n) = pt3Zero := by
    rw [minkVec3Z_sub_lift, minkVec3Z_cross_lift, hCross]
    apply pt3_ext <;> simp only [pt3OfVec3Z, vec3Zero, pt3Zero] <;> rfl
  have hDn : (0 : CReal) < pt3Dot (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n) := by
    rw [minkVec3Z_sub_lift, minkVec3Z_dot_lift]
    exact (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hDotN)
  have hUD : pt3Dot (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.d) = 0 := by
    rw [minkVec3Z_sub_lift, minkVec3Z_dot_lift, hDotD]; rfl
  refine ⟨hrPos, hDistEq, hND, hCr, hDn, fun t => ?_⟩
  have hexp : distSq (pt3OfVec3Z c.p) (pt3Add (pt3OfVec3Z c.a) (pt3Scale t (pt3OfVec3Z c.d))) =
      distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a) + (t * t) * pt3NormSq (pt3OfVec3Z c.d) := by
    unfold pt3Dot pt3Sub at hUD
    unfold distSq pt3Add pt3Scale pt3NormSq pt3Dot
    grind
  rw [hexp, hDistEq]
  have := CReal.mul_nonneg (CReal.sq_nonneg t) (pt3_normSq_nonneg (pt3OfVec3Z c.d)); grind

/-- **Exact `CReal³` Sphere-Corner Seam & `G^1` Tangent-Plane Soundness
(`sphereCornerGeom_set3_sound`):**
Lifts `MinkowskiCertMath.sphereCornerGeom_rat_radius` to `CReal³` including full `CReal³`
tangent-plane coincidence `∀ w, (P - V) · w = 0 → N · w = 0`. -/
public theorem sphereCornerGeom_set3_sound {c : MinkOffsetCertModel} (h : SphereCornerGeom c) :
    let P := pt3OfVec3Z c.p
    let V := pt3OfVec3Z c.a
    let N := pt3OfVec3Z c.n
    let r := minkCertRadiusReal c
    (0 : CReal) < r ∧
    distSq P V = r * r ∧
    pt3Cross (pt3Sub P V) N = pt3Zero ∧
    (0 : CReal) < pt3Dot (pt3Sub P V) N ∧
    (∀ w : Pt3Real, pt3Dot (pt3Sub P V) w = (0 : CReal) → pt3Dot N w = (0 : CReal)) := by
  obtain ⟨hrRat, hRadRat⟩ := sphereCornerGeom_rat_radius h
  rcases h with ⟨_, _, _, _, hCross, hDotN⟩
  dsimp only
  have hrPos : (0 : CReal) < minkCertRadiusReal c := (creal_ofRat_lt_iff 0 _).mpr hrRat
  have hDistEq : distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a) =
      minkCertRadiusReal c * minkCertRadiusReal c := by
    rw [← pt3_normSq_sub_eq_distSq, minkVec3Z_sub_lift, minkVec3Z_normSq_lift]
    have hLift := congrArg CReal.ofRat hRadRat
    unfold minkCertRadiusReal; rw [CReal.ofRat_mul] at hLift; exact hLift
  have hCr : pt3Cross (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n) = pt3Zero := by
    rw [minkVec3Z_sub_lift, minkVec3Z_cross_lift, hCross]
    apply pt3_ext <;> simp only [pt3OfVec3Z, vec3Zero, pt3Zero] <;> rfl
  have hDn : (0 : CReal) < pt3Dot (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n) := by
    rw [minkVec3Z_sub_lift, minkVec3Z_dot_lift]
    exact (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hDotN)
  exact ⟨hrPos, hDistEq, hCr, hDn, fun w hw => pt3_parallel_orth_transfer hCr hDn hw⟩

/-- **Outward-Offset + `G^1` Seam Rounding Upper Enclosure (`minkowski_round_cert_upper_set3`):**
Bridges verified `MinkowskiCertMath.minkowski_offset_cert_sound` directly to exact `ℝ³` upper
containment `C ⊆ A ⊕ B_r` plus per-certificate half-space dilation and `G^1` cylindrical/spherical
seam geometry! Producer bridge hypotheses: uniform radius agreement `hRad` and point-cover
decomposition `hCover : ∀ p, C p → MinkCertCoversPoint certs A p`. -/
public theorem minkowski_round_cert_upper_set3
    (certs : List MinkOffsetCertModel) (r : CReal) (A C : Set3)
    (hCert : MinkOffsetArrayOk certs)
    (hRad : ∀ (i : Nat) (hi : i < certs.length), minkCertRadiusReal (certs[i]'hi) = r)
    (hCover : ∀ p : Pt3Real, C p → MinkCertCoversPoint certs A p) :
    (0 : CReal) < r ∧
    (∀ p : Pt3Real, C p → MinkDilateSet3 A r p) ∧
    (∀ (i : Nat) (hi : i < certs.length),
      let c := certs[i]'hi
      (c.kind = 0 ∧
        SetEq3 (MinkDilateSet3 (HalfSpace3 (pt3OfVec3Z c.n) (CReal.ofRat (c.d0 : Rat))) r)
          (HalfSpace3 (pt3OfVec3Z c.n) (CReal.ofRat (c.d1 : Rat)))) ∨
      (c.kind = 1 ∧
        distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a) = r * r ∧
        pt3Dot (pt3OfVec3Z c.n) (pt3OfVec3Z c.d) = 0 ∧
        pt3Cross (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n) = pt3Zero ∧
        (0 : CReal) < pt3Dot (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n)) ∨
      (c.kind = 2 ∧
        distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a) = r * r ∧
        pt3Cross (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n) = pt3Zero ∧
        (0 : CReal) < pt3Dot (pt3Sub (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) (pt3OfVec3Z c.n))) := by
  obtain ⟨hLen, hGeom⟩ := minkowski_offset_cert_sound hCert
  have hrPos : (0 : CReal) < r := by
    rw [← hRad 0 hLen]
    rcases hGeom 0 hLen with ⟨_, ho⟩ | ⟨_, hc⟩ | ⟨_, hs⟩
    · exact (offsetPlaneGeom_dilate_halfSpace_setEq3 ho).1
    · exact (cylEdgeGeom_set3_sound hc).1
    · exact (sphereCornerGeom_set3_sound hs).1
  refine ⟨hrPos, ?_, ?_⟩
  · intro p hCp
    rcases hCover p hCp with hAp | ⟨i, hi, hCase⟩
    · exact minkDilateSet3_contains_base A hrPos.1 p hAp
    · have hri := hRad i hi
      rcases hCase with ⟨hk0, hd0le, hd1le, hAproj⟩ | ⟨hk1, t, hAfoot, hdle⟩ | ⟨hk2, hAv, hdle⟩
      · rcases hGeom i hi with ⟨_, ho⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · obtain ⟨_, hn2Pos, hDiffPos, hDistEq⟩ := offsetPlane_dist_eq_creal ho
          rw [hri] at hDistEq
          exact ⟨planeFootProj3 (pt3OfVec3Z (certs[i]'hi).n)
            (CReal.ofRat ((certs[i]'hi).d0 : Rat)) p, hAproj,
            (planeFootProj3_props hn2Pos hDiffPos hDistEq hd0le hd1le).2⟩
        · omega
        · omega
      · rcases hGeom i hi with ⟨h0, _⟩ | ⟨_, hc⟩ | ⟨h2, _⟩
        · omega
        · have hCyl := cylEdgeGeom_set3_sound hc
          have hrEq : distSq (pt3OfVec3Z (certs[i]'hi).p) (pt3OfVec3Z (certs[i]'hi).a) = r * r :=
            hri ▸ hCyl.2.1
          exact ⟨pt3Add (pt3OfVec3Z (certs[i]'hi).a) (pt3Scale t (pt3OfVec3Z (certs[i]'hi).d)),
            hAfoot, hrEq ▸ hdle⟩
        · omega
      · rcases hGeom i hi with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hs⟩
        · omega
        · omega
        · have hSph := sphereCornerGeom_set3_sound hs
          have hrEq : distSq (pt3OfVec3Z (certs[i]'hi).p) (pt3OfVec3Z (certs[i]'hi).a) = r * r :=
            hri ▸ hSph.2.1
          exact ⟨pt3OfVec3Z (certs[i]'hi).a, hAv, hrEq ▸ hdle⟩
  · intro i hi
    have hri := hRad i hi
    rcases hGeom i hi with ⟨hk, ho⟩ | ⟨hk, hc⟩ | ⟨hk, hs⟩
    · left; have hOff := offsetPlaneGeom_dilate_halfSpace_setEq3 ho; rw [hri] at hOff
      exact ⟨hk, hOff.2.1⟩
    · right; left; have hCyl := cylEdgeGeom_set3_sound hc; rw [hri] at hCyl
      exact ⟨hk, hCyl.2.1, hCyl.2.2.1, hCyl.2.2.2.1, hCyl.2.2.2.2.1⟩
    · right; right; have hSph := sphereCornerGeom_set3_sound hs; rw [hri] at hSph
      exact ⟨hk, hSph.2.1, hSph.2.2.1, hSph.2.2.2.1⟩

/-- **Rounding Sandwich Corollary (`minkowski_round_cert_sandwich_set3`):**
Convenience corollary pairing a producer lower-enclosure hypothesis `hBase : A ⊆ C` with the
genuinely proved upper enclosure `minkowski_round_cert_upper_set3` (`C ⊆ A ⊕ B_r`). -/
public theorem minkowski_round_cert_sandwich_set3
    (certs : List MinkOffsetCertModel) (r : CReal) (A C : Set3)
    (hCert : MinkOffsetArrayOk certs)
    (hRad : ∀ (i : Nat) (hi : i < certs.length), minkCertRadiusReal (certs[i]'hi) = r)
    (hBase : ∀ p : Pt3Real, A p → C p)
    (hCover : ∀ p : Pt3Real, C p → MinkCertCoversPoint certs A p) :
    (0 : CReal) < r ∧ (∀ p : Pt3Real, A p → C p) ∧ (∀ p : Pt3Real, C p → MinkDilateSet3 A r p) :=
  let ⟨hr, hUp, _⟩ := minkowski_round_cert_upper_set3 certs r A C hCert hRad hCover
  ⟨hr, hBase, hUp⟩

/-- **Exact `CReal³` Box Dilation Enclosure (`minkBounds_dilate_box_set3`):**
Lifts `MinkowskiCertMath.minkBoundsCertOk_sound` (`op = 0`) to `BoxSet3(A) ⊕ B_r ⊆ BoxSet3(B)`. -/
public theorem minkBounds_dilate_box_set3 {b : MinkBoundsCertModel}
    (hCert : MinkBoundsCertOk b) (hop : b.op = 0) :
    ∀ p : Pt3Real,
      MinkDilateSet3 (BoxSet3 (minkBoundsBoxA b)) (CReal.ofRat (b.r : Rat)) p →
      BoxSet3 (minkBoundsBoxB b) p := by
  have hG := minkBoundsCertOk_sound hCert
  have hAxis : ∀ k (hk : k < 3),
      b.loB.axis k = b.loA.axis k - b.r ∧ b.hiB.axis k = b.hiA.axis k + b.r ∧ 0 < b.r := by
    intro k hk; rcases hG.2 k hk with ⟨_, _, hr, hc⟩; rw [hop] at hc
    rcases hc with ⟨_, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hx := hAxis 0 (by omega); have hy := hAxis 1 (by omega); have hz := hAxis 2 (by omega)
  simp only [Vec3Z.axis] at hx hy hz
  have hrNn : (0 : CReal) ≤ CReal.ofRat (b.r : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
  rintro p ⟨q, hq, hd⟩
  have hd' : pt3NormSq (pt3Sub p q) ≤ CReal.ofRat (b.r : Rat) * CReal.ofRat (b.r : Rat) := by
    rwa [pt3_normSq_sub_eq_distSq]
  have ⟨bx, by_, bz⟩ := pt3_normSq_le_coords hrNn hd'
  unfold pt3Sub at bx by_ bz
  unfold BoxSet3 InBox3 minkBoundsBoxA at hq
  unfold BoxSet3 InBox3 minkBoundsBoxB
  rw [hx.1, hx.2.1, hy.1, hy.2.1, hz.1, hz.2.1]
  simp only [creal_ofRat_int_add, creal_ofRat_int_sub]
  grind

/-- **Exact `CReal³` Box Erosion Equality (`minkBounds_erode_box_setEq3`):**
For any certified erosion box (`MinkBoundsCertOk b`, `op = 1`), the exact Euclidean erosion
`BoxSet3(A) ⊖ B_r` is literally `SetEq3` to `BoxSet3(B)`! -/
public theorem minkBounds_erode_box_setEq3 {b : MinkBoundsCertModel}
    (hCert : MinkBoundsCertOk b) (hop : b.op = 1) :
    SetEq3 (MinkErodeSet3 (BoxSet3 (minkBoundsBoxA b)) (CReal.ofRat (b.r : Rat)))
      (BoxSet3 (minkBoundsBoxB b)) := by
  have hG := minkBoundsCertOk_sound hCert
  have hAxis : ∀ k (hk : k < 3),
      b.loB.axis k = b.loA.axis k + b.r ∧ b.hiB.axis k = b.hiA.axis k - b.r ∧ 0 < b.r := by
    intro k hk; rcases hG.2 k hk with ⟨_, _, hr, hc⟩; rw [hop] at hc
    rcases hc with ⟨h1, _⟩ | ⟨_, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hx := hAxis 0 (by omega); have hy := hAxis 1 (by omega); have hz := hAxis 2 (by omega)
  simp only [Vec3Z.axis] at hx hy hz
  let r : CReal := CReal.ofRat (b.r : Rat)
  have hrNn : (0 : CReal) ≤ r := (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
  intro p; constructor
  · intro hp
    have hxn := hp (-r, 0, 0) (by unfold pt3NormSq pt3Dot; grind)
    have hxp := hp (r, 0, 0) (by unfold pt3NormSq pt3Dot; grind)
    have hyn := hp (0, -r, 0) (by unfold pt3NormSq pt3Dot; grind)
    have hyp := hp (0, r, 0) (by unfold pt3NormSq pt3Dot; grind)
    have hzn := hp (0, 0, -r) (by unfold pt3NormSq pt3Dot; grind)
    have hzp := hp (0, 0, r) (by unfold pt3NormSq pt3Dot; grind)
    unfold BoxSet3 InBox3 minkBoundsBoxA pt3Add at hxn hxp hyn hyp hzn hzp
    unfold BoxSet3 InBox3 minkBoundsBoxB
    rw [hx.1, hx.2.1, hy.1, hy.2.1, hz.1, hz.2.1]
    simp only [creal_ofRat_int_add, creal_ofRat_int_sub]
    dsimp only [r] at hxn hxp hyn hyp hzn hzp
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  · intro hp v hv
    have ⟨bx, by_, bz⟩ := pt3_normSq_le_coords hrNn hv
    unfold BoxSet3 InBox3 minkBoundsBoxB at hp
    rw [hx.1, hx.2.1, hy.1, hy.2.1, hz.1, hz.2.1] at hp
    simp only [creal_ofRat_int_add, creal_ofRat_int_sub] at hp
    unfold BoxSet3 InBox3 minkBoundsBoxA pt3Add
    dsimp only [r] at bx by_ bz
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **Guaranteed Thin-Wall Shelling Thickness (`minkowski_shell_cert_wall_thickness_set3`):**
Bridges `MinkowskiCertMath.minkBounds_shell_cavity_clearance` (`op = 3`) to exact `ℝ³` Euclidean
clearance whenever `minkBoundsBoxA b` is an **inscribed box** contained inside the outer solid `A`
(`hBoxInA : BoxSet3 (minkBoundsBoxA b) ⊆ A`, e.g. an axis-aligned box or rounded box) and the inner
cavity `K` lies inside `minkBoundsBoxB b` (`hKInBox : K ⊆ BoxSet3 (minkBoundsBoxB b)`). Note: this
theorem does **not** certify wall thickness from an outer bounding box (`A ⊆ BoxA`) of an arbitrary
non-box or concave solid. -/
public theorem minkowski_shell_cert_wall_thickness_set3
    (b : MinkBoundsCertModel) (A K : Set3)
    (hCert : MinkBoundsCertOk b) (hop : b.op = 3)
    (hBoxInA : ∀ p : Pt3Real, InBox3 p (minkBoundsBoxA b) → A p)
    (hKInBox : ∀ p : Pt3Real, K p → InBox3 p (minkBoundsBoxB b)) :
    let t := CReal.ofRat (b.r : Rat)
    (0 : CReal) < t ∧
    (∀ p : Pt3Real, K p → MinkErodeSet3 A t p) ∧
    (∀ p : Pt3Real, K p → ∀ q : Pt3Real, ¬ Interior3 A q → t * t ≤ distSq p q) ∧
    (∀ p : Pt3Real, K p → ∀ q : Pt3Real, Boundary3 A q → t * t ≤ distSq p q) ∧
    SetDisjoint3 (Interior3 K) (ShellSet3 A t) ∧
    IsRegularClosed (ShellSet3 A t) := by
  have hG := minkBoundsCertOk_sound hCert
  have hcx := minkBounds_shell_cavity_clearance hG hop 0 (by omega)
  have hcy := minkBounds_shell_cavity_clearance hG hop 1 (by omega)
  have hcz := minkBounds_shell_cavity_clearance hG hop 2 (by omega)
  have hrPosZ : 0 < b.r := (hG.2 0 (by omega)).2.2.1
  dsimp only [Vec3Z.axis] at hcx hcy hcz
  dsimp only
  have htPos : (0 : CReal) < CReal.ofRat (b.r : Rat) :=
    (creal_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr hrPosZ)
  have liftLe : ∀ a c : Int, a + b.r ≤ c →
      CReal.ofRat (a : Rat) + CReal.ofRat (b.r : Rat) ≤ CReal.ofRat (c : Rat) := fun a c h => by
    rw [← creal_ofRat_int_add]; exact (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr h)
  have hx1 := liftLe _ _ hcx.1; have hx2 := liftLe _ _ hcx.2.2.1
  have hy1 := liftLe _ _ hcy.1; have hy2 := liftLe _ _ hcy.2.2.1
  have hz1 := liftLe _ _ hcz.1; have hz2 := liftLe _ _ hcz.2.2.1
  have hKErode : ∀ p : Pt3Real, K p → MinkErodeSet3 A (CReal.ofRat (b.r : Rat)) p := by
    intro p hKp v hv
    have hpB := hKInBox p hKp
    have ⟨bx, by_, bz⟩ := pt3_normSq_le_coords htPos.1 hv
    apply hBoxInA
    unfold InBox3 minkBoundsBoxB at hpB
    unfold InBox3 minkBoundsBoxA pt3Add
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  have hClear : ∀ p : Pt3Real, K p → ∀ q : Pt3Real, ¬ Interior3 A q →
      CReal.ofRat (b.r : Rat) * CReal.ofRat (b.r : Rat) ≤ distSq p q :=
    fun p hKp q hnq => minkErodeSet3_clearance_from_non_interior htPos.1 (hKErode p hKp) hnq
  have hClearBnd : ∀ p : Pt3Real, K p → ∀ q : Pt3Real, Boundary3 A q →
      CReal.ofRat (b.r : Rat) * CReal.ofRat (b.r : Rat) ≤ distSq p q := fun p hKp q hBq =>
    hClear p hKp q fun ⟨r, hr, hball⟩ =>
      let ⟨z, hz, hnAz⟩ := hBq.2 r hr; hnAz (hball z hz)
  have hDisj : SetDisjoint3 (Interior3 K) (ShellSet3 A (CReal.ofRat (b.r : Rat))) :=
    fun p hp hSh => shellSet3_disjoint_interior_erode A _ p (interior_mono_loc hKErode hp) hSh
  exact ⟨htPos, hKErode, hClear, hClearBnd, hDisj, shellSet3_isRegularClosed A _⟩

/-! ## 4. Zero-OCCT Analytical 2D HLR & Verified BVH Ray-Exclusion Bridge -/

public theorem hlrVisible2D_iff_no_forward_hit (S : Set3) (d p : Pt3Real) :
    HlrVisible2D S d p ↔ Boundary3 S p ∧ SetDisjoint3 (OpenForwardRay3 p d) (Interior3 S) := by
  unfold HlrVisible2D SetDisjoint3 OpenForwardRay3; constructor
  · rintro ⟨hBnd, hNo⟩; exact ⟨hBnd, fun q ⟨t, ht, hEq⟩ hInt => hNo t ht (hEq ▸ hInt)⟩
  · rintro ⟨hBnd, hDisj⟩; exact ⟨hBnd, fun t ht hInt => hDisj _ ⟨t, ht, rfl⟩ hInt⟩

public theorem hlrVisible2D_scale_dir (S : Set3) (d p : Pt3Real) {s : CReal}
    (hs : (0 : CReal) < s) :
    HlrVisible2D S (pt3Scale s d) p ↔ HlrVisible2D S d p := by
  have hSc : ∀ t : CReal, rayPoint3 p (pt3Scale s d) t = rayPoint3 p d (t * s) := fun t => by
    unfold rayPoint3 pt3Add pt3Scale; apply pt3_ext <;> simp only <;> grind
  constructor
  · rintro ⟨hBnd, hNo⟩
    refine ⟨hBnd, fun t ht hInt => ?_⟩
    apply hNo (t / s) (creal_div_pos ht hs); rwa [hSc, creal_div_mul_cancel hs.2.symm]
  · rintro ⟨hBnd, hNo⟩
    exact ⟨hBnd, fun t ht hInt => hNo (t * s) (creal_mul_pos ht hs) (hSc t ▸ hInt)⟩

public theorem hlrVisible2D_transform_equiv {R : Mat3Real} (hR : IsOrthogonal3 R)
    (t0 : Pt3Real) (S : Set3) (d p : Pt3Real) :
    HlrVisible2D (TransformSet3 R t0 S) (mat3MulVec R d) (affineApply3 R t0 p) ↔
      HlrVisible2D S d p := by
  have hRay : ∀ s : CReal,
      rayPoint3 (affineApply3 R t0 p) (mat3MulVec R d) s =
        affineApply3 R t0 (rayPoint3 p d s) := fun s => by
    unfold rayPoint3 affineApply3; rw [mat3MulVec_add, mat3MulVec_scale]
    apply pt3_ext <;> simp only [pt3Add, pt3Scale] <;> grind
  unfold HlrVisible2D
  have hBndEq :=
    (transformSet3_preserves_boundary hR t0 S _).trans (transformSet3_apply_iff hR t0 _ p)
  have hIntEq : ∀ s : CReal,
      Interior3 (TransformSet3 R t0 S) (rayPoint3 (affineApply3 R t0 p) (mat3MulVec R d) s) ↔
        Interior3 S (rayPoint3 p d s) := fun s => by
    rw [hRay s]
    exact (transformSet3_preserves_interior hR t0 S _).trans (transformSet3_apply_iff hR t0 _ _)
  exact ⟨fun ⟨hB, hN⟩ => ⟨hBndEq.mp hB, fun s hs hI => hN s hs ((hIntEq s).mpr hI)⟩,
         fun ⟨hB, hN⟩ => ⟨hBndEq.mpr hB, fun s hs hI => hN s hs ((hIntEq s).mp hI)⟩⟩

/-! ### Verified Ray-Box Exclusion (`Box3Rat`, `IvBox3Keys`, & Pure `u64` Order-Keys) -/

private theorem rayAxisMissPos1D_sound {pa da lo hi t : CReal}
    (h : RayAxisMissPos1D pa da lo hi) (ht : (0 : CReal) < t) :
    ¬ (lo ≤ pa + t * da ∧ pa + t * da ≤ hi) := fun ⟨_, _⟩ => by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · have := CReal.mul_nonneg ht.1 h2; grind
  · have := creal_mul_pos ht h2; grind
  · have := CReal.mul_nonneg ht.1 (show (0 : CReal) ≤ -da by grind); grind
  · have := creal_mul_pos ht (show (0 : CReal) < -da by grind); grind
private theorem rayAxisBeforeAt1D_sound {pa da lo hi t0 t : CReal}
    (h : RayAxisBeforeAt1D pa da lo hi t0) (hle : t ≤ t0) :
    ¬ (lo ≤ pa + t * da ∧ pa + t * da ≤ hi) := fun ⟨_, _⟩ => by
  rcases h with ⟨hd, _⟩ | ⟨hd, _⟩
  · have := CReal.mul_le_mul_of_nonneg_right hle hd.1; grind
  · have := CReal.mul_le_mul_of_nonneg_right hle (show (0 : CReal) ≤ -da by grind); grind
private theorem rayAxisAfterAt1D_sound {pa da lo hi t0 t : CReal}
    (h : RayAxisAfterAt1D pa da lo hi t0) (hge : t0 ≤ t) :
    ¬ (lo ≤ pa + t * da ∧ pa + t * da ≤ hi) := fun ⟨_, _⟩ => by
  rcases h with ⟨hd, _⟩ | ⟨hd, _⟩
  · have := CReal.mul_le_mul_of_nonneg_right hge hd.1; grind
  · have := CReal.mul_le_mul_of_nonneg_right hge (show (0 : CReal) ≤ -da by grind); grind

public theorem box3Rat_ray_disjoint (b : Box3Rat) (p d : Pt3Real)
    (h : Box3RatRayDisjointCert b p d) :
    SetDisjoint3 (OpenForwardRay3 p d) (BoxSet3 b) := by
  rintro q ⟨t, ht, rfl⟩ hin
  unfold BoxSet3 InBox3 rayPoint3 pt3Add pt3Scale at hin
  rcases hin with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  rcases h with hx | hy | hz | ⟨t0, hBef, hAft⟩
  · exact rayAxisMissPos1D_sound hx ht ⟨hx0, hx1⟩
  · exact rayAxisMissPos1D_sound hy ht ⟨hy0, hy1⟩
  · exact rayAxisMissPos1D_sound hz ht ⟨hz0, hz1⟩
  · rcases CReal.le_total t t0 with hle | hge
    · rcases hBef with bx | by_ | bz
      · exact rayAxisBeforeAt1D_sound bx hle ⟨hx0, hx1⟩
      · exact rayAxisBeforeAt1D_sound by_ hle ⟨hy0, hy1⟩
      · exact rayAxisBeforeAt1D_sound bz hle ⟨hz0, hz1⟩
    · rcases hAft with ax | ay | az
      · exact rayAxisAfterAt1D_sound ax hge ⟨hx0, hx1⟩
      · exact rayAxisAfterAt1D_sound ay hge ⟨hy0, hy1⟩
      · exact rayAxisAfterAt1D_sound az hge ⟨hz0, hz1⟩

/-- **Verified Order-Key AABB Ray Exclusion (`ivBox3_ray_disjoint`):**
Any `IvBox3Keys` satisfying `IvBox3RayDisjointCert b p d` is strictly disjoint from the open
forward ray `OpenForwardRay3 p d` in `ℝ³`. -/
public theorem ivBox3_ray_disjoint (b : IvBox3Keys) (p d : Pt3Real)
    (h : IvBox3RayDisjointCert b p d) :
    SetDisjoint3 (OpenForwardRay3 p d) (BoxSet3 b.toBox3Rat) :=
  box3Rat_ray_disjoint b.toBox3Rat p d h.2

private theorem keyAxisMiss1D {klo khi kpLo kpHi : BitVec 64} {pa da : CReal}
    (hlo : keyIsFinite klo = true) (hhi : keyIsFinite khi = true)
    (hpLo : keyIsFinite kpLo = true) (hpHi : keyIsFinite kpHi = true)
    (hIn : CReal.ofRat (keyToRat kpLo) ≤ pa ∧ pa ≤ CReal.ofRat (keyToRat kpHi))
    (h : (khi < kpLo ∧ (0 : CReal) ≤ da) ∨ (khi ≤ kpLo ∧ (0 : CReal) < da) ∨
         (kpHi < klo ∧ da ≤ (0 : CReal)) ∨ (kpHi ≤ klo ∧ da < (0 : CReal))) :
    RayAxisMissPos1D pa da (CReal.ofRat (keyToRat klo)) (CReal.ofRat (keyToRat khi)) := by
  rcases h with ⟨hk, hd⟩ | ⟨hk, hd⟩ | ⟨hk, hd⟩ | ⟨hk, hd⟩
  · have := (creal_ofRat_lt_iff _ _).mpr ((key_lt_iff_rat_lt hhi hpLo).mp hk)
    exact Or.inl ⟨by grind, hd⟩
  · exact Or.inr (Or.inl ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr
      ((key_le_iff_rat_le hhi hpLo).mp hk)) hIn.1, hd⟩)
  · have := (creal_ofRat_lt_iff _ _).mpr ((key_lt_iff_rat_lt hpHi hlo).mp hk)
    exact Or.inr (Or.inr (Or.inl ⟨by grind, hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨CReal.le_trans hIn.2 ((CReal.ofRat_le_iff _ _).mpr
      ((key_le_iff_rat_le hpHi hlo).mp hk)), hd⟩))

/-- **Pure `u64` Order-Key Ray-Box Axis Exclusion (`ivBox3KeyAxisMiss_implies_ray_disjoint`):**
Lifts `Tier0Math.key_lt_iff_rat_lt` / `key_le_iff_rat_le` directly into `IvBox3RayDisjointCert`
and `SetDisjoint3 (OpenForwardRay3 p d) (BoxSet3 b.toBox3Rat)` without rational decoding! -/
public theorem ivBox3KeyAxisMiss_implies_ray_disjoint {b bP : IvBox3Keys} {p d : Pt3Real}
    (hp : InBox3 p bP.toBox3Rat) (h : IvBox3KeyAxisMissCert b bP d) :
    IvBox3RayDisjointCert b p d ∧ SetDisjoint3 (OpenForwardRay3 p d) (BoxSet3 b.toBox3Rat) := by
  rcases h with ⟨hbWf, hbPWf, hCases⟩
  have hCert : Box3RatRayDisjointCert b.toBox3Rat p d := by
    unfold InBox3 IvBox3Keys.toBox3Rat at hp; rcases hp with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
    unfold Box3RatRayDisjointCert IvBox3Keys.toBox3Rat
    have fx := keyAxisMiss1D (da := d.1) hbWf.1 hbWf.2.1 hbPWf.1 hbPWf.2.1 ⟨hx0, hx1⟩
    have fy := keyAxisMiss1D (da := d.2.1) hbWf.2.2.1 hbWf.2.2.2.1 hbPWf.2.2.1 hbPWf.2.2.2.1
      ⟨hy0, hy1⟩
    have fz := keyAxisMiss1D (da := d.2.2) hbWf.2.2.2.2.1 hbWf.2.2.2.2.2.1
      hbPWf.2.2.2.2.1 hbPWf.2.2.2.2.2.1 ⟨hz0, hz1⟩
    rcases hCases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (fx (Or.inl h))
    · exact Or.inl (fx (Or.inr (Or.inl h)))
    · exact Or.inl (fx (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (fx (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inl (fy (Or.inl h)))
    · exact Or.inr (Or.inl (fy (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl (fy (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inl (fy (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inl (fz (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inl (fz (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inl (fz (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inl (fz (Or.inr (Or.inr (Or.inr h))))))
  exact ⟨⟨hbWf, hCert⟩, ivBox3_ray_disjoint b p d ⟨hbWf, hCert⟩⟩

/-! ### Real-Analysis Ray-Boundary Connectivity (`CReal` Dedekind Bisection) -/

private theorem twoPowInv_pos_loc (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))
private theorem twoPowInv_nonneg_loc (n : Nat) : (0 : Rat) ≤ twoPowInv n :=
  Rat.le_of_lt (twoPowInv_pos_loc n)
private theorem twoPowInv_zero_loc : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]
private theorem twoPowInv_succ_loc (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
private theorem twoPowInv_mul_pow_loc (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega, twoPowInv_succ_loc, Rat.pow_succ, Rat.div_def]
    have h2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    calc (2 : Rat) ^ j * 2 * (twoPowInv (n + j) * 2⁻¹)
        = (2 : Rat) ^ j * twoPowInv (n + j) * (2 * 2⁻¹) := by grind
      _ = twoPowInv n := by rw [ih, h2, Rat.mul_one]
private theorem nat_lt_two_pow_loc (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega
private theorem rat_abs_le_iff_loc {a b : Rat} : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold Rat.abs; split <;> grind

private theorem rat_le_two_pow_of_nonneg (r : Rat) (hr : 0 ≤ r) :
    ∃ s : Nat, r ≤ (2 : Rat) ^ s := by
  refine ⟨r.num.natAbs + 1, Rat.le_trans (b := (r.num.natAbs : Rat)) ?_ ?_⟩
  · have hden : (1 : Rat) ≤ (r.den : Rat) := Rat.natCast_le_natCast.mpr r.den_pos
    have hmul : r * (r.den : Rat) = (r.num : Rat) := by
      conv => lhs; arg 1; rw [← Rat.mkRat_self r, Rat.mkRat_eq_div]
      exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr r.den_pos))
    have := Rat.mul_le_mul_of_nonneg_left hden hr; rw [Rat.mul_one] at this
    have : (r.num : Rat) ≤ (r.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega)
    grind
  · have := nat_lt_two_pow_loc (r.num.natAbs + 1)
    simpa [Rat.natCast_pow] using
      Rat.natCast_le_natCast.mpr (show r.num.natAbs ≤ 2 ^ (r.num.natAbs + 1) by omega)
private theorem exists_twoPowInv_creal_lt {ε : CReal} (hε : (0 : CReal) < ε) :
    ∃ k : Nat, CReal.ofRat (twoPowInv k) < ε := by
  obtain ⟨N, hN⟩ := cReal_archimedean ((1 : CReal) / ε)
  refine ⟨N, ?_⟩
  have hltPow : (N : Rat) < (2 : Rat) ^ N := by
    simpa [Rat.natCast_pow] using Rat.natCast_lt_natCast.mpr (nat_lt_two_pow_loc N)
  have h2Pos : (0 : CReal) < CReal.ofRat ((2 : Rat) ^ N) :=
    (creal_ofRat_lt_iff 0 _).mpr (Rat.pow_pos (by decide))
  have h2 : (1 : CReal) < CReal.ofRat ((2 : Rat) ^ N) * ε := by
    have hm := creal_mul_lt_mul_of_pos_right
      (creal_lt_trans hN ((creal_ofRat_lt_iff _ _).mpr hltPow)) hε
    rwa [creal_div_mul_cancel hε.2.symm] at hm
  have hm := creal_mul_lt_mul_of_pos_left h2
    ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat ((2 : Rat) ^ N))).mpr h2Pos)
  rw [← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat _), CReal.mul_inv_cancel h2Pos.2.symm,
    CReal.one_mul, CReal.mul_one] at hm
  unfold twoPowInv; rwa [creal_ofRat_div, CReal.ofRat_one, CReal.div_eq_mul_inv, CReal.one_mul]
private theorem creal_exists_rat_between {u v : CReal} (huv : u < v) :
    ∃ q : Rat, u < CReal.ofRat q ∧ CReal.ofRat q < v := by
  obtain ⟨k, hk⟩ := exists_twoPowInv_creal_lt (creal_half_pos (show (0 : CReal) < v - u by grind))
  let mid : CReal := (u + v) / (2 : CReal)
  obtain ⟨seq, hseq⟩ := Quotient.exists_rep mid
  have hball : CReal.inBall mid ⟨seq.approx k, twoPowInv k, twoPowInv_nonneg_loc k⟩ := by
    rw [← hseq]
    exact CReal.inBall_of_approx seq _ fun m => by rw [Rat.add_comm]; exact seq.regular m k
  refine ⟨seq.approx k, ?_, ?_⟩
  · have h1 := hball.2; dsimp only [mid] at h1; rw [CReal.ofRat_add] at h1; grind
  · have h1 := hball.1; dsimp only [mid] at h1; rw [CReal.ofRat_sub] at h1; grind

private noncomputable def propBisectStep (P : CReal → Prop) (iv : Rat × Rat) : Rat × Rat :=
  let m := (iv.1 + iv.2) / 2
  open Classical in if P (CReal.ofRat m) then (m, iv.2) else (iv.1, m)
private noncomputable def propBisectIter (P : CReal → Prop) (a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b) | n + 1 => propBisectStep P (propBisectIter P a b n)
private theorem propBisectIter_width (P : CReal → Prop) (a b : Rat) (n : Nat) :
    (propBisectIter P a b n).2 - (propBisectIter P a b n).1 = (b - a) * twoPowInv n := by
  induction n with
  | zero => simp [propBisectIter, twoPowInv_zero_loc]
  | succ k ih =>
    simp only [propBisectIter, propBisectStep]; split
    · have : (propBisectIter P a b k).2 - ((propBisectIter P a b k).1 +
          (propBisectIter P a b k).2) / 2 =
          ((propBisectIter P a b k).2 - (propBisectIter P a b k).1) / 2 := by grind
      rw [this, ih, twoPowInv_succ_loc]; grind
    · have : ((propBisectIter P a b k).1 + (propBisectIter P a b k).2) / 2 -
          (propBisectIter P a b k).1 =
          ((propBisectIter P a b k).2 - (propBisectIter P a b k).1) / 2 := by grind
      rw [this, ih, twoPowInv_succ_loc]; grind
private theorem propBisectIter_inv (P : CReal → Prop) {a b : Rat} (hab : a ≤ b)
    (ha : P (CReal.ofRat a)) (hb : ¬ P (CReal.ofRat b)) (n : Nat) :
    (propBisectIter P a b n).1 ≤ (propBisectIter P a b n).2 ∧
    P (CReal.ofRat (propBisectIter P a b n).1) ∧ ¬ P (CReal.ofRat (propBisectIter P a b n).2) := by
  induction n with
  | zero => exact ⟨hab, ha, hb⟩
  | succ k ih =>
    simp only [propBisectIter, propBisectStep]; split
    · next h => exact ⟨by grind, h, ih.2.2⟩
    · next h => exact ⟨by grind, ih.2.1, h⟩
private theorem propBisectIter_nested (P : CReal → Prop) {a b : Rat} (hab : a ≤ b)
    {m n : Nat} (hmn : m ≤ n) :
    (propBisectIter P a b m).1 ≤ (propBisectIter P a b n).1 ∧
    (propBisectIter P a b n).2 ≤ (propBisectIter P a b m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k _ ih =>
    have hw : 0 ≤ (propBisectIter P a b k).2 - (propBisectIter P a b k).1 := by
      rw [propBisectIter_width]; exact Rat.mul_nonneg (by grind) (twoPowInv_nonneg_loc k)
    simp only [propBisectIter, propBisectStep]; split
    · exact ⟨by grind, ih.2⟩
    · exact ⟨ih.1, by grind⟩
private theorem creal_bisect_exists_cut (P : CReal → Prop) {a b : Rat} (hab : a < b)
    (ha : P (CReal.ofRat a)) (hb : ¬ P (CReal.ofRat b)) :
    ∃ tStar : CReal, CReal.ofRat a ≤ tStar ∧ tStar ≤ CReal.ofRat b ∧
      ∀ k : Nat, CReal.ofRat (propBisectIter P a b k).1 ≤ tStar ∧
        tStar ≤ CReal.ofRat (propBisectIter P a b k).2 ∧
        P (CReal.ofRat (propBisectIter P a b k).1) ∧
        ¬ P (CReal.ofRat (propBisectIter P a b k).2) := by
  have hab_le : a ≤ b := Rat.le_of_lt hab
  obtain ⟨s, hs⟩ := rat_le_two_pow_of_nonneg (b - a) (by grind)
  have hbd : ∀ n : Nat, (b - a) * twoPowInv (n + s) ≤ twoPowInv n := fun n => by
    have := Rat.mul_le_mul_of_nonneg_right hs (twoPowInv_nonneg_loc (n + s))
    rwa [twoPowInv_mul_pow_loc] at this
  let seq : RegSeq := {
    approx := fun n => (propBisectIter P a b (n + s)).1
    regular := fun m n => by
      have hpair : ∀ i j : Nat, i ≤ j →
          ((propBisectIter P a b (i + s)).1 - (propBisectIter P a b (j + s)).1).abs ≤
            twoPowInv i + twoPowInv j := fun i j hij => by
        have := propBisectIter_nested P hab_le (show i + s ≤ j + s by omega)
        have := propBisectIter_inv P hab_le ha hb (j + s)
        have := propBisectIter_width P a b (i + s); have := hbd i; have := twoPowInv_nonneg_loc j
        rw [Rat.abs_sub_comm, Rat.abs_of_nonneg (by grind)]; grind
      cases Nat.le_total m n with
      | inl h => exact hpair m n h
      | inr h => rw [Rat.abs_sub_comm, Rat.add_comm]; exact hpair n m h }
  let tStar : CReal := Quotient.mk RegSeq.setoid seq
  have hbounds : ∀ k : Nat, CReal.ofRat (propBisectIter P a b k).1 ≤ tStar ∧
      tStar ≤ CReal.ofRat (propBisectIter P a b k).2 := fun k => by
    let lo := (propBisectIter P a b k).1; let hi := (propBisectIter P a b k).2
    have := propBisectIter_inv P hab_le ha hb k
    let bk : RatBall := ⟨(lo + hi) / 2, (hi - lo) / 2, by grind⟩
    have hball : CReal.inBall tStar bk := CReal.inBall_of_approx seq bk fun n => by
      dsimp only [bk, seq]; have := twoPowInv_nonneg_loc n
      cases Nat.le_total k (n + s) with
      | inl hle =>
        have := propBisectIter_nested P hab_le hle
        have := propBisectIter_inv P hab_le ha hb (n + s); rw [rat_abs_le_iff_loc]; grind
      | inr hle =>
        have := propBisectIter_nested P hab_le hle
        have := propBisectIter_inv P hab_le ha hb (n + s)
        have := propBisectIter_width P a b (n + s); have := hbd n; rw [rat_abs_le_iff_loc]; grind
    have hb1 := hball.1; have hb2 := hball.2
    rw [show bk.mid - bk.rad = lo by dsimp [bk]; grind] at hb1
    rw [show bk.mid + bk.rad = hi by dsimp [bk]; grind] at hb2
    exact ⟨hb1, hb2⟩
  exact ⟨tStar, (hbounds 0).1, (hbounds 0).2, fun k =>
    let hi := propBisectIter_inv P hab_le ha hb k
    ⟨(hbounds k).1, (hbounds k).2, hi.2.1, hi.2.2⟩⟩

/-- Any solid enclosed in a rational AABB `box` is escaped by any non-zero forward ray. -/
public theorem bounded_in_box_ray_escapes {S : Set3} {box : Box3Rat}
    (hBound : ∀ q : Pt3Real, S q → InBox3 q box) (p : Pt3Real) {d : Pt3Real}
    (hd : d ≠ pt3Zero) :
    ∃ tEsc : CReal, (0 : CReal) < tEsc ∧ ∀ t : CReal, tEsc ≤ t → ¬ S (rayPoint3 p d t) := by
  have hComp : d.1 ≠ 0 ∨ d.2.1 ≠ 0 ∨ d.2.2 ≠ 0 :=
    Classical.byContradiction fun hall => hd <| pt3_ext
      (Classical.byContradiction fun h => hall (Or.inl h))
      (Classical.byContradiction fun h => hall (Or.inr (Or.inl h)))
      (Classical.byContradiction fun h => hall (Or.inr (Or.inr h)))
  have esc1D : ∀ (pa da lo hi : CReal), da ≠ 0 →
      ∃ tEsc : CReal, (0 : CReal) < tEsc ∧
        ∀ t : CReal, tEsc ≤ t → ¬ (lo ≤ pa + t * da ∧ pa + t * da ≤ hi) := by
    intro pa da lo hi hda
    rcases CReal.le_total da 0 with hle | hge
    · have hneg : (0 : CReal) < -da := ⟨by grind, fun h => hda (by grind)⟩
      obtain ⟨N, hN⟩ := cReal_archimedean ((pa - lo) / (-da) + 1)
      have hN0 : (0 : CReal) ≤ CReal.ofRat (N : Rat) :=
        (CReal.ofRat_le_iff 0 _).mpr (Rat.natCast_nonneg : (0 : Rat) ≤ (N : Rat))
      refine ⟨CReal.ofRat (N : Rat) + 1, by grind, fun t ht ⟨hlo, _⟩ => ?_⟩
      have hmul := creal_mul_lt_mul_of_pos_right (show (pa - lo) / (-da) < t by grind) hneg
      rw [creal_div_mul_cancel hneg.2.symm] at hmul; grind
    · have hpos : (0 : CReal) < da := ⟨hge, fun h => hda h.symm⟩
      obtain ⟨N, hN⟩ := cReal_archimedean ((hi - pa) / da + 1)
      have hN0 : (0 : CReal) ≤ CReal.ofRat (N : Rat) :=
        (CReal.ofRat_le_iff 0 _).mpr (Rat.natCast_nonneg : (0 : Rat) ≤ (N : Rat))
      refine ⟨CReal.ofRat (N : Rat) + 1, by grind, fun t ht ⟨_, hhi⟩ => ?_⟩
      have hmul := creal_mul_lt_mul_of_pos_right (show (hi - pa) / da < t by grind) hpos
      rw [creal_div_mul_cancel hpos.2.symm] at hmul; grind
  rcases hComp with hdx | hdy | hdz
  · obtain ⟨tE, htE, hOut⟩ := esc1D p.1 d.1 (CReal.ofRat box.xmin) (CReal.ofRat box.xmax) hdx
    exact ⟨tE, htE, fun t ht hS => let hin := hBound _ hS; hOut t ht ⟨hin.1, hin.2.1⟩⟩
  · obtain ⟨tE, htE, hOut⟩ := esc1D p.2.1 d.2.1 (CReal.ofRat box.ymin) (CReal.ofRat box.ymax) hdy
    exact ⟨tE, htE, fun t ht hS => let hin := hBound _ hS; hOut t ht ⟨hin.2.2.1, hin.2.2.2.1⟩⟩
  · obtain ⟨tE, htE, hOut⟩ := esc1D p.2.2 d.2.2 (CReal.ofRat box.zmin) (CReal.ofRat box.zmax) hdz
    exact ⟨tE, htE, fun t ht hS => let hin := hBound _ hS
      hOut t ht ⟨hin.2.2.2.2.1, hin.2.2.2.2.2⟩⟩

private theorem ray_ball_of_param_close {p d : Pt3Real} {tStar t r : CReal}
    (_hr : (0 : CReal) < r) {w : CReal} (hwNn : (0 : CReal) ≤ w)
    (hDiff : -w ≤ t - tStar ∧ t - tStar ≤ w) (hw1 : w ≤ 1)
    (hwProd : w * (pt3NormSq d + 1) < r * r) :
    Ball (rayPoint3 p d tStar) r (rayPoint3 p d t) := by
  unfold Ball
  have hRayDist : distSq (rayPoint3 p d tStar) (rayPoint3 p d t) =
      (t - tStar) * (t - tStar) * pt3NormSq d := by
    unfold distSq rayPoint3 pt3Add pt3Scale pt3NormSq pt3Dot; grind
  rw [hRayDist]
  have hSqLeW2 : (t - tStar) * (t - tStar) ≤ w * w := by
    have h1 := CReal.mul_nonneg (show (0 : CReal) ≤ w - (t - tStar) by grind)
      (show (0 : CReal) ≤ w + (t - tStar) by grind)
    grind
  have hW2LeW : w * w ≤ w := by
    have hm := CReal.mul_le_mul_of_nonneg_left hw1 hwNn; rwa [CReal.mul_one] at hm
  have hnn := pt3_normSq_nonneg d
  have h1 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans hSqLeW2 hW2LeW) hnn
  have h2 : w * pt3NormSq d ≤ w * (pt3NormSq d + 1) := by grind
  exact creal_lt_of_le_of_lt (CReal.le_trans h1 h2) hwProd

private theorem exists_bisect_k_ball {a b : Rat} (hab : a < b)
    (d : Pt3Real) {r : CReal} (hr : (0 : CReal) < r) :
    ∃ k : Nat,
      let w := CReal.ofRat (b - a) * CReal.ofRat (twoPowInv k)
      (0 : CReal) ≤ w ∧ w ≤ 1 ∧ w * (pt3NormSq d + 1) < r * r := by
  have hbaPos : (0 : CReal) < CReal.ofRat (b - a) := (creal_ofRat_lt_iff 0 _).mpr (by grind)
  have hdnPos : (0 : CReal) < pt3NormSq d + 1 := by have := pt3_normSq_nonneg d; grind
  have hdenPos : (0 : CReal) < CReal.ofRat (b - a) * (pt3NormSq d + 1) :=
    creal_mul_pos hbaPos hdnPos
  obtain ⟨rm, hrmPos, hrm1, hrmR⟩ := creal_min_pos creal_zero_lt_one hr
  obtain ⟨k, hk⟩ := exists_twoPowInv_creal_lt (creal_div_pos (creal_mul_pos hrmPos hrmPos) hdenPos)
  have hwNn := CReal.mul_nonneg hbaPos.1 ((CReal.ofRat_le_iff 0 _).mpr (twoPowInv_nonneg_loc k))
  have hmul := creal_mul_lt_mul_of_pos_left hk hdenPos
  rw [creal_mul_div_cancel hdenPos.2.symm] at hmul
  have hrmSq1 : rm * rm ≤ 1 := by have := CReal.mul_le_mul_of_nonneg_left hrm1 hrmPos.1; grind
  have hrmSqR : rm * rm ≤ r * r :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hrmR hrmPos.1)
      (CReal.mul_le_mul_of_nonneg_right hrmR hr.1)
  have hprod := CReal.mul_le_mul_of_nonneg_left (show (1 : CReal) ≤ pt3NormSq d + 1 by
    have := pt3_normSq_nonneg d; grind) hwNn
  rw [CReal.mul_one] at hprod
  exact ⟨k, hwNn, by grind, by grind⟩

/-- **Real-Analysis Ray-Boundary Connectivity (`ray_interior_hit_implies_boundary_hit`):**
If a forward ray enters `Int(S)` at some `t1 > 0` and eventually escapes `S` (`∀ t ≥ tEsc, ¬ S`),
then by `CReal` Dedekind bisection it MUST cross `∂S` at some strictly positive `tStar > 0`. -/
public theorem ray_interior_hit_implies_boundary_hit {S : Set3} {p d : Pt3Real}
    (hEsc : ∃ tEsc : CReal, (0 : CReal) < tEsc ∧ ∀ t : CReal, tEsc ≤ t → ¬ S (rayPoint3 p d t))
    (hInt : ∃ t1 : CReal, (0 : CReal) < t1 ∧ Interior3 S (rayPoint3 p d t1)) :
    ∃ tStar : CReal, (0 : CReal) < tStar ∧ Boundary3 S (rayPoint3 p d tStar) := by
  obtain ⟨tEsc, htEscPos, hOut⟩ := hEsc
  obtain ⟨t1, ht1Pos, r0, hr0Pos, hBall⟩ := hInt
  obtain ⟨a, haPos, haIn⟩ :
      ∃ a : Rat, (0 : Rat) < a ∧ S (rayPoint3 p d (CReal.ofRat a)) := by
    have hdnPos : (0 : CReal) < pt3NormSq d + 1 := by have := pt3_normSq_nonneg d; grind
    obtain ⟨δ1, hδ1Pos, hδ1Half, hδ1One⟩ := creal_min_pos (creal_half_pos ht1Pos) creal_zero_lt_one
    have h2dPos : (0 : CReal) < (2 : CReal) * (pt3NormSq d + 1) :=
      creal_mul_pos (by grind) hdnPos
    obtain ⟨δ, hδPos, hδLe1, hδLeEps⟩ :=
      creal_min_pos hδ1Pos (creal_div_pos (creal_mul_pos hr0Pos hr0Pos) h2dPos)
    have hloPos : (0 : CReal) < t1 - δ := by grind
    obtain ⟨a, haLo, haT1⟩ := creal_exists_rat_between (show t1 - δ < t1 by grind)
    have haPosC : (0 : CReal) < CReal.ofRat a := creal_lt_trans hloPos haLo
    refine ⟨a, (creal_ofRat_lt_iff 0 a).mp haPosC, hBall _ ?_⟩
    have hProd : δ * (pt3NormSq d + 1) < r0 * r0 := by
      have hm := CReal.mul_le_mul_of_nonneg_right hδLeEps h2dPos.1
      rw [creal_div_mul_cancel h2dPos.2.symm] at hm
      have := creal_mul_pos hδPos hdnPos; grind
    exact ray_ball_of_param_close hr0Pos hδPos.1 ⟨by grind, by grind⟩
      (CReal.le_trans hδLe1 hδ1One) hProd
  have haPosC : (0 : CReal) < CReal.ofRat a := (creal_ofRat_lt_iff 0 a).mpr haPos
  obtain ⟨N, hN⟩ := cReal_archimedean (tEsc + CReal.ofRat a + 1)
  let b : Rat := (N : Rat)
  have hab : a < b := (creal_ofRat_lt_iff a b).mp (by dsimp only [b]; grind)
  have hbOut : ¬ S (rayPoint3 p d (CReal.ofRat b)) :=
    hOut (CReal.ofRat b) (by dsimp only [b]; grind)
  let P : CReal → Prop := fun t => S (rayPoint3 p d t)
  obtain ⟨tStar, haLe, _, hCut⟩ := creal_bisect_exists_cut P hab haIn hbOut
  have htStarPos : (0 : CReal) < tStar := creal_lt_of_lt_of_le haPosC haLe
  refine ⟨tStar, htStarPos, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, hwNn, hw1, hwProd⟩ := exists_bisect_k_ball hab d hr
    obtain ⟨hLoLe, hLeHi, hInLo, _⟩ := hCut k
    have hw := congrArg CReal.ofRat (propBisectIter_width P a b k)
    rw [CReal.ofRat_sub, CReal.ofRat_mul] at hw
    exact ⟨rayPoint3 p d (CReal.ofRat (propBisectIter P a b k).1),
      ray_ball_of_param_close hr hwNn ⟨by grind, by grind⟩ hw1 hwProd, hInLo⟩
  · intro r hr
    obtain ⟨k, hwNn, hw1, hwProd⟩ := exists_bisect_k_ball hab d hr
    obtain ⟨hLoLe, hLeHi, _, hOutHi⟩ := hCut k
    have hw := congrArg CReal.ofRat (propBisectIter_width P a b k)
    rw [CReal.ofRat_sub, CReal.ofRat_mul] at hw
    exact ⟨rayPoint3 p d (CReal.ofRat (propBisectIter P a b k).2),
      ray_ball_of_param_close hr hwNn ⟨by grind, by grind⟩ hw1 hwProd, hOutHi⟩

/-! ### BVH Ray-Cull Tree Certificate & End-to-End HLR Soundness Bridges -/

/-- Pure-Lean BVH ray-exclusion certificate tree reusing `CertCheckV2`'s `BvhNodeModel` layout
(no C0/x86-64 `BvhRayPruned` checker yet): every node on the traversal frontier either misses the
ray via `IvBox3RayDisjointCert`, passes ray-face exclusion (`SetDisjoint3`), or splits into two
certified children. -/
public inductive BvhRayPruned (nodes : List BvhNodeModel) (p d : Pt3Real) : Nat → Prop where
  | boxMiss {k : Nat} (hk : k < nodes.length)
      (hMiss : IvBox3RayDisjointCert (nodes[k]'hk).bbox p d) :
      BvhRayPruned nodes p d k
  | faceDisj {k : Nat} (hk : k < nodes.length)
      (hDisj : SetDisjoint3 (OpenForwardRay3 p d) (nodes[k]'hk).pointSet) :
      BvhRayPruned nodes p d k
  | split {k : Nat} (hk : k < nodes.length)
      (hInt : ((nodes[k]'hk).flags &&& 1#32) = 0#32)
      (hL : BvhRayPruned nodes p d (nodes[k]'hk).leftOrFirst)
      (hR : BvhRayPruned nodes p d (nodes[k]'hk).rightOrCnt) :
      BvhRayPruned nodes p d k

/-- Soundness of `BvhRayPruned`: any pruned BVH node has its entire `pointSet` strictly disjoint
from `OpenForwardRay3 p d` in `ℝ³`. -/
public theorem bvhRayPruned_sound {nodes : List BvhNodeModel} {p d : Pt3Real}
    (hCoverWf : BvhTreeCoverWf nodes) (hBoxSound : BvhNodesBoxSound nodes)
    {k : Nat} (hPruned : BvhRayPruned nodes p d k) :
    ∃ hk : k < nodes.length, SetDisjoint3 (OpenForwardRay3 p d) (nodes[k]'hk).pointSet := by
  induction hPruned with
  | boxMiss hk hMiss =>
    have hDisjBox := ivBox3_ray_disjoint _ p d hMiss
    have hEnc := (hBoxSound _ (List.getElem_mem hk)).2
    exact ⟨hk, fun q hRay hPt => hDisjBox q hRay (hEnc q hPt)⟩
  | faceDisj hk hDisj => exact ⟨hk, hDisj⟩
  | split hk hInt _ _ ihL ihR =>
    obtain ⟨_, hDisjL⟩ := ihL; obtain ⟨_, hDisjR⟩ := ihR
    obtain ⟨_, _, hCov⟩ := hCoverWf _ hk hInt
    refine ⟨hk, fun q hRay hPt => ?_⟩
    rcases hCov q hPt with hL | hR
    · exact hDisjL q hRay hL
    · exact hDisjR q hRay hR

/-- **Zero-OCCT Analytical 2D HLR Visibility Soundness (`hlr_bvh_ray_disjoint_implies_visible`):**
Pure-Lean mathematical bridge reusing `CertCheckV2`'s `BvhTreeCoverWf`, `MasterBridgeBvh`'s
`BvhNodesBoxSound`, and `ivBox3_ray_disjoint` to certify exact analytical 2D visibility
`HlrVisible2D S d p` (with `hBound`, `hRootCov`, and `BvhRayPruned` as explicit producer bridge
hypotheses). -/
public theorem hlr_bvh_ray_disjoint_implies_visible
    (S : Set3) (d p : Pt3Real) (nodes : List BvhNodeModel)
    (hBnd : Boundary3 S p)
    (hBound : ∃ box : Box3Rat, ∀ q : Pt3Real, S q → InBox3 q box)
    (hd : d ≠ pt3Zero)
    (hCoverWf : BvhTreeCoverWf nodes)
    (hBoxSound : BvhNodesBoxSound nodes)
    (hRootCov : ∃ h0 : 0 < nodes.length, ∀ q : Pt3Real, Boundary3 S q → (nodes[0]'h0).pointSet q)
    (hPruned : BvhRayPruned nodes p d 0) :
    HlrVisible2D S d p := by
  obtain ⟨_, hRootDisj⟩ := bvhRayPruned_sound hCoverWf hBoxSound hPruned
  obtain ⟨_, hCov⟩ := hRootCov
  obtain ⟨box, hBox⟩ := hBound
  have hEsc := bounded_in_box_ray_escapes hBox p hd
  refine ⟨hBnd, fun t ht hInt => ?_⟩
  obtain ⟨tStar, htStarPos, hBndStar⟩ := ray_interior_hit_implies_boundary_hit hEsc ⟨t, ht, hInt⟩
  exact hRootDisj (rayPoint3 p d tStar) ⟨tStar, htStarPos, rfl⟩ (hCov _ hBndStar)

/-- **Zero-OCCT Analytical 2D HLR Occlusion Soundness (`hlr_witness_hit_implies_occluded`):**
Any direct strictly forward interior witness hit `p + tHit • d ∈ Int(S)` (`tHit > 0`)
unconditionally certifies genuine occlusion `¬ HlrVisible2D S d p`. -/
public theorem hlr_witness_hit_implies_occluded
    (S : Set3) (d p : Pt3Real) (tHit : CReal)
    (htPos : (0 : CReal) < tHit)
    (hHit : Interior3 S (rayPoint3 p d tHit)) :
    ¬ HlrVisible2D S d p :=
  fun hVis => hVis.2 tHit htPos hHit

/-- **Order-Key Box-Witness HLR Occlusion (`hlr_ivbox_witness_implies_occluded`):**
If a forward ray hits a well-formed finite order-key `IvBox3Keys` witness box (`boxHit.Wf`)
certified inside `Int(S)` at `tHit > 0`, then `boxHit.toBox3Rat.Wf` holds (via `Tier0Math`) and
`p` is genuinely occluded (`¬ HlrVisible2D S d p`). -/
public theorem hlr_ivbox_witness_implies_occluded
    (S : Set3) (d p : Pt3Real) (boxHit : IvBox3Keys) (tHit : CReal)
    (hWf : boxHit.Wf)
    (htPos : (0 : CReal) < tHit)
    (hInBox : InBox3 (rayPoint3 p d tHit) boxHit.toBox3Rat)
    (hBoxInt : ∀ q : Pt3Real, InBox3 q boxHit.toBox3Rat → Interior3 S q) :
    boxHit.toBox3Rat.Wf ∧ ¬ HlrVisible2D S d p := by
  refine ⟨?_, hlr_witness_hit_implies_occluded S d p tHit htPos (hBoxInt _ hInBox)⟩
  unfold Box3Rat.Wf IvBox3Keys.toBox3Rat
  exact ⟨(key_le_iff_rat_le hWf.1 hWf.2.1).mp hWf.2.2.2.2.2.2.1,
    (key_le_iff_rat_le hWf.2.2.1 hWf.2.2.2.1).mp hWf.2.2.2.2.2.2.2.1,
    (key_le_iff_rat_le hWf.2.2.2.2.1 hWf.2.2.2.2.2.1).mp hWf.2.2.2.2.2.2.2.2⟩

/-! ## 5. `<= std3` Compile-Time Axiom Guards (100% of Public Theorems) -/

#assert_std3 pt3_lagrange_identity
#assert_std3 pt3_cauchy_schwarz
#assert_std3 mat3Det_transpose
#assert_std3 mat3Det_mul
#assert_std3 isOrthogonal3_det_sq
#assert_std3 isOrthogonal3_det_pm_one
#assert_std3 isOrthogonal3_mul_transpose
#assert_std3 isOrthogonal3_id
#assert_std3 isOrthogonal3_transpose
#assert_std3 isOrthogonal3_mul
#assert_std3 isOrthogonal3_pow
#assert_std3 isProperRotation3_pow
#assert_std3 isOrthogonal3_preserves_dot
#assert_std3 isOrthogonal3_preserves_normSq
#assert_std3 affineApply3_inv_left
#assert_std3 affineApply3_inv_right
#assert_std3 affineApply3_isometry
#assert_std3 affineInvApply3_isometry
#assert_std3 householderMat3Gen_transpose
#assert_std3 householderMat3Gen_mul_self
#assert_std3 householderMat3Gen_orthogonal
#assert_std3 householderMat3Gen_det
#assert_std3 householderMat3_eq_gen
#assert_std3 householderMat3_orthogonal
#assert_std3 householderMat3_det
#assert_std3 mirrorPt3Gen_involutive
#assert_std3 mirrorPt3_involutive
#assert_std3 transformSet3_iff_pullback
#assert_std3 transformSet3_apply_iff
#assert_std3 transformSet3_congr
#assert_std3 transformSet3_id
#assert_std3 transformSet3_comp
#assert_std3 transformSet3_preserves_interior
#assert_std3 transformSet3_preserves_closure
#assert_std3 transformSet3_preserves_boundary
#assert_std3 transformSet3_preserves_regularize
#assert_std3 transformSet3_preserves_regular
#assert_std3 transformSet3_commutes_union
#assert_std3 transformSet3_commutes_inter
#assert_std3 transformSet3_commutes_diff
#assert_std3 transformSet3_commutes_regOp
#assert_std3 mirrorSet3Gen_involutive
#assert_std3 mirrorSet3_involutive
#assert_std3 mirrorSet3_det_neg_one_orientation_flip
#assert_std3 polarStepSet3_comp
#assert_std3 polarStepSet3_fixes_axis
#assert_std3 polarArraySet3_isRegularClosed
#assert_std3 polarArraySet3_eq_regUnion
#assert_std3 polarArraySet3_cyclic_closed
#assert_std3 profiles_transform_cert_sound_set3
#assert_std3 profiles_mirror_cert_sound_set3
#assert_std3 profiles_polar_array_cert_sound_set3
#assert_std3 minkDilateSet3_mono
#assert_std3 minkDilateSet3_mono_radius
#assert_std3 minkErodeSet3_mono
#assert_std3 minkDilateSet3_contains_base
#assert_std3 minkErodeSet3_contained_in_base
#assert_std3 mink_opening_sandwich
#assert_std3 mink_closing_sandwich
#assert_std3 mink_duality_erode_complement
#assert_std3 minkDilateSet3_commutes_transform
#assert_std3 regularize_isRegularClosed
#assert_std3 shellSet3_isRegularClosed
#assert_std3 shellSet3_subset_base
#assert_std3 minkErodeSet3_clearance_from_non_interior
#assert_std3 shellSet3_disjoint_interior_erode
#assert_std3 offsetPlaneGeom_dilate_halfSpace_setEq3
#assert_std3 cylEdgeGeom_set3_sound
#assert_std3 sphereCornerGeom_set3_sound
#assert_std3 minkowski_round_cert_upper_set3
#assert_std3 minkowski_round_cert_sandwich_set3
#assert_std3 minkBounds_dilate_box_set3
#assert_std3 minkBounds_erode_box_setEq3
#assert_std3 minkowski_shell_cert_wall_thickness_set3
#assert_std3 hlrVisible2D_iff_no_forward_hit
#assert_std3 hlrVisible2D_scale_dir
#assert_std3 hlrVisible2D_transform_equiv
#assert_std3 box3Rat_ray_disjoint
#assert_std3 ivBox3_ray_disjoint
#assert_std3 ivBox3KeyAxisMiss_implies_ray_disjoint
#assert_std3 bounded_in_box_ray_escapes
#assert_std3 ray_interior_hit_implies_boundary_hit
#assert_std3 bvhRayPruned_sound
#assert_std3 hlr_bvh_ray_disjoint_implies_visible
#assert_std3 hlr_witness_hit_implies_occluded
#assert_std3 hlr_ivbox_witness_implies_occluded

end LeanQbe.T.Examples.BRep.Proofs
