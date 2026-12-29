/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelFillet
public import LeanQbe.T.Examples.BRep.Ref.VKernelFilletV2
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
# Mathematical Soundness Proofs for Track B V2 General Curved Chamfer, Countersink,
  & Rolling-Ball Fillet Kernel (`BRep/Proofs/VKernelFilletV2Math.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `100% #assert_std3`,
`0` `RealGrind`/`CRealBridge` imports):
1. Overflow-free `i64` arithmetic bounds for all 7 new V2 functions.
2. `vkfillet_chamfer_dihedral_exact`: exact `CReal³` host-plane + bevel-plane incidence,
   signed perpendicular distances `d1, d2`, midpoint incidence, and strict positive clearance.
3. `vkfillet_countersink_cone_exact`: exact `CReal³` `F_cone(p) = 0` on BOTH plane-trim and
   cylinder-trim circles in arbitrary 3D orthonormal frames, with strict positive frustum trim.
4. `vkfillet_dihedral_cyl_g1_tangent`: exact `CReal³` rolling-ball `G^1` tangency along both
   trim lines (including exact 60°/120° `q = 2` and general Pythagorean `q = 1` dihedrals).
5. `vkfillet_plane_cyl_torus_g1_tangent`: exact `CReal³` degree-4 `TOROIDAL_SURFACE` `G^1`
   tangency along BOTH plane & cylinder contact rings in arbitrary 3D orthonormal frames.
6. `vkfillet_corner_sphere_g1_tangent`: exact `CReal³` `SPHERICAL_SURFACE` tangency to all 3
   planes and all 3 adjacent rolling-ball dihedral cylindrical blends.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup -/

private noncomputable def vkf2PowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkf2PowNC x n

private noncomputable def vkf2ZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkf2PowNC x n
  | .negSucc n => (vkf2PowNC x (n + 1))⁻¹

private theorem vkf2_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkf2_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkf2_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkf2_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkf2_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkf2_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkf2_zpow_neg (a : CReal) (n : Int) :
    vkf2ZPowNC a (-n) = (vkf2ZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkf2_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkf2_inv_inv (vkf2PowNC a (j + 1))).symm

private theorem vkf2_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkf2_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkf2_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkf2PowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkf2ZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkf2PowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkf2PowNC a n)
  zpow_neg := vkf2_zpow_neg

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
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkf2_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkf2_zero_lt_one; mul_lt_mul_of_pos_left := vkf2_mul_lt_left
  mul_lt_mul_of_pos_right := vkf2_mul_lt_right

private theorem vkf2_real_add (a b : Int) :
    vkFilletRealOfInt (a + b) = vkFilletRealOfInt a + vkFilletRealOfInt b := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_add, CReal.ofRat_add]
private theorem vkf2_real_sub (a b : Int) :
    vkFilletRealOfInt (a - b) = vkFilletRealOfInt a - vkFilletRealOfInt b := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]
private theorem vkf2_real_mul (a b : Int) :
    vkFilletRealOfInt (a * b) = vkFilletRealOfInt a * vkFilletRealOfInt b := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]
private theorem vkf2_real_neg (a : Int) :
    vkFilletRealOfInt (-a) = -vkFilletRealOfInt a := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]
private theorem vkf2_real_zero : vkFilletRealOfInt 0 = (0 : CReal) := rfl
private theorem vkf2_real_one : vkFilletRealOfInt 1 = (1 : CReal) := rfl
private theorem vkf2_real_lt_iff (a b : Int) :
    vkFilletRealOfInt a < vkFilletRealOfInt b ↔ a < b := by
  unfold vkFilletRealOfInt; rw [vkf2_ofRat_lt_iff, Rat.intCast_lt_intCast]
private theorem vkf2_real_ne_zero {a : Int} (h : a ≠ 0) : vkFilletRealOfInt a ≠ 0 := by
  intro heq; exact h (Rat.intCast_inj.mp (CReal.ofRat_inj.mp heq))
private theorem vkf2_real_pos {a : Int} (h : 0 < a) : (0 : CReal) < vkFilletRealOfInt a :=
  (vkf2_real_lt_iff 0 a).mpr h
private theorem vkf2_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vkf2_mul_lt_right ha hb; rwa [CReal.zero_mul] at this
private theorem vkf2_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  exact vkf2_mul_pos ha ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb)
private theorem vkf2_pt3_ext {p q : Pt3Real}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only at h1 h2 h3; rw [h1, h2, h3]
private theorem vkf2_cancel {a x y : CReal} (ha : a ≠ 0) (h : a * (x - y) = 0) : x = y :=
  (CReal.mul_eq_zero_iff.mp h).elim (fun h0 => absurd h0 ha) CReal.sub_eq_zero_iff.mp
private theorem vkf2_mul_one_div {a : CReal} (ha : a ≠ 0) : a * ((1 : CReal) / a) = 1 := by
  rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact CReal.mul_inv_cancel ha
private theorem vkf2_mul_div {a b : CReal} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [CReal.div_eq_mul_inv, CReal.mul_comm b a⁻¹, ← CReal.mul_assoc,
    CReal.mul_inv_cancel ha, CReal.one_mul]
private theorem vkf2_mul_ne_zero {a b : CReal} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim ha hb
private theorem vkf2_neg_self_zero {a : CReal} (h : a = -a) : a = 0 := by grind
private theorem vkf2_div_one (a : CReal) : a / (1 : CReal) = a := by
  rw [CReal.div_eq_mul_inv, vkf2_inv_one, CReal.mul_one]
private theorem vkf2_scale_inv_cancel {k s x : CReal} (hs : s * ((1 : CReal) / s) = 1) :
    k * x = (k * s) * ((1 : CReal) / s * x) := by
  calc k * x = k * (s * (1 / s)) * x := by rw [hs, CReal.mul_one]
    _ = (k * s) * (1 / s * x) := by rw [CReal.mul_assoc, CReal.mul_assoc, CReal.mul_assoc]
private theorem vkf2_mid_dist (c u v a1 a2 a3 b1 b2 b3 c1 c2 c3 : CReal) :
    c * (a1 * (u * (b1 + c1)) + a2 * (u * (b2 + c2)) + a3 * (u * (b3 + c3)) - v) =
      (c * u) * ((a1 * b1 + a2 * b2 + a3 * b3) + (a1 * c1 + a2 * c2 + a3 * c3)) - c * v := by
  grind
private theorem vkf2_cone_plane_zero {dAx rPl co ps : CReal} (hco : co * co = 1)
    (hps : ps * ps = 1) :
    (dAx * dAx) * (rPl * rPl) - (co * ps * rPl * dAx) * (co * ps * rPl * dAx) = 0 := by grind
private theorem vkf2_cone_cyl_zero {dAx dRad rCyl co ps : CReal} (hco : co * co = 1)
    (hps : ps * ps = 1) :
    (dAx * dAx) * (rCyl * rCyl) -
      (-(dRad * ps * dAx) - co * ps * (rCyl - co * dRad) * dAx) *
      (-(dRad * ps * dAx) - co * ps * (rCyl - co * dRad) * dAx) = 0 := by grind

/-! ## 1. Exact `i64` Overflow-Free Arithmetic Bounds for All 7 V2 Functions -/

private theorem vkf2_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind

private theorem vkf2_mul_abs_le {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

private theorem vkf2_mul_pos1 {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h1 : 1 * 1 ≤ a * b := Int.mul_le_mul ha hb (by omega) (by omega)
  omega

/-- Exact `i64` overflow safety for `brep_vkfillet_check_qnorm`. -/
public theorem vkFillet_qnorm_in_i64 {nx ny nz s q : Int}
    (hx : -128 ≤ nx ∧ nx ≤ 128) (hy : -128 ≤ ny ∧ ny ≤ 128) (hz : -128 ≤ nz ∧ nz ≤ 128)
    (hs : 1 ≤ s ∧ s ≤ 128) (hq : 1 ≤ q ∧ q ≤ 16) :
    0 ≤ nx * nx + ny * ny + nz * nz ∧ nx * nx + ny * ny + nz * nz ≤ 49152 ∧
    1 ≤ q * s * s ∧ q * s * s ≤ 262144 := by
  have hx2 := vkf2_mul_abs_le hx hx; have hy2 := vkf2_mul_abs_le hy hy
  have hz2 := vkf2_mul_abs_le hz hz
  have := vkf2_sq_nonneg nx; have := vkf2_sq_nonneg ny; have := vkf2_sq_nonneg nz
  have hqs := vkf2_mul_abs_le (A := 16) (B := 128) ⟨by omega, hq.2⟩ ⟨by omega, hs.2⟩
  have hqss := vkf2_mul_abs_le (A := 2048) (B := 128) hqs ⟨by omega, hs.2⟩
  have hqssPos := vkf2_mul_pos1 (vkf2_mul_pos1 hq.1 hs.1) hs.1
  omega

/-- Exact `i64` overflow safety for `brep_vkfillet_check_frame`. -/
public theorem vkFillet_frame_in_i64 {fr : VkFilletFrameModel}
    (hsc : 1 ≤ fr.frameScale ∧ fr.frameScale ≤ 128)
    (hux : -128 ≤ fr.ux ∧ fr.ux ≤ 128) (huy : -128 ≤ fr.uy ∧ fr.uy ≤ 128)
    (huz : -128 ≤ fr.uz ∧ fr.uz ≤ 128) (hvx : -128 ≤ fr.vx ∧ fr.vx ≤ 128)
    (hvy : -128 ≤ fr.vy ∧ fr.vy ≤ 128) (hvz : -128 ≤ fr.vz ∧ fr.vz ≤ 128)
    (hwx : -128 ≤ fr.wx ∧ fr.wx ≤ 128) (hwy : -128 ≤ fr.wy ∧ fr.wy ≤ 128)
    (hwz : -128 ≤ fr.wz ∧ fr.wz ≤ 128) :
    let sc : Int := (fr.frameScale : Int);
    1 ≤ sc * sc ∧ sc * sc ≤ 16384 ∧
    1 ≤ sc * sc * sc ∧ sc * sc * sc ≤ 2097152 ∧
    0 ≤ fr.ux * fr.ux + fr.uy * fr.uy + fr.uz * fr.uz ∧
    fr.ux * fr.ux + fr.uy * fr.uy + fr.uz * fr.uz ≤ 49152 ∧
    0 ≤ fr.vx * fr.vx + fr.vy * fr.vy + fr.vz * fr.vz ∧
    fr.vx * fr.vx + fr.vy * fr.vy + fr.vz * fr.vz ≤ 49152 ∧
    0 ≤ fr.wx * fr.wx + fr.wy * fr.wy + fr.wz * fr.wz ∧
    fr.wx * fr.wx + fr.wy * fr.wy + fr.wz * fr.wz ≤ 49152 ∧
    -(49152 : Int) ≤ fr.ux * fr.vx + fr.uy * fr.vy + fr.uz * fr.vz ∧
    fr.ux * fr.vx + fr.uy * fr.vy + fr.uz * fr.vz ≤ 49152 ∧
    -(49152 : Int) ≤ fr.vx * fr.wx + fr.vy * fr.wy + fr.vz * fr.wz ∧
    fr.vx * fr.wx + fr.vy * fr.wy + fr.vz * fr.wz ≤ 49152 ∧
    -(49152 : Int) ≤ fr.wx * fr.ux + fr.wy * fr.uy + fr.wz * fr.uz ∧
    fr.wx * fr.ux + fr.wy * fr.uy + fr.wz * fr.uz ≤ 49152 ∧
    -(12582912 : Int) ≤ (fr.uy * fr.vz - fr.uz * fr.vy) * fr.wx +
      (fr.uz * fr.vx - fr.ux * fr.vz) * fr.wy + (fr.ux * fr.vy - fr.uy * fr.vx) * fr.wz ∧
    (fr.uy * fr.vz - fr.uz * fr.vy) * fr.wx +
      (fr.uz * fr.vx - fr.ux * fr.vz) * fr.wy + (fr.ux * fr.vy - fr.uy * fr.vx) * fr.wz ≤
      12582912 := by
  dsimp only
  have hscI : -128 ≤ (fr.frameScale : Int) ∧ (fr.frameScale : Int) ≤ 128 := by omega
  have hs2 := vkf2_mul_abs_le hscI hscI; have hs3 := vkf2_mul_abs_le hs2 hscI
  have hs2Pos := vkf2_mul_pos1 (a := (fr.frameScale : Int)) (b := (fr.frameScale : Int))
    (by omega) (by omega)
  have hs3Pos := vkf2_mul_pos1 (b := (fr.frameScale : Int)) hs2Pos (by omega)
  have := vkf2_mul_abs_le hux hux; have := vkf2_mul_abs_le huy huy; have := vkf2_mul_abs_le huz huz
  have := vkf2_mul_abs_le hvx hvx; have := vkf2_mul_abs_le hvy hvy; have := vkf2_mul_abs_le hvz hvz
  have := vkf2_mul_abs_le hwx hwx; have := vkf2_mul_abs_le hwy hwy; have := vkf2_mul_abs_le hwz hwz
  have := vkf2_mul_abs_le hux hvx; have := vkf2_mul_abs_le huy hvy; have := vkf2_mul_abs_le huz hvz
  have := vkf2_mul_abs_le hvx hwx; have := vkf2_mul_abs_le hvy hwy; have := vkf2_mul_abs_le hvz hwz
  have := vkf2_mul_abs_le hwx hux; have := vkf2_mul_abs_le hwy huy; have := vkf2_mul_abs_le hwz huz
  have hcx : -(32768 : Int) ≤ fr.uy * fr.vz - fr.uz * fr.vy ∧
      fr.uy * fr.vz - fr.uz * fr.vy ≤ 32768 := by
    have := vkf2_mul_abs_le huy hvz; have := vkf2_mul_abs_le huz hvy; omega
  have hcy : -(32768 : Int) ≤ fr.uz * fr.vx - fr.ux * fr.vz ∧
      fr.uz * fr.vx - fr.ux * fr.vz ≤ 32768 := by
    have := vkf2_mul_abs_le huz hvx; have := vkf2_mul_abs_le hux hvz; omega
  have hcz : -(32768 : Int) ≤ fr.ux * fr.vy - fr.uy * fr.vx ∧
      fr.ux * fr.vy - fr.uy * fr.vx ≤ 32768 := by
    have := vkf2_mul_abs_le hux hvy; have := vkf2_mul_abs_le huy hvx; omega
  have := vkf2_mul_abs_le hcx hwx; have := vkf2_mul_abs_le hcy hwy; have := vkf2_mul_abs_le hcz hwz
  have := vkf2_sq_nonneg fr.ux; have := vkf2_sq_nonneg fr.uy; have := vkf2_sq_nonneg fr.uz
  have := vkf2_sq_nonneg fr.vx; have := vkf2_sq_nonneg fr.vy; have := vkf2_sq_nonneg fr.vz
  have := vkf2_sq_nonneg fr.wx; have := vkf2_sq_nonneg fr.wy; have := vkf2_sq_nonneg fr.wz
  omega

/-- Exact `i64` overflow safety for `vkFilletComputeDihedralChamfer`. -/
public theorem vkFillet_chamferDihedral_in_i64 {inp : VkFilletDihedralChamferInModel}
    (h : VkFilletDihedralChamferInValid inp) :
    let o := vkFilletComputeDihedralChamfer inp;
    -(32768 : Int) ≤ o.ax ∧ o.ax ≤ 32768 ∧
    -(32768 : Int) ≤ o.ay ∧ o.ay ≤ 32768 ∧
    -(32768 : Int) ≤ o.az ∧ o.az ≤ 32768 ∧
    0 < o.crossSq ∧ o.crossSq ≤ 3221225472 ∧
    -(2 ^ 26 : Int) ≤ o.nbx ∧ o.nbx ≤ 2 ^ 26 ∧
    -(2 ^ 26 : Int) ≤ o.nby ∧ o.nby ≤ 2 ^ 26 ∧
    -(2 ^ 26 : Int) ≤ o.nbz ∧ o.nbz ≤ 2 ^ 26 ∧
    -(2 ^ 52 : Int) ≤ o.dBevelNum ∧ o.dBevelNum ≤ 2 ^ 52 ∧
    1 ≤ o.dBevelDen ∧ o.dBevelDen ≤ 1024 ∧
    1 ≤ o.clearanceNum ∧ o.clearanceNum ≤ 2 ^ 40 ∧
    -(2 ^ 58 : Int) ≤ o.q1x ∧ o.q1x ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ o.q1y ∧ o.q1y ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ o.q1z ∧ o.q1z ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ o.q2x ∧ o.q2x ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ o.q2y ∧ o.q2y ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ o.q2z ∧ o.q2z ≤ 2 ^ 58 ∧
    1 ≤ o.qDen ∧ o.qDen ≤ 2 ^ 43 ∧
    -(2 ^ 59 : Int) ≤ o.cpx ∧ o.cpx ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ o.cpy ∧ o.cpy ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ o.cpz ∧ o.cpz ≤ 2 ^ 59 ∧
    2 ≤ o.cpDen ∧ o.cpDen ≤ 2 ^ 44 := by
  rcases h with ⟨hp0x, hp0y, hp0z, hq1, hq2, hd1, hd2, hden, hcvx, hDpos⟩
  rcases hq1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, h1s1, h1s2, hq1l, hq1u, _⟩
  rcases hq2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, h2s1, h2s2, _, _, _⟩
  unfold vkFilletV2InCoord vkFilletV2CoordBound at hp0x hp0y hp0z
  unfold vkFilletNormBound at h1x1 h1x2 h1y1 h1y2 h1z1 h1z2 h1s2 h2x1 h2x2 h2y1 h2y2 h2z1 h2z2 h2s2
  unfold vkFilletV2QMax at hq1u
  unfold vkFilletV2ValidDist vkFilletV2DistMax at hd1 hd2 hden
  unfold vkFilletValidSign at hcvx
  dsimp only [vkFilletComputeDihedralChamfer] at hDpos ⊢
  have h1x : -128 ≤ inp.n1x ∧ inp.n1x ≤ 128 := ⟨h1x1, h1x2⟩
  have h1y : -128 ≤ inp.n1y ∧ inp.n1y ≤ 128 := ⟨h1y1, h1y2⟩
  have h1z : -128 ≤ inp.n1z ∧ inp.n1z ≤ 128 := ⟨h1z1, h1z2⟩
  have h2x : -128 ≤ inp.n2x ∧ inp.n2x ≤ 128 := ⟨h2x1, h2x2⟩
  have h2y : -128 ≤ inp.n2y ∧ inp.n2y ≤ 128 := ⟨h2y1, h2y2⟩
  have h2z : -128 ≤ inp.n2z ∧ inp.n2z ≤ 128 := ⟨h2z1, h2z2⟩
  let ax := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let ay := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let az := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  have hax : -32768 ≤ ax ∧ ax ≤ 32768 := by
    have := vkf2_mul_abs_le h1y h2z; have := vkf2_mul_abs_le h1z h2y; omega
  have hay : -32768 ≤ ay ∧ ay ≤ 32768 := by
    have := vkf2_mul_abs_le h1z h2x; have := vkf2_mul_abs_le h1x h2z; omega
  have haz : -32768 ≤ az ∧ az ≤ 32768 := by
    have := vkf2_mul_abs_le h1x h2y; have := vkf2_mul_abs_le h1y h2x; omega
  let csq := ax * ax + ay * ay + az * az
  have hcsq : 0 < csq ∧ csq ≤ 3221225472 := by
    have := vkf2_mul_abs_le hax hax; have := vkf2_mul_abs_le hay hay
    have := vkf2_mul_abs_le haz haz; dsimp only [csq, ax, ay, az] at *; omega
  let qden := inp.den * csq
  have hqdenB := vkf2_mul_abs_le (a := inp.den) (b := csq) (A := 1024) (B := 3221225472)
    ⟨by omega, hden.2⟩ ⟨by omega, hcsq.2⟩
  have hqdenPos : 1 ≤ qden := vkf2_mul_pos1 hden.1 (by omega)
  dsimp only [ax, ay, az, csq, qden] at hax hay haz hcsq hqdenB hqdenPos ⊢
  have hn1sqB := (vkFillet_qnorm_in_i64 h1x h1y h1z ⟨h1s1, h1s2⟩ ⟨hq1l, hq1u⟩).2.2
  have hn2sqB := (vkFillet_qnorm_in_i64 h2x h2y h2z ⟨h2s1, h2s2⟩ ⟨hq1l, hq1u⟩).2.2
  let dot12 := inp.n1x * inp.n2x + inp.n1y * inp.n2y + inp.n1z * inp.n2z
  have hdot12 : -(49152 : Int) ≤ dot12 ∧ dot12 ≤ 49152 := by
    have := vkf2_mul_abs_le h1x h2x; have := vkf2_mul_abs_le h1y h2y
    have := vkf2_mul_abs_le h1z h2z; omega
  have hcvxB : -1 ≤ inp.convex ∧ inp.convex ≤ 1 := by rcases hcvx with h1 | h1 <;> omega
  let k1 := inp.convex * inp.d1Num * inp.normQ * inp.s2
  let k2 := inp.convex * inp.d2Num * inp.normQ * inp.s1
  have hk1B : -(2 ^ 21 : Int) ≤ k1 ∧ k1 ≤ 2 ^ 21 := by
    have a := vkf2_mul_abs_le hcvxB (B := 1024) ⟨by omega, hd1.2⟩
    have b := vkf2_mul_abs_le a (B := 16) ⟨by omega, hq1u⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h2s2⟩; omega
  have hk2B : -(2 ^ 21 : Int) ≤ k2 ∧ k2 ≤ 2 ^ 21 := by
    have a := vkf2_mul_abs_le hcvxB (B := 1024) ⟨by omega, hd2.2⟩
    have b := vkf2_mul_abs_le a (B := 16) ⟨by omega, hq1u⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h1s2⟩; omega
  let v1x := inp.normQ * inp.s1 * inp.s1 * inp.n2x - dot12 * inp.n1x
  let v1y := inp.normQ * inp.s1 * inp.s1 * inp.n2y - dot12 * inp.n1y
  let v1z := inp.normQ * inp.s1 * inp.s1 * inp.n2z - dot12 * inp.n1z
  let v2x := inp.normQ * inp.s2 * inp.s2 * inp.n1x - dot12 * inp.n2x
  let v2y := inp.normQ * inp.s2 * inp.s2 * inp.n1y - dot12 * inp.n2y
  let v2z := inp.normQ * inp.s2 * inp.s2 * inp.n1z - dot12 * inp.n2z
  have hv1x : -(2 ^ 26 : Int) ≤ v1x ∧ v1x ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le (A := 262144) ⟨by omega, hn1sqB.2⟩ h2x
    have := vkf2_mul_abs_le hdot12 h1x; omega
  have hv1y : -(2 ^ 26 : Int) ≤ v1y ∧ v1y ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le (A := 262144) ⟨by omega, hn1sqB.2⟩ h2y
    have := vkf2_mul_abs_le hdot12 h1y; omega
  have hv1z : -(2 ^ 26 : Int) ≤ v1z ∧ v1z ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le (A := 262144) ⟨by omega, hn1sqB.2⟩ h2z
    have := vkf2_mul_abs_le hdot12 h1z; omega
  have hv2x : -(2 ^ 26 : Int) ≤ v2x ∧ v2x ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le (A := 262144) ⟨by omega, hn2sqB.2⟩ h1x
    have := vkf2_mul_abs_le hdot12 h2x; omega
  have hv2y : -(2 ^ 26 : Int) ≤ v2y ∧ v2y ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le (A := 262144) ⟨by omega, hn2sqB.2⟩ h1y
    have := vkf2_mul_abs_le hdot12 h2y; omega
  have hv2z : -(2 ^ 26 : Int) ≤ v2z ∧ v2z ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le (A := 262144) ⟨by omega, hn2sqB.2⟩ h1z
    have := vkf2_mul_abs_le hdot12 h2z; omega
  have := vkf2_mul_abs_le hqdenB hp0x; have := vkf2_mul_abs_le hqdenB hp0y
  have := vkf2_mul_abs_le hqdenB hp0z
  have := vkf2_mul_abs_le hk1B hv1x; have := vkf2_mul_abs_le hk1B hv1y
  have := vkf2_mul_abs_le hk1B hv1z
  have := vkf2_mul_abs_le hk2B hv2x; have := vkf2_mul_abs_le hk2B hv2y
  have := vkf2_mul_abs_le hk2B hv2z
  have hw1 := vkf2_mul_abs_le (A := 1024) (B := 128) ⟨by omega, hd1.2⟩ ⟨by omega, h2s2⟩
  have hw2 := vkf2_mul_abs_le (A := 1024) (B := 128) ⟨by omega, hd2.2⟩ ⟨by omega, h1s2⟩
  let nbx := inp.d2Num * inp.s1 * inp.n2x + inp.d1Num * inp.s2 * inp.n1x
  let nby := inp.d2Num * inp.s1 * inp.n2y + inp.d1Num * inp.s2 * inp.n1y
  let nbz := inp.d2Num * inp.s1 * inp.n2z + inp.d1Num * inp.s2 * inp.n1z
  have hnbx : -(2 ^ 26 : Int) ≤ nbx ∧ nbx ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le hw2 h2x; have := vkf2_mul_abs_le hw1 h1x; omega
  have hnby : -(2 ^ 26 : Int) ≤ nby ∧ nby ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le hw2 h2y; have := vkf2_mul_abs_le hw1 h1y; omega
  have hnbz : -(2 ^ 26 : Int) ≤ nbz ∧ nbz ≤ 2 ^ 26 := by
    have := vkf2_mul_abs_le hw2 h2z; have := vkf2_mul_abs_le hw1 h1z; omega
  let clr := inp.normQ * inp.d1Num * inp.d2Num * inp.s1 * inp.s2
  have hclrPos : 1 ≤ clr :=
    vkf2_mul_pos1 (vkf2_mul_pos1 (vkf2_mul_pos1 (vkf2_mul_pos1 hq1l hd1.1) hd2.1) h1s1) h2s1
  have hclrB : -(2 ^ 40 : Int) ≤ clr ∧ clr ≤ 2 ^ 40 := by
    have p1 := vkf2_mul_abs_le (A := 16) (B := 1024) ⟨by omega, hq1u⟩ ⟨by omega, hd1.2⟩
    have p2 := vkf2_mul_abs_le p1 (B := 1024) ⟨by omega, hd2.2⟩
    have p3 := vkf2_mul_abs_le p2 (B := 128) ⟨by omega, h1s2⟩
    have p4 := vkf2_mul_abs_le p3 (B := 128) ⟨by omega, h2s2⟩; omega
  have hdbB : -(2 ^ 52 : Int) ≤ inp.den * (nbx * inp.p0x + nby * inp.p0y + nbz * inp.p0z) -
      inp.convex * clr ∧
      inp.den * (nbx * inp.p0x + nby * inp.p0y + nbz * inp.p0z) - inp.convex * clr ≤ 2 ^ 52 := by
    have a := vkf2_mul_abs_le hnbx hp0x; have b := vkf2_mul_abs_le hnby hp0y
    have c := vkf2_mul_abs_le hnbz hp0z
    have d := vkf2_mul_abs_le (a := inp.den) (b := nbx * inp.p0x + nby * inp.p0y + nbz * inp.p0z)
      (A := 1024) (B := 3 * 2 ^ 26 * 16384) ⟨by omega, hden.2⟩ ⟨by omega, by omega⟩
    have e := vkf2_mul_abs_le hcvxB hclrB; omega
  dsimp only [dot12, k1, k2, v1x, v1y, v1z, v2x, v2y, v2z, nbx, nby, nbz, clr] at *
  omega

/-- Exact `i64` overflow safety for `vkFilletComputeCountersink`. -/
public theorem vkFillet_countersink_in_i64 {fr : VkFilletFrameModel}
    {inp : VkFilletCountersinkInModel} (h : VkFilletCountersinkValid fr inp) :
    let o := vkFilletComputeCountersink fr inp;
    -(2 ^ 47 : Int) ≤ o.apexXNum ∧ o.apexXNum ≤ 2 ^ 47 ∧
    -(2 ^ 47 : Int) ≤ o.apexYNum ∧ o.apexYNum ≤ 2 ^ 47 ∧
    -(2 ^ 47 : Int) ≤ o.apexZNum ∧ o.apexZNum ≤ 2 ^ 47 ∧
    1 ≤ o.apexDen ∧ o.apexDen ≤ 2 ^ 30 ∧
    -(2 ^ 32 : Int) ≤ o.o0XNum ∧ o.o0XNum ≤ 2 ^ 32 ∧
    -(2 ^ 32 : Int) ≤ o.o0YNum ∧ o.o0YNum ≤ 2 ^ 32 ∧
    -(2 ^ 32 : Int) ≤ o.o0ZNum ∧ o.o0ZNum ≤ 2 ^ 32 ∧
    1 ≤ o.o0Den ∧ o.o0Den ≤ 16384 ∧
    1 ≤ o.rPlane ∧ o.rPlane ≤ 16384 ∧
    1 ≤ o.zLoNum ∧ o.zLoNum < o.zHiNum ∧ o.zHiNum ≤ 2 ^ 29 ∧
    1 ≤ o.zDen ∧ o.zDen ≤ 16384 ∧
    (o.planeSgn = 1 ∨ o.planeSgn = -1) := by
  rcases h with ⟨hfr, hccx, hccy, hccz, hcpx, hcpy, hcpz, _, _, _, _, _, _,
    hrc, hco, hdax, hdrad, _, hrpl, _, _, _⟩
  rcases hfr with ⟨hsc1, hsc2, _, _, _, _, _, _, _, _, _, _, _, _, hwx1, hwx2, hwy1, hwy2,
    hwz1, hwz2, _⟩
  unfold vkFilletV2InCoord vkFilletV2CoordBound at hccx hccy hccz hcpx hcpy hcpz
  unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrc hdax hdrad hrpl
  unfold vkFilletNormBound at hwx1 hwx2 hwy1 hwy2 hwz1 hwz2
  unfold vkFilletValidSign at hco
  dsimp only [vkFilletComputeCountersink]
  have hscI : -128 ≤ (fr.frameScale : Int) ∧ (fr.frameScale : Int) ≤ 128 := by omega
  have hs2 := vkf2_mul_abs_le hscI hscI
  have hs2Pos := vkf2_mul_pos1 (a := (fr.frameScale : Int)) (b := (fr.frameScale : Int))
    (by omega) (by omega)
  have hwx : -128 ≤ fr.wx ∧ fr.wx ≤ 128 := ⟨hwx1, hwx2⟩
  have hwy : -128 ≤ fr.wy ∧ fr.wy ≤ 128 := ⟨hwy1, hwy2⟩
  have hwz : -128 ≤ fr.wz ∧ fr.wz ≤ 128 := ⟨hwz1, hwz2⟩
  let dw := (inp.cpx - inp.ccx) * fr.wx + (inp.cpy - inp.ccy) * fr.wy + (inp.cpz - inp.ccz) * fr.wz
  have hdw : -(2 ^ 24 : Int) ≤ dw ∧ dw ≤ 2 ^ 24 := by
    have a := vkf2_mul_abs_le (a := inp.cpx - inp.ccx) (A := 32768) ⟨by omega, by omega⟩ hwx
    have b := vkf2_mul_abs_le (a := inp.cpy - inp.ccy) (A := 32768) ⟨by omega, by omega⟩ hwy
    have c := vkf2_mul_abs_le (a := inp.cpz - inp.ccz) (A := 32768) ⟨by omega, by omega⟩ hwz; omega
  let o0x := (fr.frameScale : Int) * (fr.frameScale : Int) * inp.ccx + dw * fr.wx
  let o0y := (fr.frameScale : Int) * (fr.frameScale : Int) * inp.ccy + dw * fr.wy
  let o0z := (fr.frameScale : Int) * (fr.frameScale : Int) * inp.ccz + dw * fr.wz
  have ho0x : -(2 ^ 32 : Int) ≤ o0x ∧ o0x ≤ 2 ^ 32 := by
    have := vkf2_mul_abs_le hs2 hccx; have := vkf2_mul_abs_le hdw hwx; omega
  have ho0y : -(2 ^ 32 : Int) ≤ o0y ∧ o0y ≤ 2 ^ 32 := by
    have := vkf2_mul_abs_le hs2 hccy; have := vkf2_mul_abs_le hdw hwy; omega
  have ho0z : -(2 ^ 32 : Int) ≤ o0z ∧ o0z ≤ 2 ^ 32 := by
    have := vkf2_mul_abs_le hs2 hccz; have := vkf2_mul_abs_le hdw hwz; omega
  let ps := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  have hpsSign : ps = 1 ∨ ps = -1 := by unfold ps vkFilletPlaneSgnOfDot; split <;> simp
  have hpsB : -1 ≤ ps ∧ ps ≤ 1 := by rcases hpsSign with h1 | h1 <;> omega
  have hcoB : -1 ≤ inp.cylOut ∧ inp.cylOut ≤ 1 := by rcases hco with h1 | h1 <;> omega
  let ak := inp.cylOut * ps * (fr.frameScale : Int) * (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx
  have hakB : -(2 ^ 36 : Int) ≤ ak ∧ ak ≤ 2 ^ 36 := by
    have a := vkf2_mul_abs_le hcoB hpsB
    have b := vkf2_mul_abs_le a hscI
    have c := vkf2_mul_abs_le b (B := 16384) ⟨by omega, hrpl.2⟩
    have d := vkf2_mul_abs_le c (B := 16384) ⟨by omega, hdax.2⟩; omega
  have := vkf2_mul_abs_le (a := inp.dRad) (A := 16384) ⟨by omega, hdrad.2⟩ ho0x
  have := vkf2_mul_abs_le hakB hwx
  have := vkf2_mul_abs_le (a := inp.dRad) (A := 16384) ⟨by omega, hdrad.2⟩ ho0y
  have := vkf2_mul_abs_le hakB hwy
  have := vkf2_mul_abs_le (a := inp.dRad) (A := 16384) ⟨by omega, hdrad.2⟩ ho0z
  have := vkf2_mul_abs_le hakB hwz
  have hapDenPos := vkf2_mul_pos1 hs2Pos hdrad.1
  have := vkf2_mul_abs_le hs2 (b := inp.dRad) (B := 16384) ⟨by omega, hdrad.2⟩
  have hzPlPos := vkf2_mul_pos1 hrpl.1 hdax.1
  have hzCyPos := vkf2_mul_pos1 hrc.1 hdax.1
  have := vkf2_mul_abs_le (a := inp.rCyl - inp.cylOut * inp.dRad) (b := inp.dAx)
    (A := 16384) (B := 16384) ⟨by omega, hrpl.2⟩ ⟨by omega, hdax.2⟩
  have := vkf2_mul_abs_le (a := inp.rCyl) (b := inp.dAx)
    (A := 16384) (B := 16384) ⟨by omega, hrc.2⟩ ⟨by omega, hdax.2⟩
  have hzNe : inp.rCyl * inp.dAx ≠ (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx := by
    have hdiff : inp.rCyl * inp.dAx - (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx =
        inp.cylOut * (inp.dRad * inp.dAx) := by grind
    have hprod := vkf2_mul_pos1 hdrad.1 hdax.1
    rcases hco with hc1 | hc1 <;> simp only [hc1] at hdiff ⊢ <;> omega
  dsimp only [dw, o0x, o0y, o0z, ps, ak] at *
  by_cases hlt : inp.rCyl * inp.dAx < (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      hapDenPos, by omega, ho0x.1, ho0x.2, ho0y.1, ho0y.2, ho0z.1, ho0z.2,
      hs2Pos, by omega, hrpl.1, hrpl.2, hzCyPos, trivial, by omega, hdrad.1, hdrad.2, hpsSign⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      hapDenPos, by omega, ho0x.1, ho0x.2, ho0y.1, ho0y.2, ho0z.1, ho0z.2,
      hs2Pos, by omega, hrpl.1, hrpl.2, hzPlPos, by omega, by omega, hdrad.1, hdrad.2, hpsSign⟩

/-- Exact `i64` overflow safety for `vkFilletComputeDihedralCyl`. -/
public theorem vkFillet_dihedralCyl_in_i64 {inp : VkFilletDihedralCylInModel}
    (h : VkFilletDihedralCylInValid inp) :
    let o := vkFilletComputeDihedralCyl inp;
    1 ≤ o.rSq ∧ o.rSq ≤ 2 ^ 33 ∧
    0 < o.denom ∧ o.denom ≤ 3221225472 ∧
    -(2 ^ 51 : Int) ≤ o.c0x ∧ o.c0x ≤ 2 ^ 51 ∧
    -(2 ^ 51 : Int) ≤ o.c0y ∧ o.c0y ≤ 2 ^ 51 ∧
    -(2 ^ 51 : Int) ≤ o.c0z ∧ o.c0z ≤ 2 ^ 51 ∧
    -(32768 : Int) ≤ o.ax ∧ o.ax ≤ 32768 ∧
    -(32768 : Int) ≤ o.ay ∧ o.ay ≤ 32768 ∧
    -(32768 : Int) ≤ o.az ∧ o.az ≤ 32768 ∧
    -(2 ^ 59 : Int) ≤ o.l1x ∧ o.l1x ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ o.l1y ∧ o.l1y ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ o.l1z ∧ o.l1z ≤ 2 ^ 59 ∧
    1 ≤ o.l1Denom ∧ o.l1Denom ≤ 2 ^ 40 ∧
    -(2 ^ 59 : Int) ≤ o.l2x ∧ o.l2x ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ o.l2y ∧ o.l2y ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ o.l2z ∧ o.l2z ≤ 2 ^ 59 ∧
    1 ≤ o.l2Denom ∧ o.l2Denom ≤ 2 ^ 40 ∧
    -(2 ^ 26 : Int) ≤ o.g1Dot1 ∧ o.g1Dot1 ≤ 2 ^ 26 ∧
    -(2 ^ 26 : Int) ≤ o.g1Dot2 ∧ o.g1Dot2 ≤ 2 ^ 26 := by
  rcases h with ⟨hp0x, hp0y, hp0z, hq1, hq2, hr, hcvx, hDpos⟩
  rcases hq1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, h1s1, h1s2, hql, hqu, _⟩
  rcases hq2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, h2s1, h2s2, _, _, _⟩
  unfold vkFilletV2InCoord vkFilletV2CoordBound at hp0x hp0y hp0z
  unfold vkFilletNormBound at h1x1 h1x2 h1y1 h1y2 h1z1 h1z2 h1s2 h2x1 h2x2 h2y1 h2y2 h2z1 h2z2 h2s2
  unfold vkFilletV2QMax at hqu
  unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hr
  unfold vkFilletValidSign at hcvx
  dsimp only [vkFilletComputeDihedralCyl] at hDpos ⊢
  have h1x : -128 ≤ inp.n1x ∧ inp.n1x ≤ 128 := ⟨h1x1, h1x2⟩
  have h1y : -128 ≤ inp.n1y ∧ inp.n1y ≤ 128 := ⟨h1y1, h1y2⟩
  have h1z : -128 ≤ inp.n1z ∧ inp.n1z ≤ 128 := ⟨h1z1, h1z2⟩
  have h2x : -128 ≤ inp.n2x ∧ inp.n2x ≤ 128 := ⟨h2x1, h2x2⟩
  have h2y : -128 ≤ inp.n2y ∧ inp.n2y ≤ 128 := ⟨h2y1, h2y2⟩
  have h2z : -128 ≤ inp.n2z ∧ inp.n2z ≤ 128 := ⟨h2z1, h2z2⟩
  let ax := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let ay := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let az := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  have hax : -32768 ≤ ax ∧ ax ≤ 32768 := by
    have := vkf2_mul_abs_le h1y h2z; have := vkf2_mul_abs_le h1z h2y; omega
  have hay : -32768 ≤ ay ∧ ay ≤ 32768 := by
    have := vkf2_mul_abs_le h1z h2x; have := vkf2_mul_abs_le h1x h2z; omega
  have haz : -32768 ≤ az ∧ az ≤ 32768 := by
    have := vkf2_mul_abs_le h1x h2y; have := vkf2_mul_abs_le h1y h2x; omega
  let D := ax * ax + ay * ay + az * az
  have hD : 0 < D ∧ D ≤ 3221225472 := by
    have := vkf2_mul_abs_le hax hax; have := vkf2_mul_abs_le hay hay
    have := vkf2_mul_abs_le haz haz; dsimp only [D, ax, ay, az] at *; omega
  have hcvxB : -1 ≤ inp.convex ∧ inp.convex ≤ 1 := by rcases hcvx with h1 | h1 <;> omega
  have hncvxB : -1 ≤ -inp.convex ∧ -inp.convex ≤ 1 := by omega
  have hrSqPos := vkf2_mul_pos1 (vkf2_mul_pos1 hql hr.1) hr.1
  have hrSqU : inp.normQ * inp.radius * inp.radius ≤ 2 ^ 33 := by
    have p1 := vkf2_mul_abs_le (a := inp.normQ) (b := inp.radius) (A := 16) (B := 16384)
      ⟨by omega, hqu⟩ ⟨by omega, hr.2⟩
    have p2 := vkf2_mul_abs_le p1 (B := 16384) ⟨by omega, hr.2⟩; omega
  let e1 := -inp.convex * inp.normQ * inp.radius * inp.s1
  let e2 := -inp.convex * inp.normQ * inp.radius * inp.s2
  have he1 : -(2 ^ 26 : Int) ≤ e1 ∧ e1 ≤ 2 ^ 26 := by
    have a := vkf2_mul_abs_le hncvxB (B := 16) ⟨by omega, hqu⟩
    have b := vkf2_mul_abs_le a (B := 16384) ⟨by omega, hr.2⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h1s2⟩; omega
  have he2 : -(2 ^ 26 : Int) ≤ e2 ∧ e2 ≤ 2 ^ 26 := by
    have a := vkf2_mul_abs_le hncvxB (B := 16) ⟨by omega, hqu⟩
    have b := vkf2_mul_abs_le a (B := 16384) ⟨by omega, hr.2⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h2s2⟩; omega
  let ux := e1 * inp.n2x - e2 * inp.n1x
  let uy := e1 * inp.n2y - e2 * inp.n1y
  let uz := e1 * inp.n2z - e2 * inp.n1z
  have hux : -(2 ^ 34 : Int) ≤ ux ∧ ux ≤ 2 ^ 34 := by
    have := vkf2_mul_abs_le he1 h2x; have := vkf2_mul_abs_le he2 h1x; omega
  have huy : -(2 ^ 34 : Int) ≤ uy ∧ uy ≤ 2 ^ 34 := by
    have := vkf2_mul_abs_le he1 h2y; have := vkf2_mul_abs_le he2 h1y; omega
  have huz : -(2 ^ 34 : Int) ≤ uz ∧ uz ≤ 2 ^ 34 := by
    have := vkf2_mul_abs_le he1 h2z; have := vkf2_mul_abs_le he2 h1z; omega
  have hdp0x := vkf2_mul_abs_le (a := D) (A := 3221225472) ⟨by omega, hD.2⟩ hp0x
  have hdp0y := vkf2_mul_abs_le (a := D) (A := 3221225472) ⟨by omega, hD.2⟩ hp0y
  have hdp0z := vkf2_mul_abs_le (a := D) (A := 3221225472) ⟨by omega, hD.2⟩ hp0z
  let c0x := D * inp.p0x + (uy * az - uz * ay)
  let c0y := D * inp.p0y + (uz * ax - ux * az)
  let c0z := D * inp.p0z + (ux * ay - uy * ax)
  have hc0x : -(2 ^ 51 : Int) ≤ c0x ∧ c0x ≤ 2 ^ 51 := by
    have := vkf2_mul_abs_le huy haz; have := vkf2_mul_abs_le huz hay; omega
  have hc0y : -(2 ^ 51 : Int) ≤ c0y ∧ c0y ≤ 2 ^ 51 := by
    have := vkf2_mul_abs_le huz hax; have := vkf2_mul_abs_le hux haz; omega
  have hc0z : -(2 ^ 51 : Int) ≤ c0z ∧ c0z ≤ 2 ^ 51 := by
    have := vkf2_mul_abs_le hux hay; have := vkf2_mul_abs_le huy hax; omega
  let k1 := inp.convex * inp.radius * D
  have hk1 : -(2 ^ 46 : Int) ≤ k1 ∧ k1 ≤ 2 ^ 46 := by
    have a := vkf2_mul_abs_le hcvxB (B := 16384) ⟨by omega, hr.2⟩
    have b := vkf2_mul_abs_le a (B := 3221225472) ⟨by omega, hD.2⟩; omega
  have := vkf2_mul_abs_le (a := inp.s1) (A := 128) ⟨by omega, h1s2⟩ hc0x
  have := vkf2_mul_abs_le (a := inp.s1) (A := 128) ⟨by omega, h1s2⟩ hc0y
  have := vkf2_mul_abs_le (a := inp.s1) (A := 128) ⟨by omega, h1s2⟩ hc0z
  have := vkf2_mul_abs_le (a := inp.s2) (A := 128) ⟨by omega, h2s2⟩ hc0x
  have := vkf2_mul_abs_le (a := inp.s2) (A := 128) ⟨by omega, h2s2⟩ hc0y
  have := vkf2_mul_abs_le (a := inp.s2) (A := 128) ⟨by omega, h2s2⟩ hc0z
  have := vkf2_mul_abs_le hk1 h1x; have := vkf2_mul_abs_le hk1 h1y; have := vkf2_mul_abs_le hk1 h1z
  have := vkf2_mul_abs_le hk1 h2x; have := vkf2_mul_abs_le hk1 h2y; have := vkf2_mul_abs_le hk1 h2z
  have hd1Pos := vkf2_mul_pos1 (by omega : 1 ≤ D) h1s1
  have hd2Pos := vkf2_mul_pos1 (by omega : 1 ≤ D) h2s1
  have := vkf2_mul_abs_le (a := D) (b := inp.s1) (A := 3221225472) (B := 128)
    ⟨by omega, hD.2⟩ ⟨by omega, h1s2⟩
  have := vkf2_mul_abs_le (a := D) (b := inp.s2) (A := 3221225472) (B := 128)
    ⟨by omega, hD.2⟩ ⟨by omega, h2s2⟩
  dsimp only [ax, ay, az, D, e1, e2, ux, uy, uz, c0x, c0y, c0z, k1] at *
  omega

/-- Exact `i64` overflow safety for `vkFilletComputePlaneCylTorusV2`. -/
public theorem vkFillet_planeCylTorusV2_in_i64 {fr : VkFilletFrameModel}
    {inp : VkFilletPlaneCylTorusInModel} (h : VkFilletPlaneCylTorusValid fr inp) :
    let o := vkFilletComputePlaneCylTorusV2 fr inp;
    -(2 ^ 33 : Int) ≤ o.ctorXNum ∧ o.ctorXNum ≤ 2 ^ 33 ∧
    -(2 ^ 33 : Int) ≤ o.ctorYNum ∧ o.ctorYNum ≤ 2 ^ 33 ∧
    -(2 ^ 33 : Int) ≤ o.ctorZNum ∧ o.ctorZNum ≤ 2 ^ 33 ∧
    1 ≤ o.ctorDen ∧ o.ctorDen ≤ 16384 ∧
    -(2 ^ 32 : Int) ≤ o.o0XNum ∧ o.o0XNum ≤ 2 ^ 32 ∧
    -(2 ^ 32 : Int) ≤ o.o0YNum ∧ o.o0YNum ≤ 2 ^ 32 ∧
    -(2 ^ 32 : Int) ≤ o.o0ZNum ∧ o.o0ZNum ≤ 2 ^ 32 ∧
    1 ≤ o.rMin ∧ o.rMin < o.rMaj ∧ o.rMaj ≤ 32768 ∧
    -(16384 : Int) ≤ o.axialOff ∧ o.axialOff ≤ 16384 ∧
    (o.planeSgn = 1 ∨ o.planeSgn = -1) := by
  rcases h with ⟨hfr, hccx, hccy, hccz, hcpx, hcpy, hcpz, _, _, _, _, _, _,
    hrc, hr, hco, hcvx, hns, hrmU, _, _, _⟩
  rcases hfr with ⟨hsc1, hsc2, _, _, _, _, _, _, _, _, _, _, _, _, hwx1, hwx2, hwy1, hwy2,
    hwz1, hwz2, _⟩
  unfold vkFilletV2InCoord vkFilletV2CoordBound at hccx hccy hccz hcpx hcpy hcpz
  unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hrc hr
  unfold vkFilletNormBound at hwx1 hwx2 hwy1 hwy2 hwz1 hwz2
  unfold vkFilletValidSign at hco hcvx; unfold vkFilletV2RMajMax at hrmU
  dsimp only [vkFilletComputePlaneCylTorusV2]
  have hscI : -128 ≤ (fr.frameScale : Int) ∧ (fr.frameScale : Int) ≤ 128 := by omega
  have hs2 := vkf2_mul_abs_le hscI hscI
  have hs2Pos := vkf2_mul_pos1 (a := (fr.frameScale : Int)) (b := (fr.frameScale : Int))
    (by omega) (by omega)
  have hwx : -128 ≤ fr.wx ∧ fr.wx ≤ 128 := ⟨hwx1, hwx2⟩
  have hwy : -128 ≤ fr.wy ∧ fr.wy ≤ 128 := ⟨hwy1, hwy2⟩
  have hwz : -128 ≤ fr.wz ∧ fr.wz ≤ 128 := ⟨hwz1, hwz2⟩
  let dw := (inp.cpx - inp.ccx) * fr.wx + (inp.cpy - inp.ccy) * fr.wy + (inp.cpz - inp.ccz) * fr.wz
  have hdw : -(2 ^ 24 : Int) ≤ dw ∧ dw ≤ 2 ^ 24 := by
    have a := vkf2_mul_abs_le (a := inp.cpx - inp.ccx) (A := 32768) ⟨by omega, by omega⟩ hwx
    have b := vkf2_mul_abs_le (a := inp.cpy - inp.ccy) (A := 32768) ⟨by omega, by omega⟩ hwy
    have c := vkf2_mul_abs_le (a := inp.cpz - inp.ccz) (A := 32768) ⟨by omega, by omega⟩ hwz; omega
  let o0x := (fr.frameScale : Int) * (fr.frameScale : Int) * inp.ccx + dw * fr.wx
  let o0y := (fr.frameScale : Int) * (fr.frameScale : Int) * inp.ccy + dw * fr.wy
  let o0z := (fr.frameScale : Int) * (fr.frameScale : Int) * inp.ccz + dw * fr.wz
  have ho0x : -(2 ^ 32 : Int) ≤ o0x ∧ o0x ≤ 2 ^ 32 := by
    have := vkf2_mul_abs_le hs2 hccx; have := vkf2_mul_abs_le hdw hwx; omega
  have ho0y : -(2 ^ 32 : Int) ≤ o0y ∧ o0y ≤ 2 ^ 32 := by
    have := vkf2_mul_abs_le hs2 hccy; have := vkf2_mul_abs_le hdw hwy; omega
  have ho0z : -(2 ^ 32 : Int) ≤ o0z ∧ o0z ≤ 2 ^ 32 := by
    have := vkf2_mul_abs_le hs2 hccz; have := vkf2_mul_abs_le hdw hwz; omega
  let ps := vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz
  have hpsSign : ps = 1 ∨ ps = -1 := by unfold ps vkFilletPlaneSgnOfDot; split <;> simp
  let aoff := -inp.convex * ps * inp.radius
  have haoff : -(16384 : Int) ≤ aoff ∧ aoff ≤ 16384 := by
    dsimp only [aoff]; rcases hcvx with h1 | h1 <;> rcases hpsSign with h2 | h2 <;>
      rw [h1, h2] <;> omega
  have hctk := vkf2_mul_abs_le haoff hscI
  have := vkf2_mul_abs_le hctk hwx; have := vkf2_mul_abs_le hctk hwy
  have := vkf2_mul_abs_le hctk hwz
  dsimp only [dw, o0x, o0y, o0z, ps, aoff] at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    hs2Pos, by omega, ho0x.1, ho0x.2, ho0y.1, ho0y.2, ho0z.1, ho0z.2,
    hr.1, hns, hrmU, haoff.1, haoff.2, hpsSign⟩

/-- Exact `i64` overflow safety for `vkFilletComputeCornerSphereGeneral`. -/
public theorem vkFillet_cornerSphereGeneral_in_i64 {inp : VkFilletCornerSphereInModel}
    (h : VkFilletCornerSphereInValid inp) :
    let o := vkFilletComputeCornerSphereGeneral inp;
    1 ≤ o.rSq ∧ o.rSq ≤ 2 ^ 33 ∧
    0 < o.denom ∧ o.denom ≤ 12582912 ∧
    -(12582912 : Int) ≤ o.detRaw ∧ o.detRaw ≤ 12582912 ∧
    -(2 ^ 44 : Int) ≤ o.cx ∧ o.cx ≤ 2 ^ 44 ∧
    -(2 ^ 44 : Int) ≤ o.cy ∧ o.cy ≤ 2 ^ 44 ∧
    -(2 ^ 44 : Int) ≤ o.cz ∧ o.cz ≤ 2 ^ 44 ∧
    -(2 ^ 52 : Int) ≤ o.p1x ∧ o.p1x ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ o.p1y ∧ o.p1y ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ o.p1z ∧ o.p1z ≤ 2 ^ 52 ∧
    1 ≤ o.p1Denom ∧ o.p1Denom ≤ 2 ^ 32 ∧
    -(2 ^ 52 : Int) ≤ o.p2x ∧ o.p2x ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ o.p2y ∧ o.p2y ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ o.p2z ∧ o.p2z ≤ 2 ^ 52 ∧
    1 ≤ o.p2Denom ∧ o.p2Denom ≤ 2 ^ 32 ∧
    -(2 ^ 52 : Int) ≤ o.p3x ∧ o.p3x ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ o.p3y ∧ o.p3y ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ o.p3z ∧ o.p3z ≤ 2 ^ 52 ∧
    1 ≤ o.p3Denom ∧ o.p3Denom ≤ 2 ^ 32 := by
  rcases h with ⟨hp0x, hp0y, hp0z, hq1, hq2, hq3, hr, hcvx, hdetNe⟩
  rcases hq1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, h1s1, h1s2, hql, hqu, _⟩
  rcases hq2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, h2s1, h2s2, _, _, _⟩
  rcases hq3 with ⟨h3x1, h3x2, h3y1, h3y2, h3z1, h3z2, h3s1, h3s2, _, _, _⟩
  unfold vkFilletV2InCoord vkFilletV2CoordBound at hp0x hp0y hp0z
  unfold vkFilletNormBound at h1x1 h1x2 h1y1 h1y2 h1z1 h1z2 h1s2
  unfold vkFilletNormBound at h2x1 h2x2 h2y1 h2y2 h2z1 h2z2 h2s2
  unfold vkFilletNormBound at h3x1 h3x2 h3y1 h3y2 h3z1 h3z2 h3s2
  unfold vkFilletV2QMax at hqu
  unfold vkFilletV2ValidRadius vkFilletV2CoordBound at hr
  unfold vkFilletValidSign at hcvx; unfold vkFilletCornerSphereDet at hdetNe
  dsimp only [vkFilletComputeCornerSphereGeneral]
  have h1x : -128 ≤ inp.n1x ∧ inp.n1x ≤ 128 := ⟨h1x1, h1x2⟩
  have h1y : -128 ≤ inp.n1y ∧ inp.n1y ≤ 128 := ⟨h1y1, h1y2⟩
  have h1z : -128 ≤ inp.n1z ∧ inp.n1z ≤ 128 := ⟨h1z1, h1z2⟩
  have h2x : -128 ≤ inp.n2x ∧ inp.n2x ≤ 128 := ⟨h2x1, h2x2⟩
  have h2y : -128 ≤ inp.n2y ∧ inp.n2y ≤ 128 := ⟨h2y1, h2y2⟩
  have h2z : -128 ≤ inp.n2z ∧ inp.n2z ≤ 128 := ⟨h2z1, h2z2⟩
  have h3x : -128 ≤ inp.n3x ∧ inp.n3x ≤ 128 := ⟨h3x1, h3x2⟩
  have h3y : -128 ≤ inp.n3y ∧ inp.n3y ≤ 128 := ⟨h3y1, h3y2⟩
  have h3z : -128 ≤ inp.n3z ∧ inp.n3z ≤ 128 := ⟨h3z1, h3z2⟩
  let w1x := inp.n2y * inp.n3z - inp.n2z * inp.n3y
  let w1y := inp.n2z * inp.n3x - inp.n2x * inp.n3z
  let w1z := inp.n2x * inp.n3y - inp.n2y * inp.n3x
  let w2x := inp.n3y * inp.n1z - inp.n3z * inp.n1y
  let w2y := inp.n3z * inp.n1x - inp.n3x * inp.n1z
  let w2z := inp.n3x * inp.n1y - inp.n3y * inp.n1x
  let w3x := inp.n1y * inp.n2z - inp.n1z * inp.n2y
  let w3y := inp.n1z * inp.n2x - inp.n1x * inp.n2z
  let w3z := inp.n1x * inp.n2y - inp.n1y * inp.n2x
  have hw1x : -32768 ≤ w1x ∧ w1x ≤ 32768 := by
    have := vkf2_mul_abs_le h2y h3z; have := vkf2_mul_abs_le h2z h3y; omega
  have hw1y : -32768 ≤ w1y ∧ w1y ≤ 32768 := by
    have := vkf2_mul_abs_le h2z h3x; have := vkf2_mul_abs_le h2x h3z; omega
  have hw1z : -32768 ≤ w1z ∧ w1z ≤ 32768 := by
    have := vkf2_mul_abs_le h2x h3y; have := vkf2_mul_abs_le h2y h3x; omega
  have hw2x : -32768 ≤ w2x ∧ w2x ≤ 32768 := by
    have := vkf2_mul_abs_le h3y h1z; have := vkf2_mul_abs_le h3z h1y; omega
  have hw2y : -32768 ≤ w2y ∧ w2y ≤ 32768 := by
    have := vkf2_mul_abs_le h3z h1x; have := vkf2_mul_abs_le h3x h1z; omega
  have hw2z : -32768 ≤ w2z ∧ w2z ≤ 32768 := by
    have := vkf2_mul_abs_le h3x h1y; have := vkf2_mul_abs_le h3y h1x; omega
  have hw3x : -32768 ≤ w3x ∧ w3x ≤ 32768 := by
    have := vkf2_mul_abs_le h1y h2z; have := vkf2_mul_abs_le h1z h2y; omega
  have hw3y : -32768 ≤ w3y ∧ w3y ≤ 32768 := by
    have := vkf2_mul_abs_le h1z h2x; have := vkf2_mul_abs_le h1x h2z; omega
  have hw3z : -32768 ≤ w3z ∧ w3z ≤ 32768 := by
    have := vkf2_mul_abs_le h1x h2y; have := vkf2_mul_abs_le h1y h2x; omega
  let det := inp.n1x * w1x + inp.n1y * w1y + inp.n1z * w1z
  have hdetB : -(12582912 : Int) ≤ det ∧ det ≤ 12582912 := by
    have := vkf2_mul_abs_le h1x hw1x; have := vkf2_mul_abs_le h1y hw1y
    have := vkf2_mul_abs_le h1z hw1z; omega
  let denom := if det < 0 then -det else det
  have hdenB : 0 < denom ∧ denom ≤ 12582912 := by
    have hdetNe' : det ≠ 0 := hdetNe
    dsimp only [denom]; split <;> omega
  have hcvxB : -1 ≤ inp.convex ∧ inp.convex ≤ 1 := by rcases hcvx with h1 | h1 <;> omega
  have hncvxB : -1 ≤ -inp.convex ∧ -inp.convex ≤ 1 := by omega
  have hrSqPos := vkf2_mul_pos1 (vkf2_mul_pos1 hql hr.1) hr.1
  have hrSqU : inp.normQ * inp.radius * inp.radius ≤ 2 ^ 33 := by
    have p1 := vkf2_mul_abs_le (a := inp.normQ) (b := inp.radius) (A := 16) (B := 16384)
      ⟨by omega, hqu⟩ ⟨by omega, hr.2⟩
    have p2 := vkf2_mul_abs_le p1 (B := 16384) ⟨by omega, hr.2⟩; omega
  let e1 := -inp.convex * inp.normQ * inp.radius * inp.s1
  let e2 := -inp.convex * inp.normQ * inp.radius * inp.s2
  let e3 := -inp.convex * inp.normQ * inp.radius * inp.s3
  have he1 : -(2 ^ 26 : Int) ≤ e1 ∧ e1 ≤ 2 ^ 26 := by
    have a := vkf2_mul_abs_le hncvxB (B := 16) ⟨by omega, hqu⟩
    have b := vkf2_mul_abs_le a (B := 16384) ⟨by omega, hr.2⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h1s2⟩; omega
  have he2 : -(2 ^ 26 : Int) ≤ e2 ∧ e2 ≤ 2 ^ 26 := by
    have a := vkf2_mul_abs_le hncvxB (B := 16) ⟨by omega, hqu⟩
    have b := vkf2_mul_abs_le a (B := 16384) ⟨by omega, hr.2⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h2s2⟩; omega
  have he3 : -(2 ^ 26 : Int) ≤ e3 ∧ e3 ≤ 2 ^ 26 := by
    have a := vkf2_mul_abs_le hncvxB (B := 16) ⟨by omega, hqu⟩
    have b := vkf2_mul_abs_le a (B := 16384) ⟨by omega, hr.2⟩
    have c := vkf2_mul_abs_le b (B := 128) ⟨by omega, h3s2⟩; omega
  let ox := e1 * w1x + e2 * w2x + e3 * w3x
  let oy := e1 * w1y + e2 * w2y + e3 * w3y
  let oz := e1 * w1z + e2 * w2z + e3 * w3z
  have hox : -(2 ^ 43 : Int) ≤ ox ∧ ox ≤ 2 ^ 43 := by
    have := vkf2_mul_abs_le he1 hw1x; have := vkf2_mul_abs_le he2 hw2x
    have := vkf2_mul_abs_le he3 hw3x; omega
  have hoy : -(2 ^ 43 : Int) ≤ oy ∧ oy ≤ 2 ^ 43 := by
    have := vkf2_mul_abs_le he1 hw1y; have := vkf2_mul_abs_le he2 hw2y
    have := vkf2_mul_abs_le he3 hw3y; omega
  have hoz : -(2 ^ 43 : Int) ≤ oz ∧ oz ≤ 2 ^ 43 := by
    have := vkf2_mul_abs_le he1 hw1z; have := vkf2_mul_abs_le he2 hw2z
    have := vkf2_mul_abs_le he3 hw3z; omega
  have := vkf2_mul_abs_le (a := denom) (A := 12582912) ⟨by omega, hdenB.2⟩ hp0x
  have := vkf2_mul_abs_le (a := denom) (A := 12582912) ⟨by omega, hdenB.2⟩ hp0y
  have := vkf2_mul_abs_le (a := denom) (A := 12582912) ⟨by omega, hdenB.2⟩ hp0z
  let cx := if det < 0 then denom * inp.p0x - ox else denom * inp.p0x + ox
  let cy := if det < 0 then denom * inp.p0y - oy else denom * inp.p0y + oy
  let cz := if det < 0 then denom * inp.p0z - oz else denom * inp.p0z + oz
  have hcxB : -(2 ^ 44 : Int) ≤ cx ∧ cx ≤ 2 ^ 44 := by dsimp only [cx]; split <;> omega
  have hcyB : -(2 ^ 44 : Int) ≤ cy ∧ cy ≤ 2 ^ 44 := by dsimp only [cy]; split <;> omega
  have hczB : -(2 ^ 44 : Int) ≤ cz ∧ cz ≤ 2 ^ 44 := by dsimp only [cz]; split <;> omega
  let k := inp.convex * inp.radius * denom
  have hkB : -(2 ^ 39 : Int) ≤ k ∧ k ≤ 2 ^ 39 := by
    have a := vkf2_mul_abs_le hcvxB (B := 16384) ⟨by omega, hr.2⟩
    have b := vkf2_mul_abs_le a (B := 12582912) ⟨by omega, hdenB.2⟩; omega
  have := vkf2_mul_abs_le hkB h1x; have := vkf2_mul_abs_le hkB h1y; have := vkf2_mul_abs_le hkB h1z
  have := vkf2_mul_abs_le hkB h2x; have := vkf2_mul_abs_le hkB h2y; have := vkf2_mul_abs_le hkB h2z
  have := vkf2_mul_abs_le hkB h3x; have := vkf2_mul_abs_le hkB h3y; have := vkf2_mul_abs_le hkB h3z
  have := vkf2_mul_abs_le (a := inp.s1) (A := 128) ⟨by omega, h1s2⟩ hcxB
  have := vkf2_mul_abs_le (a := inp.s1) (A := 128) ⟨by omega, h1s2⟩ hcyB
  have := vkf2_mul_abs_le (a := inp.s1) (A := 128) ⟨by omega, h1s2⟩ hczB
  have := vkf2_mul_abs_le (a := inp.s2) (A := 128) ⟨by omega, h2s2⟩ hcxB
  have := vkf2_mul_abs_le (a := inp.s2) (A := 128) ⟨by omega, h2s2⟩ hcyB
  have := vkf2_mul_abs_le (a := inp.s2) (A := 128) ⟨by omega, h2s2⟩ hczB
  have := vkf2_mul_abs_le (a := inp.s3) (A := 128) ⟨by omega, h3s2⟩ hcxB
  have := vkf2_mul_abs_le (a := inp.s3) (A := 128) ⟨by omega, h3s2⟩ hcyB
  have := vkf2_mul_abs_le (a := inp.s3) (A := 128) ⟨by omega, h3s2⟩ hczB
  have hd1Pos := vkf2_mul_pos1 (by omega : 1 ≤ denom) h1s1
  have hd2Pos := vkf2_mul_pos1 (by omega : 1 ≤ denom) h2s1
  have hd3Pos := vkf2_mul_pos1 (by omega : 1 ≤ denom) h3s1
  have := vkf2_mul_abs_le (a := denom) (b := inp.s1) (A := 12582912) (B := 128)
    ⟨by omega, hdenB.2⟩ ⟨by omega, h1s2⟩
  have := vkf2_mul_abs_le (a := denom) (b := inp.s2) (A := 12582912) (B := 128)
    ⟨by omega, hdenB.2⟩ ⟨by omega, h2s2⟩
  have := vkf2_mul_abs_le (a := denom) (b := inp.s3) (A := 12582912) (B := 128)
    ⟨by omega, hdenB.2⟩ ⟨by omega, h3s2⟩
  dsimp only [w1x, w1y, w1z, w2x, w2y, w2z, w3x, w3y, w3z, det, denom, e1, e2, e3,
    ox, oy, oz, cx, cy, cz, k] at *
  omega

/-! ## 2. Crown Jewel 1: `vkfillet_chamfer_dihedral_exact` -/

private theorem vkf2_chamfer_alg
    {p0x p0y p0z n1x n1y n1z s1 n2x n2y n2z s2 q d1 d2 den cvx t : CReal}
    (h1sq : n1x * n1x + n1y * n1y + n1z * n1z = q * s1 * s1)
    (h2sq : n2x * n2x + n2y * n2y + n2z * n2z = q * s2 * s2)
    (hCvx : cvx * cvx = 1) (hDenNe : den ≠ 0)
    (hDNe : let ax := n1y * n2z - n1z * n2y; let ay := n1z * n2x - n1x * n2z
            let az := n1x * n2y - n1y * n2x; ax * ax + ay * ay + az * az ≠ 0) :
    let ax := n1y * n2z - n1z * n2y; let ay := n1z * n2x - n1x * n2z
    let az := n1x * n2y - n1y * n2x; let D := ax * ax + ay * ay + az * az
    let dot12 := n1x * n2x + n1y * n2y + n1z * n2z
    let v1x := q * s1 * s1 * n2x - dot12 * n1x
    let v1y := q * s1 * s1 * n2y - dot12 * n1y
    let v1z := q * s1 * s1 * n2z - dot12 * n1z
    let v2x := q * s2 * s2 * n1x - dot12 * n2x
    let v2y := q * s2 * s2 * n1y - dot12 * n2y
    let v2z := q * s2 * s2 * n1z - dot12 * n2z
    let qden := den * D
    let q1x := qden * p0x - cvx * d1 * q * s2 * v1x
    let q1y := qden * p0y - cvx * d1 * q * s2 * v1y
    let q1z := qden * p0z - cvx * d1 * q * s2 * v1z
    let q2x := qden * p0x - cvx * d2 * q * s1 * v2x
    let q2y := qden * p0y - cvx * d2 * q * s1 * v2y
    let q2z := qden * p0z - cvx * d2 * q * s1 * v2z
    let nbx := d2 * s1 * n2x + d1 * s2 * n1x
    let nby := d2 * s1 * n2y + d1 * s2 * n1y
    let nbz := d2 * s1 * n2z + d1 * s2 * n1z
    let clr := q * d1 * d2 * s1 * s2
    let db := den * (nbx * p0x + nby * p0y + nbz * p0z) - cvx * clr
    let l1x := 1 / qden * q1x + t * ax; let l1y := 1 / qden * q1y + t * ay
    let l1z := 1 / qden * q1z + t * az
    let l2x := 1 / qden * q2x + t * ax; let l2y := 1 / qden * q2y + t * ay
    let l2z := 1 / qden * q2z + t * az
    n1x * (l1x - p0x) + n1y * (l1y - p0y) + n1z * (l1z - p0z) = 0 ∧
    nbx * l1x + nby * l1y + nbz * l1z = db / den ∧
    (1 / qden * q1x - p0x) * ax + (1 / qden * q1y - p0y) * ay + (1 / qden * q1z - p0z) * az = 0 ∧
    n2x * (l1x - p0x) + n2y * (l1y - p0y) + n2z * (l1z - p0z) = (-cvx) * (d1 / den) * q * s2 ∧
    n2x * (l2x - p0x) + n2y * (l2y - p0y) + n2z * (l2z - p0z) = 0 ∧
    nbx * l2x + nby * l2y + nbz * l2z = db / den ∧
    (1 / qden * q2x - p0x) * ax + (1 / qden * q2y - p0y) * ay + (1 / qden * q2z - p0z) * az = 0 ∧
    n1x * (l2x - p0x) + n1y * (l2y - p0y) + n1z * (l2z - p0z) = (-cvx) * (d2 / den) * q * s1 ∧
    nbx * (1 / (qden + qden) * (q1x + q2x)) + nby * (1 / (qden + qden) * (q1y + q2y)) +
      nbz * (1 / (qden + qden) * (q1z + q2z)) = db / den ∧
    cvx * (nbx * p0x + nby * p0y + nbz * p0z - db / den) = clr / den := by
  intro ax ay az D dot12 v1x v1y v1z v2x v2y v2z qden q1x q1y q1z q2x q2y q2z
    nbx nby nbz clr db l1x l1y l1z l2x l2y l2z
  have hQNe : qden ≠ 0 := vkf2_mul_ne_zero hDenNe hDNe
  have h2Ne : (2 : CReal) ≠ 0 := fun h0 => ((vkf2_ofRat_lt_iff 0 2).mpr (by decide)).2 h0.symm
  have hCpNe : qden + qden ≠ 0 := by
    have : qden + qden = (2 : CReal) * qden := by grind
    rw [this]; exact vkf2_mul_ne_zero h2Ne hQNe
  have hQinv := vkf2_mul_one_div hQNe
  have hCpinv := vkf2_mul_one_div hCpNe
  have hD1M := vkf2_mul_div (b := d1) hDenNe
  have hD2M := vkf2_mul_div (b := d2) hDenNe
  have hDbM := vkf2_mul_div (b := db) hDenNe
  have hClrM := vkf2_mul_div (b := clr) hDenNe
  have hLagr : (q * s1 * s1) * (q * s2 * s2) - dot12 * dot12 = D := by
    dsimp only [dot12, D, ax, ay, az]; rw [← h1sq, ← h2sq]; grind
  have hn1v1 : n1x * v1x + n1y * v1y + n1z * v1z = 0 := by
    dsimp only [v1x, v1y, v1z, dot12]; rw [← h1sq]; grind
  have hn2v1 : n2x * v1x + n2y * v1y + n2z * v1z = D := by
    dsimp only [v1x, v1y, v1z]; rw [← hLagr]; dsimp only [dot12]; rw [← h2sq]; grind
  have hn2v2 : n2x * v2x + n2y * v2y + n2z * v2z = 0 := by
    dsimp only [v2x, v2y, v2z, dot12]; rw [← h2sq]; grind
  have hn1v2 : n1x * v2x + n1y * v2y + n1z * v2z = D := by
    dsimp only [v2x, v2y, v2z]; rw [← hLagr]; dsimp only [dot12]; rw [← h1sq]; grind
  have hn1a : n1x * ax + n1y * ay + n1z * az = 0 := by dsimp only [ax, ay, az]; grind
  have hn2a : n2x * ax + n2y * ay + n2z * az = 0 := by dsimp only [ax, ay, az]; grind
  have hql : ∀ (p0 kv : CReal), qden * (1 / qden * (qden * p0 - kv) - p0) = -kv := fun p0 kv => by
    calc qden * (1 / qden * (qden * p0 - kv) - p0)
        = (qden * (1 / qden)) * (qden * p0 - kv) - qden * p0 := by grind
      _ = -kv := by rw [hQinv]; grind
  have hqlt : ∀ (p0 kv a : CReal),
      qden * (1 / qden * (qden * p0 - kv) + t * a - p0) = -kv + qden * t * a := fun p0 kv a => by
    calc qden * (1 / qden * (qden * p0 - kv) + t * a - p0)
        = (qden * (1 / qden)) * (qden * p0 - kv) + qden * t * a - qden * p0 := by grind
      _ = -kv + qden * t * a := by rw [hQinv]; grind
  have hL1n1 : n1x * (l1x - p0x) + n1y * (l1y - p0y) + n1z * (l1z - p0z) = 0 :=
    vkf2_cancel hQNe (by
      calc qden * (n1x * (l1x - p0x) + n1y * (l1y - p0y) + n1z * (l1z - p0z) - 0)
          = n1x * (qden * (l1x - p0x)) + n1y * (qden * (l1y - p0y)) +
            n1z * (qden * (l1z - p0z)) := by grind
        _ = -(cvx * d1 * q * s2) * (n1x * v1x + n1y * v1y + n1z * v1z) +
            qden * t * (n1x * ax + n1y * ay + n1z * az) := by
              dsimp only [l1x, l1y, l1z, q1x, q1y, q1z]; rw [hqlt, hqlt, hqlt]; grind
        _ = 0 := by rw [hn1v1, hn1a]; grind)
  have hL1n2 : n2x * (l1x - p0x) + n2y * (l1y - p0y) + n2z * (l1z - p0z) =
      (-cvx) * (d1 / den) * q * s2 :=
    vkf2_cancel hQNe (by
      calc qden * (n2x * (l1x - p0x) + n2y * (l1y - p0y) + n2z * (l1z - p0z) -
              (-cvx) * (d1 / den) * q * s2)
          = n2x * (qden * (l1x - p0x)) + n2y * (qden * (l1y - p0y)) +
            n2z * (qden * (l1z - p0z)) + D * cvx * (den * (d1 / den)) * q * s2 := by
              dsimp only [qden]; grind
        _ = -(cvx * d1 * q * s2) * (n2x * v1x + n2y * v1y + n2z * v1z) +
            qden * t * (n2x * ax + n2y * ay + n2z * az) + D * cvx * d1 * q * s2 := by
              dsimp only [l1x, l1y, l1z, q1x, q1y, q1z]; rw [hqlt, hqlt, hqlt, hD1M]; grind
        _ = 0 := by rw [hn2v1, hn2a]; grind)
  have hL2n2 : n2x * (l2x - p0x) + n2y * (l2y - p0y) + n2z * (l2z - p0z) = 0 :=
    vkf2_cancel hQNe (by
      calc qden * (n2x * (l2x - p0x) + n2y * (l2y - p0y) + n2z * (l2z - p0z) - 0)
          = n2x * (qden * (l2x - p0x)) + n2y * (qden * (l2y - p0y)) +
            n2z * (qden * (l2z - p0z)) := by grind
        _ = -(cvx * d2 * q * s1) * (n2x * v2x + n2y * v2y + n2z * v2z) +
            qden * t * (n2x * ax + n2y * ay + n2z * az) := by
              dsimp only [l2x, l2y, l2z, q2x, q2y, q2z]; rw [hqlt, hqlt, hqlt]; grind
        _ = 0 := by rw [hn2v2, hn2a]; grind)
  have hL2n1 : n1x * (l2x - p0x) + n1y * (l2y - p0y) + n1z * (l2z - p0z) =
      (-cvx) * (d2 / den) * q * s1 :=
    vkf2_cancel hQNe (by
      calc qden * (n1x * (l2x - p0x) + n1y * (l2y - p0y) + n1z * (l2z - p0z) -
              (-cvx) * (d2 / den) * q * s1)
          = n1x * (qden * (l2x - p0x)) + n1y * (qden * (l2y - p0y)) +
            n1z * (qden * (l2z - p0z)) + D * cvx * (den * (d2 / den)) * q * s1 := by
              dsimp only [qden]; grind
        _ = -(cvx * d2 * q * s1) * (n1x * v2x + n1y * v2y + n1z * v2z) +
            qden * t * (n1x * ax + n1y * ay + n1z * az) + D * cvx * d2 * q * s1 := by
              dsimp only [l2x, l2y, l2z, q2x, q2y, q2z]; rw [hqlt, hqlt, hqlt, hD2M]; grind
        _ = 0 := by rw [hn1v2, hn1a]; grind)
  have hNbL1 : nbx * l1x + nby * l1y + nbz * l1z = db / den :=
    vkf2_cancel hDenNe (by
      have hsp : nbx * l1x + nby * l1y + nbz * l1z = (nbx * p0x + nby * p0y + nbz * p0z) +
          d2 * s1 * (n2x * (l1x - p0x) + n2y * (l1y - p0y) + n2z * (l1z - p0z)) +
          d1 * s2 * (n1x * (l1x - p0x) + n1y * (l1y - p0y) + n1z * (l1z - p0z)) := by
        dsimp only [nbx, nby, nbz]; grind
      rw [hsp, hL1n2, hL1n1]
      calc den * ((nbx * p0x + nby * p0y + nbz * p0z) +
              d2 * s1 * (-cvx * (d1 / den) * q * s2) + d1 * s2 * 0 - db / den)
          = den * (nbx * p0x + nby * p0y + nbz * p0z) -
            cvx * q * (den * (d1 / den)) * d2 * s1 * s2 - den * (db / den) := by grind
        _ = 0 := by rw [hD1M, hDbM]; dsimp only [db, clr]; grind)
  have hNbL2 : nbx * l2x + nby * l2y + nbz * l2z = db / den :=
    vkf2_cancel hDenNe (by
      have hsp : nbx * l2x + nby * l2y + nbz * l2z = (nbx * p0x + nby * p0y + nbz * p0z) +
          d2 * s1 * (n2x * (l2x - p0x) + n2y * (l2y - p0y) + n2z * (l2z - p0z)) +
          d1 * s2 * (n1x * (l2x - p0x) + n1y * (l2y - p0y) + n1z * (l2z - p0z)) := by
        dsimp only [nbx, nby, nbz]; grind
      rw [hsp, hL2n2, hL2n1]
      calc den * ((nbx * p0x + nby * p0y + nbz * p0z) +
              d2 * s1 * 0 + d1 * s2 * (-cvx * (d2 / den) * q * s1) - db / den)
          = den * (nbx * p0x + nby * p0y + nbz * p0z) -
            cvx * q * d1 * (den * (d2 / den)) * s1 * s2 - den * (db / den) := by grind
        _ = 0 := by rw [hD2M, hDbM]; dsimp only [db, clr]; grind)
  have hQ1a : (1 / qden * q1x - p0x) * ax + (1 / qden * q1y - p0y) * ay +
      (1 / qden * q1z - p0z) * az = 0 :=
    vkf2_cancel hQNe (by
      calc qden * ((1 / qden * q1x - p0x) * ax + (1 / qden * q1y - p0y) * ay +
              (1 / qden * q1z - p0z) * az - 0)
          = (qden * (1 / qden * q1x - p0x)) * ax + (qden * (1 / qden * q1y - p0y)) * ay +
            (qden * (1 / qden * q1z - p0z)) * az := by grind
        _ = -(cvx * d1 * q * s2) * ((q * s1 * s1) * (n2x * ax + n2y * ay + n2z * az) -
              dot12 * (n1x * ax + n1y * ay + n1z * az)) := by
              dsimp only [q1x, q1y, q1z]; rw [hql, hql, hql]; dsimp only [v1x, v1y, v1z]; grind
        _ = 0 := by rw [hn2a, hn1a]; grind)
  have hQ2a : (1 / qden * q2x - p0x) * ax + (1 / qden * q2y - p0y) * ay +
      (1 / qden * q2z - p0z) * az = 0 :=
    vkf2_cancel hQNe (by
      calc qden * ((1 / qden * q2x - p0x) * ax + (1 / qden * q2y - p0y) * ay +
              (1 / qden * q2z - p0z) * az - 0)
          = (qden * (1 / qden * q2x - p0x)) * ax + (qden * (1 / qden * q2y - p0y)) * ay +
            (qden * (1 / qden * q2z - p0z)) * az := by grind
        _ = -(cvx * d2 * q * s1) * ((q * s2 * s2) * (n1x * ax + n1y * ay + n1z * az) -
              dot12 * (n2x * ax + n2y * ay + n2z * az)) := by
              dsimp only [q2x, q2y, q2z]; rw [hql, hql, hql]; dsimp only [v2x, v2y, v2z]; grind
        _ = 0 := by rw [hn1a, hn2a]; grind)
  have hnbA : nbx * ax + nby * ay + nbz * az = 0 := by
    dsimp only [nbx, nby, nbz]
    calc (d2 * s1 * n2x + d1 * s2 * n1x) * ax + (d2 * s1 * n2y + d1 * s2 * n1y) * ay +
          (d2 * s1 * n2z + d1 * s2 * n1z) * az
        = d2 * s1 * (n2x * ax + n2y * ay + n2z * az) +
          d1 * s2 * (n1x * ax + n1y * ay + n1z * az) := by grind
      _ = 0 := by rw [hn2a, hn1a]; grind
  have hq1nb : nbx * q1x + nby * q1y + nbz * q1z = qden * (db / den) := by
    calc nbx * q1x + nby * q1y + nbz * q1z
        = (qden * (1 / qden)) * (nbx * q1x + nby * q1y + nbz * q1z) +
          qden * t * (nbx * ax + nby * ay + nbz * az) := by rw [hQinv, hnbA]; grind
      _ = qden * (nbx * l1x + nby * l1y + nbz * l1z) := by dsimp only [l1x, l1y, l1z]; grind
      _ = qden * (db / den) := by rw [hNbL1]
  have hq2nb : nbx * q2x + nby * q2y + nbz * q2z = qden * (db / den) := by
    calc nbx * q2x + nby * q2y + nbz * q2z
        = (qden * (1 / qden)) * (nbx * q2x + nby * q2y + nbz * q2z) +
          qden * t * (nbx * ax + nby * ay + nbz * az) := by rw [hQinv, hnbA]; grind
      _ = qden * (nbx * l2x + nby * l2y + nbz * l2z) := by dsimp only [l2x, l2y, l2z]; grind
      _ = qden * (db / den) := by rw [hNbL2]
  have hNbCp : nbx * (1 / (qden + qden) * (q1x + q2x)) +
      nby * (1 / (qden + qden) * (q1y + q2y)) +
      nbz * (1 / (qden + qden) * (q1z + q2z)) = db / den :=
    vkf2_cancel hCpNe (by
      calc (qden + qden) * (nbx * (1 / (qden + qden) * (q1x + q2x)) +
              nby * (1 / (qden + qden) * (q1y + q2y)) +
              nbz * (1 / (qden + qden) * (q1z + q2z)) - db / den)
          = ((qden + qden) * (1 / (qden + qden))) *
              ((nbx * q1x + nby * q1y + nbz * q1z) + (nbx * q2x + nby * q2y + nbz * q2z)) -
            (qden + qden) * (db / den) :=
              vkf2_mid_dist (qden + qden) (1 / (qden + qden)) (db / den)
                nbx nby nbz q1x q1y q1z q2x q2y q2z
        _ = 1 * (qden * (db / den) + qden * (db / den)) - (qden + qden) * (db / den) := by
              rw [hCpinv, hq1nb, hq2nb]
        _ = 0 := by rw [CReal.one_mul, CReal.add_mul, CReal.sub_self])
  have hClr : cvx * (nbx * p0x + nby * p0y + nbz * p0z - db / den) = clr / den :=
    vkf2_cancel hDenNe (by
      calc den * (cvx * (nbx * p0x + nby * p0y + nbz * p0z - db / den) - clr / den)
          = cvx * (den * (nbx * p0x + nby * p0y + nbz * p0z) - den * (db / den)) -
            den * (clr / den) := by grind
        _ = (cvx * cvx) * clr - clr := by rw [hDbM, hClrM]; dsimp only [db]; grind
        _ = 0 := by rw [hCvx]; grind)
  exact ⟨hL1n1, hNbL1, hQ1a, hL1n2, hL2n2, hNbL2, hQ2a, hL2n1, hNbCp, hClr⟩

/-- **V2 Crown Jewel 1 (`vkfillet_chamfer_dihedral_exact`)**:
For any valid general dihedral planar edge chamfer `VkFilletDihedralChamferInValid inp`,
let `out := vkFilletComputeDihedralChamfer inp`. For ANY parameter `t : CReal`:
1. `0 < out.crossSq` and `0 < out.clearanceNum`.
2. Both trim lines `L1(t), L2(t)` lie simultaneously on their host plane AND on the computed
   bevel plane in `CReal³`, at exact signed perpendicular distances `d1, d2` from the adjacent
   host plane, with anchor offsets orthogonal to edge axis `a`.
3. Bevel midpoint `C_pt` lies on the bevel plane, and original sharp edge `p0` has strict
   positive signed clearance `cvx * (n_bevel · p0 - d_bevel) = clearance_num / den > 0`. -/
public theorem vkfillet_chamfer_dihedral_exact {inp : VkFilletDihedralChamferInModel}
    (h : VkFilletDihedralChamferInValid inp) (t : CReal) :
    let o := vkFilletComputeDihedralChamfer inp
    let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
    let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
    let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
    let nb := vkFilletPt3OfInt o.nbx o.nby o.nbz
    let a  := vkFilletPt3OfInt o.ax o.ay o.az
    let L1 := vkFilletChamferTrim1LineReal o t
    let L2 := vkFilletChamferTrim2LineReal o t
    let Q1 := vkFilletRatPt3Real o.q1x o.q1y o.q1z o.qDen
    let Q2 := vkFilletRatPt3Real o.q2x o.q2y o.q2z o.qDen
    let Cp := vkFilletRatPt3Real o.cpx o.cpy o.cpz o.cpDen
    let dBevel := vkFilletRealOfInt o.dBevelNum / vkFilletRealOfInt o.dBevelDen
    let cvx := vkFilletRealOfInt inp.convex
    let d1 := vkFilletRealOfInt inp.d1Num / vkFilletRealOfInt inp.den
    let d2 := vkFilletRealOfInt inp.d2Num / vkFilletRealOfInt inp.den
    let q := vkFilletRealOfInt inp.normQ
    let s1 := vkFilletRealOfInt inp.s1
    let s2 := vkFilletRealOfInt inp.s2
    0 < o.crossSq ∧ 0 < o.clearanceNum ∧
    pt3Dot n1 (pt3Sub L1 p0) = 0 ∧
    pt3Dot nb L1 = dBevel ∧
    pt3Dot (pt3Sub Q1 p0) a = 0 ∧
    pt3Dot n2 (pt3Sub L1 p0) = (-cvx) * d1 * q * s2 ∧
    (pt3Dot n2 (pt3Sub L1 p0)) * (pt3Dot n2 (pt3Sub L1 p0)) = (q * d1 * d1) * pt3NormSq n2 ∧
    pt3Dot n2 (pt3Sub L2 p0) = 0 ∧
    pt3Dot nb L2 = dBevel ∧
    pt3Dot (pt3Sub Q2 p0) a = 0 ∧
    pt3Dot n1 (pt3Sub L2 p0) = (-cvx) * d2 * q * s1 ∧
    (pt3Dot n1 (pt3Sub L2 p0)) * (pt3Dot n1 (pt3Sub L2 p0)) = (q * d2 * d2) * pt3NormSq n1 ∧
    pt3Dot nb Cp = dBevel ∧
    cvx * (pt3Dot nb p0 - dBevel) =
      vkFilletRealOfInt o.clearanceNum / vkFilletRealOfInt o.dBevelDen ∧
    (0 : CReal) < cvx * (pt3Dot nb p0 - dBevel) := by
  have hBnd := vkFillet_chamferDihedral_in_i64 h
  rcases h with ⟨_, _, _, hq1, hq2, hd1, hd2, hden, hcvx, hDpos⟩
  rcases hq1 with ⟨_, _, _, _, _, _, _, _, _, _, h1sq⟩
  rcases hq2 with ⟨_, _, _, _, _, _, _, _, _, _, h2sq⟩
  unfold vkFilletV2ValidDist at hd1 hd2 hden; unfold vkFilletValidSign at hcvx
  have h1sqR : vkFilletRealOfInt inp.n1x * vkFilletRealOfInt inp.n1x +
      vkFilletRealOfInt inp.n1y * vkFilletRealOfInt inp.n1y +
      vkFilletRealOfInt inp.n1z * vkFilletRealOfInt inp.n1z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s1 * vkFilletRealOfInt inp.s1 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h1sq
  have h2sqR : vkFilletRealOfInt inp.n2x * vkFilletRealOfInt inp.n2x +
      vkFilletRealOfInt inp.n2y * vkFilletRealOfInt inp.n2y +
      vkFilletRealOfInt inp.n2z * vkFilletRealOfInt inp.n2z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s2 * vkFilletRealOfInt inp.s2 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h2sq
  have hCvxSq : vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.convex = 1 := by
    rcases hcvx with h1 | h1 <;> rw [h1] <;> simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hDenNe : vkFilletRealOfInt inp.den ≠ 0 := vkf2_real_ne_zero (by omega)
  have hDNe : vkFilletRealOfInt ((inp.n1y * inp.n2z - inp.n1z * inp.n2y) *
      (inp.n1y * inp.n2z - inp.n1z * inp.n2y) +
      (inp.n1z * inp.n2x - inp.n1x * inp.n2z) * (inp.n1z * inp.n2x - inp.n1x * inp.n2z) +
      (inp.n1x * inp.n2y - inp.n1y * inp.n2x) * (inp.n1x * inp.n2y - inp.n1y * inp.n2x)) ≠ 0 :=
    vkf2_real_ne_zero (by omega)
  have hClrPos : (0 : CReal) <
      vkFilletRealOfInt (vkFilletComputeDihedralChamfer inp).clearanceNum /
        vkFilletRealOfInt (vkFilletComputeDihedralChamfer inp).dBevelDen :=
    vkf2_div_pos (vkf2_real_pos hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (vkf2_real_pos (by omega))
  dsimp only [vkFilletComputeDihedralChamfer, vkFilletChamferTrim1LineReal,
    vkFilletChamferTrim2LineReal, vkFilletRatPt3Real, vkFilletPt3OfInt,
    pt3Add, pt3Sub, pt3Scale, pt3Dot, pt3NormSq] at hClrPos ⊢
  simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul] at hDNe hClrPos ⊢
  have hAlg := vkf2_chamfer_alg (p0x := vkFilletRealOfInt inp.p0x)
    (p0y := vkFilletRealOfInt inp.p0y) (p0z := vkFilletRealOfInt inp.p0z)
    (d1 := vkFilletRealOfInt inp.d1Num) (d2 := vkFilletRealOfInt inp.d2Num) (t := t)
    h1sqR h2sqR hCvxSq hDenNe hDNe
  rcases hAlg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨hBnd.2.2.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1, h2, h3, h4, ?_, h5, h6, h7, h8, ?_, h9, h10, ?_⟩
  · rw [h4, h2sqR]; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hClrPos hDNe hDenNe; grind
  · rw [h8, h1sqR]; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hClrPos hDNe hDenNe; grind
  · rw [h10]; exact hClrPos

/-! ## 3. Crown Jewel 2: `vkfillet_countersink_cone_exact` -/

private theorem vkf2_o0_frame_rel
    {sc ux uy uz vx vy vz wx wy wz ccx ccy ccz cpx cpy cpz : CReal}
    (hs : sc ≠ 0)
    (hww : wx * wx + wy * wy + wz * wz = sc * sc)
    (hwu : wx * ux + wy * uy + wz * uz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0) :
    let dw := (cpx - ccx) * wx + (cpy - ccy) * wy + (cpz - ccz) * wz
    let o0x := sc * sc * ccx + dw * wx
    let o0y := sc * sc * ccy + dw * wy
    let o0z := sc * sc * ccz + dw * wz
    (1 / (sc * sc) * o0x - ccx) * (1 / sc * ux) +
      (1 / (sc * sc) * o0y - ccy) * (1 / sc * uy) +
      (1 / (sc * sc) * o0z - ccz) * (1 / sc * uz) = 0 ∧
    (1 / (sc * sc) * o0x - ccx) * (1 / sc * vx) +
      (1 / (sc * sc) * o0y - ccy) * (1 / sc * vy) +
      (1 / (sc * sc) * o0z - ccz) * (1 / sc * vz) = 0 ∧
    (1 / (sc * sc) * o0x - cpx) * (1 / sc * wx) +
      (1 / (sc * sc) * o0y - cpy) * (1 / sc * wy) +
      (1 / (sc * sc) * o0z - cpz) * (1 / sc * wz) = 0 := by
  intro dw o0x o0y o0z
  have hs2Ne := vkf2_mul_ne_zero hs hs
  have hs3Ne := vkf2_mul_ne_zero hs2Ne hs
  have hsInv := vkf2_mul_one_div hs
  have hs2Inv := vkf2_mul_one_div hs2Ne
  have hsubC : ∀ c w : CReal, (sc * sc) * (1 / (sc * sc) * (sc * sc * c + dw * w) - c) =
      dw * w := fun c w => by
    calc (sc * sc) * (1 / (sc * sc) * (sc * sc * c + dw * w) - c)
        = ((sc * sc) * (1 / (sc * sc))) * (sc * sc * c + dw * w) - sc * sc * c := by grind
      _ = dw * w := by rw [hs2Inv]; grind
  refine ⟨vkf2_cancel hs3Ne ?_, vkf2_cancel hs3Ne ?_, vkf2_cancel hs3Ne ?_⟩
  · calc (sc * sc * sc) * ((1 / (sc * sc) * o0x - ccx) * (1 / sc * ux) +
            (1 / (sc * sc) * o0y - ccy) * (1 / sc * uy) +
            (1 / (sc * sc) * o0z - ccz) * (1 / sc * uz) - 0)
        = (sc * (1 / sc)) * ((sc * sc * (1 / (sc * sc) * o0x - ccx)) * ux +
            (sc * sc * (1 / (sc * sc) * o0y - ccy)) * uy +
            (sc * sc * (1 / (sc * sc) * o0z - ccz)) * uz) := by grind
      _ = 1 * (dw * (wx * ux + wy * uy + wz * uz)) := by
            rw [hsInv]; dsimp only [o0x, o0y, o0z]; rw [hsubC, hsubC, hsubC]; grind
      _ = 0 := by rw [hwu]; grind
  · calc (sc * sc * sc) * ((1 / (sc * sc) * o0x - ccx) * (1 / sc * vx) +
            (1 / (sc * sc) * o0y - ccy) * (1 / sc * vy) +
            (1 / (sc * sc) * o0z - ccz) * (1 / sc * vz) - 0)
        = (sc * (1 / sc)) * ((sc * sc * (1 / (sc * sc) * o0x - ccx)) * vx +
            (sc * sc * (1 / (sc * sc) * o0y - ccy)) * vy +
            (sc * sc * (1 / (sc * sc) * o0z - ccz)) * vz) := by grind
      _ = 1 * (dw * (vx * wx + vy * wy + vz * wz)) := by
            rw [hsInv]; dsimp only [o0x, o0y, o0z]; rw [hsubC, hsubC, hsubC]; grind
      _ = 0 := by rw [hvw]; grind
  · calc (sc * sc * sc) * ((1 / (sc * sc) * o0x - cpx) * (1 / sc * wx) +
            (1 / (sc * sc) * o0y - cpy) * (1 / sc * wy) +
            (1 / (sc * sc) * o0z - cpz) * (1 / sc * wz) - 0)
        = (sc * (1 / sc)) * ((((sc * sc) * (1 / (sc * sc))) * o0x - sc * sc * cpx) * wx +
            (((sc * sc) * (1 / (sc * sc))) * o0y - sc * sc * cpy) * wy +
            (((sc * sc) * (1 / (sc * sc))) * o0z - sc * sc * cpz) * wz) := by grind
      _ = 1 * (dw * (wx * wx + wy * wy + wz * wz) - sc * sc * dw) := by
            rw [hsInv, hs2Inv]; dsimp only [o0x, o0y, o0z, dw]; grind
      _ = 0 := by rw [hww]; grind

private theorem vkf2_w_shift_rel
    {sc ux uy uz vx vy vz wx wy wz o0x o0y o0z k den : CReal}
    (hs : sc ≠ 0) (hd : den ≠ 0)
    (hww : wx * wx + wy * wy + wz * wz = sc * sc)
    (hwu : wx * ux + wy * uy + wz * uz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0) :
    let apx := den * o0x + k * sc * wx
    let apy := den * o0y + k * sc * wy
    let apz := den * o0z + k * sc * wz
    (1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx) * (1 / sc * ux) +
      (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy) * (1 / sc * uy) +
      (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz) * (1 / sc * uz) = 0 ∧
    (1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx) * (1 / sc * vx) +
      (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy) * (1 / sc * vy) +
      (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz) * (1 / sc * vz) = 0 ∧
    (1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx) * (1 / sc * wx) +
      (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy) * (1 / sc * wy) +
      (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz) * (1 / sc * wz) = -(k / den) := by
  intro apx apy apz
  have hs2Ne := vkf2_mul_ne_zero hs hs
  have hs2dNe := vkf2_mul_ne_zero hs2Ne hd
  have hs3dNe := vkf2_mul_ne_zero hs2dNe hs
  have hsInv := vkf2_mul_one_div hs
  have hs2Inv := vkf2_mul_one_div hs2Ne
  have hs2dInv := vkf2_mul_one_div hs2dNe
  have hkd := vkf2_mul_div (b := k) hd
  have hdiff : ∀ o w : CReal,
      (sc * sc * den) * (1 / (sc * sc) * o - 1 / (sc * sc * den) * (den * o + k * sc * w)) =
        -(k * sc * w) := fun o w => by
    calc (sc * sc * den) * (1 / (sc * sc) * o - 1 / (sc * sc * den) * (den * o + k * sc * w))
        = den * ((sc * sc) * (1 / (sc * sc))) * o -
          ((sc * sc * den) * (1 / (sc * sc * den))) * (den * o + k * sc * w) := by grind
      _ = -(k * sc * w) := by rw [hs2Inv, hs2dInv]; grind
  refine ⟨vkf2_cancel hs3dNe ?_, vkf2_cancel hs3dNe ?_, vkf2_cancel hs3dNe ?_⟩
  · calc (sc * sc * den * sc) * ((1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx) * (1 / sc * ux) +
            (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy) * (1 / sc * uy) +
            (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz) * (1 / sc * uz) - 0)
        = (sc * (1 / sc)) *
            (((sc * sc * den) * (1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx)) * ux +
            ((sc * sc * den) * (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy)) * uy +
            ((sc * sc * den) * (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz)) * uz) := by grind
      _ = 1 * (-(k * sc) * (wx * ux + wy * uy + wz * uz)) := by
            rw [hsInv]; dsimp only [apx, apy, apz]; rw [hdiff, hdiff, hdiff]; grind
      _ = 0 := by rw [hwu]; grind
  · calc (sc * sc * den * sc) * ((1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx) * (1 / sc * vx) +
            (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy) * (1 / sc * vy) +
            (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz) * (1 / sc * vz) - 0)
        = (sc * (1 / sc)) *
            (((sc * sc * den) * (1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx)) * vx +
            ((sc * sc * den) * (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy)) * vy +
            ((sc * sc * den) * (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz)) * vz) := by grind
      _ = 1 * (-(k * sc) * (vx * wx + vy * wy + vz * wz)) := by
            rw [hsInv]; dsimp only [apx, apy, apz]; rw [hdiff, hdiff, hdiff]; grind
      _ = 0 := by rw [hvw]; grind
  · calc (sc * sc * den * sc) * ((1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx) * (1 / sc * wx) +
            (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy) * (1 / sc * wy) +
            (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz) * (1 / sc * wz) - -(k / den))
        = (sc * (1 / sc)) *
            (((sc * sc * den) * (1 / (sc * sc) * o0x - 1 / (sc * sc * den) * apx)) * wx +
            ((sc * sc * den) * (1 / (sc * sc) * o0y - 1 / (sc * sc * den) * apy)) * wy +
            ((sc * sc * den) * (1 / (sc * sc) * o0z - 1 / (sc * sc * den) * apz)) * wz) +
          sc * sc * sc * (den * (k / den)) := by grind
      _ = 1 * (-(k * sc) * (wx * wx + wy * wy + wz * wz)) + sc * sc * sc * k := by
            rw [hsInv, hkd]; dsimp only [apx, apy, apz]; rw [hdiff, hdiff, hdiff]; grind
      _ = 0 := by rw [hww]; grind

/-- **V2 Crown Jewel 2 (`vkfillet_countersink_cone_exact`)**:
For any valid circular-hole or outer-boss conical countersink `VkFilletCountersinkValid fr inp`
in ANY right-handed orthonormal 3D frame `fr`, let `out := vkFilletComputeCountersink fr inp`:
1. Strict positive frustum trim separated from the singular apex:
   `0 < z_lo < z_hi` and `z_hi - z_lo = d_ax`.
2. Every point `p : Pt3Real` on the **plane-trim circle** (`radius = R_plane`) satisfies BOTH
   `F_cone(p) = 0` AND host-plane incidence `(p - C_p) · W_p = 0` identically in `CReal³`!
3. Every point `p : Pt3Real` on the **cylinder-trim circle** (`radius = R_cyl`, offset `d_ax`)
   satisfies BOTH `F_cone(p) = 0` AND host-cylinder incidence
   `((p - C_c) · U_hat)² + ((p - C_c) · V_hat)² = R_cyl²` identically in `CReal³`! -/
public theorem vkfillet_countersink_cone_exact {fr : VkFilletFrameModel}
    {inp : VkFilletCountersinkInModel} (h : VkFilletCountersinkValid fr inp) :
    let o := vkFilletComputeCountersink fr inp
    let uH := vkFilletFrameUHatReal fr
    let vH := vkFilletFrameVHatReal fr
    let wP := vkFilletPt3OfInt inp.wpx inp.wpy inp.wpz
    let cP := vkFilletPt3OfInt inp.cpx inp.cpy inp.cpz
    let cC := vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz
    let zLo := vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen
    let zHi := vkFilletRealOfInt o.zHiNum / vkFilletRealOfInt o.zDen
    (0 : CReal) < zLo ∧ zLo < zHi ∧ zHi - zLo = vkFilletRealOfInt inp.dAx ∧
    (∀ p : Pt3Real, VkFilletCountersinkOnPlaneCircle fr o p →
      vkFilletCountersinkConePolyReal fr o p = 0 ∧
      pt3Dot (pt3Sub p cP) wP = 0) ∧
    (∀ p : Pt3Real, VkFilletCountersinkOnCylCircle fr o p →
      vkFilletCountersinkConePolyReal fr o p = 0 ∧
      (pt3Dot (pt3Sub p cC) uH) * (pt3Dot (pt3Sub p cC) uH) +
        (pt3Dot (pt3Sub p cC) vH) * (pt3Dot (pt3Sub p cC) vH) =
        vkFilletRealOfInt inp.rCyl * vkFilletRealOfInt inp.rCyl) := by
  have hBnd := vkFillet_countersink_in_i64 h
  rcases h with ⟨hfr, _, _, _, _, _, _, _, _, _, _, _, _, hrc, hco, hdax, hdrad, _, hrpl,
    hwpx, hwpy, hwpz⟩
  rcases hfr with ⟨hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hww, _, hvw, hwu, _⟩
  unfold vkFilletV2ValidRadius at hrc hdax hdrad hrpl; unfold vkFilletValidSign at hco
  have hsNe : vkFilletRealOfInt (fr.frameScale : Int) ≠ 0 := vkf2_real_ne_zero (by omega)
  have hdrNe : vkFilletRealOfInt inp.dRad ≠ 0 := vkf2_real_ne_zero (by omega)
  have hsInv := vkf2_mul_one_div hsNe
  have hcoSq : vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.cylOut = 1 := by
    rcases hco with h1 | h1 <;> rw [h1] <;> simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hpsSq : vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
      vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) = 1 := by
    rcases hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with h1 | h1 <;>
      dsimp only [vkFilletComputeCountersink] at h1 <;> rw [h1] <;>
      simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hzLoPos : (0 : CReal) <
      vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zLoNum /
        vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zDen :=
    vkf2_div_pos (vkf2_real_pos hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (vkf2_real_pos (by omega))
  have hzLt : vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zLoNum /
        vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zDen <
      vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zHiNum /
        vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zDen := by
    have hlt := (vkf2_real_lt_iff _ _).mpr hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    exact vkf2_mul_lt_right hlt
      ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := vkFilletRealOfInt inp.dRad)).mpr
        (vkf2_real_pos (by omega)))
  have hzDiff : vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zHiNum /
        vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zDen -
      vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zLoNum /
        vkFilletRealOfInt (vkFilletComputeCountersink fr inp).zDen =
      vkFilletRealOfInt inp.dAx := by
    dsimp only [vkFilletComputeCountersink]
    apply vkf2_cancel hdrNe
    rcases hco with hc1 | hc1
    · have hlt : ¬ inp.rCyl * inp.dAx < (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx := by
        rw [hc1]; have hpos : 0 < inp.dRad * inp.dAx := Int.mul_pos hdrad.1 hdax.1
        have : inp.rCyl * inp.dAx - (inp.rCyl - 1 * inp.dRad) * inp.dAx = inp.dRad * inp.dAx := by
          grind
        omega
      simp only [hlt, ↓reduceIte]
      rw [hc1, CReal.mul_sub, CReal.mul_sub, vkf2_mul_div hdrNe, vkf2_mul_div hdrNe]
      simp only [vkf2_real_sub, vkf2_real_mul, vkf2_real_one]; grind
    · have hlt : inp.rCyl * inp.dAx < (inp.rCyl - inp.cylOut * inp.dRad) * inp.dAx := by
        rw [hc1]; have hpos : 0 < inp.dRad * inp.dAx := Int.mul_pos hdrad.1 hdax.1
        have : (inp.rCyl - -1 * inp.dRad) * inp.dAx - inp.rCyl * inp.dAx = inp.dRad * inp.dAx := by
          grind
        omega
      simp only [hlt, ↓reduceIte]
      rw [hc1, CReal.mul_sub, CReal.mul_sub, vkf2_mul_div hdrNe, vkf2_mul_div hdrNe]
      simp only [vkf2_real_sub, vkf2_real_mul, vkf2_real_neg, vkf2_real_one]; grind
  have hwwR : vkFilletRealOfInt fr.wx * vkFilletRealOfInt fr.wx +
      vkFilletRealOfInt fr.wy * vkFilletRealOfInt fr.wy +
      vkFilletRealOfInt fr.wz * vkFilletRealOfInt fr.wz =
      vkFilletRealOfInt (fr.frameScale : Int) * vkFilletRealOfInt (fr.frameScale : Int) := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt hww
  have hwuR : vkFilletRealOfInt fr.wx * vkFilletRealOfInt fr.ux +
      vkFilletRealOfInt fr.wy * vkFilletRealOfInt fr.uy +
      vkFilletRealOfInt fr.wz * vkFilletRealOfInt fr.uz = 0 := by
    simpa only [vkf2_real_add, vkf2_real_mul, vkf2_real_zero] using congrArg vkFilletRealOfInt hwu
  have hvwR : vkFilletRealOfInt fr.vx * vkFilletRealOfInt fr.wx +
      vkFilletRealOfInt fr.vy * vkFilletRealOfInt fr.wy +
      vkFilletRealOfInt fr.vz * vkFilletRealOfInt fr.wz = 0 := by
    simpa only [vkf2_real_add, vkf2_real_mul, vkf2_real_zero] using congrArg vkFilletRealOfInt hvw
  have hO0Rel := vkf2_o0_frame_rel (ccx := vkFilletRealOfInt inp.ccx)
    (ccy := vkFilletRealOfInt inp.ccy) (ccz := vkFilletRealOfInt inp.ccz)
    (cpx := vkFilletRealOfInt inp.cpx) (cpy := vkFilletRealOfInt inp.cpy)
    (cpz := vkFilletRealOfInt inp.cpz) hsNe hwwR hwuR hvwR
  have hApRel := vkf2_w_shift_rel
    (o0x := vkFilletRealOfInt (vkFilletComputeCountersink fr inp).o0XNum)
    (o0y := vkFilletRealOfInt (vkFilletComputeCountersink fr inp).o0YNum)
    (o0z := vkFilletRealOfInt (vkFilletComputeCountersink fr inp).o0ZNum)
    (k := vkFilletRealOfInt inp.cylOut *
      vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
      vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) * vkFilletRealOfInt inp.dAx)
    (den := vkFilletRealOfInt inp.dRad) hsNe hdrNe hwwR hwuR hvwR
  have hApexShift :
      let o := vkFilletComputeCountersink fr inp
      let o0 := vkFilletRatPt3Real o.o0XNum o.o0YNum o.o0ZNum o.o0Den
      let ap := vkFilletRatPt3Real o.apexXNum o.apexYNum o.apexZNum o.apexDen
      let zAp := (vkFilletRealOfInt inp.cylOut *
        vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
        vkFilletRealOfInt o.rPlane * vkFilletRealOfInt inp.dAx) / vkFilletRealOfInt inp.dRad
      pt3Dot (pt3Sub o0 ap) (vkFilletFrameUHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 ap) (vkFilletFrameVHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 ap) (vkFilletFrameWHatReal fr) = -zAp := by
    have hAkEq :
        vkFilletRealOfInt inp.cylOut *
          vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
          vkFilletRealOfInt (fr.frameScale : Int) *
          (vkFilletRealOfInt inp.rCyl - vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.dRad) *
          vkFilletRealOfInt inp.dAx =
        (vkFilletRealOfInt inp.cylOut *
          vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
          (vkFilletRealOfInt inp.rCyl - vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.dRad) *
          vkFilletRealOfInt inp.dAx) * vkFilletRealOfInt (fr.frameScale : Int) := by
      clear hApRel hO0Rel hsInv hwwR hwuR hvwR hcoSq hpsSq; grind
    dsimp only [vkFilletComputeCountersink, vkFilletRatPt3Real, vkFilletFrameUHatReal,
      vkFilletFrameVHatReal, vkFilletFrameWHatReal, vkFilletPt3OfInt, pt3Sub, pt3Scale, pt3Dot]
    simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul]
    rw [hAkEq]
    dsimp only at hApRel
    simp only [vkFilletComputeCountersink, vkf2_real_add, vkf2_real_sub, vkf2_real_mul] at hApRel
    exact hApRel
  have hO0Dot :
      let o := vkFilletComputeCountersink fr inp
      let o0 := vkFilletRatPt3Real o.o0XNum o.o0YNum o.o0ZNum o.o0Den
      let cC := vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz
      let cP := vkFilletPt3OfInt inp.cpx inp.cpy inp.cpz
      pt3Dot (pt3Sub o0 cC) (vkFilletFrameUHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 cC) (vkFilletFrameVHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 cP) (vkFilletFrameWHatReal fr) = 0 := by
    dsimp only [vkFilletComputeCountersink, vkFilletRatPt3Real, vkFilletFrameUHatReal,
      vkFilletFrameVHatReal, vkFilletFrameWHatReal, vkFilletPt3OfInt, pt3Sub, pt3Scale, pt3Dot]
    simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul]
    exact hO0Rel
  have hDotSplit : ∀ (a b c d : Pt3Real),
      pt3Dot (pt3Sub a c) d = pt3Dot (pt3Sub a b) d + pt3Dot (pt3Sub b c) d := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
    dsimp only [pt3Sub, pt3Dot]; grind
  have hwpE : vkFilletPt3OfInt inp.wpx inp.wpy inp.wpz =
      pt3Scale (vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
        vkFilletRealOfInt (fr.frameScale : Int)) (vkFilletFrameWHatReal fr) := by
    apply vkf2_pt3_ext
    · dsimp only [vkFilletPt3OfInt, vkFilletFrameWHatReal, vkFilletRatPt3Real, pt3Scale]
      conv => lhs; rw [hwpx, vkf2_real_mul]
      exact vkf2_scale_inv_cancel hsInv
    · dsimp only [vkFilletPt3OfInt, vkFilletFrameWHatReal, vkFilletRatPt3Real, pt3Scale]
      conv => lhs; rw [hwpy, vkf2_real_mul]
      exact vkf2_scale_inv_cancel hsInv
    · dsimp only [vkFilletPt3OfInt, vkFilletFrameWHatReal, vkFilletRatPt3Real, pt3Scale]
      conv => lhs; rw [hwpz, vkf2_real_mul]
      exact vkf2_scale_inv_cancel hsInv
  have hZmul := vkf2_mul_div (b := vkFilletRealOfInt inp.cylOut *
    vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
    vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) * vkFilletRealOfInt inp.dAx) hdrNe
  refine ⟨hzLoPos, hzLt, hzDiff, ?_, ?_⟩
  · intro p ⟨hlz, hrho⟩
    dsimp only [vkFilletCountersinkConePolyReal]
    rw [hDotSplit p _ _ (vkFilletFrameUHatReal fr),
        hDotSplit p _ _ (vkFilletFrameVHatReal fr),
        hDotSplit p _ _ (vkFilletFrameWHatReal fr)]
    rw [hApexShift.1, hApexShift.2.1, hApexShift.2.2, hlz]
    refine ⟨?_, ?_⟩
    · dsimp only [vkFilletComputeCountersink] at hrho ⊢
      simp only [CReal.add_zero, CReal.zero_add]
      rw [hrho]
      let z := (vkFilletRealOfInt inp.cylOut *
        vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
        vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) * vkFilletRealOfInt inp.dAx) /
        vkFilletRealOfInt inp.dRad
      calc (vkFilletRealOfInt inp.dAx * vkFilletRealOfInt inp.dAx) *
            (vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) *
              vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad)) -
            (vkFilletRealOfInt inp.dRad * vkFilletRealOfInt inp.dRad) * (-z * -z)
          = (vkFilletRealOfInt inp.dAx * vkFilletRealOfInt inp.dAx) *
            (vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) *
              vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad)) -
            (vkFilletRealOfInt inp.dRad * z) * (vkFilletRealOfInt inp.dRad * z) := by
              generalize z = z0; clear hZmul hsInv hO0Rel hApRel hApexShift hO0Dot hwpE
                hwwR hwuR hvwR; grind
        _ = 0 := by rw [hZmul]; exact vkf2_cone_plane_zero hcoSq hpsSq
    · rw [hwpE]
      have hscDot : ∀ (k : CReal) (x y : Pt3Real),
          pt3Dot x (pt3Scale k y) = k * pt3Dot x y := fun k ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ => by
        dsimp only [pt3Dot, pt3Scale]; grind
      rw [hscDot, hDotSplit p (vkFilletRatPt3Real (vkFilletComputeCountersink fr inp).o0XNum
            (vkFilletComputeCountersink fr inp).o0YNum (vkFilletComputeCountersink fr inp).o0ZNum
            (vkFilletComputeCountersink fr inp).o0Den) _ (vkFilletFrameWHatReal fr),
          hlz, hO0Dot.2.2]; grind
  · intro p ⟨hlz, hrho⟩
    dsimp only [vkFilletCountersinkConePolyReal]
    rw [hDotSplit p _ _ (vkFilletFrameUHatReal fr),
        hDotSplit p _ _ (vkFilletFrameVHatReal fr),
        hDotSplit p _ _ (vkFilletFrameWHatReal fr)]
    rw [hApexShift.1, hApexShift.2.1, hApexShift.2.2, hlz]
    refine ⟨?_, ?_⟩
    · dsimp only [vkFilletComputeCountersink] at hrho ⊢
      simp only [CReal.add_zero]
      rw [hrho]
      let z := (vkFilletRealOfInt inp.cylOut *
        vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
        vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) * vkFilletRealOfInt inp.dAx) /
        vkFilletRealOfInt inp.dRad
      have hrplR : vkFilletRealOfInt (inp.rCyl - inp.cylOut * inp.dRad) =
          vkFilletRealOfInt inp.rCyl -
            vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.dRad := by
        rw [vkf2_real_sub, vkf2_real_mul]
      calc (vkFilletRealOfInt inp.dAx * vkFilletRealOfInt inp.dAx) *
            (vkFilletRealOfInt inp.rCyl * vkFilletRealOfInt inp.rCyl) -
            (vkFilletRealOfInt inp.dRad * vkFilletRealOfInt inp.dRad) *
            ((-(vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
              vkFilletRealOfInt inp.dAx) + -z) *
             (-(vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
              vkFilletRealOfInt inp.dAx) + -z))
          = (vkFilletRealOfInt inp.dAx * vkFilletRealOfInt inp.dAx) *
            (vkFilletRealOfInt inp.rCyl * vkFilletRealOfInt inp.rCyl) -
            (-(vkFilletRealOfInt inp.dRad *
                vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
                vkFilletRealOfInt inp.dAx) - vkFilletRealOfInt inp.dRad * z) *
            (-(vkFilletRealOfInt inp.dRad *
                vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
                vkFilletRealOfInt inp.dAx) - vkFilletRealOfInt inp.dRad * z) := by
              generalize z = z0; clear hZmul hsInv hO0Rel hApRel hApexShift hO0Dot hwpE
                hwwR hwuR hvwR; grind
        _ = 0 := by rw [hZmul, hrplR]; exact vkf2_cone_cyl_zero hcoSq hpsSq
    · rw [hDotSplit p (vkFilletRatPt3Real (vkFilletComputeCountersink fr inp).o0XNum
            (vkFilletComputeCountersink fr inp).o0YNum (vkFilletComputeCountersink fr inp).o0ZNum
            (vkFilletComputeCountersink fr inp).o0Den) _ (vkFilletFrameUHatReal fr),
          hDotSplit p (vkFilletRatPt3Real (vkFilletComputeCountersink fr inp).o0XNum
            (vkFilletComputeCountersink fr inp).o0YNum (vkFilletComputeCountersink fr inp).o0ZNum
            (vkFilletComputeCountersink fr inp).o0Den) _ (vkFilletFrameVHatReal fr),
          hO0Dot.1, hO0Dot.2.1]
      simp only [CReal.add_zero]; exact hrho

/-! ## 4. Crown Jewel 3: `vkfillet_dihedral_cyl_g1_tangent` -/

private theorem vkf2_qnorm_contact_diff {D s c0 r sgn n : CReal} (hD : D ≠ 0) (hs : s ≠ 0) :
    1 / (D * s) * (s * c0 + sgn * r * D * n) - 1 / D * c0 = sgn * r / s * n := by
  have hDs := vkf2_mul_ne_zero hD hs
  have hDsInv := vkf2_mul_one_div hDs
  have hDInv := vkf2_mul_one_div hD
  have hsInv := vkf2_mul_div (b := sgn * r) hs
  exact vkf2_cancel hDs (by
    calc (D * s) * (1 / (D * s) * (s * c0 + sgn * r * D * n) - 1 / D * c0 - sgn * r / s * n)
        = ((D * s) * (1 / (D * s))) * (s * c0 + sgn * r * D * n) -
          s * (D * (1 / D)) * c0 - D * (s * (sgn * r / s)) * n := by grind
      _ = 0 := by rw [hDsInv, hDInv, hsInv]; grind)

private theorem vkf2_qnorm_plane_contact {nx ny nz sd q r sgn p0x p0y p0z cx cy cz px py pz : CReal}
    (hsq : nx * nx + ny * ny + nz * nz = q * sd * sd) (hSgn : sgn * sgn = 1)
    (hs : sd ≠ 0)
    (hNc : nx * (cx - p0x) + ny * (cy - p0y) + nz * (cz - p0z) = (-sgn) * q * r * sd)
    (hpx : px - cx = (sgn * r / sd) * nx)
    (hpy : py - cy = (sgn * r / sd) * ny)
    (hpz : pz - cz = (sgn * r / sd) * nz) :
    (nx * (cx - p0x) + ny * (cy - p0y) + nz * (cz - p0z)) *
      (nx * (cx - p0x) + ny * (cy - p0y) + nz * (cz - p0z)) =
      (q * r * r) * (nx * nx + ny * ny + nz * nz) ∧
    nx * (px - p0x) + ny * (py - p0y) + nz * (pz - p0z) = 0 ∧
    (px - cx) * (px - cx) + (py - cy) * (py - cy) + (pz - cz) * (pz - cz) = q * r * r ∧
    (sgn * (px - cx), sgn * (py - cy), sgn * (pz - cz)) =
      (r / sd * nx, r / sd * ny, r / sd * nz) ∧
    (cx - px) * nx + (cy - py) * ny + (cz - pz) * nz = (-sgn) * q * r * sd := by
  have hsu := vkf2_mul_div (b := sgn * r) hs
  have hsr := vkf2_mul_div (b := r) hs
  have hs2 := vkf2_mul_ne_zero hs hs
  generalize sgn * r / sd = u at hpx hpy hpz hsu ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hNc, hsq]; clear hsu hsr hpx hpy hpz; grind
  · apply vkf2_cancel hs
    have hpx' : px - p0x = (cx - p0x) + u * nx := by clear hsu hsr hpy hpz hNc hsq; grind
    have hpy' : py - p0y = (cy - p0y) + u * ny := by clear hsu hsr hpx hpz hNc hsq; grind
    have hpz' : pz - p0z = (cz - p0z) + u * nz := by clear hsu hsr hpx hpy hNc hsq; grind
    rw [hpx', hpy', hpz']
    calc sd * (nx * (cx - p0x + u * nx) + ny * (cy - p0y + u * ny) +
            nz * (cz - p0z + u * nz) - 0)
        = sd * (nx * (cx - p0x) + ny * (cy - p0y) + nz * (cz - p0z)) +
          (sd * u) * (nx * nx + ny * ny + nz * nz) := by clear hsu hsr hpx hpy hpz hNc hsq; grind
      _ = 0 := by rw [hNc, hsu, hsq]; clear hsr hpx hpy hpz; grind
  · apply vkf2_cancel hs2
    rw [hpx, hpy, hpz]
    calc (sd * sd) * ((u * nx) * (u * nx) + (u * ny) * (u * ny) + (u * nz) * (u * nz) - q * r * r)
        = (sd * u) * (sd * u) * (nx * nx + ny * ny + nz * nz) - (sd * sd) * (q * r * r) := by
            clear hsu hsr hpx hpy hpz hNc hsq; grind
      _ = 0 := by rw [hsu, hsq]; clear hsr hpx hpy hpz hNc; grind
  · generalize r / sd = w at hsr ⊢
    have hcomp : ∀ v : CReal, sgn * (u * v) = w * v := fun v =>
      vkf2_cancel hs (by
        calc sd * (sgn * (u * v) - w * v)
            = sgn * (sd * u) * v - (sd * w) * v := by clear hsu hsr hpx hpy hpz hNc hsq; grind
          _ = 0 := by rw [hsu, hsr]; clear hpx hpy hpz hNc hsq; grind)
    apply vkf2_pt3_ext <;> dsimp only
    · rw [hpx]; exact hcomp nx
    · rw [hpy]; exact hcomp ny
    · rw [hpz]; exact hcomp nz
  · apply vkf2_cancel hs
    have hx' : cx - px = -(u * nx) := by clear hsu hsr hpy hpz hNc hsq; grind
    have hy' : cy - py = -(u * ny) := by clear hsu hsr hpx hpz hNc hsq; grind
    have hz' : cz - pz = -(u * nz) := by clear hsu hsr hpx hpy hNc hsq; grind
    rw [hx', hy', hz']
    calc sd * (-(u * nx) * nx + -(u * ny) * ny + -(u * nz) * nz - (-sgn) * q * r * sd)
        = -(sd * u) * (nx * nx + ny * ny + nz * nz) + sgn * q * r * (sd * sd) := by
            clear hsu hsr hpx hpy hpz hNc hsq; grind
      _ = 0 := by rw [hsu, hsq]; clear hsr hpx hpy hpz hNc; grind

/-- **V2 Crown Jewel 3 (`vkfillet_dihedral_cyl_g1_tangent`)**:
For any valid general dihedral rolling-ball cylinder fillet `VkFilletDihedralCylInValid inp`
(supporting BOTH general Pythagorean angles `q = 1` AND exact 60°/120° `q = 2` AND tetrahedral
`q = 3`!) and ANY spine parameter `t : CReal`:
1. Spine `C(t)` lies at exact squared Euclidean distance `r_sq = q * r²` from BOTH planes.
2. Both trim lines `L1(t), L2(t)` lie on their respective host planes AND on the cylinder.
3. Exact `G^1` outward normal match along both trim lines with strict positive scale `r / s_i > 0`
   and exact dot certificates `(C(t) - L_i(t)) · n_i = g1_dot_i`. -/
public theorem vkfillet_dihedral_cyl_g1_tangent {inp : VkFilletDihedralCylInModel}
    (h : VkFilletDihedralCylInValid inp) (t : CReal) :
    let o := vkFilletComputeDihedralCyl inp
    let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
    let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
    let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
    let a  := vkFilletPt3OfInt o.ax o.ay o.az
    let C  := vkFilletDihedralCylSpineReal o t
    let L1 := vkFilletDihedralCylL1Real o t
    let L2 := vkFilletDihedralCylL2Real o t
    let rSq := vkFilletRealOfInt o.rSq
    let cvx := vkFilletRealOfInt inp.convex
    let r := vkFilletRealOfInt inp.radius
    let s1 := vkFilletRealOfInt inp.s1
    let s2 := vkFilletRealOfInt inp.s2
    (pt3Dot n1 (pt3Sub C p0)) * (pt3Dot n1 (pt3Sub C p0)) = rSq * pt3NormSq n1 ∧
    (pt3Dot n2 (pt3Sub C p0)) * (pt3Dot n2 (pt3Sub C p0)) = rSq * pt3NormSq n2 ∧
    pt3Dot n1 (pt3Sub L1 p0) = 0 ∧ pt3Dot n2 (pt3Sub L2 p0) = 0 ∧
    pt3Dot (pt3Sub L1 C) a = 0 ∧ pt3Dot (pt3Sub L2 C) a = 0 ∧
    distSq L1 C = rSq ∧ distSq L2 C = rSq ∧
    (0 : CReal) < r / s1 ∧ (0 : CReal) < r / s2 ∧
    pt3Scale cvx (pt3Sub L1 C) = pt3Scale (r / s1) n1 ∧
    pt3Scale cvx (pt3Sub L2 C) = pt3Scale (r / s2) n2 ∧
    pt3Dot (pt3Sub C L1) n1 = vkFilletRealOfInt o.g1Dot1 ∧
    pt3Dot (pt3Sub C L2) n2 = vkFilletRealOfInt o.g1Dot2 := by
  rcases h with ⟨_, _, _, hq1, hq2, hr, hcvx, hDpos⟩
  rcases hq1 with ⟨_, _, _, _, _, _, h1s1, _, _, _, h1sq⟩
  rcases hq2 with ⟨_, _, _, _, _, _, h2s1, _, _, _, h2sq⟩
  unfold vkFilletV2ValidRadius at hr; unfold vkFilletValidSign at hcvx
  have h1sqR : vkFilletRealOfInt inp.n1x * vkFilletRealOfInt inp.n1x +
      vkFilletRealOfInt inp.n1y * vkFilletRealOfInt inp.n1y +
      vkFilletRealOfInt inp.n1z * vkFilletRealOfInt inp.n1z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s1 * vkFilletRealOfInt inp.s1 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h1sq
  have h2sqR : vkFilletRealOfInt inp.n2x * vkFilletRealOfInt inp.n2x +
      vkFilletRealOfInt inp.n2y * vkFilletRealOfInt inp.n2y +
      vkFilletRealOfInt inp.n2z * vkFilletRealOfInt inp.n2z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s2 * vkFilletRealOfInt inp.s2 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h2sq
  have hCvxSq : vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.convex = 1 := by
    rcases hcvx with h1 | h1 <;> rw [h1] <;> simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hs1Ne : vkFilletRealOfInt inp.s1 ≠ 0 := vkf2_real_ne_zero (by omega)
  have hs2Ne : vkFilletRealOfInt inp.s2 ≠ 0 := vkf2_real_ne_zero (by omega)
  have hDNe : vkFilletRealOfInt ((inp.n1y * inp.n2z - inp.n1z * inp.n2y) *
      (inp.n1y * inp.n2z - inp.n1z * inp.n2y) +
      (inp.n1z * inp.n2x - inp.n1x * inp.n2z) * (inp.n1z * inp.n2x - inp.n1x * inp.n2z) +
      (inp.n1x * inp.n2y - inp.n1y * inp.n2x) * (inp.n1x * inp.n2y - inp.n1y * inp.n2x)) ≠ 0 :=
    vkf2_real_ne_zero (by omega)
  have hrs1Pos : (0 : CReal) < vkFilletRealOfInt inp.radius / vkFilletRealOfInt inp.s1 :=
    vkf2_div_pos (vkf2_real_pos hr.1) (vkf2_real_pos h1s1)
  have hrs2Pos : (0 : CReal) < vkFilletRealOfInt inp.radius / vkFilletRealOfInt inp.s2 :=
    vkf2_div_pos (vkf2_real_pos hr.1) (vkf2_real_pos h2s1)
  dsimp only [vkFilletComputeDihedralCyl, vkFilletDihedralCylSpineReal,
    vkFilletDihedralCylL1Real, vkFilletDihedralCylL2Real, vkFilletRatPt3Real,
    vkFilletPt3OfInt, pt3Add, pt3Sub, pt3Scale, pt3Dot, pt3NormSq, distSq]
  simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul, vkf2_real_neg] at hDNe ⊢
  let n1x := vkFilletRealOfInt inp.n1x; let n1y := vkFilletRealOfInt inp.n1y
  let n1z := vkFilletRealOfInt inp.n1z; let s1 := vkFilletRealOfInt inp.s1
  let n2x := vkFilletRealOfInt inp.n2x; let n2y := vkFilletRealOfInt inp.n2y
  let n2z := vkFilletRealOfInt inp.n2z; let s2 := vkFilletRealOfInt inp.s2
  let p0x := vkFilletRealOfInt inp.p0x; let p0y := vkFilletRealOfInt inp.p0y
  let p0z := vkFilletRealOfInt inp.p0z
  let q := vkFilletRealOfInt inp.normQ; let r := vkFilletRealOfInt inp.radius
  let cvx := vkFilletRealOfInt inp.convex
  let ax := n1y * n2z - n1z * n2y; let ay := n1z * n2x - n1x * n2z
  let az := n1x * n2y - n1y * n2x; let D := ax * ax + ay * ay + az * az
  let e1 := (-cvx) * q * r * s1; let e2 := (-cvx) * q * r * s2
  let ux := e1 * n2x - e2 * n1x; let uy := e1 * n2y - e2 * n1y; let uz := e1 * n2z - e2 * n1z
  let c0x := D * p0x + (uy * az - uz * ay)
  let c0y := D * p0y + (uz * ax - ux * az)
  let c0z := D * p0z + (ux * ay - uy * ax)
  have hDinv := vkf2_mul_one_div hDNe
  have hN1off : n1x * (uy * az - uz * ay) + n1y * (uz * ax - ux * az) +
      n1z * (ux * ay - uy * ax) = e1 * D := by dsimp only [ux, uy, uz, D, ax, ay, az]; grind
  have hN2off : n2x * (uy * az - uz * ay) + n2y * (uz * ax - ux * az) +
      n2z * (ux * ay - uy * ax) = e2 * D := by dsimp only [ux, uy, uz, D, ax, ay, az]; grind
  have hN1a : n1x * ax + n1y * ay + n1z * az = 0 := by dsimp only [ax, ay, az]; grind
  have hN2a : n2x * ax + n2y * ay + n2z * az = 0 := by dsimp only [ax, ay, az]; grind
  have hDc : ∀ p off a : CReal,
      D * (1 / D * (D * p + off) + t * a - p) = off + D * t * a := fun p off a => by
    calc D * (1 / D * (D * p + off) + t * a - p)
        = (D * (1 / D)) * (D * p + off) + D * t * a - D * p := by grind
      _ = off + D * t * a := by rw [hDinv]; grind
  have hN1C : n1x * (1 / D * c0x + t * ax - p0x) +
      n1y * (1 / D * c0y + t * ay - p0y) + n1z * (1 / D * c0z + t * az - p0z) = e1 :=
    vkf2_cancel hDNe (by
      calc D * (n1x * (1 / D * c0x + t * ax - p0x) + n1y * (1 / D * c0y + t * ay - p0y) +
              n1z * (1 / D * c0z + t * az - p0z) - e1)
          = n1x * (D * (1 / D * c0x + t * ax - p0x)) + n1y * (D * (1 / D * c0y + t * ay - p0y)) +
            n1z * (D * (1 / D * c0z + t * az - p0z)) - e1 * D := by grind
        _ = (n1x * (uy * az - uz * ay) + n1y * (uz * ax - ux * az) + n1z * (ux * ay - uy * ax)) +
            D * t * (n1x * ax + n1y * ay + n1z * az) - e1 * D := by
              dsimp only [c0x, c0y, c0z]; rw [hDc, hDc, hDc]; grind
        _ = 0 := by rw [hN1off, hN1a]; grind)
  have hN2C : n2x * (1 / D * c0x + t * ax - p0x) +
      n2y * (1 / D * c0y + t * ay - p0y) + n2z * (1 / D * c0z + t * az - p0z) = e2 :=
    vkf2_cancel hDNe (by
      calc D * (n2x * (1 / D * c0x + t * ax - p0x) + n2y * (1 / D * c0y + t * ay - p0y) +
              n2z * (1 / D * c0z + t * az - p0z) - e2)
          = n2x * (D * (1 / D * c0x + t * ax - p0x)) + n2y * (D * (1 / D * c0y + t * ay - p0y)) +
            n2z * (D * (1 / D * c0z + t * az - p0z)) - e2 * D := by grind
        _ = (n2x * (uy * az - uz * ay) + n2y * (uz * ax - ux * az) + n2z * (ux * ay - uy * ax)) +
            D * t * (n2x * ax + n2y * ay + n2z * az) - e2 * D := by
              dsimp only [c0x, c0y, c0z]; rw [hDc, hDc, hDc]; grind
        _ = 0 := by rw [hN2off, hN2a]; grind)
  have hShift : ∀ (a b c : CReal), (a + c) - (b + c) = a - b := fun a b c => by grind
  have hd1x : 1 / (D * s1) * (s1 * c0x + cvx * r * D * n1x) + t * ax -
      (1 / D * c0x + t * ax) = cvx * r / s1 * n1x := by
    rw [hShift]; exact vkf2_qnorm_contact_diff hDNe hs1Ne
  have hd1y : 1 / (D * s1) * (s1 * c0y + cvx * r * D * n1y) + t * ay -
      (1 / D * c0y + t * ay) = cvx * r / s1 * n1y := by
    rw [hShift]; exact vkf2_qnorm_contact_diff hDNe hs1Ne
  have hd1z : 1 / (D * s1) * (s1 * c0z + cvx * r * D * n1z) + t * az -
      (1 / D * c0z + t * az) = cvx * r / s1 * n1z := by
    rw [hShift]; exact vkf2_qnorm_contact_diff hDNe hs1Ne
  have hd2x : 1 / (D * s2) * (s2 * c0x + cvx * r * D * n2x) + t * ax -
      (1 / D * c0x + t * ax) = cvx * r / s2 * n2x := by
    rw [hShift]; exact vkf2_qnorm_contact_diff hDNe hs2Ne
  have hd2y : 1 / (D * s2) * (s2 * c0y + cvx * r * D * n2y) + t * ay -
      (1 / D * c0y + t * ay) = cvx * r / s2 * n2y := by
    rw [hShift]; exact vkf2_qnorm_contact_diff hDNe hs2Ne
  have hd2z : 1 / (D * s2) * (s2 * c0z + cvx * r * D * n2z) + t * az -
      (1 / D * c0z + t * az) = cvx * r / s2 * n2z := by
    rw [hShift]; exact vkf2_qnorm_contact_diff hDNe hs2Ne
  have hC1 := vkf2_qnorm_plane_contact h1sqR hCvxSq hs1Ne hN1C hd1x hd1y hd1z
  have hC2 := vkf2_qnorm_plane_contact h2sqR hCvxSq hs2Ne hN2C hd2x hd2y hd2z
  have hDotScale : ∀ (k a1 a2 a3 b1 b2 b3 : CReal),
      k * a1 * b1 + k * a2 * b2 + k * a3 * b3 = k * (a1 * b1 + a2 * b2 + a3 * b3) :=
    fun k a1 a2 a3 b1 b2 b3 => by
      rw [CReal.mul_add, CReal.mul_add, CReal.mul_assoc, CReal.mul_assoc, CReal.mul_assoc]
  refine ⟨hC1.1, hC2.1, hC1.2.1, hC2.2.1, ?_, ?_, hC1.2.2.1, hC2.2.2.1,
    hrs1Pos, hrs2Pos, hC1.2.2.2.1, hC2.2.2.2.1, hC1.2.2.2.2, hC2.2.2.2.2⟩
  · rw [hd1x, hd1y, hd1z, hDotScale, hN1a, CReal.mul_zero]
  · rw [hd2x, hd2y, hd2z, hDotScale, hN2a, CReal.mul_zero]

/-! ## 5. Crown Jewel 4: `vkfillet_plane_cyl_torus_g1_tangent` -/

/-- **V2 Crown Jewel 4 (`vkfillet_plane_cyl_torus_g1_tangent`)**:
For any valid arbitrary-frame circular-edge plane–cylinder toroidal rolling-ball fillet
`VkFilletPlaneCylTorusValid fr inp`, let `out := vkFilletComputePlaneCylTorusV2 fr inp`:
1. Strictly non-spindle (`0 < r_min < R_maj`).
2. Every point `p` on the **plane tangency ring** satisfies `F_torus(p) = 0`, host-plane
   incidence `(p - C_p) · W_p = 0`, and exact `G^1` normal match:
   `cvx • ∇F_torus(p) = (8 r R²) • (planeSgn • W_hat)` with `8 r R² > 0`.
3. Every point `p` on the **cylinder tangency ring** satisfies `F_torus(p) = 0`, host-cylinder
   incidence `((p - C_c) · U_hat)² + ((p - C_c) · V_hat)² = R_cyl²`, and exact `G^1` normal match:
   `cvx • ∇F_torus(p) = (8 r R) • (cylOut • radVec)` with `8 r R > 0`. -/
private theorem vkf2_torus_ring1_poly {lx ly R r cvx ps : CReal}
    {uH vH wH : Pt3Real} (hrho : lx * lx + ly * ly = R * R)
    (hcvx : cvx * cvx = 1) (hps : ps * ps = 1) :
    let lz := cvx * ps * r
    let S := (lx * lx + ly * ly) + lz * lz + R * R - r * r
    S * S - (4 : CReal) * (R * R) * (lx * lx + ly * ly) = 0 ∧
    pt3Scale cvx (pt3Add (pt3Add (pt3Scale ((4 : CReal) * (S - (2 : CReal) * (R * R)) * lx) uH)
      (pt3Scale ((4 : CReal) * (S - (2 : CReal) * (R * R)) * ly) vH))
      (pt3Scale ((4 : CReal) * lz * S) wH)) =
      pt3Scale ((8 : CReal) * r * (R * R)) (pt3Scale ps wH) := by
  rcases uH with ⟨u1, u2, u3⟩; rcases vH with ⟨v1, v2, v3⟩; rcases wH with ⟨w1, w2, w3⟩
  dsimp only [pt3Add, pt3Scale]
  refine ⟨by rw [hrho]; grind, vkf2_pt3_ext ?_ ?_ ?_⟩ <;> dsimp only <;> rw [hrho] <;> grind

private theorem vkf2_torus_ring2_poly {lx ly R r rCyl cvx co : CReal}
    {uH vH wH : Pt3Real} (hrho : lx * lx + ly * ly = rCyl * rCyl)
    (hrc : rCyl = R + cvx * co * r) (hcvx : cvx * cvx = 1) (hco : co * co = 1) :
    let lz : CReal := 0
    let S := (lx * lx + ly * ly) + lz * lz + R * R - r * r
    S * S - (4 : CReal) * (R * R) * (lx * lx + ly * ly) = 0 ∧
    pt3Scale cvx (pt3Add (pt3Add (pt3Scale ((4 : CReal) * (S - (2 : CReal) * (R * R)) * lx) uH)
      (pt3Scale ((4 : CReal) * (S - (2 : CReal) * (R * R)) * ly) vH))
      (pt3Scale ((4 : CReal) * lz * S) wH)) =
      pt3Scale ((8 : CReal) * r * R) (pt3Scale co (pt3Add (pt3Scale lx uH) (pt3Scale ly vH))) := by
  rcases uH with ⟨u1, u2, u3⟩; rcases vH with ⟨v1, v2, v3⟩; rcases wH with ⟨w1, w2, w3⟩
  dsimp only [pt3Add, pt3Scale]
  refine ⟨by rw [hrho, hrc]; grind, vkf2_pt3_ext ?_ ?_ ?_⟩ <;> dsimp only <;>
    rw [hrho, hrc] <;> grind

public theorem vkfillet_plane_cyl_torus_g1_tangent {fr : VkFilletFrameModel}
    {inp : VkFilletPlaneCylTorusInModel} (h : VkFilletPlaneCylTorusValid fr inp) :
    let o := vkFilletComputePlaneCylTorusV2 fr inp
    let uH := vkFilletFrameUHatReal fr
    let vH := vkFilletFrameVHatReal fr
    let wH := vkFilletFrameWHatReal fr
    let wP := vkFilletPt3OfInt inp.wpx inp.wpy inp.wpz
    let cP := vkFilletPt3OfInt inp.cpx inp.cpy inp.cpz
    let cC := vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz
    let ctor := vkFilletRatPt3Real o.ctorXNum o.ctorYNum o.ctorZNum o.ctorDen
    let R := vkFilletRealOfInt o.rMaj
    let r := vkFilletRealOfInt o.rMin
    let cvx := vkFilletRealOfInt inp.convex
    (0 : CReal) < r ∧ r < R ∧
    (∀ p : Pt3Real, VkFilletTorusV2OnPlaneRing fr o p →
      vkFilletTorusV2PolyReal fr o p = 0 ∧
      pt3Dot (pt3Sub p cP) wP = 0 ∧
      (0 : CReal) < (8 : CReal) * r * (R * R) ∧
      pt3Scale cvx (vkFilletTorusV2GradReal fr o p) =
        pt3Scale ((8 : CReal) * r * (R * R))
          (pt3Scale (vkFilletRealOfInt o.planeSgn) wH)) ∧
    (∀ p : Pt3Real, VkFilletTorusV2OnCylRing fr o p →
      vkFilletTorusV2PolyReal fr o p = 0 ∧
      (pt3Dot (pt3Sub p cC) uH) * (pt3Dot (pt3Sub p cC) uH) +
        (pt3Dot (pt3Sub p cC) vH) * (pt3Dot (pt3Sub p cC) vH) =
        vkFilletRealOfInt inp.rCyl * vkFilletRealOfInt inp.rCyl ∧
      (0 : CReal) < (8 : CReal) * r * R ∧
      pt3Scale cvx (vkFilletTorusV2GradReal fr o p) =
        pt3Scale ((8 : CReal) * r * R)
          (pt3Scale (vkFilletRealOfInt o.cylOut)
            (pt3Add (pt3Scale (pt3Dot (pt3Sub p ctor) uH) uH)
              (pt3Scale (pt3Dot (pt3Sub p ctor) vH) vH)))) := by
  have hBnd := vkFillet_planeCylTorusV2_in_i64 h
  rcases h with ⟨hfr, _, _, _, _, _, _, _, _, _, _, _, _, hrc, hr, hco, hcvx, hns, _,
    hwpx, hwpy, hwpz⟩
  rcases hfr with ⟨hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hww, _, hvw, hwu, _⟩
  unfold vkFilletV2ValidRadius at hrc hr; unfold vkFilletValidSign at hco hcvx
  have hsNe : vkFilletRealOfInt (fr.frameScale : Int) ≠ 0 := vkf2_real_ne_zero (by omega)
  have hsInv := vkf2_mul_one_div hsNe
  have hrPos : (0 : CReal) < vkFilletRealOfInt inp.radius := vkf2_real_pos hr.1
  have hltR : vkFilletRealOfInt inp.radius <
      vkFilletRealOfInt (inp.rCyl - inp.convex * inp.cylOut * inp.radius) :=
    (vkf2_real_lt_iff _ _).mpr hns
  have hRPos : (0 : CReal) < vkFilletRealOfInt (inp.rCyl - inp.convex * inp.cylOut * inp.radius) :=
    by grind
  have h8 : (0 : CReal) < (8 : CReal) := (vkf2_ofRat_lt_iff 0 8).mpr (by decide)
  have h8rR : (0 : CReal) < (8 : CReal) * vkFilletRealOfInt inp.radius *
      vkFilletRealOfInt (inp.rCyl - inp.convex * inp.cylOut * inp.radius) :=
    vkf2_mul_pos (vkf2_mul_pos h8 hrPos) hRPos
  have h8rR2 : (0 : CReal) < (8 : CReal) * vkFilletRealOfInt inp.radius *
      (vkFilletRealOfInt (inp.rCyl - inp.convex * inp.cylOut * inp.radius) *
        vkFilletRealOfInt (inp.rCyl - inp.convex * inp.cylOut * inp.radius)) := by
    have := vkf2_mul_pos h8rR hRPos; grind
  have hCvxSq : vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.convex = 1 := by
    rcases hcvx with h1 | h1 <;> rw [h1] <;> simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hCoSq : vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.cylOut = 1 := by
    rcases hco with h1 | h1 <;> rw [h1] <;> simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hPsSq : vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
      vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) = 1 := by
    rcases hBnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with h1 | h1 <;>
      dsimp only [vkFilletComputePlaneCylTorusV2] at h1 <;> rw [h1] <;>
      simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hwwR : vkFilletRealOfInt fr.wx * vkFilletRealOfInt fr.wx +
      vkFilletRealOfInt fr.wy * vkFilletRealOfInt fr.wy +
      vkFilletRealOfInt fr.wz * vkFilletRealOfInt fr.wz =
      vkFilletRealOfInt (fr.frameScale : Int) * vkFilletRealOfInt (fr.frameScale : Int) := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt hww
  have hwuR : vkFilletRealOfInt fr.wx * vkFilletRealOfInt fr.ux +
      vkFilletRealOfInt fr.wy * vkFilletRealOfInt fr.uy +
      vkFilletRealOfInt fr.wz * vkFilletRealOfInt fr.uz = 0 := by
    simpa only [vkf2_real_add, vkf2_real_mul, vkf2_real_zero] using congrArg vkFilletRealOfInt hwu
  have hvwR : vkFilletRealOfInt fr.vx * vkFilletRealOfInt fr.wx +
      vkFilletRealOfInt fr.vy * vkFilletRealOfInt fr.wy +
      vkFilletRealOfInt fr.vz * vkFilletRealOfInt fr.wz = 0 := by
    simpa only [vkf2_real_add, vkf2_real_mul, vkf2_real_zero] using congrArg vkFilletRealOfInt hvw
  have hO0Rel := vkf2_o0_frame_rel (ccx := vkFilletRealOfInt inp.ccx)
    (ccy := vkFilletRealOfInt inp.ccy) (ccz := vkFilletRealOfInt inp.ccz)
    (cpx := vkFilletRealOfInt inp.cpx) (cpy := vkFilletRealOfInt inp.cpy)
    (cpz := vkFilletRealOfInt inp.cpz) hsNe hwwR hwuR hvwR
  have hShift1 := vkf2_w_shift_rel
    (o0x := vkFilletRealOfInt (vkFilletComputePlaneCylTorusV2 fr inp).o0XNum)
    (o0y := vkFilletRealOfInt (vkFilletComputePlaneCylTorusV2 fr inp).o0YNum)
    (o0z := vkFilletRealOfInt (vkFilletComputePlaneCylTorusV2 fr inp).o0ZNum)
    (k := (-vkFilletRealOfInt inp.convex) *
      vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
      vkFilletRealOfInt inp.radius)
    (den := 1) hsNe CReal.one_ne_zero hwwR hwuR hvwR
  have hTorShift :
      let o := vkFilletComputePlaneCylTorusV2 fr inp
      let o0 := vkFilletRatPt3Real o.o0XNum o.o0YNum o.o0ZNum o.ctorDen
      let ct := vkFilletRatPt3Real o.ctorXNum o.ctorYNum o.ctorZNum o.ctorDen
      pt3Dot (pt3Sub o0 ct) (vkFilletFrameUHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 ct) (vkFilletFrameVHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 ct) (vkFilletFrameWHatReal fr) =
        vkFilletRealOfInt inp.convex *
          vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
          vkFilletRealOfInt inp.radius := by
    dsimp only [vkFilletComputePlaneCylTorusV2, vkFilletRatPt3Real, vkFilletFrameUHatReal,
      vkFilletFrameVHatReal, vkFilletFrameWHatReal, vkFilletPt3OfInt, pt3Sub, pt3Scale, pt3Dot]
    simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul, vkf2_real_neg]
    simp only [vkFilletComputePlaneCylTorusV2, vkf2_real_add, vkf2_real_sub, vkf2_real_mul,
      CReal.one_mul, CReal.mul_one, vkf2_div_one] at hShift1
    refine ⟨hShift1.1, hShift1.2.1, ?_⟩
    rw [hShift1.2.2]; clear hShift1 hO0Rel hsInv hwwR hwuR hvwR; grind
  have hDotSplit : ∀ (a b c d : Pt3Real),
      pt3Dot (pt3Sub a c) d = pt3Dot (pt3Sub a b) d + pt3Dot (pt3Sub b c) d := by
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
    dsimp only [pt3Sub, pt3Dot]; grind
  have hO0Dot :
      let o := vkFilletComputePlaneCylTorusV2 fr inp
      let o0 := vkFilletRatPt3Real o.o0XNum o.o0YNum o.o0ZNum o.ctorDen
      let cC := vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz
      let cP := vkFilletPt3OfInt inp.cpx inp.cpy inp.cpz
      pt3Dot (pt3Sub o0 cC) (vkFilletFrameUHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 cC) (vkFilletFrameVHatReal fr) = 0 ∧
      pt3Dot (pt3Sub o0 cP) (vkFilletFrameWHatReal fr) = 0 := by
    dsimp only [vkFilletComputePlaneCylTorusV2, vkFilletRatPt3Real, vkFilletFrameUHatReal,
      vkFilletFrameVHatReal, vkFilletFrameWHatReal, vkFilletPt3OfInt, pt3Sub, pt3Scale, pt3Dot]
    simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul]
    exact hO0Rel
  have hwpE : vkFilletPt3OfInt inp.wpx inp.wpy inp.wpz =
      pt3Scale (vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
        vkFilletRealOfInt (fr.frameScale : Int)) (vkFilletFrameWHatReal fr) := by
    apply vkf2_pt3_ext
    · dsimp only [vkFilletPt3OfInt, vkFilletFrameWHatReal, vkFilletRatPt3Real, pt3Scale]
      conv => lhs; rw [hwpx, vkf2_real_mul]
      exact vkf2_scale_inv_cancel hsInv
    · dsimp only [vkFilletPt3OfInt, vkFilletFrameWHatReal, vkFilletRatPt3Real, pt3Scale]
      conv => lhs; rw [hwpy, vkf2_real_mul]
      exact vkf2_scale_inv_cancel hsInv
    · dsimp only [vkFilletPt3OfInt, vkFilletFrameWHatReal, vkFilletRatPt3Real, pt3Scale]
      conv => lhs; rw [hwpz, vkf2_real_mul]
      exact vkf2_scale_inv_cancel hsInv
  refine ⟨hrPos, hltR, ?_, ?_⟩
  · intro p ⟨hlz, hrho⟩
    have hpx : pt3Dot (pt3Sub p (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)) (vkFilletFrameUHatReal fr) =
        pt3Dot (pt3Sub p (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).o0XNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0YNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0ZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)) (vkFilletFrameUHatReal fr) := by
      rw [hDotSplit p _ _ (vkFilletFrameUHatReal fr), hTorShift.1, CReal.add_zero]
    have hpy : pt3Dot (pt3Sub p (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)) (vkFilletFrameVHatReal fr) =
        pt3Dot (pt3Sub p (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).o0XNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0YNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0ZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)) (vkFilletFrameVHatReal fr) := by
      rw [hDotSplit p _ _ (vkFilletFrameVHatReal fr), hTorShift.2.1, CReal.add_zero]
    have hpz : pt3Dot (pt3Sub p (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)) (vkFilletFrameWHatReal fr) =
        vkFilletRealOfInt inp.convex *
          vkFilletRealOfInt (vkFilletPlaneSgnOfDot fr inp.wpx inp.wpy inp.wpz) *
          vkFilletRealOfInt inp.radius := by
      rw [hDotSplit p _ _ (vkFilletFrameWHatReal fr), hlz, hTorShift.2.2, CReal.zero_add]
    have hT1 := vkf2_torus_ring1_poly (r := vkFilletRealOfInt inp.radius)
      (uH := vkFilletFrameUHatReal fr) (vH := vkFilletFrameVHatReal fr)
      (wH := vkFilletFrameWHatReal fr) hrho hCvxSq hPsSq
    refine ⟨?_, ?_, h8rR2, ?_⟩
    · dsimp only [vkFilletTorusV2PolyReal]; rw [hpx, hpy, hpz]; exact hT1.1
    · rw [hwpE]
      have hscDot : ∀ (k : CReal) (x y : Pt3Real),
          pt3Dot x (pt3Scale k y) = k * pt3Dot x y := fun k ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ => by
        dsimp only [pt3Dot, pt3Scale]; grind
      rw [hscDot, hDotSplit p (vkFilletRatPt3Real
            (vkFilletComputePlaneCylTorusV2 fr inp).o0XNum
            (vkFilletComputePlaneCylTorusV2 fr inp).o0YNum
            (vkFilletComputePlaneCylTorusV2 fr inp).o0ZNum
            (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen) _ (vkFilletFrameWHatReal fr),
          hlz, hO0Dot.2.2, CReal.add_zero, CReal.mul_zero]
    · dsimp only [vkFilletTorusV2GradReal]; rw [hpx, hpy, hpz]; exact hT1.2
  · intro p ⟨hlz, hrho⟩
    have hRcyl : vkFilletRealOfInt inp.rCyl =
        vkFilletRealOfInt (inp.rCyl - inp.convex * inp.cylOut * inp.radius) +
          vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.cylOut *
            vkFilletRealOfInt inp.radius := by
      simp only [vkf2_real_sub, vkf2_real_mul]; grind
    have hCtC_u : pt3Dot (pt3Sub (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)
          (vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz)) (vkFilletFrameUHatReal fr) = 0 := by
      have hsub := hDotSplit (vkFilletRatPt3Real (vkFilletComputePlaneCylTorusV2 fr inp).o0XNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0YNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0ZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)
        (vkFilletRatPt3Real (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)
        (vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz) (vkFilletFrameUHatReal fr)
      rw [hO0Dot.1, hTorShift.1, CReal.zero_add] at hsub; exact hsub.symm
    have hCtC_v : pt3Dot (pt3Sub (vkFilletRatPt3Real
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)
          (vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz)) (vkFilletFrameVHatReal fr) = 0 := by
      have hsub := hDotSplit (vkFilletRatPt3Real (vkFilletComputePlaneCylTorusV2 fr inp).o0XNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0YNum
          (vkFilletComputePlaneCylTorusV2 fr inp).o0ZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)
        (vkFilletRatPt3Real (vkFilletComputePlaneCylTorusV2 fr inp).ctorXNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorYNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorZNum
          (vkFilletComputePlaneCylTorusV2 fr inp).ctorDen)
        (vkFilletPt3OfInt inp.ccx inp.ccy inp.ccz) (vkFilletFrameVHatReal fr)
      rw [hO0Dot.2.1, hTorShift.2.1, CReal.zero_add] at hsub; exact hsub.symm
    have hT2 := vkf2_torus_ring2_poly
      (uH := vkFilletFrameUHatReal fr) (vH := vkFilletFrameVHatReal fr)
      (wH := vkFilletFrameWHatReal fr) hrho hRcyl hCvxSq hCoSq
    refine ⟨?_, ?_, h8rR, ?_⟩
    · dsimp only [vkFilletTorusV2PolyReal]; rw [hlz]; exact hT2.1
    · rw [hDotSplit p _ _ (vkFilletFrameUHatReal fr),
          hDotSplit p _ _ (vkFilletFrameVHatReal fr), hCtC_u, hCtC_v]
      simp only [CReal.add_zero]; exact hrho
    · dsimp only [vkFilletTorusV2GradReal]; rw [hlz]; exact hT2.2

/-! ## 6. Crown Jewel 5: `vkfillet_corner_sphere_g1_tangent` -/

private theorem vkf2_sum3_sq_zero {a b c : Int} (h : ¬ (0 < a * a + b * b + c * c)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := vkf2_sq_nonneg a; have hb := vkf2_sq_nonneg b; have hc := vkf2_sq_nonneg c
  have hpos : ∀ x : Int, x ≠ 0 → 0 < x * x := fun x hx => by
    rcases Int.lt_trichotomy x 0 with h1 | h1 | h1
    · exact Int.mul_pos_of_neg_of_neg h1 h1
    · exact absurd h1 hx
    · exact Int.mul_pos h1 h1
  refine ⟨Classical.byContradiction fun hn => by have := hpos a hn; omega,
    Classical.byContradiction fun hn => by have := hpos b hn; omega,
    Classical.byContradiction fun hn => by have := hpos c hn; omega⟩

private theorem vkf2_corner_cyl_seam {inp : VkFilletDihedralCylInModel} {c : Pt3Real}
    (hValid : VkFilletDihedralCylInValid inp)
    (hN1c : pt3Dot (vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z)
        (pt3Sub c (vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z)) =
      (-vkFilletRealOfInt inp.convex) * vkFilletRealOfInt inp.normQ *
        vkFilletRealOfInt inp.radius * vkFilletRealOfInt inp.s1)
    (hN2c : pt3Dot (vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z)
        (pt3Sub c (vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z)) =
      (-vkFilletRealOfInt inp.convex) * vkFilletRealOfInt inp.normQ *
        vkFilletRealOfInt inp.radius * vkFilletRealOfInt inp.s2) :
    let cyl := vkFilletComputeDihedralCyl inp
    let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
    let a := vkFilletPt3OfInt cyl.ax cyl.ay cyl.az
    let t := pt3Dot (pt3Sub c p0) a / pt3NormSq a
    let L := vkFilletDihedralCylSpineReal cyl t
    let rSq := vkFilletRealOfInt cyl.rSq
    let cvx := vkFilletRealOfInt inp.convex
    VkFilletDihedralCylInValid inp ∧
    L = c ∧
    (∀ q : Pt3Real, distSq q c = rSq → pt3Dot (pt3Sub q c) a = 0 →
      pt3Dot (pt3Sub q L) a = 0 ∧
      distSq q L = rSq ∧
      pt3Scale cvx (pt3Sub q L) = pt3Scale cvx (pt3Sub q c)) := by
  have hDpos := hValid.2.2.2.2.2.2.2
  have hDNe : vkFilletRealOfInt (vkFilletComputeDihedralCyl inp).denom ≠ 0 := by
    dsimp only [vkFilletComputeDihedralCyl]; exact vkf2_real_ne_zero (by omega)
  have hL : vkFilletDihedralCylSpineReal (vkFilletComputeDihedralCyl inp)
      (pt3Dot (pt3Sub c (vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z))
        (vkFilletPt3OfInt (vkFilletComputeDihedralCyl inp).ax
          (vkFilletComputeDihedralCyl inp).ay (vkFilletComputeDihedralCyl inp).az) /
       pt3NormSq (vkFilletPt3OfInt (vkFilletComputeDihedralCyl inp).ax
          (vkFilletComputeDihedralCyl inp).ay (vkFilletComputeDihedralCyl inp).az)) = c := by
    rcases c with ⟨cx, cy, cz⟩
    dsimp only [vkFilletDihedralCylSpineReal, vkFilletComputeDihedralCyl, vkFilletRatPt3Real,
      vkFilletPt3OfInt, pt3Add, pt3Sub, pt3Scale, pt3NormSq, pt3Dot] at hN1c hN2c hDNe ⊢
    simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul, vkf2_real_neg] at hN1c hN2c hDNe ⊢
    have hDinv := vkf2_mul_one_div hDNe
    have htm := vkf2_mul_div (b := (cx - vkFilletRealOfInt inp.p0x) *
        (vkFilletRealOfInt inp.n1y * vkFilletRealOfInt inp.n2z -
          vkFilletRealOfInt inp.n1z * vkFilletRealOfInt inp.n2y) +
      (cy - vkFilletRealOfInt inp.p0y) *
        (vkFilletRealOfInt inp.n1z * vkFilletRealOfInt inp.n2x -
          vkFilletRealOfInt inp.n1x * vkFilletRealOfInt inp.n2z) +
      (cz - vkFilletRealOfInt inp.p0z) *
        (vkFilletRealOfInt inp.n1x * vkFilletRealOfInt inp.n2y -
          vkFilletRealOfInt inp.n1y * vkFilletRealOfInt inp.n2x)) hDNe
    apply vkf2_pt3_ext <;> dsimp only <;> apply vkf2_cancel hDNe
    · rw [CReal.mul_sub, CReal.mul_add, ← CReal.mul_assoc, hDinv, CReal.one_mul,
        ← CReal.mul_assoc, htm]; grind
    · rw [CReal.mul_sub, CReal.mul_add, ← CReal.mul_assoc, hDinv, CReal.one_mul,
        ← CReal.mul_assoc, htm]; grind
    · rw [CReal.mul_sub, CReal.mul_add, ← CReal.mul_assoc, hDinv, CReal.one_mul,
        ← CReal.mul_assoc, htm]; grind
  refine ⟨hValid, hL, fun q hq hperp => ?_⟩
  rw [hL]; exact ⟨hperp, hq, rfl⟩

private theorem vkf2_cramer3_offset
    {n1x n1y n1z n2x n2y n2z n3x n3y n3z p0x p0y p0z e1 e2 e3 D : CReal}
    (hD : D ≠ 0)
    (hSign : let det := n1x * (n2y * n3z - n2z * n3y) + n1y * (n2z * n3x - n2x * n3z) +
               n1z * (n2x * n3y - n2y * n3x)
             (D = det ∧ True) ∨ (D = -det ∧ True))
    {cx cy cz : CReal}
    (hcx : let w1x := n2y * n3z - n2z * n3y; let w2x := n3y * n1z - n3z * n1y
           let w3x := n1y * n2z - n1z * n2y; let ox := e1 * w1x + e2 * w2x + e3 * w3x
           let det := n1x * (n2y * n3z - n2z * n3y) + n1y * (n2z * n3x - n2x * n3z) +
               n1z * (n2x * n3y - n2y * n3x)
           (D = det → cx = D * p0x + ox) ∧ (D = -det → cx = D * p0x - ox))
    (hcy : let w1y := n2z * n3x - n2x * n3z; let w2y := n3z * n1x - n3x * n1z
           let w3y := n1z * n2x - n1x * n2z; let oy := e1 * w1y + e2 * w2y + e3 * w3y
           let det := n1x * (n2y * n3z - n2z * n3y) + n1y * (n2z * n3x - n2x * n3z) +
               n1z * (n2x * n3y - n2y * n3x)
           (D = det → cy = D * p0y + oy) ∧ (D = -det → cy = D * p0y - oy))
    (hcz : let w1z := n2x * n3y - n2y * n3x; let w2z := n3x * n1y - n3y * n1x
           let w3z := n1x * n2y - n1y * n2x; let oz := e1 * w1z + e2 * w2z + e3 * w3z
           let det := n1x * (n2y * n3z - n2z * n3y) + n1y * (n2z * n3x - n2x * n3z) +
               n1z * (n2x * n3y - n2y * n3x)
           (D = det → cz = D * p0z + oz) ∧ (D = -det → cz = D * p0z - oz)) :
    n1x * (1 / D * cx - p0x) + n1y * (1 / D * cy - p0y) + n1z * (1 / D * cz - p0z) = e1 ∧
    n2x * (1 / D * cx - p0x) + n2y * (1 / D * cy - p0y) + n2z * (1 / D * cz - p0z) = e2 ∧
    n3x * (1 / D * cx - p0x) + n3y * (1 / D * cy - p0y) + n3z * (1 / D * cz - p0z) = e3 := by
  have hDinv := vkf2_mul_one_div hD
  have hsub : ∀ v p : CReal, D * (1 / D * v - p) = v - D * p := fun v p => by
    calc D * (1 / D * v - p) = (D * (1 / D)) * v - D * p := by grind
      _ = v - D * p := by rw [hDinv]; grind
  have h3 : n1x * (cx - D * p0x) + n1y * (cy - D * p0y) + n1z * (cz - D * p0z) = e1 * D ∧
      n2x * (cx - D * p0x) + n2y * (cy - D * p0y) + n2z * (cz - D * p0z) = e2 * D ∧
      n3x * (cx - D * p0x) + n3y * (cy - D * p0y) + n3z * (cz - D * p0z) = e3 * D := by
    rcases hSign with ⟨hd, _⟩ | ⟨hd, _⟩
    · rw [hcx.1 hd, hcy.1 hd, hcz.1 hd, hd]; refine ⟨by grind, by grind, by grind⟩
    · rw [hcx.2 hd, hcy.2 hd, hcz.2 hd, hd]; refine ⟨by grind, by grind, by grind⟩
  refine ⟨vkf2_cancel hD ?_, vkf2_cancel hD ?_, vkf2_cancel hD ?_⟩
  · calc D * (n1x * (1 / D * cx - p0x) + n1y * (1 / D * cy - p0y) + n1z * (1 / D * cz - p0z) - e1)
        = n1x * (D * (1 / D * cx - p0x)) + n1y * (D * (1 / D * cy - p0y)) +
          n1z * (D * (1 / D * cz - p0z)) - e1 * D := by grind
      _ = 0 := by rw [hsub, hsub, hsub, h3.1]; grind
  · calc D * (n2x * (1 / D * cx - p0x) + n2y * (1 / D * cy - p0y) + n2z * (1 / D * cz - p0z) - e2)
        = n2x * (D * (1 / D * cx - p0x)) + n2y * (D * (1 / D * cy - p0y)) +
          n2z * (D * (1 / D * cz - p0z)) - e2 * D := by grind
      _ = 0 := by rw [hsub, hsub, hsub, h3.2.1]; grind
  · calc D * (n3x * (1 / D * cx - p0x) + n3y * (1 / D * cy - p0y) + n3z * (1 / D * cz - p0z) - e3)
        = n3x * (D * (1 / D * cx - p0x)) + n3y * (D * (1 / D * cy - p0y)) +
          n3z * (D * (1 / D * cz - p0z)) - e3 * D := by grind
      _ = 0 := by rw [hsub, hsub, hsub, h3.2.2]; grind

/-- **V2 Crown Jewel 5 (`vkfillet_corner_sphere_g1_tangent`)**:
For any valid general 3-plane corner spherical blend `VkFilletCornerSphereInValid inp`
(`det(n1, n2, n3) ≠ 0`, `q ∈ [1, 16]`), let `out := vkFilletComputeCornerSphereGeneral inp`:
1. Sphere center `C_sph` lies at exact squared Euclidean distance `r_sq = q * r²` from ALL 3
   planes `n_i · (x - p0) = 0`.
2. All 3 contact points `P_1, P_2, P_3` lie on their host plane AND on the sphere with exact
   `G^1` outward normal match `cvx • (P_i - C_sph) = (r / s_i) • n_i`.
3. All 3 adjacent rolling-ball dihedral cylindrical blends `(1,2)`, `(2,3)`, `(3,1)` are valid,
   their spine lines pass through `C_sph`, and every sphere-to-cylinder seam point `q`
   perpendicular to the cylinder axis lies on the cylinder with identical `G^1` outward normal! -/
public theorem vkfillet_corner_sphere_g1_tangent {inp : VkFilletCornerSphereInModel}
    (h : VkFilletCornerSphereInValid inp) :
    let o := vkFilletComputeCornerSphereGeneral inp
    let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
    let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
    let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
    let n3 := vkFilletPt3OfInt inp.n3x inp.n3y inp.n3z
    let C := vkFilletCornerSphereCenterReal o
    let P1 := vkFilletCornerSphereContactReal o 1
    let P2 := vkFilletCornerSphereContactReal o 2
    let P3 := vkFilletCornerSphereContactReal o 3
    let rSq := vkFilletRealOfInt o.rSq
    let cvx := vkFilletRealOfInt inp.convex
    let r := vkFilletRealOfInt inp.radius
    let c12 := vkFilletComputeDihedralCyl (vkFilletCornerPair12 inp)
    let c23 := vkFilletComputeDihedralCyl (vkFilletCornerPair23 inp)
    let c31 := vkFilletComputeDihedralCyl (vkFilletCornerPair31 inp)
    (pt3Dot n1 (pt3Sub C p0)) * (pt3Dot n1 (pt3Sub C p0)) = rSq * pt3NormSq n1 ∧
    (pt3Dot n2 (pt3Sub C p0)) * (pt3Dot n2 (pt3Sub C p0)) = rSq * pt3NormSq n2 ∧
    (pt3Dot n3 (pt3Sub C p0)) * (pt3Dot n3 (pt3Sub C p0)) = rSq * pt3NormSq n3 ∧
    pt3Dot n1 (pt3Sub P1 p0) = 0 ∧ distSq P1 C = rSq ∧
    pt3Scale cvx (pt3Sub P1 C) = pt3Scale (r / vkFilletRealOfInt inp.s1) n1 ∧
    pt3Dot n2 (pt3Sub P2 p0) = 0 ∧ distSq P2 C = rSq ∧
    pt3Scale cvx (pt3Sub P2 C) = pt3Scale (r / vkFilletRealOfInt inp.s2) n2 ∧
    pt3Dot n3 (pt3Sub P3 p0) = 0 ∧ distSq P3 C = rSq ∧
    pt3Scale cvx (pt3Sub P3 C) = pt3Scale (r / vkFilletRealOfInt inp.s3) n3 ∧
    (VkFilletDihedralCylInValid (vkFilletCornerPair12 inp) ∧
      let a := vkFilletPt3OfInt c12.ax c12.ay c12.az
      let L := vkFilletDihedralCylSpineReal c12 (pt3Dot (pt3Sub C p0) a / pt3NormSq a)
      L = C ∧ ∀ q : Pt3Real, distSq q C = rSq → pt3Dot (pt3Sub q C) a = 0 →
        pt3Dot (pt3Sub q L) a = 0 ∧ distSq q L = rSq ∧
        pt3Scale cvx (pt3Sub q L) = pt3Scale cvx (pt3Sub q C)) ∧
    (VkFilletDihedralCylInValid (vkFilletCornerPair23 inp) ∧
      let a := vkFilletPt3OfInt c23.ax c23.ay c23.az
      let L := vkFilletDihedralCylSpineReal c23 (pt3Dot (pt3Sub C p0) a / pt3NormSq a)
      L = C ∧ ∀ q : Pt3Real, distSq q C = rSq → pt3Dot (pt3Sub q C) a = 0 →
        pt3Dot (pt3Sub q L) a = 0 ∧ distSq q L = rSq ∧
        pt3Scale cvx (pt3Sub q L) = pt3Scale cvx (pt3Sub q C)) ∧
    (VkFilletDihedralCylInValid (vkFilletCornerPair31 inp) ∧
      let a := vkFilletPt3OfInt c31.ax c31.ay c31.az
      let L := vkFilletDihedralCylSpineReal c31 (pt3Dot (pt3Sub C p0) a / pt3NormSq a)
      L = C ∧ ∀ q : Pt3Real, distSq q C = rSq → pt3Dot (pt3Sub q C) a = 0 →
        pt3Dot (pt3Sub q L) a = 0 ∧ distSq q L = rSq ∧
        pt3Scale cvx (pt3Sub q L) = pt3Scale cvx (pt3Sub q C)) := by
  have hOrig := h
  rcases h with ⟨hp0x, hp0y, hp0z, hq1, hq2, hq3, hr, hcvx, hdetNe⟩
  have hq1' := hq1; have hq2' := hq2; have hq3' := hq3
  rcases hq1 with ⟨_, _, _, _, _, _, h1s1, _, _, _, h1sq⟩
  rcases hq2 with ⟨_, _, _, _, _, _, h2s1, _, _, _, h2sq⟩
  rcases hq3 with ⟨_, _, _, _, _, _, h3s1, _, _, _, h3sq⟩
  unfold vkFilletV2ValidRadius at hr; unfold vkFilletValidSign at hcvx
  unfold vkFilletCornerSphereDet at hdetNe
  have h1sqR : vkFilletRealOfInt inp.n1x * vkFilletRealOfInt inp.n1x +
      vkFilletRealOfInt inp.n1y * vkFilletRealOfInt inp.n1y +
      vkFilletRealOfInt inp.n1z * vkFilletRealOfInt inp.n1z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s1 * vkFilletRealOfInt inp.s1 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h1sq
  have h2sqR : vkFilletRealOfInt inp.n2x * vkFilletRealOfInt inp.n2x +
      vkFilletRealOfInt inp.n2y * vkFilletRealOfInt inp.n2y +
      vkFilletRealOfInt inp.n2z * vkFilletRealOfInt inp.n2z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s2 * vkFilletRealOfInt inp.s2 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h2sq
  have h3sqR : vkFilletRealOfInt inp.n3x * vkFilletRealOfInt inp.n3x +
      vkFilletRealOfInt inp.n3y * vkFilletRealOfInt inp.n3y +
      vkFilletRealOfInt inp.n3z * vkFilletRealOfInt inp.n3z =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.s3 * vkFilletRealOfInt inp.s3 := by
    simpa only [vkf2_real_add, vkf2_real_mul] using congrArg vkFilletRealOfInt h3sq
  have hCvxSq : vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.convex = 1 := by
    rcases hcvx with h1 | h1 <;> rw [h1] <;> simp only [vkf2_real_neg, vkf2_real_one] <;> grind
  have hs1Ne : vkFilletRealOfInt inp.s1 ≠ 0 := vkf2_real_ne_zero (by omega)
  have hs2Ne : vkFilletRealOfInt inp.s2 ≠ 0 := vkf2_real_ne_zero (by omega)
  have hs3Ne : vkFilletRealOfInt inp.s3 ≠ 0 := vkf2_real_ne_zero (by omega)
  have hCross12 :
      0 < (inp.n1y * inp.n2z - inp.n1z * inp.n2y) * (inp.n1y * inp.n2z - inp.n1z * inp.n2y) +
      (inp.n1z * inp.n2x - inp.n1x * inp.n2z) * (inp.n1z * inp.n2x - inp.n1x * inp.n2z) +
      (inp.n1x * inp.n2y - inp.n1y * inp.n2x) * (inp.n1x * inp.n2y - inp.n1y * inp.n2x) :=
    Classical.byContradiction fun hle => by
      rcases vkf2_sum3_sq_zero hle with ⟨h1, h2, h3⟩; apply hdetNe; grind
  have hCross23 :
      0 < (inp.n2y * inp.n3z - inp.n2z * inp.n3y) * (inp.n2y * inp.n3z - inp.n2z * inp.n3y) +
      (inp.n2z * inp.n3x - inp.n2x * inp.n3z) * (inp.n2z * inp.n3x - inp.n2x * inp.n3z) +
      (inp.n2x * inp.n3y - inp.n2y * inp.n3x) * (inp.n2x * inp.n3y - inp.n2y * inp.n3x) :=
    Classical.byContradiction fun hle => by
      rcases vkf2_sum3_sq_zero hle with ⟨h1, h2, h3⟩; apply hdetNe; grind
  have hCross31 :
      0 < (inp.n3y * inp.n1z - inp.n3z * inp.n1y) * (inp.n3y * inp.n1z - inp.n3z * inp.n1y) +
      (inp.n3z * inp.n1x - inp.n3x * inp.n1z) * (inp.n3z * inp.n1x - inp.n3x * inp.n1z) +
      (inp.n3x * inp.n1y - inp.n3y * inp.n1x) * (inp.n3x * inp.n1y - inp.n3y * inp.n1x) :=
    Classical.byContradiction fun hle => by
      rcases vkf2_sum3_sq_zero hle with ⟨h1, h2, h3⟩; apply hdetNe; grind
  have hV12 : VkFilletDihedralCylInValid (vkFilletCornerPair12 inp) :=
    ⟨hp0x, hp0y, hp0z, hq1', hq2', hr, hcvx, hCross12⟩
  have hV23 : VkFilletDihedralCylInValid (vkFilletCornerPair23 inp) :=
    ⟨hp0x, hp0y, hp0z, hq2', hq3', hr, hcvx, hCross23⟩
  have hV31 : VkFilletDihedralCylInValid (vkFilletCornerPair31 inp) :=
    ⟨hp0x, hp0y, hp0z, hq3', hq1', hr, hcvx, hCross31⟩
  have hBnd := vkFillet_cornerSphereGeneral_in_i64 hOrig
  have hDenNe : vkFilletRealOfInt (vkFilletComputeCornerSphereGeneral inp).denom ≠ 0 :=
    vkf2_real_ne_zero (by omega)
  have hN123 :
      let o := vkFilletComputeCornerSphereGeneral inp
      let C := vkFilletCornerSphereCenterReal o
      let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
      pt3Dot (vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z) (pt3Sub C p0) =
        (-vkFilletRealOfInt inp.convex) * vkFilletRealOfInt inp.normQ *
          vkFilletRealOfInt inp.radius * vkFilletRealOfInt inp.s1 ∧
      pt3Dot (vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z) (pt3Sub C p0) =
        (-vkFilletRealOfInt inp.convex) * vkFilletRealOfInt inp.normQ *
          vkFilletRealOfInt inp.radius * vkFilletRealOfInt inp.s2 ∧
      pt3Dot (vkFilletPt3OfInt inp.n3x inp.n3y inp.n3z) (pt3Sub C p0) =
        (-vkFilletRealOfInt inp.convex) * vkFilletRealOfInt inp.normQ *
          vkFilletRealOfInt inp.radius * vkFilletRealOfInt inp.s3 := by
    dsimp only [vkFilletCornerSphereCenterReal, vkFilletComputeCornerSphereGeneral,
      vkFilletRatPt3Real, vkFilletPt3OfInt, pt3Sub, pt3Scale, pt3Dot] at hDenNe ⊢
    by_cases hneg : inp.n1x * (inp.n2y * inp.n3z - inp.n2z * inp.n3y) +
        inp.n1y * (inp.n2z * inp.n3x - inp.n2x * inp.n3z) +
        inp.n1z * (inp.n2x * inp.n3y - inp.n2y * inp.n3x) < 0
    · simp only [hneg, ↓reduceIte] at hDenNe ⊢
      simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul, vkf2_real_neg] at hDenNe ⊢
      exact vkf2_cramer3_offset hDenNe (Or.inr ⟨rfl, trivial⟩)
        ⟨fun hd => False.elim (hDenNe (by rw [hd, vkf2_neg_self_zero hd.symm])), fun _ => rfl⟩
        ⟨fun hd => False.elim (hDenNe (by rw [hd, vkf2_neg_self_zero hd.symm])), fun _ => rfl⟩
        ⟨fun hd => False.elim (hDenNe (by rw [hd, vkf2_neg_self_zero hd.symm])), fun _ => rfl⟩
    · simp only [hneg, ↓reduceIte] at hDenNe ⊢
      simp only [vkf2_real_add, vkf2_real_sub, vkf2_real_mul, vkf2_real_neg] at hDenNe ⊢
      exact vkf2_cramer3_offset hDenNe (Or.inl ⟨rfl, trivial⟩)
        ⟨fun _ => rfl, fun hd => False.elim (hDenNe (vkf2_neg_self_zero hd))⟩
        ⟨fun _ => rfl, fun hd => False.elim (hDenNe (vkf2_neg_self_zero hd))⟩
        ⟨fun _ => rfl, fun hd => False.elim (hDenNe (vkf2_neg_self_zero hd))⟩
  have hDiff1 :
      let o := vkFilletComputeCornerSphereGeneral inp
      let C := vkFilletCornerSphereCenterReal o
      let P1 := vkFilletCornerSphereContactReal o 1
      P1.1 - C.1 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s1 * vkFilletRealOfInt inp.n1x ∧
      P1.2.1 - C.2.1 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s1 * vkFilletRealOfInt inp.n1y ∧
      P1.2.2 - C.2.2 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s1 * vkFilletRealOfInt inp.n1z := by
    dsimp only [vkFilletCornerSphereCenterReal, vkFilletCornerSphereContactReal,
      vkFilletComputeCornerSphereGeneral, vkFilletRatPt3Real, vkFilletPt3OfInt, pt3Scale]
    simp only [vkf2_real_add, vkf2_real_mul]
    exact ⟨vkf2_qnorm_contact_diff hDenNe hs1Ne, vkf2_qnorm_contact_diff hDenNe hs1Ne,
      vkf2_qnorm_contact_diff hDenNe hs1Ne⟩
  have hDiff2 :
      let o := vkFilletComputeCornerSphereGeneral inp
      let C := vkFilletCornerSphereCenterReal o
      let P2 := vkFilletCornerSphereContactReal o 2
      P2.1 - C.1 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s2 * vkFilletRealOfInt inp.n2x ∧
      P2.2.1 - C.2.1 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s2 * vkFilletRealOfInt inp.n2y ∧
      P2.2.2 - C.2.2 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s2 * vkFilletRealOfInt inp.n2z := by
    dsimp only [vkFilletCornerSphereCenterReal, vkFilletCornerSphereContactReal,
      vkFilletComputeCornerSphereGeneral, vkFilletRatPt3Real, vkFilletPt3OfInt, pt3Scale]
    simp only [vkf2_real_add, vkf2_real_mul]
    exact ⟨vkf2_qnorm_contact_diff hDenNe hs2Ne, vkf2_qnorm_contact_diff hDenNe hs2Ne,
      vkf2_qnorm_contact_diff hDenNe hs2Ne⟩
  have hDiff3 :
      let o := vkFilletComputeCornerSphereGeneral inp
      let C := vkFilletCornerSphereCenterReal o
      let P3 := vkFilletCornerSphereContactReal o 3
      P3.1 - C.1 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s3 * vkFilletRealOfInt inp.n3x ∧
      P3.2.1 - C.2.1 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s3 * vkFilletRealOfInt inp.n3y ∧
      P3.2.2 - C.2.2 = vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.radius /
        vkFilletRealOfInt inp.s3 * vkFilletRealOfInt inp.n3z := by
    dsimp only [vkFilletCornerSphereCenterReal, vkFilletCornerSphereContactReal,
      vkFilletComputeCornerSphereGeneral, vkFilletRatPt3Real, vkFilletPt3OfInt, pt3Scale]
    simp only [vkf2_real_add, vkf2_real_mul]
    exact ⟨vkf2_qnorm_contact_diff hDenNe hs3Ne, vkf2_qnorm_contact_diff hDenNe hs3Ne,
      vkf2_qnorm_contact_diff hDenNe hs3Ne⟩
  have hC1 := vkf2_qnorm_plane_contact h1sqR hCvxSq hs1Ne hN123.1 hDiff1.1 hDiff1.2.1 hDiff1.2.2
  have hC2 := vkf2_qnorm_plane_contact h2sqR hCvxSq hs2Ne hN123.2.1 hDiff2.1 hDiff2.2.1 hDiff2.2.2
  have hC3 := vkf2_qnorm_plane_contact h3sqR hCvxSq hs3Ne hN123.2.2 hDiff3.1 hDiff3.2.1 hDiff3.2.2
  have hS12 := vkf2_corner_cyl_seam hV12 hN123.1 hN123.2.1
  have hS23 := vkf2_corner_cyl_seam hV23 hN123.2.1 hN123.2.2
  have hS31 := vkf2_corner_cyl_seam hV31 hN123.2.2 hN123.1
  have hrSqEq : vkFilletRealOfInt (vkFilletComputeCornerSphereGeneral inp).rSq =
      vkFilletRealOfInt inp.normQ * vkFilletRealOfInt inp.radius *
        vkFilletRealOfInt inp.radius := by
    dsimp only [vkFilletComputeCornerSphereGeneral]; simp only [vkf2_real_mul]
  refine ⟨?_, ?_, ?_, hC1.2.1, ?_, hC1.2.2.2.1, hC2.2.1, ?_, hC2.2.2.2.1,
    hC3.2.1, ?_, hC3.2.2.2.1, hS12, hS23, hS31⟩
  · rw [hrSqEq]; exact hC1.1
  · rw [hrSqEq]; exact hC2.1
  · rw [hrSqEq]; exact hC3.1
  · rw [hrSqEq]; exact hC1.2.2.1
  · rw [hrSqEq]; exact hC2.2.2.1
  · rw [hrSqEq]; exact hC3.2.2.1

#assert_std3 vkFillet_qnorm_in_i64
#assert_std3 vkFillet_frame_in_i64
#assert_std3 vkFillet_chamferDihedral_in_i64
#assert_std3 vkFillet_countersink_in_i64
#assert_std3 vkFillet_dihedralCyl_in_i64
#assert_std3 vkFillet_planeCylTorusV2_in_i64
#assert_std3 vkFillet_cornerSphereGeneral_in_i64
#assert_std3 vkfillet_chamfer_dihedral_exact
#assert_std3 vkfillet_countersink_cone_exact
#assert_std3 vkfillet_dihedral_cyl_g1_tangent
#assert_std3 vkfillet_plane_cyl_torus_g1_tangent
#assert_std3 vkfillet_corner_sphere_g1_tangent

end LeanQbe.T.Examples.BRep.Proofs
