/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.MinkowskiCert
public import LeanQbe.T.Examples.BRep.Spec.MinkowskiCert
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Geometric Soundness & Signed-`BitVec 64` Overflow-Free Bridges (`MinkowskiCertMath`)

Complete `<= std3`, `0 sorry` mathematical foundation for Phase-2 `MinkowskiCert`:
* Exact 3D Euclidean vector identities in `ℤ³` (`vec3_lagrange_identity`, `vec3_cauchy_schwarz`,
  `vec3_parallel_orth_transfer`, `vec3_parallel_same_dir`).
* Soundness theorems over `ℤ` and `ℚ` (`Rat`) for:
  - `OffsetPlaneGeom`: exact parallel distance `r = rNum / rDen` and global minimum inter-plane
    point distance `||P - Q|| >= r`.
  - `CylEdgeGeom`: exact Lagrange cross-product distance to axis, global minimum point-to-axis
    distance `||P - (A + t•D)|| >= r`, and perpendicularity `N · D = 0`.
  - `SphereCornerGeom`: exact sphere radius `r` and `G^1` tangent-plane coincidence
    (`W · (P - V) = 0 → W · N = 0`).
  - `MinkOffsetArrayOk`: array-level soundness `minkowski_offset_cert_sound`.
  - `MinkBoundsGeom`: morphological monotonicity across `DILATE`, `ERODE`, `OPEN_CLOSE`, and
    `SHELL_CAVITY` (strict wall clearance `>= r` on all 6 faces).
* Exact overflow-free signed `BitVec 64` arithmetic bridges for `MinkowskiCertWp.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Exact 3D Integer Vector Algebra (`ℤ³`) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]; exact Int.mul_nonneg h' h'

private theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0
  · intro h; subst h; rfl

private theorem int_mul_le_mul_abs {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (A - a) * (B - b) + (A + a) * (B + b) = 2 * (A * B + a * b) := by grind
  have e2 : (A - a) * (B + b) + (A + a) * (B - b) = 2 * (A * B - a * b) := by grind
  omega

public theorem vec3NormSq_nonneg (v : Vec3Z) : 0 ≤ vec3NormSq v := by
  unfold vec3NormSq vec3Dot
  have hx := int_sq_nonneg v.x
  have hy := int_sq_nonneg v.y
  have hz := int_sq_nonneg v.z
  omega

public theorem vec3NormSq_eq_zero_iff (v : Vec3Z) : vec3NormSq v = 0 ↔ v = vec3Zero := by
  cases v with
  | mk x y z =>
    unfold vec3NormSq vec3Dot vec3Zero
    dsimp only
    constructor
    · intro h
      have hx := int_sq_nonneg x
      have hy := int_sq_nonneg y
      have hz := int_sq_nonneg z
      have hx0 : x = 0 := (int_sq_eq_zero_iff x).mp (by omega)
      have hy0 : y = 0 := (int_sq_eq_zero_iff y).mp (by omega)
      have hz0 : z = 0 := (int_sq_eq_zero_iff z).mp (by omega)
      subst hx0; subst hy0; subst hz0; rfl
    · intro h; cases h; rfl

public theorem vec3NormSq_pos_iff (v : Vec3Z) : 0 < vec3NormSq v ↔ v ≠ vec3Zero := by
  have hnn := vec3NormSq_nonneg v
  constructor
  · intro hpos hz; rw [hz] at hpos; exact absurd hpos (by decide)
  · intro hne
    have hnz : vec3NormSq v ≠ 0 := fun h0 => hne ((vec3NormSq_eq_zero_iff v).mp h0)
    omega

/-- Exact 3D Lagrange identity in `ℤ`: `||u||² ||v||² = (u · v)² + ||u × v||²`. -/
public theorem vec3_lagrange_identity (u v : Vec3Z) :
    vec3NormSq u * vec3NormSq v =
      vec3Dot u v * vec3Dot u v + vec3NormSq (vec3Cross u v) := by
  cases u; cases v
  unfold vec3NormSq vec3Dot vec3Cross
  dsimp only
  grind

/-- Exact 3D Cauchy-Schwarz inequality in `ℤ`: `(u · v)² ≤ ||u||² ||v||²`. -/
public theorem vec3_cauchy_schwarz (u v : Vec3Z) :
    vec3Dot u v * vec3Dot u v ≤ vec3NormSq u * vec3NormSq v := by
  have hlag := vec3_lagrange_identity u v
  have hnn := vec3NormSq_nonneg (vec3Cross u v)
  omega

/-- If `u × n = 0` and `u · n > 0`, then `u` and `n` are positively collinear (`cos θ = +1`)
and both have strictly positive squared norm. -/
public theorem vec3_parallel_same_dir {u n : Vec3Z}
    (hcross : vec3Cross u n = vec3Zero) (hdot : 0 < vec3Dot u n) :
    vec3Dot u n * vec3Dot u n = vec3NormSq u * vec3NormSq n ∧
    0 < vec3NormSq u ∧ 0 < vec3NormSq n := by
  have hlag := vec3_lagrange_identity u n
  rw [hcross] at hlag
  have hzero : vec3NormSq vec3Zero = 0 := rfl
  rw [hzero, Int.add_zero] at hlag
  have hposProd : 0 < vec3NormSq u * vec3NormSq n := by
    rw [hlag]; exact Int.mul_pos hdot hdot
  have hu0 := vec3NormSq_nonneg u
  have hn0 := vec3NormSq_nonneg n
  have huPos : 0 < vec3NormSq u := Classical.byContradiction fun hle => by
    have h0 : vec3NormSq u = 0 := by omega
    rw [h0, Int.zero_mul] at hposProd; omega
  have hnPos : 0 < vec3NormSq n := Classical.byContradiction fun hle => by
    have h0 : vec3NormSq n = 0 := by omega
    rw [h0, Int.mul_zero] at hposProd; omega
  exact ⟨hlag.symm, huPos, hnPos⟩

/-- Orthogonality transfer along positively collinear vectors: if `u × n = 0`, `u · n > 0`, and
`u · d = 0`, then `n · d = 0` in `ℤ`. -/
public theorem vec3_parallel_orth_transfer {u n d : Vec3Z}
    (hcross : vec3Cross u n = vec3Zero) (hdot : 0 < vec3Dot u n)
    (horth : vec3Dot u d = 0) : vec3Dot n d = 0 := by
  have ⟨_, huPos, _⟩ := vec3_parallel_same_dir hcross hdot
  cases u with | mk ux uy uz =>
  cases n with | mk nx ny nz =>
  cases d with | mk dx dy dz =>
  unfold vec3Cross vec3Zero at hcross
  have hcx : uy * nz - uz * ny = 0 := congrArg Vec3Z.x hcross
  have hcy : uz * nx - ux * nz = 0 := congrArg Vec3Z.y hcross
  have hcz : ux * ny - uy * nx = 0 := congrArg Vec3Z.z hcross
  unfold vec3Dot at horth ⊢
  unfold vec3NormSq vec3Dot at huPos
  dsimp only at hcx hcy hcz horth huPos ⊢
  have hmul : (ux * ux + uy * uy + uz * uz) * (nx * dx + ny * dy + nz * dz) = 0 := by
    have h1 : ux * (nx * dx + ny * dy + nz * dz) =
        nx * (ux * dx + uy * dy + uz * dz) + (ux * ny - uy * nx) * dy -
          (uz * nx - ux * nz) * dz := by grind
    have h2 : uy * (nx * dx + ny * dy + nz * dz) =
        ny * (ux * dx + uy * dy + uz * dz) - (ux * ny - uy * nx) * dx +
          (uy * nz - uz * ny) * dz := by grind
    have h3 : uz * (nx * dx + ny * dy + nz * dz) =
        nz * (ux * dx + uy * dy + uz * dz) + (uz * nx - ux * nz) * dx -
          (uy * nz - uz * ny) * dy := by grind
    have hx0 : ux * (nx * dx + ny * dy + nz * dz) = 0 := by rw [h1, horth, hcz, hcy]; grind
    have hy0 : uy * (nx * dx + ny * dy + nz * dz) = 0 := by rw [h2, horth, hcz, hcx]; grind
    have hz0 : uz * (nx * dx + ny * dy + nz * dz) = 0 := by rw [h3, horth, hcy, hcx]; grind
    calc (ux * ux + uy * uy + uz * uz) * (nx * dx + ny * dy + nz * dz)
        = ux * (ux * (nx * dx + ny * dy + nz * dz)) +
          uy * (uy * (nx * dx + ny * dy + nz * dz)) +
          uz * (uz * (nx * dx + ny * dy + nz * dz)) := by grind
      _ = 0 := by rw [hx0, hy0, hz0]; grind
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact h0

#assert_std3 vec3NormSq_nonneg
#assert_std3 vec3NormSq_eq_zero_iff
#assert_std3 vec3NormSq_pos_iff
#assert_std3 vec3_lagrange_identity
#assert_std3 vec3_cauchy_schwarz
#assert_std3 vec3_parallel_same_dir
#assert_std3 vec3_parallel_orth_transfer

/-! ## 2. Exact `ℤ` and `ℚ` Soundness Theorems for All 5 Certificates -/

private theorem rat_intCast_pos {a : Int} (h : 0 < a) : (0 : Rat) < (a : Rat) := by
  exact Rat.intCast_lt_intCast.mpr h

private theorem rat_intCast_ne_zero {a : Int} (h : 0 < a) : (a : Rat) ≠ 0 := by
  intro heq
  have hlt := rat_intCast_pos h
  rw [heq] at hlt
  exact Rat.lt_irrefl hlt

private theorem rat_div_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) := by
  have ha' : (0 : Rat) < (a : Rat) := rat_intCast_pos ha
  have hb' : (0 : Rat) < (b : Rat) := rat_intCast_pos hb
  have hb0 : (b : Rat) ≠ 0 := rat_intCast_ne_zero hb
  have hprod : (b : Rat) * (b : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (b : Rat) hb0
  have hinv : (0 : Rat) < (b : Rat)⁻¹ := by
    by_cases hgt : (0 : Rat) < (b : Rat)⁻¹
    · exact hgt
    · exfalso
      by_cases heq : (b : Rat)⁻¹ = 0
      · rw [heq, Rat.mul_zero] at hprod; exact absurd hprod (by decide)
      · have hneg : (b : Rat)⁻¹ < 0 := by grind
        have hposNeg : (0 : Rat) < -((b : Rat)⁻¹) := by grind
        have hmulPos : (0 : Rat) < (b : Rat) * (-((b : Rat)⁻¹)) := Rat.mul_pos hb' hposNeg
        have hmulNeg : (b : Rat) * (-((b : Rat)⁻¹)) = -1 := by grind
        rw [hmulNeg] at hmulPos
        exact absurd hmulPos (by decide)
  rw [Rat.div_def]
  exact Rat.mul_pos ha' hinv

private theorem rat_div_sq_eq {a b c d : Int} (hb : 0 < b) (hd : 0 < d)
    (heq : a * d = c * b) : (a : Rat) / (b : Rat) = (c : Rat) / (d : Rat) := by
  have hb0 : (b : Rat) ≠ 0 := rat_intCast_ne_zero hb
  have hd0 : (d : Rat) ≠ 0 := rat_intCast_ne_zero hd
  have hcast : (a : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, heq]
  grind

public theorem offsetPlaneCertOk_sound {c : MinkOffsetCertModel} (h : OffsetPlaneCertOk c) :
    OffsetPlaneGeom c := h.2.2.2.2.2

/-- Exact `ℚ` parallel-plane offset distance: `(d1 - d0)² / ||N||² = (rNum / rDen)²`. -/
public theorem offsetPlaneGeom_rat_distance {c : MinkOffsetCertModel} (h : OffsetPlaneGeom c) :
    let r : Rat := (c.rNum : Rat) / (c.rDen : Rat)
    0 < r ∧ (((c.d1 - c.d0 : Int) : Rat) * ((c.d1 - c.d0 : Int) : Rat)) /
      ((vec3NormSq c.n : Int) : Rat) = r * r := by
  rcases h with ⟨hrn, hrd, hn2, _, heq⟩
  dsimp only
  refine ⟨rat_div_pos_of_pos hrn hrd, ?_⟩
  have hdiv := rat_div_sq_eq hn2 (Int.mul_pos hrd hrd) heq
  have h1 : (((c.d1 - c.d0) * (c.d1 - c.d0) : Int) : Rat) =
      ((c.d1 - c.d0 : Int) : Rat) * ((c.d1 - c.d0 : Int) : Rat) := Rat.intCast_mul _ _
  have h2 : ((c.rNum * c.rNum : Int) : Rat) = (c.rNum : Rat) * (c.rNum : Rat) :=
    Rat.intCast_mul _ _
  have h3 : ((c.rDen * c.rDen : Int) : Rat) = (c.rDen : Rat) * (c.rDen : Rat) :=
    Rat.intCast_mul _ _
  have hrd0 : (c.rDen : Rat) ≠ 0 := rat_intCast_ne_zero hrd
  rw [h1, h2, h3] at hdiv
  grind

/-- Global minimum inter-plane distance: for EVERY `P` on `N · P = d1` and EVERY `Q` on
`N · Q = d0`, `||P - Q||² · rDen² ≥ rNum²`. -/
public theorem offsetPlaneGeom_min_distance {c : MinkOffsetCertModel} (h : OffsetPlaneGeom c)
    (p q : Vec3Z) (hp : vec3Dot c.n p = c.d1) (hq : vec3Dot c.n q = c.d0) :
    c.rNum * c.rNum ≤ vec3NormSq (vec3Sub p q) * (c.rDen * c.rDen) := by
  rcases h with ⟨_, hrd, hn2, _, heq⟩
  have hdot : vec3Dot c.n (vec3Sub p q) = c.d1 - c.d0 := by
    simp only [vec3Dot, vec3Sub] at hp hq ⊢; grind
  have hcs := vec3_cauchy_schwarz c.n (vec3Sub p q)
  rw [hdot] at hcs
  have hrd2 : 0 ≤ c.rDen * c.rDen := int_sq_nonneg c.rDen
  have hmul : (c.d1 - c.d0) * (c.d1 - c.d0) * (c.rDen * c.rDen) ≤
      (vec3NormSq c.n * vec3NormSq (vec3Sub p q)) * (c.rDen * c.rDen) :=
    Int.mul_le_mul_of_nonneg_right hcs hrd2
  rw [heq] at hmul
  have hre : (vec3NormSq c.n * vec3NormSq (vec3Sub p q)) * (c.rDen * c.rDen) =
      (vec3NormSq (vec3Sub p q) * (c.rDen * c.rDen)) * vec3NormSq c.n := by grind
  rw [hre] at hmul
  exact Int.le_of_mul_le_mul_right hmul hn2

public theorem cylEdgeCertOk_sound {c : MinkOffsetCertModel} (h : CylEdgeCertOk c) :
    CylEdgeGeom c := h.2.2.2.2.2.2

/-- Exact Lagrange cross-product distance from seam point `P` to cylinder axis `(A, D)`. -/
public theorem cylEdgeGeom_cross_distance {c : MinkOffsetCertModel} (h : CylEdgeGeom c) :
    vec3NormSq (vec3Cross (vec3Sub c.p c.a) c.d) * (c.rDen * c.rDen) =
      (c.rNum * c.rNum) * vec3NormSq c.d := by
  rcases h with ⟨_, _, _, _, hdot, hrad, _, _⟩
  have hlag := vec3_lagrange_identity (vec3Sub c.p c.a) c.d
  rw [hdot, Int.zero_mul, Int.zero_add] at hlag
  calc vec3NormSq (vec3Cross (vec3Sub c.p c.a) c.d) * (c.rDen * c.rDen)
      = (vec3NormSq (vec3Sub c.p c.a) * vec3NormSq c.d) * (c.rDen * c.rDen) := by rw [hlag]
    _ = (vec3NormSq (vec3Sub c.p c.a) * (c.rDen * c.rDen)) * vec3NormSq c.d := by grind
    _ = (c.rNum * c.rNum) * vec3NormSq c.d := by rw [hrad]

/-- Global minimum distance from `P` to every axis point `A + t • D` (`t ∈ ℤ`):
`||P - (A + t • D)||² · rDen² ≥ rNum²`. -/
public theorem cylEdgeGeom_axis_min_distance {c : MinkOffsetCertModel} (h : CylEdgeGeom c)
    (t : Int) :
    c.rNum * c.rNum ≤
      vec3NormSq (vec3Sub c.p (vec3Add c.a (vec3Scale t c.d))) * (c.rDen * c.rDen) := by
  rcases h with ⟨_, hrd, _, _, hdot, hrad, _, _⟩
  have hexp : vec3NormSq (vec3Sub c.p (vec3Add c.a (vec3Scale t c.d))) =
      vec3NormSq (vec3Sub c.p c.a) + (t * t) * vec3NormSq c.d := by
    simp only [vec3NormSq, vec3Dot, vec3Sub, vec3Add, vec3Scale] at hdot ⊢
    grind
  have hnn : 0 ≤ (t * t) * vec3NormSq c.d :=
    Int.mul_nonneg (int_sq_nonneg t) (vec3NormSq_nonneg c.d)
  have hle : vec3NormSq (vec3Sub c.p c.a) ≤
      vec3NormSq (vec3Sub c.p (vec3Add c.a (vec3Scale t c.d))) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hle (int_sq_nonneg c.rDen)
  omega

/-- Exact perpendicularity of adjacent plane normal `N` to cylinder axis `D` (`N · D = 0`). -/
public theorem cylEdgeGeom_normal_orth_axis {c : MinkOffsetCertModel} (h : CylEdgeGeom c) :
    vec3Dot c.n c.d = 0 :=
  vec3_parallel_orth_transfer h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 h.2.2.2.2.1

/-- Exact `ℚ` squared radius for a certified cylinder-edge seam point. -/
public theorem cylEdgeGeom_rat_radius {c : MinkOffsetCertModel} (h : CylEdgeGeom c) :
    let r : Rat := (c.rNum : Rat) / (c.rDen : Rat)
    0 < r ∧ ((vec3NormSq (vec3Sub c.p c.a) : Int) : Rat) = r * r := by
  rcases h with ⟨hrn, hrd, _, _, _, hrad, _, _⟩
  dsimp only
  refine ⟨rat_div_pos_of_pos hrn hrd, ?_⟩
  have hcast : ((vec3NormSq (vec3Sub c.p c.a) : Int) : Rat) * ((c.rDen : Rat) * (c.rDen : Rat)) =
      (c.rNum : Rat) * (c.rNum : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, hrad]
  have hrd0 : (c.rDen : Rat) ≠ 0 := rat_intCast_ne_zero hrd
  grind

public theorem sphereCornerCertOk_sound {c : MinkOffsetCertModel} (h : SphereCornerCertOk c) :
    SphereCornerGeom c := h.2.2.2.2.2

/-- Exact `G^1` tangent-plane coincidence at a sphere-corner seam: every vector tangent to
`S(V, r)` at `P` is orthogonal to the adjacent plane normal `N`. -/
public theorem sphereCornerGeom_tangent_plane_match {c : MinkOffsetCertModel}
    (h : SphereCornerGeom c) (w : Vec3Z) (hw : vec3Dot (vec3Sub c.p c.a) w = 0) :
    vec3Dot c.n w = 0 :=
  vec3_parallel_orth_transfer h.2.2.2.2.1 h.2.2.2.2.2 hw

/-- Exact `ℚ` squared radius for a certified sphere-corner seam point. -/
public theorem sphereCornerGeom_rat_radius {c : MinkOffsetCertModel} (h : SphereCornerGeom c) :
    let r : Rat := (c.rNum : Rat) / (c.rDen : Rat)
    0 < r ∧ ((vec3NormSq (vec3Sub c.p c.a) : Int) : Rat) = r * r := by
  rcases h with ⟨hrn, hrd, _, hrad, _, _⟩
  dsimp only
  refine ⟨rat_div_pos_of_pos hrn hrd, ?_⟩
  have hcast : ((vec3NormSq (vec3Sub c.p c.a) : Int) : Rat) * ((c.rDen : Rat) * (c.rDen : Rat)) =
      (c.rNum : Rat) * (c.rNum : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, hrad]
  have hrd0 : (c.rDen : Rat) ≠ 0 := rat_intCast_ne_zero hrd
  grind

/-- Array-level soundness: certifying `MinkOffsetArrayOk certs` guarantees `certs` is non-empty
and every entry satisfies its exact unbounded geometric predicate `MinkOffsetCertGeom`. -/
public theorem minkowski_offset_cert_sound {certs : List MinkOffsetCertModel}
    (h : MinkOffsetArrayOk certs) :
    0 < certs.length ∧
    ∀ (i : Nat) (hi : i < certs.length), MinkOffsetCertGeom (certs[i]'hi) := by
  refine ⟨h.1, fun i hi => ?_⟩
  rcases h.2 i hi with ⟨hk, hc⟩ | ⟨hk, hc⟩ | ⟨hk, hc⟩
  · exact Or.inl ⟨hk, offsetPlaneCertOk_sound hc⟩
  · exact Or.inr (Or.inl ⟨hk, cylEdgeCertOk_sound hc⟩)
  · exact Or.inr (Or.inr ⟨hk, sphereCornerCertOk_sound hc⟩)

public theorem minkBoundsCertOk_sound {b : MinkBoundsCertModel} (h : MinkBoundsCertOk b) :
    MinkBoundsGeom b := h.2.2.2

public theorem minkBounds_dilate_monotone {b : MinkBoundsCertModel}
    (h : MinkBoundsGeom b) (hop : b.op = 0) (k : Nat) (hk : k < 3) :
    b.loB.axis k < b.loA.axis k ∧ b.loA.axis k < b.hiA.axis k ∧
    b.hiA.axis k < b.hiB.axis k ∧
    b.hiB.axis k - b.loB.axis k = (b.hiA.axis k - b.loA.axis k) + 2 * b.r := by
  rcases h.2 k hk with ⟨hla, hlb, hr, hcases⟩
  rw [hop] at hcases
  rcases hcases with ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega

public theorem minkBounds_erode_monotone {b : MinkBoundsCertModel}
    (h : MinkBoundsGeom b) (hop : b.op = 1) (k : Nat) (hk : k < 3) :
    b.loA.axis k < b.loB.axis k ∧ b.loB.axis k < b.hiB.axis k ∧
    b.hiB.axis k < b.hiA.axis k ∧
    (b.hiB.axis k - b.loB.axis k) + 2 * b.r = b.hiA.axis k - b.loA.axis k := by
  rcases h.2 k hk with ⟨hla, hlb, hr, hcases⟩
  rw [hop] at hcases
  rcases hcases with ⟨h1, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega

public theorem minkBounds_open_close_invariant {b : MinkBoundsCertModel}
    (h : MinkBoundsGeom b) (hop : b.op = 2) (k : Nat) (hk : k < 3) :
    b.loB.axis k = b.loA.axis k ∧ b.hiB.axis k = b.hiA.axis k := by
  rcases h.2 k hk with ⟨_, _, _, hcases⟩
  rw [hop] at hcases
  rcases hcases with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ <;> omega

public theorem minkBounds_shell_cavity_clearance {b : MinkBoundsCertModel}
    (h : MinkBoundsGeom b) (hop : b.op = 3) (k : Nat) (hk : k < 3) :
    b.loA.axis k + b.r ≤ b.loB.axis k ∧ b.loB.axis k < b.hiB.axis k ∧
    b.hiB.axis k + b.r ≤ b.hiA.axis k ∧
    2 * b.r < b.hiA.axis k - b.loA.axis k := by
  rcases h.2 k hk with ⟨hla, hlb, hr, hcases⟩
  rw [hop] at hcases
  rcases hcases with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, h2⟩ <;> omega

#assert_std3 offsetPlaneCertOk_sound
#assert_std3 offsetPlaneGeom_rat_distance
#assert_std3 offsetPlaneGeom_min_distance
#assert_std3 cylEdgeCertOk_sound
#assert_std3 cylEdgeGeom_cross_distance
#assert_std3 cylEdgeGeom_axis_min_distance
#assert_std3 cylEdgeGeom_normal_orth_axis
#assert_std3 cylEdgeGeom_rat_radius
#assert_std3 sphereCornerCertOk_sound
#assert_std3 sphereCornerGeom_tangent_plane_match
#assert_std3 sphereCornerGeom_rat_radius
#assert_std3 minkowski_offset_cert_sound
#assert_std3 minkBoundsCertOk_sound
#assert_std3 minkBounds_dilate_monotone
#assert_std3 minkBounds_erode_monotone
#assert_std3 minkBounds_open_close_invariant
#assert_std3 minkBounds_shell_cavity_clearance

/-! ## 3. Exact Overflow-Free Signed `BitVec 64` Arithmetic Bridges -/

public theorem bv32_sext64_ofInt_toInt {v : Int} (hv : inI32Range v) :
    (BitVec.signExtend 64 (BitVec.ofInt 32 v)).toInt = v := by
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  unfold inI32Range at hv
  exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_ofInt_toInt {v : Int} (hv : inI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  unfold inI64Range at hv
  exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_eq_iff_toInt_eq (a b : BitVec 64) : a = b ↔ a.toInt = b.toInt := by
  constructor
  · intro h; subst h; rfl
  · exact BitVec.eq_of_toInt_eq

public theorem bv64_add_toInt {a b : BitVec 64}
    (hlo : -2 ^ 63 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_sub_toInt {a b : BitVec 64}
    (hlo : -2 ^ 63 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_mul_toInt {a b : BitVec 64}
    (hlo : -2 ^ 63 ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_pos_range_check_iff (x : BitVec 64) {B : Nat} (hB : B < 2 ^ 62) :
    (x - 1#64).toNat < B ↔ 1 ≤ x.toInt ∧ x.toInt ≤ (B : Int) := by
  have hlt := x.isLt
  have hxt := BitVec.toInt_eq_toNat_cond x
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hsub : (x - 1#64).toNat = (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, h1]
  rw [hsub]
  by_cases h0 : x.toNat = 0
  · rw [h0] at hxt ⊢; split at hxt <;> omega
  · have hmod : (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = x.toNat - 1 := by omega
    rw [hmod]
    split at hxt <;> omega

public theorem bv64_sym_range_check_iff (x : BitVec 64) {B : Nat} (hB : 2 * B < 2 ^ 62) :
    (x + BitVec.ofNat 64 B).toNat ≤ 2 * B ↔ -(B : Int) ≤ x.toInt ∧ x.toInt ≤ (B : Int) := by
  have hlt := x.isLt
  have hxt := BitVec.toInt_eq_toNat_cond x
  have hBmod : B % 2 ^ 64 = B := Nat.mod_eq_of_lt (by omega)
  have hadd : (x + BitVec.ofNat 64 B).toNat = (x.toNat + B) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hBmod]
  rw [hadd]
  by_cases hge : 2 ^ 64 ≤ x.toNat + B
  · have hmod : (x.toNat + B) % 2 ^ 64 = x.toNat + B - 2 ^ 64 := by omega
    rw [hmod]
    split at hxt <;> omega
  · have hmod : (x.toNat + B) % 2 ^ 64 = x.toNat + B := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split at hxt <;> omega

public theorem bv64_vec3_normSq_coord_toInt {x y z : BitVec 64}
    (hx : inMinkCoord x.toInt) (hy : inMinkCoord y.toInt) (hz : inMinkCoord z.toInt) :
    (x * x + y * y + z * z).toInt =
      x.toInt * x.toInt + y.toInt * y.toInt + z.toInt * z.toInt ∧
    0 ≤ x.toInt * x.toInt + y.toInt * y.toInt + z.toInt * z.toInt ∧
    x.toInt * x.toInt + y.toInt * y.toInt + z.toInt * z.toInt ≤ 805306368 := by
  unfold inMinkCoord minkCoordBound at hx hy hz
  have bx := int_mul_le_mul_abs hx hx
  have by' := int_mul_le_mul_abs hy hy
  have bz := int_mul_le_mul_abs hz hz
  have sx := int_sq_nonneg x.toInt
  have sy := int_sq_nonneg y.toInt
  have sz := int_sq_nonneg z.toInt
  have hxx : (x * x).toInt = x.toInt * x.toInt := bv64_mul_toInt (by omega) (by omega)
  have hyy : (y * y).toInt = y.toInt * y.toInt := bv64_mul_toInt (by omega) (by omega)
  have hzz : (z * z).toInt = z.toInt * z.toInt := bv64_mul_toInt (by omega) (by omega)
  have hxy : (x * x + y * y).toInt = x.toInt * x.toInt + y.toInt * y.toInt := by
    rw [bv64_add_toInt (by rw [hxx, hyy]; omega) (by rw [hxx, hyy]; omega), hxx, hyy]
  have hxyz : (x * x + y * y + z * z).toInt =
      x.toInt * x.toInt + y.toInt * y.toInt + z.toInt * z.toInt := by
    rw [bv64_add_toInt (by rw [hxy, hzz]; omega) (by rw [hxy, hzz]; omega), hxy, hzz]
  exact ⟨hxyz, by omega, by omega⟩

public theorem bv64_offset_plane_eq_iff {rNum rDen nx ny nz d0 d1 : BitVec 64}
    (hrn : inMinkPosRadius rNum.toInt) (hrd : inMinkPosRadius rDen.toInt)
    (hnx : inMinkCoord nx.toInt) (hny : inMinkCoord ny.toInt) (hnz : inMinkCoord nz.toInt)
    (hd0 : inMinkCoord d0.toInt) (hd1 : inMinkCoord d1.toInt) :
    let n2 := nx * nx + ny * ny + nz * nz
    let dd := d1 - d0
    n2.toInt = nx.toInt * nx.toInt + ny.toInt * ny.toInt + nz.toInt * nz.toInt ∧
    dd.toInt = d1.toInt - d0.toInt ∧
    ((dd * dd) * (rDen * rDen)).toInt =
      (d1.toInt - d0.toInt) * (d1.toInt - d0.toInt) * (rDen.toInt * rDen.toInt) ∧
    ((rNum * rNum) * n2).toInt =
      (rNum.toInt * rNum.toInt) *
        (nx.toInt * nx.toInt + ny.toInt * ny.toInt + nz.toInt * nz.toInt) := by
  dsimp only
  obtain ⟨hn2Eq, hn2Lo, hn2Hi⟩ := bv64_vec3_normSq_coord_toInt hnx hny hnz
  simp only [inMinkPosRadius, inMinkCoord, minkCoordBound] at hrn hrd hd0 hd1
  have hdd : (d1 - d0).toInt = d1.toInt - d0.toInt := bv64_sub_toInt (by omega) (by omega)
  have hddB : -32768 ≤ d1.toInt - d0.toInt ∧ d1.toInt - d0.toInt ≤ 32768 := by omega
  have hddSqB := int_mul_le_mul_abs hddB hddB
  have hrdB : -16384 ≤ rDen.toInt ∧ rDen.toInt ≤ 16384 := by omega
  have hrdSqB := int_mul_le_mul_abs hrdB hrdB
  have hrnB : -16384 ≤ rNum.toInt ∧ rNum.toInt ≤ 16384 := by omega
  have hrnSqB := int_mul_le_mul_abs hrnB hrnB
  have hddSq : ((d1 - d0) * (d1 - d0)).toInt = (d1.toInt - d0.toInt) * (d1.toInt - d0.toInt) := by
    rw [bv64_mul_toInt (by rw [hdd]; omega) (by rw [hdd]; omega), hdd]
  have hrdSq : (rDen * rDen).toInt = rDen.toInt * rDen.toInt :=
    bv64_mul_toInt (by omega) (by omega)
  have hrnSq : (rNum * rNum).toInt = rNum.toInt * rNum.toInt :=
    bv64_mul_toInt (by omega) (by omega)
  have hlhsB := int_mul_le_mul_abs hddSqB hrdSqB
  have hrhsB := int_mul_le_mul_abs hrnSqB
    (by omega : -805306368 ≤ nx.toInt * nx.toInt + ny.toInt * ny.toInt + nz.toInt * nz.toInt ∧
      nx.toInt * nx.toInt + ny.toInt * ny.toInt + nz.toInt * nz.toInt ≤ 805306368)
  have hlhs : (((d1 - d0) * (d1 - d0)) * (rDen * rDen)).toInt =
      (d1.toInt - d0.toInt) * (d1.toInt - d0.toInt) * (rDen.toInt * rDen.toInt) := by
    rw [bv64_mul_toInt (by rw [hddSq, hrdSq]; omega) (by rw [hddSq, hrdSq]; omega), hddSq, hrdSq]
  have hrhs : ((rNum * rNum) * (nx * nx + ny * ny + nz * nz)).toInt =
      (rNum.toInt * rNum.toInt) *
        (nx.toInt * nx.toInt + ny.toInt * ny.toInt + nz.toInt * nz.toInt) := by
    rw [bv64_mul_toInt (by rw [hrnSq, hn2Eq]; omega) (by rw [hrnSq, hn2Eq]; omega), hrnSq, hn2Eq]
  exact ⟨hn2Eq, hdd, hlhs, hrhs⟩

public theorem bv64_diff_dot_toInt {px py pz ax ay az vx vy vz : BitVec 64}
    (hpx : inMinkCoord px.toInt) (hpy : inMinkCoord py.toInt) (hpz : inMinkCoord pz.toInt)
    (hax : inMinkCoord ax.toInt) (hay : inMinkCoord ay.toInt) (haz : inMinkCoord az.toInt)
    (hvx : inMinkCoord vx.toInt) (hvy : inMinkCoord vy.toInt) (hvz : inMinkCoord vz.toInt) :
    let ux := px - ax
    let uy := py - ay
    let uz := pz - az
    ux.toInt = px.toInt - ax.toInt ∧
    uy.toInt = py.toInt - ay.toInt ∧
    uz.toInt = pz.toInt - az.toInt ∧
    (ux * vx + uy * vy + uz * vz).toInt =
      (px.toInt - ax.toInt) * vx.toInt +
      (py.toInt - ay.toInt) * vy.toInt +
      (pz.toInt - az.toInt) * vz.toInt := by
  dsimp only
  unfold inMinkCoord minkCoordBound at hpx hpy hpz hax hay haz hvx hvy hvz
  have hux : (px - ax).toInt = px.toInt - ax.toInt := bv64_sub_toInt (by omega) (by omega)
  have huy : (py - ay).toInt = py.toInt - ay.toInt := bv64_sub_toInt (by omega) (by omega)
  have huz : (pz - az).toInt = pz.toInt - az.toInt := bv64_sub_toInt (by omega) (by omega)
  have bux : -32768 ≤ px.toInt - ax.toInt ∧ px.toInt - ax.toInt ≤ 32768 := by omega
  have buy : -32768 ≤ py.toInt - ay.toInt ∧ py.toInt - ay.toInt ≤ 32768 := by omega
  have buz : -32768 ≤ pz.toInt - az.toInt ∧ pz.toInt - az.toInt ≤ 32768 := by omega
  have b1 := int_mul_le_mul_abs bux hvx
  have b2 := int_mul_le_mul_abs buy hvy
  have b3 := int_mul_le_mul_abs buz hvz
  have m1 : ((px - ax) * vx).toInt = (px.toInt - ax.toInt) * vx.toInt := by
    rw [bv64_mul_toInt (by rw [hux]; omega) (by rw [hux]; omega), hux]
  have m2 : ((py - ay) * vy).toInt = (py.toInt - ay.toInt) * vy.toInt := by
    rw [bv64_mul_toInt (by rw [huy]; omega) (by rw [huy]; omega), huy]
  have m3 : ((pz - az) * vz).toInt = (pz.toInt - az.toInt) * vz.toInt := by
    rw [bv64_mul_toInt (by rw [huz]; omega) (by rw [huz]; omega), huz]
  have s12 : ((px - ax) * vx + (py - ay) * vy).toInt =
      (px.toInt - ax.toInt) * vx.toInt + (py.toInt - ay.toInt) * vy.toInt := by
    rw [bv64_add_toInt (by rw [m1, m2]; omega) (by rw [m1, m2]; omega), m1, m2]
  have s123 : ((px - ax) * vx + (py - ay) * vy + (pz - az) * vz).toInt =
      (px.toInt - ax.toInt) * vx.toInt + (py.toInt - ay.toInt) * vy.toInt +
      (pz.toInt - az.toInt) * vz.toInt := by
    rw [bv64_add_toInt (by rw [s12, m3]; omega) (by rw [s12, m3]; omega), s12, m3]
  exact ⟨hux, huy, huz, s123⟩

public theorem bv64_diff_cross_comp_toInt {p1 a1 p2 a2 n1 n2 : BitVec 64}
    (hp1 : inMinkCoord p1.toInt) (ha1 : inMinkCoord a1.toInt)
    (hp2 : inMinkCoord p2.toInt) (ha2 : inMinkCoord a2.toInt)
    (hn1 : inMinkCoord n1.toInt) (hn2 : inMinkCoord n2.toInt) :
    ((p1 - a1) * n2 - (p2 - a2) * n1).toInt =
      (p1.toInt - a1.toInt) * n2.toInt - (p2.toInt - a2.toInt) * n1.toInt := by
  unfold inMinkCoord minkCoordBound at hp1 ha1 hp2 ha2 hn1 hn2
  have hu1 : (p1 - a1).toInt = p1.toInt - a1.toInt := bv64_sub_toInt (by omega) (by omega)
  have hu2 : (p2 - a2).toInt = p2.toInt - a2.toInt := bv64_sub_toInt (by omega) (by omega)
  have b1 := int_mul_le_mul_abs
    (by omega : -32768 ≤ p1.toInt - a1.toInt ∧ p1.toInt - a1.toInt ≤ 32768) hn2
  have b2 := int_mul_le_mul_abs
    (by omega : -32768 ≤ p2.toInt - a2.toInt ∧ p2.toInt - a2.toInt ≤ 32768) hn1
  have m1 : ((p1 - a1) * n2).toInt = (p1.toInt - a1.toInt) * n2.toInt := by
    rw [bv64_mul_toInt (by rw [hu1]; omega) (by rw [hu1]; omega), hu1]
  have m2 : ((p2 - a2) * n1).toInt = (p2.toInt - a2.toInt) * n1.toInt := by
    rw [bv64_mul_toInt (by rw [hu2]; omega) (by rw [hu2]; omega), hu2]
  rw [bv64_sub_toInt (by rw [m1, m2]; omega) (by rw [m1, m2]; omega), m1, m2]

public theorem bv64_diff_rad_eq_toInt {rNum rDen px py pz ax ay az : BitVec 64}
    (hrn : inMinkPosRadius rNum.toInt) (hrd : inMinkPosRadius rDen.toInt)
    (hpx : inMinkCoord px.toInt) (hpy : inMinkCoord py.toInt) (hpz : inMinkCoord pz.toInt)
    (hax : inMinkCoord ax.toInt) (hay : inMinkCoord ay.toInt) (haz : inMinkCoord az.toInt) :
    let ux := px - ax
    let uy := py - ay
    let uz := pz - az
    let u2 := ux * ux + uy * uy + uz * uz
    (u2 * (rDen * rDen)).toInt =
      ((px.toInt - ax.toInt) * (px.toInt - ax.toInt) +
       (py.toInt - ay.toInt) * (py.toInt - ay.toInt) +
       (pz.toInt - az.toInt) * (pz.toInt - az.toInt)) * (rDen.toInt * rDen.toInt) ∧
    (rNum * rNum).toInt = rNum.toInt * rNum.toInt := by
  dsimp only
  simp only [inMinkPosRadius, inMinkCoord, minkCoordBound] at hrn hrd hpx hpy hpz hax hay haz
  have hux : (px - ax).toInt = px.toInt - ax.toInt := bv64_sub_toInt (by omega) (by omega)
  have huy : (py - ay).toInt = py.toInt - ay.toInt := bv64_sub_toInt (by omega) (by omega)
  have huz : (pz - az).toInt = pz.toInt - az.toInt := bv64_sub_toInt (by omega) (by omega)
  have bux : -32768 ≤ px.toInt - ax.toInt ∧ px.toInt - ax.toInt ≤ 32768 := by omega
  have buy : -32768 ≤ py.toInt - ay.toInt ∧ py.toInt - ay.toInt ≤ 32768 := by omega
  have buz : -32768 ≤ pz.toInt - az.toInt ∧ pz.toInt - az.toInt ≤ 32768 := by omega
  have bx := int_mul_le_mul_abs bux bux
  have by' := int_mul_le_mul_abs buy buy
  have bz := int_mul_le_mul_abs buz buz
  have m1 : ((px - ax) * (px - ax)).toInt = (px.toInt - ax.toInt) * (px.toInt - ax.toInt) := by
    rw [bv64_mul_toInt (by rw [hux]; omega) (by rw [hux]; omega), hux]
  have m2 : ((py - ay) * (py - ay)).toInt = (py.toInt - ay.toInt) * (py.toInt - ay.toInt) := by
    rw [bv64_mul_toInt (by rw [huy]; omega) (by rw [huy]; omega), huy]
  have m3 : ((pz - az) * (pz - az)).toInt = (pz.toInt - az.toInt) * (pz.toInt - az.toInt) := by
    rw [bv64_mul_toInt (by rw [huz]; omega) (by rw [huz]; omega), huz]
  have s12 : ((px - ax) * (px - ax) + (py - ay) * (py - ay)).toInt =
      (px.toInt - ax.toInt) * (px.toInt - ax.toInt) +
      (py.toInt - ay.toInt) * (py.toInt - ay.toInt) := by
    rw [bv64_add_toInt (by rw [m1, m2]; omega) (by rw [m1, m2]; omega), m1, m2]
  have hu2 : ((px - ax) * (px - ax) + (py - ay) * (py - ay) + (pz - az) * (pz - az)).toInt =
      (px.toInt - ax.toInt) * (px.toInt - ax.toInt) +
      (py.toInt - ay.toInt) * (py.toInt - ay.toInt) +
      (pz.toInt - az.toInt) * (pz.toInt - az.toInt) := by
    rw [bv64_add_toInt (by rw [s12, m3]; omega) (by rw [s12, m3]; omega), s12, m3]
  have hrdB : -16384 ≤ rDen.toInt ∧ rDen.toInt ≤ 16384 := by omega
  have hrnB : -16384 ≤ rNum.toInt ∧ rNum.toInt ≤ 16384 := by omega
  have hrdSqB := int_mul_le_mul_abs hrdB hrdB
  have hrnSqB := int_mul_le_mul_abs hrnB hrnB
  have hrdSq : (rDen * rDen).toInt = rDen.toInt * rDen.toInt :=
    bv64_mul_toInt (by omega) (by omega)
  have hrnSq : (rNum * rNum).toInt = rNum.toInt * rNum.toInt :=
    bv64_mul_toInt (by omega) (by omega)
  have hprodB := int_mul_le_mul_abs
    (by omega :
      -3221225472 ≤ (px.toInt - ax.toInt) * (px.toInt - ax.toInt) +
        (py.toInt - ay.toInt) * (py.toInt - ay.toInt) +
        (pz.toInt - az.toInt) * (pz.toInt - az.toInt) ∧
      (px.toInt - ax.toInt) * (px.toInt - ax.toInt) +
        (py.toInt - ay.toInt) * (py.toInt - ay.toInt) +
        (pz.toInt - az.toInt) * (pz.toInt - az.toInt) ≤ 3221225472) hrdSqB
  have hprod :
      (((px - ax) * (px - ax) + (py - ay) * (py - ay) + (pz - az) * (pz - az)) *
        (rDen * rDen)).toInt =
      ((px.toInt - ax.toInt) * (px.toInt - ax.toInt) +
       (py.toInt - ay.toInt) * (py.toInt - ay.toInt) +
       (pz.toInt - az.toInt) * (pz.toInt - az.toInt)) * (rDen.toInt * rDen.toInt) := by
    rw [bv64_mul_toInt (by rw [hu2, hrdSq]; omega) (by rw [hu2, hrdSq]; omega), hu2, hrdSq]
  exact ⟨hprod, hrnSq⟩

#assert_std3 bv32_sext64_ofInt_toInt
#assert_std3 bv64_ofInt_toInt
#assert_std3 bv64_eq_iff_toInt_eq
#assert_std3 bv64_add_toInt
#assert_std3 bv64_sub_toInt
#assert_std3 bv64_mul_toInt
#assert_std3 bv64_pos_range_check_iff
#assert_std3 bv64_sym_range_check_iff
#assert_std3 bv64_vec3_normSq_coord_toInt
#assert_std3 bv64_offset_plane_eq_iff
#assert_std3 bv64_diff_dot_toInt
#assert_std3 bv64_diff_cross_comp_toInt
#assert_std3 bv64_diff_rad_eq_toInt

end LeanQbe.T.Examples.BRep.Proofs
