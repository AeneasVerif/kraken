/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMathAlg
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Data.Rat.Lemmas
import Init.Grind
import Init.Omega

/-!
# Flagship Mathematical Proofs for `NativeBRepShellOffset` (`BRep/Proofs/ShellOffsetMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`100%` `#assert_std3`, all decls `<= 250` L, all public decls prefixed `shoff*` / `Shoff*`):
1. `shoff_isqrt_spec`, `shoff_sdiv_pos_mul_eq`, `shoff_offset_surf_valid`.
2. **`shoff_offset_surf_exact_dist`**: Across ALL 5 analytic surfaces (`Plane`, `Cylinder`,
   `Sphere`, `Torus`, Pythagorean `Cone`), `F_offset(p + t · n_unit(p)) = 0` in `CReal³`!
3. **`shoff_offset_csg_valid_and_monotone`**: Valid CSG offset produces a valid `VkabSolidDesc`
   with exact signed-distance leaf offset and exact finite-slab shift!
4. **`shoff_wire_miter_exact_dist_and_noninvert`**: Every miter vertex `V_i'` lies at exact
   signed perpendicular distance `t` from BOTH incident edges `L_{i-1}` and `L_i` in `CReal²`,
   with strict edge non-inversion and strictly positive 128-bit signed doubled area!
5. **`shoff_shell_box_volume_exact`**: Exact algebraic volume `V_shell = V_outer - V_inner > 0`
   and exact wall-thickness clearance on every remaining wall!
6. **`shoff_draft_plane_hinge_and_slope_exact`**: Every point on `L_hinge = Plane ∩ PartingPlane`
   satisfies `F_drafted(p) = 0` in `CReal³` and exact rational draft slope `tan(α) = d_num / d_den`!
7. **`shoff_draft_cyl_to_cone_exact`**: Valid `Cone`, parting-plane circle incidence in `CReal³`,
   and exact frustum cross-section radius `R(h) = R_cyl - h · d_num / d_den > 0`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Instance -/

private noncomputable def shoffMPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * shoffMPowNC x n

private noncomputable def shoffMZPowNC (x : CReal) : Int → CReal
  | .ofNat n => shoffMPowNC x n
  | .negSucc n => (shoffMPowNC x (n + 1))⁻¹

private theorem shoffM_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem shoffM_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private noncomputable local instance : Pow CReal Nat := ⟨shoffMPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨shoffMZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (shoffMPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  ofNat_eq_natCast _ := rfl
  zsmul_natCast_eq_nsmul n a := by
    change CReal.ofRat ((n : Int) : Rat) * a = CReal.ofRat (n : Rat) * a; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  intCast_ofNat _ := rfl
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (shoffMPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k => cases k with | zero => exact shoffM_inv_one.symm | succ _ => rfl
    | negSucc j => exact (shoffM_inv_inv (shoffMPowNC a (j + 1))).symm

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

/-! ## 1. Basic Integer Helpers: `isqrt`, `sdiv`, & `i128` -/

private theorem shoff_isqrtAux_spec :
    ∀ (fuel n lo hi : Nat),
      lo < hi → hi - lo ≤ 2 ^ fuel → lo * lo ≤ n → n < hi * hi →
      (shoffIsqrtAux n lo hi fuel) * (shoffIsqrtAux n lo hi fuel) ≤ n ∧
      n < (shoffIsqrtAux n lo hi fuel + 1) * (shoffIsqrtAux n lo hi fuel + 1)
  | 0, n, lo, hi, hlt, hdiff, hlo, hhi => by
      have heq : hi = lo + 1 := by simp at hdiff; omega
      subst heq; exact ⟨hlo, hhi⟩
  | fuel + 1, n, lo, hi, hlt, hdiff, hlo, hhi => by
      simp only [shoffIsqrtAux]
      by_cases h1 : lo + 1 < hi
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (lo + hi) / 2 * ((lo + hi) / 2) ≤ n
        · simp only [h2, ↓reduceIte]
          apply shoff_isqrtAux_spec fuel n ((lo + hi) / 2) hi (by omega)
          · have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
            omega
          · exact h2
          · exact hhi
        · simp only [h2, ↓reduceIte]
          apply shoff_isqrtAux_spec fuel n lo ((lo + hi) / 2) (by omega)
          · have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
            omega
          · exact hlo
          · omega
      · simp only [h1, ↓reduceIte]
        have heq : hi = lo + 1 := by omega
        subst heq; exact ⟨hlo, hhi⟩

public theorem shoff_isqrt_spec {n : Nat} (hn : n < 2 ^ 32) :
    shoffIsqrt n * shoffIsqrt n ≤ n ∧ n < (shoffIsqrt n + 1) * (shoffIsqrt n + 1) := by
  unfold shoffIsqrt
  by_cases h0 : n = 0
  · subst h0; decide
  · simp only [h0, ↓reduceIte]
    exact shoff_isqrtAux_spec 20 n 0 65536 (by omega) (by decide) (by omega) (by omega)

public theorem shoff_sdiv_pos_mul_eq {v : Int} {d : Nat} (_hd : 0 < d) :
    shoffSDivPos v d * (d : Int) = v ↔ (v.natAbs / d) * d = v.natAbs := by
  unfold shoffSDivPos
  by_cases hv : v < 0
  · rw [ite_eq_left hv]
    have hnat : -(v.natAbs : Int) = v := by omega
    constructor
    · intro h
      have h1 : -(((v.natAbs / d : Nat) : Int) * (d : Int)) = -(v.natAbs : Int) := by
        rw [← Int.neg_mul, hnat]; exact h
      have h2 := Int.neg_inj.mp h1
      rw [← Int.natCast_mul] at h2
      exact Int.ofNat.inj h2
    · intro h
      have h1 := congrArg (fun k : Nat => (k : Int)) h
      rw [Int.natCast_mul] at h1
      rw [Int.neg_mul, h1, hnat]
  · rw [ite_eq_right hv]
    have hnat : (v.natAbs : Int) = v := by omega
    constructor
    · intro h
      have h1 : (((v.natAbs / d) * d : Nat) : Int) = (v.natAbs : Int) := by
        rw [Int.natCast_mul, hnat]; exact h
      exact Int.ofNat.inj h1
    · intro h
      have h1 := congrArg (fun k : Nat => (k : Int)) h
      rw [Int.natCast_mul, hnat] at h1
      exact h1

public theorem shoff_sdiv_pos_of_dvd {v : Int} {d : Nat} (hd : 0 < d) (hdvd : d ∣ v.natAbs) :
    shoffSDivPos v d * (d : Int) = v := by
  rw [shoff_sdiv_pos_mul_eq hd]
  exact Nat.div_mul_cancel hdvd

public theorem shoff_sdiv_pos_bound {v : Int} {d : Nat} (_hd : 0 < d) :
    (shoffSDivPos v d).natAbs ≤ v.natAbs := by
  unfold shoffSDivPos
  by_cases hv : v < 0
  · simp only [hv, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.div_le_self _ _
  · simp only [hv, ↓reduceIte, Int.natAbs_natCast]; exact Nat.div_le_self _ _

public theorem shoff_i128_val_ofInt (v : Int) :
    vkabI128Val (vkabI128OfInt v) = v := by
  unfold vkabI128Val vkabI128OfInt
  dsimp only
  have hmod : 0 ≤ v % (2 ^ 64 : Int) := Int.emod_nonneg v (by decide)
  have htoNat : ((v % (2 ^ 64 : Int)).toNat : Int) = v % (2 ^ 64 : Int) := Int.toNat_of_nonneg hmod
  rw [htoNat]
  have hdiv : (2 ^ 64 : Int) * (v / (2 ^ 64 : Int)) + v % (2 ^ 64 : Int) = v :=
    Int.mul_ediv_add_emod v (2 ^ 64 : Int)
  have hsub : v - v % (2 ^ 64 : Int) = (v / (2 ^ 64 : Int)) * (2 ^ 64 : Int) := by omega
  rw [hsub, Int.mul_ediv_cancel _ (by decide)]
  omega

/-! ## 2. Export 1 Math: Analytic Surface Offset Validity & Exact `CReal³` Distance -/

/-- Exact offset of a valid analytic surface produces a valid `VkabSurfValid` surface. -/
public theorem shoff_offset_surf_valid {s : VkabSurfModel} {tNum : Int} {tDen : Nat}
    (hOk : ShoffOffsetSurfOk s tNum tDen) :
    VkabSurfValid (shoffOffsetSurf s tNum tDen) := by
  rcases hOk with ⟨hVal, _, _, _, hKind⟩
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨hid, hk, hsc1, hsc2, hcx, hcy, hcz,
    hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2,
    huu, hvv, hww, huv, hvw, hwu, hdet, hcs, hco, hto⟩
  unfold shoffOffsetSurf VkabSurfValid
  by_cases hP : s.kind = vkabSurfPlane
  · rw [ite_eq_left hP] at hKind ⊢
    rcases hKind with ⟨_, _, _, hcx', hcy', hcz'⟩
    exact ⟨hid, hk, hsc1, hsc2, hcx', hcy', hcz',
      hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2,
      huu, hvv, hww, huv, hvw, hwu, hdet, hcs, hco, hto⟩
  · rw [ite_eq_right hP] at hKind ⊢
    by_cases hCS : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere
    · rw [ite_eq_left hCS] at hKind ⊢
      rcases hKind with ⟨_, hpos, hle⟩
      have hNegB : -vkabCoordBound ≤ s.r1 + shoffSDivPos tNum tDen := by
        unfold vkabCoordBound; omega
      have hNotCo : s.kind ≠ vkabSurfCone := by rcases hCS with h | h <;> rw [h] <;> decide
      have hNotTo : s.kind ≠ vkabSurfTorus := by rcases hCS with h | h <;> rw [h] <;> decide
      exact ⟨hid, hk, hsc1, hsc2, hcx, hcy, hcz,
        hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, ⟨hNegB, hle⟩, hr2,
        huu, hvv, hww, huv, hvw, hwu, hdet, fun _ => hpos,
        fun h => False.elim (hNotCo h), fun h => False.elim (hNotTo h)⟩
    · rw [ite_eq_right hCS] at hKind ⊢
      by_cases hT : s.kind = vkabSurfTorus
      · rw [ite_eq_left hT] at hKind ⊢
        rcases hKind with ⟨_, hpos, hlt⟩
        have hr1le : s.r1 ≤ vkabCoordBound := hr1.2
        have hr2B : vkabInCoord (s.r2 + shoffSDivPos tNum tDen) := by
          unfold vkabInCoord vkabCoordBound at hr1le ⊢; omega
        have hNotCo : s.kind ≠ vkabSurfCone := by rw [hT]; decide
        exact ⟨hid, hk, hsc1, hsc2, hcx, hcy, hcz,
          hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2B,
          huu, hvv, hww, huv, hvw, hwu, hdet, hcs,
          fun h => False.elim (hNotCo h), fun _ => ⟨hpos, hlt⟩⟩
      · rw [ite_eq_right hT] at hKind ⊢
        rcases hKind with ⟨_, _, _, _, _, hcx', hcy', hcz'⟩
        exact ⟨hid, hk, hsc1, hsc2, hcx', hcy', hcz',
          hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1, hr2,
          huu, hvv, hww, huv, hvw, hwu, hdet, hcs, hco, hto⟩

private theorem shoff_unscale_dot {sc r a c : CReal}
    (hsc : sc ≠ 0) (h : (sc⁻¹ * a) * r = sc⁻¹ * c) : a * r = c := by
  rw [CReal.mul_assoc] at h
  exact shoff_cancel_left (fun h0 => by
    have h1 := CReal.mul_inv_cancel hsc; rw [h0, CReal.mul_zero] at h1
    exact CReal.one_ne_zero h1.symm) h

private theorem shoff_shift_scale_coord {lx na r t : CReal} (hr : r ≠ 0) (hna : na * r = lx) :
    lx + t * na - 0 = lx * (1 + t * r⁻¹) := by
  have h1 : na = lx * r⁻¹ := shoff_eq_of_mul_eq hr hna
  rw [h1, CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_zero, CReal.mul_add, CReal.mul_one,
    CReal.mul_comm t (lx * r⁻¹), CReal.mul_assoc, CReal.mul_comm r⁻¹ t]

private theorem shoff_offset_plane_dist {s : VkabSurfModel} {tNum : Int} {tDen : Nat}
    {p n : Pt3} (hP : s.kind = vkabSurfPlane) (hsc1 : 1 ≤ s.frameScale) (htD1 : 1 ≤ tDen)
    (hdx : shoffSDivPos (tNum * s.wx) (tDen * s.frameScale) * ((tDen * s.frameScale : Nat) : Int) =
      tNum * s.wx)
    (hdy : shoffSDivPos (tNum * s.wy) (tDen * s.frameScale) * ((tDen * s.frameScale : Nat) : Int) =
      tNum * s.wy)
    (hdz : shoffSDivPos (tNum * s.wz) (tDen * s.frameScale) * ((tDen * s.frameScale : Nat) : Int) =
      tNum * s.wz)
    (hOn : vkabSurfEvalReal s p = 0)
    (hN : n = ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx,
      (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy,
      (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz)) :
    vkabSurfEvalReal (shoffOffsetSurf s tNum tDen)
      (shoffAddScaled3 p (shoffOfInt tNum * (shoffOfNat tDen)⁻¹) n) = 0 := by
  have hscNe : shoffOfNat s.frameScale ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have htNe : shoffOfNat tDen ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hInv : (shoffOfNat tDen * shoffOfNat s.frameScale)⁻¹ =
      (shoffOfNat s.frameScale)⁻¹ * (shoffOfNat tDen)⁻¹ := shoff_inv_mul_inv htNe hscNe
  have mkD : ∀ w : Int,
      shoffSDivPos (tNum * w) (tDen * s.frameScale) * ((tDen * s.frameScale : Nat) : Int) =
        tNum * w →
      shoffOfInt (shoffSDivPos (tNum * w) (tDen * s.frameScale)) =
        (shoffOfInt tNum * (shoffOfNat tDen)⁻¹) * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt w) := by
    intro w hw
    have h := congrArg shoffOfInt hw
    rw [shoff_ofInt_mul, shoff_ofInt_mul, Int.natCast_mul, shoff_ofInt_mul,
      ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt] at h
    have hEq := shoff_eq_of_mul_eq (shoff_mul_ne_zero htNe hscNe) h
    rw [hEq, hInv]; clear hw h hEq; grind
  have h1 := mkD s.wx hdx; have h2 := mkD s.wy hdy; have h3 := mkD s.wz hdz
  unfold shoffOffsetSurf; rw [ite_eq_left hP]
  unfold vkabSurfEvalReal at hOn ⊢
  rw [hP] at hOn ⊢
  simp only [↓reduceIte, shoffAddScaled3] at hOn ⊢
  rw [hN]
  change (p.1 + _ * _ - shoffOfInt (s.cx + _)) * shoffOfInt s.wx +
    (p.2.1 + _ * _ - shoffOfInt (s.cy + _)) * shoffOfInt s.wy +
    (p.2.2 + _ * _ - shoffOfInt (s.cz + _)) * shoffOfInt s.wz = 0
  rw [shoff_ofInt_add, shoff_ofInt_add, shoff_ofInt_add, h1, h2, h3]
  have hCancel : ∀ a b : CReal, a + b - (shoffOfInt s.cx + b) = a - shoffOfInt s.cx := fun a b => by
    clear h1 h2 h3 hOn; grind
  have hSub : ∀ a c b : CReal, a + b - (c + b) = a - c := fun a c b => by
    clear h1 h2 h3 hOn hCancel; grind
  rw [hSub, hSub, hSub]; exact hOn

private theorem shoff_offset_cone_dist {s : VkabSurfModel} {tNum : Int} {tDen : Nat}
    {p n : Pt3} (hVal : VkabSurfValid s) (hCone : s.kind = vkabSurfCone) (htD1 : 1 ≤ tDen)
    (hPyth : shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs) *
      shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs) =
      s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)
    (hhPos : 0 < shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs))
    (hdx : let h := shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)
      shoffSDivPos (-(tNum * (h : Int)) * s.wx) (tDen * s.r1.natAbs * s.frameScale) *
        ((tDen * s.r1.natAbs * s.frameScale : Nat) : Int) = -(tNum * (h : Int)) * s.wx)
    (hdy : let h := shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)
      shoffSDivPos (-(tNum * (h : Int)) * s.wy) (tDen * s.r1.natAbs * s.frameScale) *
        ((tDen * s.r1.natAbs * s.frameScale : Nat) : Int) = -(tNum * (h : Int)) * s.wy)
    (hdz : let h := shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)
      shoffSDivPos (-(tNum * (h : Int)) * s.wz) (tDen * s.r1.natAbs * s.frameScale) *
        ((tDen * s.r1.natAbs * s.frameScale : Nat) : Int) = -(tNum * (h : Int)) * s.wz)
    (hOn : vkabSurfEvalReal s p = 0)
    (hzPos : (0 : CReal) < shoffDot3 (p.1 - shoffOfInt s.cx, p.2.1 - shoffOfInt s.cy,
        p.2.2 - shoffOfInt s.cz)
      ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx,
       (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy,
       (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz))
    (hnu : shoffDot3 n ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.ux,
        (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.uy,
        (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.uz) *
      (shoffOfInt s.r1 * shoffOfNat (shoffIsqrt
        (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)) *
        shoffDot3 (p.1 - shoffOfInt s.cx, p.2.1 - shoffOfInt s.cy, p.2.2 - shoffOfInt s.cz)
          ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz)) =
      shoffOfInt s.r2 * shoffOfInt s.r2 *
        shoffDot3 (p.1 - shoffOfInt s.cx, p.2.1 - shoffOfInt s.cy, p.2.2 - shoffOfInt s.cz)
          ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.ux,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.uy,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.uz))
    (hnv : shoffDot3 n ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.vx,
        (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.vy,
        (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.vz) *
      (shoffOfInt s.r1 * shoffOfNat (shoffIsqrt
        (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)) *
        shoffDot3 (p.1 - shoffOfInt s.cx, p.2.1 - shoffOfInt s.cy, p.2.2 - shoffOfInt s.cz)
          ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz)) =
      shoffOfInt s.r2 * shoffOfInt s.r2 *
        shoffDot3 (p.1 - shoffOfInt s.cx, p.2.1 - shoffOfInt s.cy, p.2.2 - shoffOfInt s.cz)
          ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.vx,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.vy,
           (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.vz))
    (hnw : shoffDot3 n ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx,
        (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy,
        (shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz) *
      shoffOfNat (shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)) =
      -shoffOfInt s.r1) :
    vkabSurfEvalReal (shoffOffsetSurf s tNum tDen)
      (shoffAddScaled3 p (shoffOfInt tNum * (shoffOfNat tDen)⁻¹) n) = 0 := by
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨_, _, hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hww, _, hvw, hwu, _, _, hco, _⟩
  have hr1Pos : 0 < s.r1 := (hco hCone).1
  have hr2Pos : 0 < s.r2 := (hco hCone).2
  let h := shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)
  let t : CReal := shoffOfInt tNum * (shoffOfNat tDen)⁻¹
  let sc : CReal := shoffOfNat s.frameScale
  let lx : CReal := (p.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
    (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy + (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz
  let ly : CReal := (p.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
    (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy + (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz
  let lz : CReal := (p.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
    (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy + (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz
  have hscNe : sc ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have htNe : shoffOfNat tDen ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hr1Ne : shoffOfInt s.r1 ≠ 0 := shoff_ofInt_ne_zero (by omega)
  have hhNe : shoffOfNat h ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hOn' : (shoffOfInt s.r2 * shoffOfInt s.r2) * (lx * lx + ly * ly) -
      (shoffOfInt s.r1 * shoffOfInt s.r1) * (lz * lz) = 0 := by
    unfold vkabSurfEvalReal at hOn; rw [hCone] at hOn
    simp only [show vkabSurfCone ≠ vkabSurfPlane by decide,
      show vkabSurfCone ≠ vkabSurfCylinder by decide, ↓reduceIte] at hOn
    exact hOn
  have hlzNe : lz ≠ 0 := by
    intro h0; dsimp only [shoffDot3] at hzPos
    rw [shoff_dot_scale_left] at hzPos
    change (0 : CReal) < sc⁻¹ * lz at hzPos
    rw [h0, CReal.mul_zero] at hzPos; exact hzPos.2 rfl
  have hPythR : shoffOfNat h * shoffOfNat h =
      shoffOfInt s.r1 * shoffOfInt s.r1 + shoffOfInt s.r2 * shoffOfInt s.r2 := by
    have hNat := congrArg (fun k : Nat => (k : Int)) hPyth
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hNat
    have hr1Eq : (s.r1.natAbs : Int) = s.r1 := by omega
    have hr2Eq : (s.r2.natAbs : Int) = s.r2 := by omega
    rw [hr1Eq, hr2Eq] at hNat
    have hR := congrArg shoffOfInt hNat
    simpa [shoff_ofInt_add, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using hR
  let dzS : CReal := -(t * shoffOfNat h * (shoffOfInt s.r1)⁻¹)
  have mkD : ∀ w : Int,
      shoffSDivPos (-(tNum * (h : Int)) * w) (tDen * s.r1.natAbs * s.frameScale) *
        ((tDen * s.r1.natAbs * s.frameScale : Nat) : Int) = -(tNum * (h : Int)) * w →
      shoffOfInt (shoffSDivPos (-(tNum * (h : Int)) * w) (tDen * s.r1.natAbs * s.frameScale)) =
        dzS * (sc⁻¹ * shoffOfInt w) := by
    intro w hw
    have hr1Abs : (s.r1.natAbs : Int) = s.r1 := by omega
    have h := congrArg shoffOfInt hw
    simp only [Int.natCast_mul, hr1Abs, shoff_ofInt_mul, shoff_ofInt_neg,
      ← shoff_ofNat_eq_ofInt] at h
    have hDenNe : shoffOfNat tDen * shoffOfInt s.r1 * sc ≠ 0 :=
      shoff_mul_ne_zero (shoff_mul_ne_zero htNe hr1Ne) hscNe
    have hEq := shoff_eq_of_mul_eq hDenNe h
    rw [hEq, shoff_inv_mul_inv (shoff_mul_ne_zero htNe hr1Ne) hscNe, shoff_inv_mul_inv htNe hr1Ne]
    dsimp only [dzS, t]
    clear hw h hEq hDenNe hOn' hPythR hOn hzPos hnu hnv hnw hdx hdy hdz; grind
  have h1 := mkD s.wx hdx; have h2 := mkD s.wy hdy; have h3 := mkD s.wz hdz
  have hWu : shoffOfInt s.wx * shoffOfInt s.ux + shoffOfInt s.wy * shoffOfInt s.uy +
      shoffOfInt s.wz * shoffOfInt s.uz = 0 := by
    have := congrArg shoffOfInt hwu
    simpa [shoff_ofInt_add, shoff_ofInt_mul, shoff_ofInt_zero] using this
  have hWv : shoffOfInt s.wx * shoffOfInt s.vx + shoffOfInt s.wy * shoffOfInt s.vy +
      shoffOfInt s.wz * shoffOfInt s.vz = 0 := by
    have := congrArg shoffOfInt hvw
    have h0 : shoffOfInt s.vx * shoffOfInt s.wx + shoffOfInt s.vy * shoffOfInt s.wy +
        shoffOfInt s.vz * shoffOfInt s.wz = 0 := by
      simpa [shoff_ofInt_add, shoff_ofInt_mul, shoff_ofInt_zero] using this
    rw [CReal.mul_comm (shoffOfInt s.vx), CReal.mul_comm (shoffOfInt s.vy),
      CReal.mul_comm (shoffOfInt s.vz)] at h0; exact h0
  have hWw : shoffOfInt s.wx * shoffOfInt s.wx + shoffOfInt s.wy * shoffOfInt s.wy +
      shoffOfInt s.wz * shoffOfInt s.wz = sc * sc := by
    have := congrArg shoffOfInt hww
    simpa [shoff_ofInt_add, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using this
  have hnu' : (n.1 * shoffOfInt s.ux + n.2.1 * shoffOfInt s.uy + n.2.2 * shoffOfInt s.uz) *
      (shoffOfInt s.r1 * shoffOfNat h * lz) = sc * (shoffOfInt s.r2 * shoffOfInt s.r2 * lx) := by
    dsimp only [shoffDot3] at hnu
    rw [shoff_dot_scale_left, shoff_dot_scale_left, shoff_dot_scale_left] at hnu
    have hL : sc⁻¹ * (n.1 * shoffOfInt s.ux + n.2.1 * shoffOfInt s.uy + n.2.2 * shoffOfInt s.uz) *
        (shoffOfInt s.r1 * shoffOfNat h * (sc⁻¹ * lz)) =
        (sc⁻¹ * sc⁻¹) * ((n.1 * shoffOfInt s.ux + n.2.1 * shoffOfInt s.uy +
          n.2.2 * shoffOfInt s.uz) * (shoffOfInt s.r1 * shoffOfNat h * lz)) := by
      clear hnu; grind
    have hR : shoffOfInt s.r2 * shoffOfInt s.r2 * (sc⁻¹ * lx) =
        (sc⁻¹ * sc⁻¹) * (sc * (shoffOfInt s.r2 * shoffOfInt s.r2 * lx)) := by
      have hsc1' := shoff_inv_mul_self hscNe
      calc shoffOfInt s.r2 * shoffOfInt s.r2 * (sc⁻¹ * lx) =
          1 * (sc⁻¹ * (shoffOfInt s.r2 * shoffOfInt s.r2 * lx)) := by clear hnu hL hsc1'; grind
        _ = (sc⁻¹ * sc) * (sc⁻¹ * (shoffOfInt s.r2 * shoffOfInt s.r2 * lx)) := by rw [hsc1']
        _ = (sc⁻¹ * sc⁻¹) * (sc * (shoffOfInt s.r2 * shoffOfInt s.r2 * lx)) := by
            clear hnu hL hsc1'; grind
    rw [hL, hR] at hnu
    have hInvNe : sc⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel hscNe; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    exact shoff_cancel_left (shoff_mul_ne_zero hInvNe hInvNe) hnu
  have hnv' : (n.1 * shoffOfInt s.vx + n.2.1 * shoffOfInt s.vy + n.2.2 * shoffOfInt s.vz) *
      (shoffOfInt s.r1 * shoffOfNat h * lz) = sc * (shoffOfInt s.r2 * shoffOfInt s.r2 * ly) := by
    dsimp only [shoffDot3] at hnv
    rw [shoff_dot_scale_left, shoff_dot_scale_left, shoff_dot_scale_left] at hnv
    have hL : sc⁻¹ * (n.1 * shoffOfInt s.vx + n.2.1 * shoffOfInt s.vy + n.2.2 * shoffOfInt s.vz) *
        (shoffOfInt s.r1 * shoffOfNat h * (sc⁻¹ * lz)) =
        (sc⁻¹ * sc⁻¹) * ((n.1 * shoffOfInt s.vx + n.2.1 * shoffOfInt s.vy +
          n.2.2 * shoffOfInt s.vz) * (shoffOfInt s.r1 * shoffOfNat h * lz)) := by
      clear hnv; grind
    have hR : shoffOfInt s.r2 * shoffOfInt s.r2 * (sc⁻¹ * ly) =
        (sc⁻¹ * sc⁻¹) * (sc * (shoffOfInt s.r2 * shoffOfInt s.r2 * ly)) := by
      have hsc1' := shoff_inv_mul_self hscNe
      calc shoffOfInt s.r2 * shoffOfInt s.r2 * (sc⁻¹ * ly) =
          1 * (sc⁻¹ * (shoffOfInt s.r2 * shoffOfInt s.r2 * ly)) := by clear hnv hL hsc1'; grind
        _ = (sc⁻¹ * sc) * (sc⁻¹ * (shoffOfInt s.r2 * shoffOfInt s.r2 * ly)) := by rw [hsc1']
        _ = (sc⁻¹ * sc⁻¹) * (sc * (shoffOfInt s.r2 * shoffOfInt s.r2 * ly)) := by
            clear hnv hL hsc1'; grind
    rw [hL, hR] at hnv
    have hInvNe : sc⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel hscNe; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    exact shoff_cancel_left (shoff_mul_ne_zero hInvNe hInvNe) hnv
  have hnw' : (n.1 * shoffOfInt s.wx + n.2.1 * shoffOfInt s.wy + n.2.2 * shoffOfInt s.wz) *
      shoffOfNat h = -(sc * shoffOfInt s.r1) := by
    dsimp only [shoffDot3] at hnw
    rw [shoff_dot_scale_left] at hnw
    have h1 := congrArg (sc * ·) hnw
    have hL : sc * (sc⁻¹ * (n.1 * shoffOfInt s.wx + n.2.1 * shoffOfInt s.wy +
        n.2.2 * shoffOfInt s.wz) * shoffOfNat h) =
        (sc * sc⁻¹) * ((n.1 * shoffOfInt s.wx + n.2.1 * shoffOfInt s.wy +
          n.2.2 * shoffOfInt s.wz) * shoffOfNat h) := by clear h1 hnw; grind
    rw [hL, CReal.mul_inv_cancel hscNe, CReal.one_mul] at h1
    rw [h1]; clear h1 hL hnw; grind
  let kc : CReal := 1 + t * sc * (shoffOfInt s.r2 * shoffOfInt s.r2) *
    (shoffOfInt s.r1 * shoffOfNat h * lz)⁻¹
  have hDenKc : shoffOfInt s.r1 * shoffOfNat h * lz ≠ 0 :=
    shoff_mul_ne_zero (shoff_mul_ne_zero hr1Ne hhNe) hlzNe
  have hLx' : (p.1 + t * n.1 - (shoffOfInt s.cx + dzS * (sc⁻¹ * shoffOfInt s.wx))) *
      shoffOfInt s.ux +
    (p.2.1 + t * n.2.1 - (shoffOfInt s.cy + dzS * (sc⁻¹ * shoffOfInt s.wy))) * shoffOfInt s.uy +
    (p.2.2 + t * n.2.2 - (shoffOfInt s.cz + dzS * (sc⁻¹ * shoffOfInt s.wz))) * shoffOfInt s.uz =
      lx * kc := by
    rw [shoff_local_shift_eq]
    have hdc : dzS * (sc⁻¹ * shoffOfInt s.wx) * shoffOfInt s.ux +
        dzS * (sc⁻¹ * shoffOfInt s.wy) * shoffOfInt s.uy +
        dzS * (sc⁻¹ * shoffOfInt s.wz) * shoffOfInt s.uz =
        (dzS * sc⁻¹) * (shoffOfInt s.wx * shoffOfInt s.ux + shoffOfInt s.wy * shoffOfInt s.uy +
          shoffOfInt s.wz * shoffOfInt s.uz) := by clear hWu; grind
    rw [hdc, hWu, CReal.mul_zero, shoff_eq_of_mul_eq hDenKc hnu']
    dsimp only [lx, kc]; clear hdc hWu hnu'; grind
  have hLy' : (p.1 + t * n.1 - (shoffOfInt s.cx + dzS * (sc⁻¹ * shoffOfInt s.wx))) *
      shoffOfInt s.vx +
    (p.2.1 + t * n.2.1 - (shoffOfInt s.cy + dzS * (sc⁻¹ * shoffOfInt s.wy))) * shoffOfInt s.vy +
    (p.2.2 + t * n.2.2 - (shoffOfInt s.cz + dzS * (sc⁻¹ * shoffOfInt s.wz))) * shoffOfInt s.vz =
      ly * kc := by
    rw [shoff_local_shift_eq]
    have hdc : dzS * (sc⁻¹ * shoffOfInt s.wx) * shoffOfInt s.vx +
        dzS * (sc⁻¹ * shoffOfInt s.wy) * shoffOfInt s.vy +
        dzS * (sc⁻¹ * shoffOfInt s.wz) * shoffOfInt s.vz =
        (dzS * sc⁻¹) * (shoffOfInt s.wx * shoffOfInt s.vx + shoffOfInt s.wy * shoffOfInt s.vy +
          shoffOfInt s.wz * shoffOfInt s.vz) := by clear hWv; grind
    rw [hdc, hWv, CReal.mul_zero, shoff_eq_of_mul_eq hDenKc hnv']
    dsimp only [ly, kc]; clear hdc hWv hnv'; grind
  have hLz' : (p.1 + t * n.1 - (shoffOfInt s.cx + dzS * (sc⁻¹ * shoffOfInt s.wx))) *
      shoffOfInt s.wx +
    (p.2.1 + t * n.2.1 - (shoffOfInt s.cy + dzS * (sc⁻¹ * shoffOfInt s.wy))) * shoffOfInt s.wy +
    (p.2.2 + t * n.2.2 - (shoffOfInt s.cz + dzS * (sc⁻¹ * shoffOfInt s.wz))) * shoffOfInt s.wz =
      lz * kc := by
    rw [shoff_local_shift_eq]
    have hdc : dzS * (sc⁻¹ * shoffOfInt s.wx) * shoffOfInt s.wx +
        dzS * (sc⁻¹ * shoffOfInt s.wy) * shoffOfInt s.wy +
        dzS * (sc⁻¹ * shoffOfInt s.wz) * shoffOfInt s.wz = dzS * sc := by
      have h1 : dzS * (sc⁻¹ * shoffOfInt s.wx) * shoffOfInt s.wx +
          dzS * (sc⁻¹ * shoffOfInt s.wy) * shoffOfInt s.wy +
          dzS * (sc⁻¹ * shoffOfInt s.wz) * shoffOfInt s.wz =
          (dzS * sc⁻¹) * (shoffOfInt s.wx * shoffOfInt s.wx + shoffOfInt s.wy * shoffOfInt s.wy +
            shoffOfInt s.wz * shoffOfInt s.wz) := by clear hWw; grind
      rw [h1, hWw]
      calc dzS * sc⁻¹ * (sc * sc) = dzS * (sc⁻¹ * sc) * sc := by clear h1 hWw; grind
        _ = dzS * 1 * sc := by rw [shoff_inv_mul_self hscNe]
        _ = dzS * sc := by rw [CReal.mul_one]
    rw [hdc, shoff_eq_of_mul_eq hhNe hnw']
    exact shoff_cone_z_scale_alg hr1Ne hhNe hlzNe hPythR
  have hNotP : s.kind ≠ vkabSurfPlane := by rw [hCone]; decide
  have hNotCS : ¬(s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) := by
    intro h0; rcases h0 with h0 | h0 <;> rw [hCone] at h0 <;> revert h0 <;> decide
  have hNotT : s.kind ≠ vkabSurfTorus := by rw [hCone]; decide
  unfold shoffOffsetSurf
  rw [ite_eq_right hNotP, ite_eq_right hNotCS, ite_eq_right hNotT]
  unfold vkabSurfEvalReal
  simp only [hCone, show vkabSurfCone ≠ vkabSurfPlane by decide,
    show vkabSurfCone ≠ vkabSurfCylinder by decide, ↓reduceIte, shoffAddScaled3]
  change (shoffOfInt s.r2 * shoffOfInt s.r2) *
      (((p.1 + t * n.1 - shoffOfInt (s.cx + _)) * shoffOfInt s.ux +
        (p.2.1 + t * n.2.1 - shoffOfInt (s.cy + _)) * shoffOfInt s.uy +
        (p.2.2 + t * n.2.2 - shoffOfInt (s.cz + _)) * shoffOfInt s.uz) *
       ((p.1 + t * n.1 - shoffOfInt (s.cx + _)) * shoffOfInt s.ux +
        (p.2.1 + t * n.2.1 - shoffOfInt (s.cy + _)) * shoffOfInt s.uy +
        (p.2.2 + t * n.2.2 - shoffOfInt (s.cz + _)) * shoffOfInt s.uz) +
       ((p.1 + t * n.1 - shoffOfInt (s.cx + _)) * shoffOfInt s.vx +
        (p.2.1 + t * n.2.1 - shoffOfInt (s.cy + _)) * shoffOfInt s.vy +
        (p.2.2 + t * n.2.2 - shoffOfInt (s.cz + _)) * shoffOfInt s.vz) *
       ((p.1 + t * n.1 - shoffOfInt (s.cx + _)) * shoffOfInt s.vx +
        (p.2.1 + t * n.2.1 - shoffOfInt (s.cy + _)) * shoffOfInt s.vy +
        (p.2.2 + t * n.2.2 - shoffOfInt (s.cz + _)) * shoffOfInt s.vz)) -
    (shoffOfInt s.r1 * shoffOfInt s.r1) *
      (((p.1 + t * n.1 - shoffOfInt (s.cx + _)) * shoffOfInt s.wx +
        (p.2.1 + t * n.2.1 - shoffOfInt (s.cy + _)) * shoffOfInt s.wy +
        (p.2.2 + t * n.2.2 - shoffOfInt (s.cz + _)) * shoffOfInt s.wz) *
       ((p.1 + t * n.1 - shoffOfInt (s.cx + _)) * shoffOfInt s.wx +
        (p.2.1 + t * n.2.1 - shoffOfInt (s.cy + _)) * shoffOfInt s.wy +
        (p.2.2 + t * n.2.2 - shoffOfInt (s.cz + _)) * shoffOfInt s.wz)) = 0
  rw [shoff_ofInt_add, shoff_ofInt_add, shoff_ofInt_add, h1, h2, h3, hLx', hLy', hLz']
  have hFac : (shoffOfInt s.r2 * shoffOfInt s.r2) * (lx * kc * (lx * kc) + ly * kc * (ly * kc)) -
      (shoffOfInt s.r1 * shoffOfInt s.r1) * (lz * kc * (lz * kc)) =
      (kc * kc) * ((shoffOfInt s.r2 * shoffOfInt s.r2) * (lx * lx + ly * ly) -
        (shoffOfInt s.r1 * shoffOfInt s.r1) * (lz * lz)) := by
    clear hOn' hLx' hLy' hLz' h1 h2 h3; grind
  rw [hFac, hOn', CReal.mul_zero]

/-- **[FLAGSHIP THEOREM 1]** Across ALL 5 analytic surfaces (`Plane`, `Cylinder`, `Sphere`,
`Torus`, Pythagorean `Cone`), every point `p` on `F_s(p) = 0` shifted by `t · n_unit(p)` along
its unit outward normal lies identically on `F_{offset}(p + t · n_unit(p)) = 0` in `CReal³`! -/
public theorem shoff_offset_surf_exact_dist
    {s : VkabSurfModel} {tNum : Int} {tDen : Nat}
    (hOk : ShoffOffsetSurfOk s tNum tDen)
    {p n : Pt3} (hOn : vkabSurfEvalReal s p = 0)
    (hNorm : ShoffUnitNormal s p n) :
    let t : CReal := shoffOfInt tNum * (shoffOfNat tDen)⁻¹
    vkabSurfEvalReal (shoffOffsetSurf s tNum tDen) (shoffAddScaled3 p t n) = 0 := by
  rcases hOk with ⟨hVal, _, htDen1, _, hKind⟩
  have hValCopy := hVal
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨_, hk, hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hcs, _, hto⟩
  have hscNe : shoffOfNat s.frameScale ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have htNe : shoffOfNat tDen ≠ 0 := shoff_ofNat_ne_zero (by omega)
  let t : CReal := shoffOfInt tNum * (shoffOfNat tDen)⁻¹
  let sc : CReal := shoffOfNat s.frameScale
  let lx : CReal := (p.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
    (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy + (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz
  let ly : CReal := (p.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
    (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy + (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz
  let lz : CReal := (p.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
    (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy + (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz
  rcases hNorm with ⟨_, hN⟩
  by_cases hP : s.kind = vkabSurfPlane
  · rw [ite_eq_left hP] at hKind hN
    rcases hKind with ⟨hdx, hdy, hdz, _, _, _⟩
    exact shoff_offset_plane_dist hP hsc1 htDen1 hdx hdy hdz hOn hN
  · rw [ite_eq_right hP] at hKind hN
    by_cases hCyl : s.kind = vkabSurfCylinder
    · have hCS : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere := Or.inl hCyl
      rw [ite_eq_left hCS] at hKind; rw [ite_eq_left hCyl] at hN
      rcases hKind with ⟨hdt, _, _⟩; rcases hN with ⟨hnu, hnv, _⟩
      have hr1Ne : shoffOfInt s.r1 ≠ 0 := shoff_ofInt_ne_zero (by have := hcs hCS; omega)
      have hdtEq : shoffOfInt (shoffSDivPos tNum tDen) = t := by
        have h := congrArg shoffOfInt hdt
        rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] at h
        exact shoff_eq_of_mul_eq htNe h
      have hOn' : lx * lx + ly * ly - (sc * shoffOfInt s.r1) * (sc * shoffOfInt s.r1) = 0 := by
        unfold vkabSurfEvalReal at hOn; rw [ite_eq_right hP, ite_eq_left hCyl] at hOn; exact hOn
      dsimp only [shoffDot3] at hnu hnv
      rw [shoff_dot_scale_left, shoff_dot_scale_left] at hnu hnv
      have hnu' := shoff_unscale_dot hscNe hnu
      have hnv' := shoff_unscale_dot hscNe hnv
      unfold shoffOffsetSurf; dsimp only; rw [ite_eq_right hP, ite_eq_left hCS]
      unfold vkabSurfEvalReal; dsimp only [shoffAddScaled3]; rw [ite_eq_right hP, ite_eq_left hCyl]
      change ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
          (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
          (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz) *
        ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
          (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
          (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz) +
        ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
          (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
          (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz) *
        ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
          (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
          (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz) -
        (sc * shoffOfInt (s.r1 + shoffSDivPos tNum tDen)) *
          (sc * shoffOfInt (s.r1 + shoffSDivPos tNum tDen)) = 0
      have hLx' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
          (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
          (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz =
          lx * (1 + t * (shoffOfInt s.r1)⁻¹) := by
        have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
          (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.ux) (shoffOfInt s.uy)
          (shoffOfInt s.uz) t
        simp only [CReal.add_zero, CReal.zero_mul] at hS
        rw [hS]; exact shoff_shift_scale_coord hr1Ne hnu'
      have hLy' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
          (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
          (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz =
          ly * (1 + t * (shoffOfInt s.r1)⁻¹) := by
        have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
          (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.vx) (shoffOfInt s.vy)
          (shoffOfInt s.vz) t
        simp only [CReal.add_zero, CReal.zero_mul] at hS
        rw [hS]; exact shoff_shift_scale_coord hr1Ne hnv'
      rw [hLx', hLy', shoff_ofInt_add, hdtEq]
      exact shoff_cyl_offset_alg hr1Ne hOn'
    · rw [ite_eq_right hCyl] at hN
      by_cases hSph : s.kind = vkabSurfSphere
      · have hCS : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere := Or.inr hSph
        have hConeNe : s.kind ≠ vkabSurfCone := by rw [hSph]; decide
        rw [ite_eq_left hCS] at hKind; rw [ite_eq_left hSph] at hN
        rcases hKind with ⟨hdt, _, _⟩; rcases hN with ⟨hnu, hnv, hnw⟩
        have hr1Ne : shoffOfInt s.r1 ≠ 0 := shoff_ofInt_ne_zero (by have := hcs hCS; omega)
        have hdtEq : shoffOfInt (shoffSDivPos tNum tDen) = t := by
          have h := congrArg shoffOfInt hdt
          rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] at h
          exact shoff_eq_of_mul_eq htNe h
        have hOn' : lx * lx + ly * ly + lz * lz -
            (sc * shoffOfInt s.r1) * (sc * shoffOfInt s.r1) = 0 := by
          unfold vkabSurfEvalReal at hOn
          rw [ite_eq_right hP, ite_eq_right hCyl, ite_eq_right hConeNe, ite_eq_left hSph] at hOn;
          exact hOn
        dsimp only [shoffDot3] at hnu hnv hnw
        rw [shoff_dot_scale_left, shoff_dot_scale_left] at hnu hnv hnw
        have hnu' := shoff_unscale_dot hscNe hnu
        have hnv' := shoff_unscale_dot hscNe hnv
        have hnw' := shoff_unscale_dot hscNe hnw
        unfold shoffOffsetSurf; dsimp only; rw [ite_eq_right hP, ite_eq_left hCS]
        unfold vkabSurfEvalReal; dsimp only [shoffAddScaled3]
        rw [ite_eq_right hP, ite_eq_right hCyl, ite_eq_right hConeNe, ite_eq_left hSph]
        change ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz) *
          ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz) +
          ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz) *
          ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz) +
          ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz) *
          ((p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz) -
          (sc * shoffOfInt (s.r1 + shoffSDivPos tNum tDen)) *
            (sc * shoffOfInt (s.r1 + shoffSDivPos tNum tDen)) = 0
        have hLx' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz =
            lx * (1 + t * (shoffOfInt s.r1)⁻¹) := by
          have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
            (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.ux) (shoffOfInt s.uy)
            (shoffOfInt s.uz) t
          simp only [CReal.add_zero, CReal.zero_mul] at hS
          rw [hS]; exact shoff_shift_scale_coord hr1Ne hnu'
        have hLy' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz =
            ly * (1 + t * (shoffOfInt s.r1)⁻¹) := by
          have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
            (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.vx) (shoffOfInt s.vy)
            (shoffOfInt s.vz) t
          simp only [CReal.add_zero, CReal.zero_mul] at hS
          rw [hS]; exact shoff_shift_scale_coord hr1Ne hnv'
        have hLz' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
            (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
            (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz =
            lz * (1 + t * (shoffOfInt s.r1)⁻¹) := by
          have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
            (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.wx) (shoffOfInt s.wy)
            (shoffOfInt s.wz) t
          simp only [CReal.add_zero, CReal.zero_mul] at hS
          rw [hS]; exact shoff_shift_scale_coord hr1Ne hnw'
        rw [hLx', hLy', hLz', shoff_ofInt_add, hdtEq]
        exact shoff_sph_offset_alg hr1Ne hOn'
      · have hCS : ¬(s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) := by
          intro h; rcases h with h | h <;> contradiction
        rw [ite_eq_right hCS] at hKind; rw [ite_eq_right hSph] at hN
        by_cases hTor : s.kind = vkabSurfTorus
        · have hConeNe : s.kind ≠ vkabSurfCone := by rw [hTor]; decide
          rw [ite_eq_left hTor] at hKind; rw [ite_eq_right hConeNe] at hN
          rcases hKind with ⟨hdt, _, _⟩
          rcases hN with ⟨rho, hrhoPos, hrhoSq, htorEq, hnu, hnv, hnw⟩
          have hr2Ne : shoffOfInt s.r2 ≠ 0 := shoff_ofInt_ne_zero (by have := (hto hTor).1; omega)
          have hrhoNe : rho ≠ 0 := fun h => hrhoPos.2 h.symm
          have hdtEq : shoffOfInt (shoffSDivPos tNum tDen) = t := by
            have h := congrArg shoffOfInt hdt
            rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] at h
            exact shoff_eq_of_mul_eq htNe h
          dsimp only [shoffDot3] at hrhoSq htorEq hnu hnv hnw
          rw [shoff_dot_scale_left, shoff_dot_scale_left] at hrhoSq
          rw [shoff_dot_scale_left] at htorEq
          have hnu' : (n.1 * shoffOfInt s.ux + n.2.1 * shoffOfInt s.uy + n.2.2 * shoffOfInt s.uz) *
              (shoffOfInt s.r2 * rho) = (rho - shoffOfInt s.r1) * lx := by
            rw [shoff_dot_scale_left, shoff_dot_scale_left] at hnu
            have h1 : (rho - shoffOfInt s.r1) * (sc⁻¹ * lx) =
                sc⁻¹ * ((rho - shoffOfInt s.r1) * lx) := by clear hnu; grind
            rw [h1, CReal.mul_assoc] at hnu
            have hInvNe : sc⁻¹ ≠ 0 := fun h0 => by
              have h2 := CReal.mul_inv_cancel hscNe; rw [h0, CReal.mul_zero] at h2
              exact CReal.one_ne_zero h2.symm
            exact shoff_cancel_left hInvNe hnu
          have hnv' : (n.1 * shoffOfInt s.vx + n.2.1 * shoffOfInt s.vy + n.2.2 * shoffOfInt s.vz) *
              (shoffOfInt s.r2 * rho) = (rho - shoffOfInt s.r1) * ly := by
            rw [shoff_dot_scale_left, shoff_dot_scale_left] at hnv
            have h1 : (rho - shoffOfInt s.r1) * (sc⁻¹ * ly) =
                sc⁻¹ * ((rho - shoffOfInt s.r1) * ly) := by clear hnv; grind
            rw [h1, CReal.mul_assoc] at hnv
            have hInvNe : sc⁻¹ ≠ 0 := fun h0 => by
              have h2 := CReal.mul_inv_cancel hscNe; rw [h0, CReal.mul_zero] at h2
              exact CReal.one_ne_zero h2.symm
            exact shoff_cancel_left hInvNe hnv
          have hnw' : (n.1 * shoffOfInt s.wx + n.2.1 * shoffOfInt s.wy + n.2.2 * shoffOfInt s.wz) *
              shoffOfInt s.r2 = lz := by
            rw [shoff_dot_scale_left, shoff_dot_scale_left] at hnw;
            exact shoff_unscale_dot hscNe hnw
          have hRho2 : lx * lx + ly * ly = sc * sc * (rho * rho) := by
            have h1 := congrArg (sc * sc * ·) hrhoSq
            have hR : sc * sc * ((sc⁻¹ * lx) * (sc⁻¹ * lx) + (sc⁻¹ * ly) * (sc⁻¹ * ly)) =
                ((sc⁻¹ * sc⁻¹) * (sc * sc)) * (lx * lx + ly * ly) := by clear h1 hrhoSq; grind
            rw [hR, shoff_inv2_mul_sq hscNe, CReal.one_mul] at h1
            exact h1.symm
          have hLz2 : lz * lz = sc * sc * (shoffOfInt s.r2 * shoffOfInt s.r2 -
              (rho - shoffOfInt s.r1) * (rho - shoffOfInt s.r1)) := by
            have hZ : (sc⁻¹ * lz) * (sc⁻¹ * lz) = shoffOfInt s.r2 * shoffOfInt s.r2 -
                (rho - shoffOfInt s.r1) * (rho - shoffOfInt s.r1) := by
              clear hRho2 hnu' hnv' hnw'; grind
            have h1 := congrArg (sc * sc * ·) hZ
            have hL : sc * sc * ((sc⁻¹ * lz) * (sc⁻¹ * lz)) =
                ((sc⁻¹ * sc⁻¹) * (sc * sc)) * (lz * lz) := by clear h1 hZ; grind
            rw [hL, shoff_inv2_mul_sq hscNe, CReal.one_mul] at h1; exact h1
          let kxy : CReal := 1 + t * (rho - shoffOfInt s.r1) * (shoffOfInt s.r2 * rho)⁻¹
          let kz : CReal := 1 + t * (shoffOfInt s.r2)⁻¹
          have hR2Rho : shoffOfInt s.r2 * rho ≠ 0 := shoff_mul_ne_zero hr2Ne hrhoNe
          have hLx' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
              (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
              (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz = lx * kxy := by
            have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
              (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.ux) (shoffOfInt s.uy)
              (shoffOfInt s.uz) t
            simp only [CReal.add_zero, CReal.zero_mul] at hS
            rw [hS, shoff_eq_of_mul_eq hR2Rho hnu']
            dsimp only [lx, kxy]; clear hS hnu' hnv' hnw' hRho2 hLz2; grind
          have hLy' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
              (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
              (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz = ly * kxy := by
            have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
              (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.vx) (shoffOfInt s.vy)
              (shoffOfInt s.vz) t
            simp only [CReal.add_zero, CReal.zero_mul] at hS
            rw [hS, shoff_eq_of_mul_eq hR2Rho hnv']
            dsimp only [ly, kxy]; clear hS hnu' hnv' hnw' hRho2 hLz2 hLx'; grind
          have hLz' : (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
              (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
              (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz = lz * kz := by
            have hS := shoff_local_shift_eq p.1 p.2.1 p.2.2 (shoffOfInt s.cx) (shoffOfInt s.cy)
              (shoffOfInt s.cz) 0 0 0 n.1 n.2.1 n.2.2 (shoffOfInt s.wx) (shoffOfInt s.wy)
              (shoffOfInt s.wz) t
            simp only [CReal.add_zero, CReal.zero_mul] at hS
            rw [hS]; exact shoff_shift_scale_coord hr2Ne hnw'
          unfold shoffOffsetSurf; dsimp only;
          rw [ite_eq_right hP, ite_eq_right hCS, ite_eq_left hTor]
          unfold vkabSurfEvalReal; dsimp only [shoffAddScaled3]
          rw [ite_eq_right hP, ite_eq_right hCyl, ite_eq_right hConeNe, ite_eq_right hSph]
          change let lx' := (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.ux +
              (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.uy +
              (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.uz
            let ly' := (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.vx +
              (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.vy +
              (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.vz
            let lz' := (p.1 + t * n.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
              (p.2.1 + t * n.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
              (p.2.2 + t * n.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz
            let rho2 := lx' * lx' + ly' * ly'
            let sr1 := sc * shoffOfInt s.r1
            let sr2 := sc * shoffOfInt (s.r2 + shoffSDivPos tNum tDen)
            let q := rho2 + lz' * lz' + sr1 * sr1 - sr2 * sr2
            q * q - ((4 : CReal) * (sr1 * sr1)) * rho2 = 0
          dsimp only; rw [hLx', hLy', hLz', shoff_ofInt_add, hdtEq]
          exact shoff_torus_offset_alg hr2Ne hrhoNe hRho2 hLz2
        · have hCone : s.kind = vkabSurfCone := by
            unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere vkabSurfTorus at *
            omega
          rw [ite_eq_right hTor] at hKind; rw [ite_eq_left hCone] at hN
          rcases hKind with ⟨hPyth, hhPos, hdx, hdy, hdz, _, _, _⟩
          rcases hN with ⟨hzPos, hnu, hnv, hnw⟩
          exact shoff_offset_cone_dist hValCopy hCone htDen1 hPyth hhPos hdx hdy hdz hOn
            hzPos hnu hnv hnw

/-! ## 3. Export 2 Math: CSG Solid Offset Validity & Half-Space / Slab Shift -/

/-- **[FLAGSHIP THEOREM 2]** Valid CSG solid offset produces a valid `VkabSolidDescValid` solid
whose every leaf surface satisfies exact constant-distance offset (`shoff_offset_surf_exact_dist`)
and whose every finite axial slab shifts by exact `± sc * t` in world coordinates! -/
public theorem shoff_offset_csg_valid_and_monotone
    {sol : VkabSolidDescModel} {tNum : Int} {tDen sCap nCap : Nat}
    (hOk : ShoffOffsetCsgOk sol tNum tDen sCap nCap) :
    let outSol := shoffOffsetCsg sol tNum tDen
    VkabSolidDescValid outSol ∧
    (∀ (i : Nat) (hi : i < sol.surfs.length) (p n : Pt3),
      let s := sol.surfs[i]'hi
      vkabSurfEvalReal s p = 0 → ShoffUnitNormal s p n →
      vkabSurfEvalReal (outSol.surfs.getD i default)
        (shoffAddScaled3 p (shoffOfInt tNum * (shoffOfNat tDen)⁻¹) n) = 0) ∧
    (∀ (j : Nat) (hj : j < sol.nodes.length),
      let nd := sol.nodes[j]'hj
      nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      let sIn := sol.surfs.getD nd.leftIdx default
      let sOut := outSol.surfs.getD nd.leftIdx default
      let ndOut := outSol.nodes.getD j default
      let dt : CReal := shoffOfInt tNum * (shoffOfNat tDen)⁻¹ * shoffOfNat sIn.frameScale
      let effDt : CReal := if nd.rightIdx = 0 then dt else -dt
      ∀ p : Pt3,
        let lzIn := (p.1 - shoffOfInt sIn.cx) * shoffOfInt sIn.wx +
          (p.2.1 - shoffOfInt sIn.cy) * shoffOfInt sIn.wy +
          (p.2.2 - shoffOfInt sIn.cz) * shoffOfInt sIn.wz
        let lzOut := (p.1 - shoffOfInt sOut.cx) * shoffOfInt sOut.wx +
          (p.2.1 - shoffOfInt sOut.cy) * shoffOfInt sOut.wy +
          (p.2.2 - shoffOfInt sOut.cz) * shoffOfInt sOut.wz
        (shoffOfInt ndOut.zLo ≤ lzOut ∧ lzOut ≤ shoffOfInt ndOut.zHi) ↔
          (shoffOfInt nd.zLo - effDt ≤ lzIn ∧ lzIn ≤ shoffOfInt nd.zHi + effDt)) := by
  rcases hOk with ⟨htN, htD1, htD2, hns1, hns2, hnn1, hnn2, _, _, hSurfs, hNodes⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simpa [shoffOffsetCsg] using hns1, by simpa [shoffOffsetCsg] using hns2,
      by simpa [shoffOffsetCsg] using hnn1, by simpa [shoffOffsetCsg] using hnn2, ?_⟩
    intro i hi
    have hi0 : i < sol.nodes.length := by simpa [shoffOffsetCsg] using hi
    have hnd := hNodes i hi0
    rcases hnd with ⟨hV, hSl⟩
    have hGetN : (shoffOffsetCsg sol tNum tDen).nodes[i]'hi =
        shoffOffsetCsgNode sol.surfs tNum tDen (sol.nodes[i]'hi0) := by
      simp [shoffOffsetCsg]
    dsimp only; rw [hGetN]
    let nd := sol.nodes[i]'hi0
    have hLenS : (shoffOffsetCsg sol tNum tDen).surfs.length = sol.surfs.length := by
      simp [shoffOffsetCsg]
    constructor
    · rw [hLenS]; unfold VkabCsgNodeValid at hV ⊢
      by_cases hLeaf : nd.op = vkabCsgLeaf
      · rw [ite_eq_left hLeaf] at hV; rcases hV with ⟨hli, hri, hhs, _⟩
        by_cases hSlab : nd.hasSlab = 1
        · rcases hSl hLeaf hSlab with ⟨_, _, _, hLoB, hHiB, hLt⟩
          have hNodeEq : (shoffOffsetCsgNode sol.surfs tNum tDen nd).op = vkabCsgLeaf ∧
              (shoffOffsetCsgNode sol.surfs tNum tDen nd).leftIdx = nd.leftIdx ∧
              (shoffOffsetCsgNode sol.surfs tNum tDen nd).rightIdx = nd.rightIdx ∧
              (shoffOffsetCsgNode sol.surfs tNum tDen nd).hasSlab = nd.hasSlab := by
            unfold shoffOffsetCsgNode; rw [ite_eq_left ⟨hLeaf, hSlab⟩]; exact ⟨hLeaf, rfl, rfl, rfl⟩
          rw [ite_eq_left hNodeEq.1, hNodeEq.2.1, hNodeEq.2.2.1, hNodeEq.2.2.2]
          refine ⟨hli, hri, hhs, fun _ => ⟨?_, ?_, hLt⟩⟩
          · exact ⟨by have := hLoB.1; unfold shoffSlabBound at this; omega,
                   by have := hLoB.2; unfold shoffSlabBound at this; omega⟩
          · exact ⟨by have := hHiB.1; unfold shoffSlabBound at this; omega,
                   by have := hHiB.2; unfold shoffSlabBound at this; omega⟩
        · have hNoSlab : ¬(nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1) := fun h => hSlab h.2
          have hNodeEq : shoffOffsetCsgNode sol.surfs tNum tDen nd = nd := by
            unfold shoffOffsetCsgNode; rw [ite_eq_right hNoSlab]
          rw [hNodeEq, ite_eq_left hLeaf]; exact ⟨hli, hri, hhs, fun h => False.elim (hSlab h)⟩
      · have hNoLeaf : ¬(nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1) := fun h => hLeaf h.1
        have hNodeEq : shoffOffsetCsgNode sol.surfs tNum tDen nd = nd := by
          unfold shoffOffsetCsgNode; rw [ite_eq_right hNoLeaf]
        rw [hNodeEq]; exact hV
    · intro hLeaf'
      have hOp : (shoffOffsetCsgNode sol.surfs tNum tDen nd).op = nd.op := by
        unfold shoffOffsetCsgNode; by_cases h : nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
      have hLeaf : nd.op = vkabCsgLeaf := hOp.symm.trans hLeaf'
      have hli : nd.leftIdx < sol.surfs.length := by
        unfold VkabCsgNodeValid at hV; rw [ite_eq_left hLeaf] at hV; exact hV.1
      have hIdx : (shoffOffsetCsgNode sol.surfs tNum tDen nd).leftIdx = nd.leftIdx := by
        unfold shoffOffsetCsgNode; by_cases h : nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
      rw [hIdx]
      have hSurfEq : (shoffOffsetCsg sol tNum tDen).surfs.getD nd.leftIdx default =
          shoffOffsetSurf (sol.surfs[nd.leftIdx]'hli) tNum tDen := by
        rw [List.getD_eq_getElem?_getD]
        simp only [shoffOffsetCsg, List.getElem?_map, List.getElem?_eq_getElem hli, Option.map_some,
          Option.getD_some]
      rw [hSurfEq]; exact shoff_offset_surf_valid (hSurfs nd.leftIdx hli)
  · intro i hi p n
    dsimp only
    intro hOn hNorm
    have hSurfEq : (shoffOffsetCsg sol tNum tDen).surfs.getD i default =
        shoffOffsetSurf (sol.surfs[i]'hi) tNum tDen := by
      rw [List.getD_eq_getElem?_getD]
      simp only [shoffOffsetCsg, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some]
    rw [hSurfEq]; exact shoff_offset_surf_exact_dist (hSurfs i hi) hOn hNorm
  · intro j hj
    dsimp only
    intro hLeaf hSlab p
    have hnd := hNodes j hj
    rcases hnd with ⟨hV, hSl⟩
    have hli : (sol.nodes[j]'hj).leftIdx < sol.surfs.length := by
      unfold VkabCsgNodeValid at hV; rw [ite_eq_left hLeaf] at hV; exact hV.1
    rcases hSl hLeaf hSlab with ⟨_, _, hdtSc, _, _, _⟩
    have hSOutEq : (shoffOffsetCsg sol tNum tDen).surfs.getD (sol.nodes[j]'hj).leftIdx default =
        shoffOffsetSurf (sol.surfs.getD (sol.nodes[j]'hj).leftIdx default) tNum tDen := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp only [shoffOffsetCsg, List.getElem?_map, List.getElem?_eq_getElem hli, Option.map_some,
        Option.getD_some]
    have hNdOutEq : (shoffOffsetCsg sol tNum tDen).nodes.getD j default =
        shoffOffsetCsgNode sol.surfs tNum tDen (sol.nodes[j]'hj) := by
      rw [List.getD_eq_getElem?_getD]
      simp only [shoffOffsetCsg, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
    let sIn := sol.surfs.getD (sol.nodes[j]'hj).leftIdx default
    let sOut := shoffOffsetSurf sIn tNum tDen
    have hW : sOut.wx = sIn.wx ∧ sOut.wy = sIn.wy ∧ sOut.wz = sIn.wz := by
      dsimp only [sOut]; unfold shoffOffsetSurf
      by_cases h1 : sIn.kind = vkabSurfPlane
      · rw [ite_eq_left h1]; exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right h1]
        by_cases h2 : sIn.kind = vkabSurfCylinder ∨ sIn.kind = vkabSurfSphere
        · rw [ite_eq_left h2]; exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right h2]
          by_cases h3 : sIn.kind = vkabSurfTorus
          · rw [ite_eq_left h3]; exact ⟨rfl, rfl, rfl⟩
          · rw [ite_eq_right h3]; exact ⟨rfl, rfl, rfl⟩
    have htNe : shoffOfNat tDen ≠ 0 := shoff_ofNat_ne_zero (by omega)
    have hdtScR : shoffOfInt (shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen) =
        shoffOfInt tNum * (shoffOfNat tDen)⁻¹ * shoffOfNat sIn.frameScale := by
      have h1 := congrArg shoffOfInt hdtSc
      rw [shoff_ofInt_mul, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt] at h1
      have h2 := shoff_eq_of_mul_eq htNe h1
      rw [h2]; clear h1 h2 hdtSc; grind
    rw [hSOutEq, hNdOutEq]
    have hNdZ : (shoffOffsetCsgNode sol.surfs tNum tDen (sol.nodes[j]'hj)).zLo =
        (sol.nodes[j]'hj).zLo -
          (if (sol.nodes[j]'hj).rightIdx = 0 then
            shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen
           else -shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen) -
          ((sOut.cx - sIn.cx) * sIn.wx + (sOut.cy - sIn.cy) * sIn.wy +
            (sOut.cz - sIn.cz) * sIn.wz) ∧
        (shoffOffsetCsgNode sol.surfs tNum tDen (sol.nodes[j]'hj)).zHi =
        (sol.nodes[j]'hj).zHi +
          (if (sol.nodes[j]'hj).rightIdx = 0 then
            shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen
           else -shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen) -
          ((sOut.cx - sIn.cx) * sIn.wx + (sOut.cy - sIn.cy) * sIn.wy +
            (sOut.cz - sIn.cz) * sIn.wz) := by
      unfold shoffOffsetCsgNode; rw [ite_eq_left ⟨hLeaf, hSlab⟩]; exact ⟨rfl, rfl⟩
    rw [hNdZ.1, hNdZ.2, hW.1, hW.2.1, hW.2.2]
    let shiftLz := (sOut.cx - sIn.cx) * sIn.wx + (sOut.cy - sIn.cy) * sIn.wy +
      (sOut.cz - sIn.cz) * sIn.wz
    have hLzEq :
        (p.1 - shoffOfInt sOut.cx) * shoffOfInt sIn.wx +
        (p.2.1 - shoffOfInt sOut.cy) * shoffOfInt sIn.wy +
        (p.2.2 - shoffOfInt sOut.cz) * shoffOfInt sIn.wz =
        ((p.1 - shoffOfInt sIn.cx) * shoffOfInt sIn.wx +
         (p.2.1 - shoffOfInt sIn.cy) * shoffOfInt sIn.wy +
         (p.2.2 - shoffOfInt sIn.cz) * shoffOfInt sIn.wz) - shoffOfInt shiftLz := by
      dsimp only [shiftLz]
      simp only [shoff_ofInt_add, shoff_ofInt_sub, shoff_ofInt_mul]
      clear hW hdtScR hNdZ hSOutEq hNdOutEq; grind
    have hLoEq :
        shoffOfInt ((sol.nodes[j]'hj).zLo -
          (if (sol.nodes[j]'hj).rightIdx = 0 then
            shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen
           else -shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen) - shiftLz) =
        (shoffOfInt (sol.nodes[j]'hj).zLo -
          (if (sol.nodes[j]'hj).rightIdx = 0 then
            shoffOfInt tNum * (shoffOfNat tDen)⁻¹ * shoffOfNat sIn.frameScale
           else -(shoffOfInt tNum * (shoffOfNat tDen)⁻¹ * shoffOfNat sIn.frameScale))) -
          shoffOfInt shiftLz := by
      by_cases hri : (sol.nodes[j]'hj).rightIdx = 0 <;>
        simp only [hri, ↓reduceIte, shoff_ofInt_sub, shoff_ofInt_neg, hdtScR]
    have hHiEq :
        shoffOfInt ((sol.nodes[j]'hj).zHi +
          (if (sol.nodes[j]'hj).rightIdx = 0 then
            shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen
           else -shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen) - shiftLz) =
        (shoffOfInt (sol.nodes[j]'hj).zHi +
          (if (sol.nodes[j]'hj).rightIdx = 0 then
            shoffOfInt tNum * (shoffOfNat tDen)⁻¹ * shoffOfNat sIn.frameScale
           else -(shoffOfInt tNum * (shoffOfNat tDen)⁻¹ * shoffOfNat sIn.frameScale))) -
          shoffOfInt shiftLz := by
      by_cases hri : (sol.nodes[j]'hj).rightIdx = 0 <;>
        simp only [hri, ↓reduceIte, shoff_ofInt_add, shoff_ofInt_sub, shoff_ofInt_neg, hdtScR]
    rw [hLzEq, hLoEq, hHiEq]
    have hSubAdd : ∀ a b : CReal, a - b + b = a := fun a b => by
      rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have := CReal.add_le_add_right (shoffOfInt shiftLz) h1
        rwa [hSubAdd, hSubAdd] at this
      · have := CReal.add_le_add_right (shoffOfInt shiftLz) h2
        rwa [hSubAdd, hSubAdd] at this
    · rintro ⟨h1, h2⟩
      constructor
      · have := CReal.add_le_add_right (-shoffOfInt shiftLz) h1
        rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg] at this
      · have := CReal.add_le_add_right (-shoffOfInt shiftLz) h2
        rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg] at this

/-! ## 4. Export 3 Math: 2D Wire Miter Exact Signed Distance & Non-Inversion -/

/-- Prefix LCM is strictly positive and divisible by every reduced vertex denominator `rq_i`. -/
public theorem shoff_wire_lcm_dvd {segs : List ShoffWireSeg2DModel} {tNum : Int} {tDen : Nat}
    (hIn : ShoffWireInputValid segs tNum tDen) (hP1 : ShoffWirePass1Ok segs tNum tDen) :
    ∀ k, k ≤ segs.length →
      0 < shoffWireLcmPrefix segs tNum tDen k ∧
      shoffWireLcmPrefix segs tNum tDen k ≤ shoffMaxCommonDen ∧
      ∀ i, i < k → (shoffWireMiterRaw segs tNum tDen i).den ∣
        shoffWireLcmPrefix segs tNum tDen k
  | 0, _ => ⟨by simp [shoffWireLcmPrefix], by simp [shoffWireLcmPrefix, shoffMaxCommonDen],
      fun _ h => by omega⟩
  | k + 1, hk => by
      have hPrev := shoff_wire_lcm_dvd hIn hP1 k (by omega)
      rcases hPrev with ⟨hLpos, _, hDvdPrev⟩
      have hkLt : k < segs.length := by omega
      rcases hP1 k hkLt with ⟨hdNe, _, _, _, _, hLle⟩
      have htDen1 : 1 ≤ tDen := hIn.2.2.2.1
      let raw := shoffWireMiterRaw segs tNum tDen k
      have hrqPos : 0 < raw.den := by
        dsimp only [raw, shoffWireMiterRaw]
        let prev := if k = 0 then segs.length - 1 else k - 1
        let sp := segs.getD prev default
        let sc := segs.getD k default
        let d := sp.nx * sc.ny - sp.ny * sc.nx
        have hqiPos : 0 < d.natAbs * tDen := Nat.mul_pos (Int.natAbs_pos.mpr hdNe) (by omega)
        let qi := d.natAbs * tDen
        let nx1 := if d < 0 then -(shoffLineRhs sp tNum tDen * sc.ny -
            sp.ny * shoffLineRhs sc tNum tDen)
          else shoffLineRhs sp tNum tDen * sc.ny - sp.ny * shoffLineRhs sc tNum tDen
        let ny1 := if d < 0 then -(sp.nx * shoffLineRhs sc tNum tDen -
            shoffLineRhs sp tNum tDen * sc.nx)
          else sp.nx * shoffLineRhs sc tNum tDen - shoffLineRhs sp tNum tDen * sc.nx
        let g := Nat.gcd (Nat.gcd qi nx1.natAbs) ny1.natAbs
        have hgDvd : g ∣ qi := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hgPos : 0 < g := Nat.pos_of_dvd_of_pos hgDvd hqiPos
        have hgNe : g ≠ 0 := by omega
        change 0 < (if g = 0 then
            ({ xNum := 0, yNum := 0, den := 0, arcR := _ } : ShoffWireOutPtModel)
          else { xNum := _, yNum := _, den := qi / g, arcR := _ }).den
        rw [ite_eq_right hgNe]
        exact Nat.div_pos (Nat.le_of_dvd hqiPos hgDvd) hgPos
      let lPrev := shoffWireLcmPrefix segs tNum tDen k
      let g := Nat.gcd lPrev raw.den
      have hgPos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hLpos
      have hgNe : g ≠ 0 := by omega
      have hqdivPos : 0 < raw.den / g :=
        Nat.div_pos (Nat.le_of_dvd hrqPos (Nat.gcd_dvd_right _ _)) hgPos
      have hStep : shoffWireLcmPrefix segs tNum tDen (k + 1) = lPrev * (raw.den / g) := by
        simp [shoffWireLcmPrefix, lPrev, raw, g, hgNe]
      rw [hStep]
      refine ⟨Nat.mul_pos hLpos hqdivPos, ?_, ?_⟩
      · exact Nat.le_trans (Nat.mul_le_mul_right (raw.den / g) hLle)
          (Nat.div_mul_le_self shoffMaxCommonDen (raw.den / g))
      · intro i hi
        by_cases hik : i = k
        · subst hik
          have hmul : lPrev * (raw.den / g) = (lPrev / g) * raw.den := by
            have h1 : lPrev = (lPrev / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
            have h2 : raw.den = g * (raw.den / g) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
            calc lPrev * (raw.den / g) = ((lPrev / g) * g) * (raw.den / g) := by rw [← h1]
              _ = (lPrev / g) * (g * (raw.den / g)) := Nat.mul_assoc _ _ _
              _ = (lPrev / g) * raw.den := by rw [← h2]
          rw [hmul]; exact Nat.dvd_mul_left _ _
        · exact Nat.dvd_trans (hDvdPrev i (by omega)) (Nat.dvd_mul_right _ _)

private theorem shoff_scale_ratio_eq {rawX mul L rq g nx1 qi nx0 d dAbs tDen : CReal}
    (hL : L ≠ 0) (hRq : rq ≠ 0) (_hG : g ≠ 0) (hD : d ≠ 0) (hTd : tDen ≠ 0) (hDa : dAbs ≠ 0)
    (hMul : mul * rq = L) (hRX : rawX * g = nx1) (hRD : rq * g = qi)
    (hSign : nx1 * d = nx0 * dAbs) (hQi : qi = dAbs * tDen) :
    (rawX * mul) * L⁻¹ = nx0 * (d * tDen)⁻¹ := by
  have h1 : mul * L⁻¹ = rq⁻¹ := by
    apply shoff_cancel_left hRq
    calc rq * (mul * L⁻¹) = (mul * rq) * L⁻¹ := by clear hMul; grind
      _ = L * L⁻¹ := by rw [hMul]
      _ = 1 := CReal.mul_inv_cancel hL
      _ = rq * rq⁻¹ := (CReal.mul_inv_cancel hRq).symm
  have h2 : rawX * rq⁻¹ = nx1 * qi⁻¹ := by
    have hQiNe : qi ≠ 0 := by rw [hQi]; exact shoff_mul_ne_zero hDa hTd
    apply shoff_cancel_right hRq
    apply shoff_cancel_right hQiNe
    calc rawX * rq⁻¹ * rq * qi = rawX * (rq⁻¹ * rq) * (rq * g) := by rw [hRD]; clear hRD; grind
      _ = rawX * 1 * (rq * g) := by rw [shoff_inv_mul_self hRq]
      _ = (rawX * g) * rq := by clear hRX; grind
      _ = nx1 * rq := by rw [hRX]
      _ = nx1 * (qi⁻¹ * qi) * rq := by rw [shoff_inv_mul_self hQiNe, CReal.mul_one]
      _ = nx1 * qi⁻¹ * rq * qi := by clear hRX hRD; grind
  have h3 : nx1 * qi⁻¹ = nx0 * (d * tDen)⁻¹ := by
    have hQiNe : qi ≠ 0 := by rw [hQi]; exact shoff_mul_ne_zero hDa hTd
    have hDtNe : d * tDen ≠ 0 := shoff_mul_ne_zero hD hTd
    apply shoff_cancel_right hQiNe
    apply shoff_cancel_right hDtNe
    calc nx1 * qi⁻¹ * qi * (d * tDen) = (nx1 * (qi⁻¹ * qi)) * (d * tDen) := by clear hSign; grind
      _ = nx1 * 1 * (d * tDen) := by rw [shoff_inv_mul_self hQiNe]
      _ = (nx1 * d) * tDen := by clear hSign; grind
      _ = (nx0 * dAbs) * tDen := by rw [hSign]
      _ = nx0 * qi := by rw [hQi]; clear hQi hSign; grind
      _ = nx0 * ((d * tDen)⁻¹ * (d * tDen)) * qi := by
          rw [shoff_inv_mul_self hDtNe, CReal.mul_one]
      _ = nx0 * (d * tDen)⁻¹ * qi * (d * tDen) := by clear hQi hSign; grind
  rw [CReal.mul_assoc, h1, h2, h3]

/-- **[FLAGSHIP THEOREM 3]** For every valid 2D wire miter offset, EVERY output miter vertex
`V_i'` lies at exact signed perpendicular distance `t = tNum / tDen` from BOTH incident edges
`L_{i-1}` and `L_i` in `CReal²`, EVERY offset edge preserves strict positive orientation
`(V_{i+1}' - V_i') · (V_{i+1} - V_i) > 0` in `CReal`, AND the exact 128-bit signed doubled area
is strictly positive! -/
public theorem shoff_wire_miter_exact_dist_and_noninvert
    {segs : List ShoffWireSeg2DModel} {tNum : Int} {tDen ptsCap : Nat}
    (hOk : ShoffWireOffsetOk segs tNum tDen ptsCap) :
    let out := shoffOffsetWire2D segs tNum tDen
    let t : CReal := shoffOfInt tNum * (shoffOfNat tDen)⁻¹
    out.pts.length = segs.length ∧
    0 < out.commonDen ∧ out.commonDen ≤ shoffMaxCommonDen ∧
    0 < vkabI128Val out.area2 ∧
    ∀ (i : Nat) (hi : i < segs.length),
      let prev := if i = 0 then segs.length - 1 else i - 1
      let nxt := if i + 1 < segs.length then i + 1 else 0
      let q := shoffWirePtReal (out.pts.getD i default)
      let qNxt := shoffWirePtReal (out.pts.getD nxt default)
      let si := segs[i]'hi
      let sPrev := segs.getD prev default
      let sNxt := segs.getD nxt default
      shoffEdgeSignedDistReal sPrev q = t ∧
      shoffEdgeSignedDistReal si q = t ∧
      (0 : CReal) <
        (qNxt.1 - q.1) * shoffOfInt (sNxt.vx - si.vx) +
        (qNxt.2 - q.2) * shoffOfInt (sNxt.vy - si.vy) := by
  rcases hOk with ⟨hIn, _, hP1, hP2⟩
  rcases hIn with ⟨hLen3, hLenMax, htN, htD1, htD2, hInArea, hSegs⟩
  have hLcm := shoff_wire_lcm_dvd ⟨hLen3, hLenMax, htN, htD1, htD2, hInArea, hSegs⟩
    hP1 segs.length (Nat.le_refl _)
  rcases hLcm with ⟨hLpos, hLle, hLdvd⟩
  rcases hP2 with ⟨hAreaPos, hNonInv⟩
  refine ⟨by simp [shoffOffsetWire2D, shoffWireScaledPts], hLpos, hLle, ?_, ?_⟩
  · simpa [shoffOffsetWire2D, shoff_i128_val_ofInt] using hAreaPos
  · intro i hi
    let prev := if i = 0 then segs.length - 1 else i - 1
    let nxt := if i + 1 < segs.length then i + 1 else 0
    have hPrevLt : prev < segs.length := by
      dsimp only [prev]; by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] <;> omega
    have hNxtLt : nxt < segs.length := by
      dsimp only [nxt]; by_cases h1 : i + 1 < segs.length <;> simp only [h1, ↓reduceIte] <;> omega
    have hOutI : (shoffOffsetWire2D segs tNum tDen).pts.getD i default =
        shoffWireScaledPt segs tNum tDen i := by
      simp [shoffOffsetWire2D, shoffWireScaledPts, List.getD, hi]
    have hOutNxt : (shoffOffsetWire2D segs tNum tDen).pts.getD nxt default =
        shoffWireScaledPt segs tNum tDen nxt := by
      simp [shoffOffsetWire2D, shoffWireScaledPts, List.getD, hNxtLt]
    dsimp only; rw [hOutI, hOutNxt]
    rcases hP1 i hi with ⟨hdNe, _, _, _, _, _⟩
    have hScP : 1 ≤ (segs.getD prev default).nScale := by
      have : segs.getD prev default = segs[prev]'hPrevLt := by simp [List.getD, hPrevLt]
      rw [this]; exact (hSegs prev hPrevLt).2.2.2.2.1
    have hScI : 1 ≤ (segs[i]'hi).nScale := (hSegs i hi).2.2.2.2.1
    let L := shoffWireLcmPrefix segs tNum tDen segs.length
    let raw := shoffWireMiterRaw segs tNum tDen i
    have hDvdI : raw.den ∣ L := hLdvd i hi
    have hRqPos : 0 < raw.den := Nat.pos_of_dvd_of_pos hDvdI hLpos
    have hRqNe : raw.den ≠ 0 := by omega
    let sp := segs.getD prev default
    let sc := segs[i]'hi
    have hScGet : segs.getD i default = sc := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    let d := sp.nx * sc.ny - sp.ny * sc.nx
    let rp := shoffLineRhs sp tNum tDen
    let rc := shoffLineRhs sc tNum tDen
    let nx0 := rp * sc.ny - sp.ny * rc
    let ny0 := sp.nx * rc - rp * sc.nx
    let nx1 := if d < 0 then -nx0 else nx0
    let ny1 := if d < 0 then -ny0 else ny0
    let qi := d.natAbs * tDen
    let g := Nat.gcd (Nat.gcd qi nx1.natAbs) ny1.natAbs
    have hdNe' : d ≠ 0 := by dsimp only [d, sp]; rw [← hScGet]; exact hdNe
    have hqiPos : 0 < qi := Nat.mul_pos (Int.natAbs_pos.mpr hdNe') (by omega)
    have hgDvdQi : g ∣ qi := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hgDvdNx : g ∣ nx1.natAbs := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hgDvdNy : g ∣ ny1.natAbs := Nat.gcd_dvd_right _ _
    have hgPos : 0 < g := Nat.pos_of_dvd_of_pos hgDvdQi hqiPos
    have hgNe : g ≠ 0 := by omega
    have hRawEq : raw.xNum = shoffSDivPos nx1 g ∧ raw.yNum = shoffSDivPos ny1 g ∧
        raw.den = qi / g := by
      have hM : raw = ShoffWireOutPtModel.mk (shoffSDivPos nx1 g) (shoffSDivPos ny1 g) (qi / g)
          (if 0 < sc.arcR then sc.arcR + shoffSDivPos tNum tDen else 0) := by
        dsimp only [raw, shoffWireMiterRaw]
        simp only [hScGet]
        change (if g = 0 then _ else _) = _
        rw [ite_eq_right hgNe]
      rw [hM]; exact ⟨rfl, rfl, rfl⟩
    have hMulR : shoffOfNat (L / raw.den) * shoffOfNat raw.den = shoffOfNat L := by
      have h1 := congrArg (fun k : Nat => (k : Int)) (Nat.div_mul_cancel hDvdI)
      rw [Int.natCast_mul] at h1
      have h2 := congrArg shoffOfInt h1
      rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt,
        ← shoff_ofNat_eq_ofInt] at h2; exact h2
    have hRawX : shoffOfInt raw.xNum * shoffOfNat g = shoffOfInt nx1 := by
      rw [hRawEq.1]
      have h := congrArg shoffOfInt (shoff_sdiv_pos_of_dvd hgPos hgDvdNx)
      rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] at h; exact h
    have hRawY : shoffOfInt raw.yNum * shoffOfNat g = shoffOfInt ny1 := by
      rw [hRawEq.2.1]
      have h := congrArg shoffOfInt (shoff_sdiv_pos_of_dvd hgPos hgDvdNy)
      rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] at h; exact h
    have hRawD : shoffOfNat raw.den * shoffOfNat g = shoffOfNat qi := by
      rw [hRawEq.2.2]
      have h1 := congrArg (fun k : Nat => (k : Int)) (Nat.div_mul_cancel hgDvdQi)
      rw [Int.natCast_mul] at h1
      have h := congrArg shoffOfInt h1
      rw [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt,
        ← shoff_ofNat_eq_ofInt] at h; exact h
    have mkSign : ∀ n0 : Int,
        shoffOfInt (if d < 0 then -n0 else n0) * shoffOfInt d =
          shoffOfInt n0 * shoffOfNat d.natAbs := by
      intro n0; by_cases hdlt : d < 0
      · rw [ite_eq_left hdlt]
        have hda : (d.natAbs : Int) = -d := by omega
        rw [shoff_ofNat_eq_ofInt, hda, shoff_ofInt_neg, shoff_ofInt_neg]
        rw [CReal.neg_mul, CReal.mul_neg]
      · rw [ite_eq_right hdlt]
        have hda : (d.natAbs : Int) = d := by omega
        rw [shoff_ofNat_eq_ofInt, hda]
    have hQiR : shoffOfNat qi = shoffOfNat d.natAbs * shoffOfNat tDen := by
      dsimp only [qi]; rw [shoff_ofNat_eq_ofInt, shoff_ofNat_eq_ofInt, shoff_ofNat_eq_ofInt,
        Int.natCast_mul, shoff_ofInt_mul]
    have hQx : shoffOfInt (shoffWireScaledPt segs tNum tDen i).xNum * (shoffOfNat L)⁻¹ =
        shoffOfInt nx0 * (shoffOfInt d * shoffOfNat tDen)⁻¹ := by
      have hScX : (shoffWireScaledPt segs tNum tDen i).xNum =
          raw.xNum * ((L / raw.den : Nat) : Int) := by
        dsimp only [shoffWireScaledPt]
        change raw.xNum * ((if raw.den = 0 then 0 else L / raw.den : Nat) : Int) = _
        rw [ite_eq_right hRqNe]
      rw [hScX, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt]
      exact shoff_scale_ratio_eq (shoff_ofNat_ne_zero (by omega)) (shoff_ofNat_ne_zero hRqNe)
        (shoff_ofNat_ne_zero hgNe) (shoff_ofInt_ne_zero hdNe') (shoff_ofNat_ne_zero (by omega))
        (shoff_ofNat_ne_zero (Int.natAbs_ne_zero.mpr hdNe'))
        hMulR hRawX hRawD (mkSign nx0) hQiR
    have hQy : shoffOfInt (shoffWireScaledPt segs tNum tDen i).yNum * (shoffOfNat L)⁻¹ =
        shoffOfInt ny0 * (shoffOfInt d * shoffOfNat tDen)⁻¹ := by
      have hScY : (shoffWireScaledPt segs tNum tDen i).yNum =
          raw.yNum * ((L / raw.den : Nat) : Int) := by
        dsimp only [shoffWireScaledPt]
        change raw.yNum * ((if raw.den = 0 then 0 else L / raw.den : Nat) : Int) = _
        rw [ite_eq_right hRqNe]
      rw [hScY, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt]
      exact shoff_scale_ratio_eq (shoff_ofNat_ne_zero (by omega)) (shoff_ofNat_ne_zero hRqNe)
        (shoff_ofNat_ne_zero hgNe) (shoff_ofInt_ne_zero hdNe') (shoff_ofNat_ne_zero (by omega))
        (shoff_ofNat_ne_zero (Int.natAbs_ne_zero.mpr hdNe'))
        hMulR hRawY hRawD (mkSign ny0) hQiR
    have hCramP : shoffOfInt sp.nx * shoffOfInt nx0 + shoffOfInt sp.ny * shoffOfInt ny0 =
        (shoffOfNat tDen * (shoffOfInt sp.nx * shoffOfInt sp.vx +
          shoffOfInt sp.ny * shoffOfInt sp.vy) + shoffOfNat sp.nScale * shoffOfInt tNum) *
        shoffOfInt d := by
      have hInt : sp.nx * nx0 + sp.ny * ny0 = rp * d := by
        dsimp only [nx0, ny0, d]; clear hQx hQy hRawX hRawY hRawD hMulR; grind
      have h := congrArg shoffOfInt hInt
      simp only [rp, shoffLineRhs, shoff_ofInt_add, shoff_ofInt_mul,
        ← shoff_ofNat_eq_ofInt] at h
      exact h
    have hCramC : shoffOfInt sc.nx * shoffOfInt nx0 + shoffOfInt sc.ny * shoffOfInt ny0 =
        (shoffOfNat tDen * (shoffOfInt sc.nx * shoffOfInt sc.vx +
          shoffOfInt sc.ny * shoffOfInt sc.vy) + shoffOfNat sc.nScale * shoffOfInt tNum) *
        shoffOfInt d := by
      have hInt : sc.nx * nx0 + sc.ny * ny0 = rc * d := by
        dsimp only [nx0, ny0, d]; clear hQx hQy hRawX hRawY hRawD hMulR hCramP; grind
      have h := congrArg shoffOfInt hInt
      simp only [rc, shoffLineRhs, shoff_ofInt_add, shoff_ofInt_mul,
        ← shoff_ofNat_eq_ofInt] at h
      exact h
    have hScPNe : shoffOfNat sp.nScale ≠ 0 := shoff_ofNat_ne_zero (Nat.ne_of_gt hScP)
    have hScINe : shoffOfNat sc.nScale ≠ 0 := shoff_ofNat_ne_zero (Nat.ne_of_gt hScI)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [shoffEdgeSignedDistReal, shoffWirePtReal]
      have hDenEq : (shoffWireScaledPt segs tNum tDen i).den = L := rfl
      rw [hDenEq, hQx, hQy]
      exact shoff_cramer_dist_alg hScPNe
        (shoff_ofNat_ne_zero (by omega)) (shoff_ofInt_ne_zero hdNe') hCramP
    · dsimp only [shoffEdgeSignedDistReal, shoffWirePtReal]
      have hDenEq : (shoffWireScaledPt segs tNum tDen i).den = L := rfl
      rw [hDenEq, hQx, hQy]
      exact shoff_cramer_dist_alg hScINe
        (shoff_ofNat_ne_zero (by omega)) (shoff_ofInt_ne_zero hdNe') hCramC
    · have hni := hNonInv i hi
      dsimp only [shoffWirePtReal]
      have hDI : (shoffWireScaledPt segs tNum tDen i).den = L := rfl
      have hDN : (shoffWireScaledPt segs tNum tDen nxt).den = L := rfl
      rw [hDI, hDN]
      have hEq :
          (shoffOfInt (shoffWireScaledPt segs tNum tDen nxt).xNum * (shoffOfNat L)⁻¹ -
           shoffOfInt (shoffWireScaledPt segs tNum tDen i).xNum * (shoffOfNat L)⁻¹) *
            shoffOfInt ((segs.getD nxt default).vx - (segs[i]'hi).vx) +
          (shoffOfInt (shoffWireScaledPt segs tNum tDen nxt).yNum * (shoffOfNat L)⁻¹ -
           shoffOfInt (shoffWireScaledPt segs tNum tDen i).yNum * (shoffOfNat L)⁻¹) *
            shoffOfInt ((segs.getD nxt default).vy - (segs[i]'hi).vy) =
          shoffOfInt
            (((shoffWireScaledPt segs tNum tDen nxt).xNum -
              (shoffWireScaledPt segs tNum tDen i).xNum) *
                ((segs.getD nxt default).vx - (segs[i]'hi).vx) +
             ((shoffWireScaledPt segs tNum tDen nxt).yNum -
              (shoffWireScaledPt segs tNum tDen i).yNum) *
                ((segs.getD nxt default).vy - (segs[i]'hi).vy)) * (shoffOfNat L)⁻¹ := by
        simp only [shoff_ofInt_add, shoff_ofInt_sub, shoff_ofInt_mul]
        clear hQx hQy hRawX hRawY hRawD hMulR hCramP hCramC hni; grind
      rw [hEq]
      exact shoff_mul_pos (shoff_ofInt_pos hni) (shoff_inv_pos (shoff_ofNat_pos hLpos))

/-! ## 5. Export 4 Math: Thin-Wall Box Shelling Volume & Wall Clearance -/

/-- **[FLAGSHIP THEOREM 4]** Exact algebraic shell volume `V_shell = V_outer - V_inner > 0`,
non-degenerate inner cavity, and exact wall-thickness clearance `≥ wallT` (and `wallT - lipW > 0`
on stepped lip rim) on every remaining wall! -/
public theorem shoff_shell_box_volume_exact {inp : ShoffBoxShellInModel}
    (hOk : ShoffBoxShellOk inp) :
    let out := shoffShellBox inp
    out.inXmin < out.inXmax ∧ out.inYmin < out.inYmax ∧ out.inZmin < out.inZmax ∧
    out.volInner < out.volOuter ∧
    out.volShell = out.volOuter - out.volInner ∧
    0 < out.volShell ∧
    0 < out.minWallClr ∧
    (inp.openMask % 2 = 0 → out.inXmin - inp.xmin = inp.wallT) ∧
    ((inp.openMask / 2) % 2 = 0 → inp.xmax - out.inXmax = inp.wallT) ∧
    ((inp.openMask / 4) % 2 = 0 → out.inYmin - inp.ymin = inp.wallT) ∧
    ((inp.openMask / 8) % 2 = 0 → inp.ymax - out.inYmax = inp.wallT) ∧
    ((inp.openMask / 16) % 2 = 0 → out.inZmin - inp.zmin = inp.wallT) ∧
    ((inp.openMask / 32) % 2 = 0 → inp.zmax - out.inZmax = inp.wallT) ∧
    (0 < inp.lipH →
      out.lipXmin - inp.xmin = inp.wallT - inp.lipW ∧
      inp.xmax - out.lipXmax = inp.wallT - inp.lipW ∧
      out.lipYmin - inp.ymin = inp.wallT - inp.lipW ∧
      inp.ymax - out.lipYmax = inp.wallT - inp.lipW ∧
      out.inZmin < out.lipZmin ∧ out.lipZmin < out.lipZmax) := by
  rcases hOk with ⟨_, _, _, _, _, _, hx, hy, hz, hwt1, _, hdx2, hdy2, hdz2, hom, hpop,
    hlh0, hlw0, hlip0, hlipPos⟩
  dsimp only [shoffShellBox]
  let ix0 := if inp.openMask % 2 = 1 then inp.xmin else inp.xmin + inp.wallT
  let ix1 := if (inp.openMask / 2) % 2 = 1 then inp.xmax else inp.xmax - inp.wallT
  let iy0 := if (inp.openMask / 4) % 2 = 1 then inp.ymin else inp.ymin + inp.wallT
  let iy1 := if (inp.openMask / 8) % 2 = 1 then inp.ymax else inp.ymax - inp.wallT
  let iz0 := if (inp.openMask / 16) % 2 = 1 then inp.zmin else inp.zmin + inp.wallT
  let iz1 := if (inp.openMask / 32) % 2 = 1 then inp.zmax else inp.zmax - inp.wallT
  have hix : ix0 < ix1 := by
    dsimp only [ix0, ix1]
    by_cases h1 : inp.openMask % 2 = 1 <;> by_cases h2 : (inp.openMask / 2) % 2 = 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  have hiy : iy0 < iy1 := by
    dsimp only [iy0, iy1]
    by_cases h1 : (inp.openMask / 4) % 2 = 1 <;> by_cases h2 : (inp.openMask / 8) % 2 = 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  have hiz : iz0 < iz1 := by
    dsimp only [iz0, iz1]
    by_cases h1 : (inp.openMask / 16) % 2 = 1 <;> by_cases h2 : (inp.openMask / 32) % 2 = 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  have hdxLe : (ix1 - ix0).toNat ≤ (inp.xmax - inp.xmin).toNat := by
    dsimp only [ix0, ix1]
    by_cases h1 : inp.openMask % 2 = 1 <;> by_cases h2 : (inp.openMask / 2) % 2 = 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  have hdyLe : (iy1 - iy0).toNat ≤ (inp.ymax - inp.ymin).toNat := by
    dsimp only [iy0, iy1]
    by_cases h1 : (inp.openMask / 4) % 2 = 1 <;> by_cases h2 : (inp.openMask / 8) % 2 = 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  have hdzLe : (iz1 - iz0).toNat ≤ (inp.zmax - inp.zmin).toNat := by
    dsimp only [iz0, iz1]
    by_cases h1 : (inp.openMask / 16) % 2 = 1 <;> by_cases h2 : (inp.openMask / 32) % 2 = 1 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  have hVolLt :
      (ix1 - ix0).toNat * (iy1 - iy0).toNat * (iz1 - iz0).toNat +
      (if 0 < inp.lipH then
        (((if 0 < inp.lipH then ix1 + inp.lipW else ix1) -
          (if 0 < inp.lipH then ix0 - inp.lipW else ix0)).toNat *
         ((if 0 < inp.lipH then iy1 + inp.lipW else iy1) -
          (if 0 < inp.lipH then iy0 - inp.lipW else iy0)).toNat -
         (ix1 - ix0).toNat * (iy1 - iy0).toNat) * inp.lipH.toNat
       else 0) <
      (inp.xmax - inp.xmin).toNat * (inp.ymax - inp.ymin).toNat * (inp.zmax - inp.zmin).toNat := by
    by_cases hlh : 0 < inp.lipH
    · simp only [hlh, ↓reduceIte]
      rcases hlipPos hlh with ⟨hom32, hlhLt, hlw1, hlw2⟩
      have hix0E : ix0 = inp.xmin + inp.wallT := by dsimp only [ix0]; rw [hom32]; rfl
      have hix1E : ix1 = inp.xmax - inp.wallT := by dsimp only [ix1]; rw [hom32]; rfl
      have hiy0E : iy0 = inp.ymin + inp.wallT := by dsimp only [iy0]; rw [hom32]; rfl
      have hiy1E : iy1 = inp.ymax - inp.wallT := by dsimp only [iy1]; rw [hom32]; rfl
      have hiz0E : iz0 = inp.zmin + inp.wallT := by dsimp only [iz0]; rw [hom32]; rfl
      have hiz1E : iz1 = inp.zmax := by dsimp only [iz1]; rw [hom32]; rfl
      have hLdxLt : ((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat < (inp.xmax - inp.xmin).toNat := by
        omega
      have hLdyLt : ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat < (inp.ymax - inp.ymin).toNat := by
        omega
      have hIdzLt : (iz1 - iz0).toNat < (inp.zmax - inp.zmin).toNat := by omega
      have hHle : inp.lipH.toNat ≤ (iz1 - iz0).toNat := by omega
      have hA_le : (ix1 - ix0).toNat * (iy1 - iy0).toNat ≤
          ((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat *
            ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat :=
        Nat.mul_le_mul (by omega) (by omega)
      have hBound :
          (ix1 - ix0).toNat * (iy1 - iy0).toNat * (iz1 - iz0).toNat +
          (((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat *
            ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat -
           (ix1 - ix0).toNat * (iy1 - iy0).toNat) * inp.lipH.toNat ≤
          ((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat *
            ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat * (iz1 - iz0).toNat := by
        let A := (ix1 - ix0).toNat * (iy1 - iy0).toNat
        let B := ((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat *
          ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat
        let Z := (iz1 - iz0).toNat
        have h1 : (B - A) * inp.lipH.toNat ≤ (B - A) * Z := Nat.mul_le_mul_left _ hHle
        have h2 : A * Z + (B - A) * Z = B * Z := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hA_le]
        exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_of_eq h2)
      have hStrict :
          ((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat *
            ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat * (iz1 - iz0).toNat <
          (inp.xmax - inp.xmin).toNat * (inp.ymax - inp.ymin).toNat *
            (inp.zmax - inp.zmin).toNat := by
        have hXY : ((ix1 + inp.lipW) - (ix0 - inp.lipW)).toNat *
            ((iy1 + inp.lipW) - (iy0 - inp.lipW)).toNat <
            (inp.xmax - inp.xmin).toNat * (inp.ymax - inp.ymin).toNat :=
          Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_left _ (Nat.le_of_lt hLdyLt))
            (Nat.mul_lt_mul_of_pos_right hLdxLt (by omega))
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_left _ (Nat.le_of_lt hIdzLt))
          (Nat.mul_lt_mul_of_pos_right hXY (by omega))
      exact Nat.lt_of_le_of_lt hBound hStrict
    · simp only [hlh, ↓reduceIte, Nat.add_zero]
      have hOneStrict :
          (ix1 - ix0).toNat < (inp.xmax - inp.xmin).toNat ∨
          (iy1 - iy0).toNat < (inp.ymax - inp.ymin).toNat := by
        unfold shoffPop6 at hpop
        dsimp only [ix0, ix1, iy0, iy1]
        by_cases b0 : inp.openMask % 2 = 1
        · by_cases b1 : (inp.openMask / 2) % 2 = 1
          · have hb2 : (inp.openMask / 4) % 2 ≠ 1 := by omega
            right; rw [ite_eq_right hb2]
            by_cases b3 : (inp.openMask / 8) % 2 = 1
            · rw [ite_eq_left b3]; omega
            · rw [ite_eq_right b3]; omega
          · left; rw [ite_eq_left b0, ite_eq_right b1]; omega
        · left; rw [ite_eq_right b0]
          by_cases b1 : (inp.openMask / 2) % 2 = 1
          · rw [ite_eq_left b1]; omega
          · rw [ite_eq_right b1]; omega
      have hDxPos : 0 < (inp.xmax - inp.xmin).toNat := by omega
      have hDyPos : 0 < (inp.ymax - inp.ymin).toNat := by omega
      have hDzPos : 0 < (inp.zmax - inp.zmin).toNat := by omega
      rcases hOneStrict with hS | hS
      · have hXY := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hdyLe)
          (Nat.mul_lt_mul_of_pos_right hS hDyPos)
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hdzLe)
          (Nat.mul_lt_mul_of_pos_right hXY hDzPos)
      · have hXY := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hdxLe)
          (Nat.mul_lt_mul_of_pos_left hS hDxPos)
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hdzLe)
          (Nat.mul_lt_mul_of_pos_right hXY hDzPos)
  have hClrPos : 0 < (inp.wallT - inp.lipW).toNat := by
    by_cases hlh : 0 < inp.lipH
    · have := (hlipPos hlh).2.2.2; omega
    · have := hlip0 (by omega); omega
  refine ⟨hix, hiy, hiz, hVolLt, rfl, Nat.sub_pos_of_lt hVolLt, hClrPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp only [h, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  · intro h; simp only [h, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  · intro h; simp only [h, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  · intro h; simp only [h, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  · intro h; simp only [h, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  · intro h; simp only [h, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  · intro hlh
    rcases hlipPos hlh with ⟨hom32, hlhLt, hlw1, hlw2⟩
    simp only [hlh, hom32, ↓reduceIte]; omega

/-! ## 6. Export 5 Math: Parting-Plane Planar Face Drafting -/

private theorem shoff_scale_cancel2_int {a b g : Int} (hg : g ≠ 0)
    (h : a * (g * g) = b * (g * g)) : a = b :=
  Int.eq_of_mul_eq_mul_right (fun h0 => by rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hg h) h

private theorem shoff_scale_cancel3_int {a b g : Int} (hg : g ≠ 0)
    (h : a * (g * g * g) = b * (g * g * g)) : a = b :=
  Int.eq_of_mul_eq_mul_right (fun h0 => by
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · rcases Int.mul_eq_zero.mp h1 with h2 | h2 <;> exact hg h2
    · exact hg h1) h

/-- Exact validity (`VkabSurfValid`) of the drafted planar face (`shoffDraftPlane`). -/
public theorem shoff_draft_plane_valid {s : VkabSurfModel} {dr : ShoffDraftSpecModel}
    (hOk : ShoffDraftPlaneOk s dr) :
    VkabSurfValid (shoffDraftPlane s dr) := by
  rcases hOk with ⟨hVal, hKindP, hDr, hWpull, hPyth, hh1, hh2, _, _, _, hcx, hcy, hcz, hfs1, hfs2⟩
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨hid, _, hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hww, _, _, _, _, _, _, _⟩
  rcases hDr with ⟨_, _, _, _, _, _, hps1, _, hpp, _, _, hdd1, _⟩
  let h := shoffIsqrt (dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs)
  let g := shoffDraftPlaneGcd s dr h
  let sraw := h * dr.pullS * s.frameScale
  have hsrawPos : 0 < sraw := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hgDvdS : g ∣ sraw := by
    dsimp only [g, shoffDraftPlaneGcd, sraw]
    repeat (apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    exact Nat.dvd_refl _
  have hgPos : 0 < g := Nat.pos_of_dvd_of_pos hgDvdS hsrawPos
  have hPythI : (h : Int) * (h : Int) = dr.dNum * dr.dNum + dr.dDen * dr.dDen := by
    have hNat := congrArg (fun k : Nat => (k : Int)) hPyth
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hNat
    have h1 : (dr.dNum.natAbs : Int) * (dr.dNum.natAbs : Int) = dr.dNum * dr.dNum := by
      cases Int.natAbs_eq dr.dNum with
      | inl h => rw [← h]
      | inr h => have : (dr.dNum.natAbs : Int) = -dr.dNum := by omega
                 rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have h2 : (dr.dDen.natAbs : Int) = dr.dDen := by omega
    rw [h1, h2] at hNat; exact hNat
  let sc : Int := (s.frameScale : Int)
  let ps : Int := (dr.pullS : Int)
  let hi : Int := (h : Int)
  let ux := hi * (dr.pullY * s.wz - dr.pullZ * s.wy)
  let uy := hi * (dr.pullZ * s.wx - dr.pullX * s.wz)
  let uz := hi * (dr.pullX * s.wy - dr.pullY * s.wx)
  let vx := dr.dDen * sc * dr.pullX - dr.dNum * ps * s.wx
  let vy := dr.dDen * sc * dr.pullY - dr.dNum * ps * s.wy
  let vz := dr.dDen * sc * dr.pullZ - dr.dNum * ps * s.wz
  let wx := dr.dNum * sc * dr.pullX + dr.dDen * ps * s.wx
  let wy := dr.dNum * sc * dr.pullY + dr.dDen * ps * s.wy
  let wz := dr.dNum * sc * dr.pullZ + dr.dDen * ps * s.wz
  have hDvdAll : g ∣ ux.natAbs ∧ g ∣ uy.natAbs ∧ g ∣ uz.natAbs ∧
      g ∣ vx.natAbs ∧ g ∣ vy.natAbs ∧ g ∣ vz.natAbs ∧
      g ∣ wx.natAbs ∧ g ∣ wy.natAbs ∧ g ∣ wz.natAbs := by
    dsimp only [g, shoffDraftPlaneGcd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · repeat (first | exact Nat.gcd_dvd_right _ _ | apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    · exact Nat.gcd_dvd_right _ _
  rcases hDvdAll with ⟨dux, duy, duz, dvx, dvy, dvz, dwx, dwy, dwz⟩
  let out := shoffDraftPlane s dr
  have hgi : (g : Int) ≠ 0 := by omega
  have hS : (out.frameScale : Int) * (g : Int) = hi * ps * sc := by
    have h1 := congrArg (fun k : Nat => (k : Int)) (Nat.div_mul_cancel hgDvdS)
    rw [Int.natCast_mul] at h1
    have h2 : (sraw : Int) = hi * ps * sc := by
      dsimp only [sraw, hi, ps, sc]; rw [Int.natCast_mul, Int.natCast_mul]
    rw [h2] at h1; exact h1
  have huxE : out.ux * (g : Int) = ux := shoff_sdiv_pos_of_dvd hgPos dux
  have huyE : out.uy * (g : Int) = uy := shoff_sdiv_pos_of_dvd hgPos duy
  have huzE : out.uz * (g : Int) = uz := shoff_sdiv_pos_of_dvd hgPos duz
  have hvxE : out.vx * (g : Int) = vx := shoff_sdiv_pos_of_dvd hgPos dvx
  have hvyE : out.vy * (g : Int) = vy := shoff_sdiv_pos_of_dvd hgPos dvy
  have hvzE : out.vz * (g : Int) = vz := shoff_sdiv_pos_of_dvd hgPos dvz
  have hwxE : out.wx * (g : Int) = wx := shoff_sdiv_pos_of_dvd hgPos dwx
  have hwyE : out.wy * (g : Int) = wy := shoff_sdiv_pos_of_dvd hgPos dwy
  have hwzE : out.wz * (g : Int) = wz := shoff_sdiv_pos_of_dvd hgPos dwz
  have hAlg := shoff_draft_frame_int_alg s.wx s.wy s.wz dr.pullX dr.pullY dr.pullZ
    dr.dNum dr.dDen sc ps hi hww hpp hWpull hPythI
  rcases hAlg with ⟨hUUraw, hVVraw, hWWraw, hUVraw, hVWraw, hWUraw, hDetRaw⟩
  have hDotLift : ∀ a1 a2 a3 b1 b2 b3 A1 A2 A3 B1 B2 B3 : Int,
      a1 * (g : Int) = A1 → a2 * (g : Int) = A2 → a3 * (g : Int) = A3 →
      b1 * (g : Int) = B1 → b2 * (g : Int) = B2 → b3 * (g : Int) = B3 →
      (a1 * b1 + a2 * b2 + a3 * b3) * ((g : Int) * (g : Int)) = A1 * B1 + A2 * B2 + A3 * B3 := by
    intro a1 a2 a3 b1 b2 b3 A1 A2 A3 B1 B2 B3 e1 e2 e3 f1 f2 f3
    have h1 : (a1 * b1 + a2 * b2 + a3 * b3) * ((g : Int) * (g : Int)) =
        (a1 * (g : Int)) * (b1 * (g : Int)) + (a2 * (g : Int)) * (b2 * (g : Int)) +
        (a3 * (g : Int)) * (b3 * (g : Int)) := by clear e1 e2 e3 f1 f2 f3; grind
    rw [h1, e1, e2, e3, f1, f2, f3]
  have hSqS : ((out.frameScale : Int) * (out.frameScale : Int)) * ((g : Int) * (g : Int)) =
      (hi * ps * sc) * (hi * ps * sc) := by
    have h1 : ((out.frameScale : Int) * (out.frameScale : Int)) * ((g : Int) * (g : Int)) =
        ((out.frameScale : Int) * (g : Int)) * ((out.frameScale : Int) * (g : Int)) := by
      clear hS; grind
    rw [h1, hS]
  have hUU : out.ux * out.ux + out.uy * out.uy + out.uz * out.uz =
      (out.frameScale : Int) * (out.frameScale : Int) := by
    apply shoff_scale_cancel2_int hgi
    have hL := hDotLift _ _ _ _ _ _ _ _ _ _ _ _ huxE huyE huzE huxE huyE huzE
    rw [hL, hSqS]; exact hUUraw
  have hVV : out.vx * out.vx + out.vy * out.vy + out.vz * out.vz =
      (out.frameScale : Int) * (out.frameScale : Int) := by
    apply shoff_scale_cancel2_int hgi
    have hL := hDotLift _ _ _ _ _ _ _ _ _ _ _ _ hvxE hvyE hvzE hvxE hvyE hvzE
    rw [hL, hSqS]; exact hVVraw
  have hWW : out.wx * out.wx + out.wy * out.wy + out.wz * out.wz =
      (out.frameScale : Int) * (out.frameScale : Int) := by
    apply shoff_scale_cancel2_int hgi
    have hL := hDotLift _ _ _ _ _ _ _ _ _ _ _ _ hwxE hwyE hwzE hwxE hwyE hwzE
    rw [hL, hSqS]; exact hWWraw
  have hUV : out.ux * out.vx + out.uy * out.vy + out.uz * out.vz = 0 := by
    apply shoff_scale_cancel2_int hgi
    have hL := hDotLift _ _ _ _ _ _ _ _ _ _ _ _ huxE huyE huzE hvxE hvyE hvzE
    rw [hL, Int.zero_mul]; exact hUVraw
  have hVW : out.vx * out.wx + out.vy * out.wy + out.vz * out.wz = 0 := by
    apply shoff_scale_cancel2_int hgi
    have hL := hDotLift _ _ _ _ _ _ _ _ _ _ _ _ hvxE hvyE hvzE hwxE hwyE hwzE
    rw [hL, Int.zero_mul]; exact hVWraw
  have hWU : out.wx * out.ux + out.wy * out.uy + out.wz * out.uz = 0 := by
    apply shoff_scale_cancel2_int hgi
    have hL := hDotLift _ _ _ _ _ _ _ _ _ _ _ _ hwxE hwyE hwzE huxE huyE huzE
    rw [hL, Int.zero_mul]; exact hWUraw
  have hDet : (out.uy * out.vz - out.uz * out.vy) * out.wx +
      (out.uz * out.vx - out.ux * out.vz) * out.wy +
      (out.ux * out.vy - out.uy * out.vx) * out.wz =
      (out.frameScale : Int) * (out.frameScale : Int) * (out.frameScale : Int) := by
    apply shoff_scale_cancel3_int hgi
    have hL : ((out.uy * out.vz - out.uz * out.vy) * out.wx +
        (out.uz * out.vx - out.ux * out.vz) * out.wy +
        (out.ux * out.vy - out.uy * out.vx) * out.wz) * ((g : Int) * (g : Int) * (g : Int)) =
        ((out.uy * (g : Int)) * (out.vz * (g : Int)) -
          (out.uz * (g : Int)) * (out.vy * (g : Int))) * (out.wx * (g : Int)) +
        ((out.uz * (g : Int)) * (out.vx * (g : Int)) -
          (out.ux * (g : Int)) * (out.vz * (g : Int))) * (out.wy * (g : Int)) +
        ((out.ux * (g : Int)) * (out.vy * (g : Int)) -
          (out.uy * (g : Int)) * (out.vx * (g : Int))) * (out.wz * (g : Int)) := by
      clear huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hS hDetRaw hUU hVV hWW hUV hVW hWU; grind
    have hR : ((out.frameScale : Int) * (out.frameScale : Int) * (out.frameScale : Int)) *
        ((g : Int) * (g : Int) * (g : Int)) =
        ((out.frameScale : Int) * (g : Int)) * ((out.frameScale : Int) * (g : Int)) *
          ((out.frameScale : Int) * (g : Int)) := by clear hS hL; grind
    rw [hL, hR, huxE, huyE, huzE, hvxE, hvyE, hvzE, hwxE, hwyE, hwzE, hS]
    exact hDetRaw
  have hBoundOfSq : ∀ a : Int, a * a ≤ (out.frameScale : Int) * (out.frameScale : Int) →
      vkabInFrame a := by
    intro a ha
    have hNatLe : a.natAbs * a.natAbs ≤ vkabFrameScaleMax * vkabFrameScaleMax := by
      have h1 : (a.natAbs * a.natAbs : Nat) ≤ out.frameScale * out.frameScale := by
        have hI : (a.natAbs : Int) * (a.natAbs : Int) = a * a := by
          cases Int.natAbs_eq a with
          | inl h => rw [← h]
          | inr h => have : (a.natAbs : Int) = -a := by omega
                     rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        have hCast : ((a.natAbs * a.natAbs : Nat) : Int) ≤
            ((out.frameScale * out.frameScale : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_mul, hI]; exact ha
        exact Int.ofNat_le.mp hCast
      exact Nat.le_trans h1 (Nat.mul_le_mul hfs2 hfs2)
    have hAbsLe : a.natAbs ≤ vkabFrameScaleMax := by
      by_cases hlt : vkabFrameScaleMax < a.natAbs
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · omega
    unfold vkabInFrame vkabFrameScaleMaxI; unfold vkabFrameScaleMax at hAbsLe; omega
  have hF : vkabInFrame out.ux ∧ vkabInFrame out.uy ∧ vkabInFrame out.uz ∧
      vkabInFrame out.vx ∧ vkabInFrame out.vy ∧ vkabInFrame out.vz ∧
      vkabInFrame out.wx ∧ vkabInFrame out.wy ∧ vkabInFrame out.wz :=
    ⟨hBoundOfSq _ (by have := shoff_sq_nonneg out.uy; have := shoff_sq_nonneg out.uz; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.ux; have := shoff_sq_nonneg out.uz; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.ux; have := shoff_sq_nonneg out.uy; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.vy; have := shoff_sq_nonneg out.vz; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.vx; have := shoff_sq_nonneg out.vz; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.vx; have := shoff_sq_nonneg out.vy; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.wy; have := shoff_sq_nonneg out.wz; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.wx; have := shoff_sq_nonneg out.wz; omega),
     hBoundOfSq _ (by have := shoff_sq_nonneg out.wx; have := shoff_sq_nonneg out.wy; omega)⟩
  rcases hF with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  unfold VkabSurfValid
  exact ⟨hid, by change vkabSurfPlane ≤ vkabSurfTorus; decide, hfs1, hfs2, hcx, hcy, hcz,
    b1, b2, b3, b4, b5, b6, b7, b8, b9,
    ⟨by change -vkabCoordBound ≤ 0; decide, by change 0 ≤ vkabCoordBound; decide⟩,
    ⟨by change -vkabCoordBound ≤ 0; decide, by change 0 ≤ vkabCoordBound; decide⟩,
    hUU, hVV, hWW, hUV, hVW, hWU, hDet,
    fun h => by rcases h with h | h <;> simp [shoffDraftPlane, vkabSurfPlane,
      vkabSurfCylinder, vkabSurfSphere] at h,
    fun h => by simp [shoffDraftPlane, vkabSurfPlane, vkabSurfCone] at h,
    fun h => by simp [shoffDraftPlane, vkabSurfPlane, vkabSurfTorus] at h⟩

private theorem shoff_draft_unit_comp {fsOut g h ps sc dn dd px wx outW : CReal}
    (hFs : fsOut ≠ 0) (hG : g ≠ 0) (hH : h ≠ 0) (hPs : ps ≠ 0) (hSc : sc ≠ 0)
    (hS : fsOut * g = h * ps * sc) (hW : outW * g = dn * sc * px + dd * ps * wx) :
    fsOut⁻¹ * outW = (dn * h⁻¹) * (ps⁻¹ * px) + (dd * h⁻¹) * (sc⁻¹ * wx) := by
  have h1 := shoff_eq_of_mul_eq hG hS
  have h2 := shoff_eq_of_mul_eq hG hW
  apply shoff_cancel_left hFs
  rw [← CReal.mul_assoc, CReal.mul_inv_cancel hFs, CReal.one_mul]
  apply shoff_cancel_right hG
  rw [hW, CReal.mul_add]
  have hA : fsOut * (dn * h⁻¹ * (ps⁻¹ * px)) * g = dn * sc * px := by
    calc fsOut * (dn * h⁻¹ * (ps⁻¹ * px)) * g =
        (fsOut * g) * (dn * h⁻¹ * (ps⁻¹ * px)) := by clear hS hW h1 h2; grind
      _ = (h * ps * sc) * (dn * h⁻¹ * (ps⁻¹ * px)) := by rw [hS]
      _ = (h * h⁻¹) * (ps * ps⁻¹) * (dn * sc * px) := by clear hS hW h1 h2; grind
      _ = 1 * 1 * (dn * sc * px) := by rw [CReal.mul_inv_cancel hH, CReal.mul_inv_cancel hPs]
      _ = dn * sc * px := by rw [CReal.mul_one, CReal.one_mul]
  have hB : fsOut * (dd * h⁻¹ * (sc⁻¹ * wx)) * g = dd * ps * wx := by
    calc fsOut * (dd * h⁻¹ * (sc⁻¹ * wx)) * g =
        (fsOut * g) * (dd * h⁻¹ * (sc⁻¹ * wx)) := by clear hS hW h1 h2 hA; grind
      _ = (h * ps * sc) * (dd * h⁻¹ * (sc⁻¹ * wx)) := by rw [hS]
      _ = (h * h⁻¹) * (sc * sc⁻¹) * (dd * ps * wx) := by clear hS hW h1 h2 hA; grind
      _ = 1 * 1 * (dd * ps * wx) := by rw [CReal.mul_inv_cancel hH, CReal.mul_inv_cancel hSc]
      _ = dd * ps * wx := by rw [CReal.mul_one, CReal.one_mul]
  rw [CReal.add_mul, hA, hB]

/-- **[FLAGSHIP THEOREM 5]** Every point `p` on the parting-plane hinge line
`L_hinge = Plane ∩ PartingPlane` satisfies `F_drafted(p) = 0` identically in `CReal³`, AND the
drafted unit normal `n_draft` makes exact rational draft angle `tan(α) = d_num / d_den` with
the unit pull direction `d_pull`! -/
public theorem shoff_draft_plane_hinge_and_slope_exact
    {s : VkabSurfModel} {dr : ShoffDraftSpecModel} (hOk : ShoffDraftPlaneOk s dr) :
    let out := shoffDraftPlane s dr
    let h := shoffIsqrt (dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs)
    let invScOut := (shoffOfNat out.frameScale)⁻¹
    let invPs := (shoffOfNat dr.pullS)⁻¹
    let nDraft : Pt3 :=
      (invScOut * shoffOfInt out.wx, invScOut * shoffOfInt out.wy, invScOut * shoffOfInt out.wz)
    let dPull : Pt3 :=
      (invPs * shoffOfInt dr.pullX, invPs * shoffOfInt dr.pullY, invPs * shoffOfInt dr.pullZ)
    VkabSurfValid out ∧
    (∀ p : Pt3,
      vkabSurfEvalReal s p = 0 →
      shoffDot3 (p.1 - shoffOfInt dr.partX, p.2.1 - shoffOfInt dr.partY,
        p.2.2 - shoffOfInt dr.partZ) dPull = 0 →
      vkabSurfEvalReal out p = 0) ∧
    shoffDot3 nDraft dPull = shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ ∧
    shoffNormSq3 (shoffCross3 nDraft dPull) =
      (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹) * (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹) ∧
    shoffDot3 nDraft dPull * (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹)⁻¹ =
      shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹ := by
  have hValOut := shoff_draft_plane_valid hOk
  rcases hOk with ⟨hVal, hKindP, hDr, hWpull, hPyth, hh1, _, hqx, hqy, hqz, _, _, _, hfs1, _⟩
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨_, _, hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hww, _, _, _, _, _, _, _⟩
  rcases hDr with ⟨_, _, _, _, _, _, hps1, _, hpp, _, _, hdd1, _⟩
  let out := shoffDraftPlane s dr
  let h := shoffIsqrt (dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs)
  let g := shoffDraftPlaneGcd s dr h
  let sraw := h * dr.pullS * s.frameScale
  have hsrawPos : 0 < sraw := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hgDvdS : g ∣ sraw := by
    dsimp only [g, shoffDraftPlaneGcd, sraw]
    repeat (apply Nat.dvd_trans (Nat.gcd_dvd_left _ _))
    exact Nat.dvd_refl _
  have hgPos : 0 < g := Nat.pos_of_dvd_of_pos hgDvdS hsrawPos
  have hscNe : shoffOfNat s.frameScale ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hpsNe : shoffOfNat dr.pullS ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hhNe : shoffOfNat h ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hgNe : shoffOfNat g ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hfsNe : shoffOfNat out.frameScale ≠ 0 :=
    shoff_ofNat_ne_zero (by have : 1 ≤ out.frameScale := hfs1; omega)
  have hddNe : shoffOfInt dr.dDen ≠ 0 := shoff_ofInt_ne_zero (by omega)
  let sc : Int := (s.frameScale : Int)
  let ps : Int := (dr.pullS : Int)
  let wxRaw := dr.dNum * sc * dr.pullX + dr.dDen * ps * s.wx
  let wyRaw := dr.dNum * sc * dr.pullY + dr.dDen * ps * s.wy
  let wzRaw := dr.dNum * sc * dr.pullZ + dr.dDen * ps * s.wz
  have hDvdW : g ∣ wxRaw.natAbs ∧ g ∣ wyRaw.natAbs ∧ g ∣ wzRaw.natAbs := by
    dsimp only [g, shoffDraftPlaneGcd]
    exact ⟨Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _)
             (Nat.gcd_dvd_right _ _)),
           Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),
           Nat.gcd_dvd_right _ _⟩
  have hS : shoffOfNat out.frameScale * shoffOfNat g =
      shoffOfNat h * shoffOfNat dr.pullS * shoffOfNat s.frameScale := by
    have h1 := congrArg (fun k : Nat => (k : Int)) (Nat.div_mul_cancel hgDvdS)
    rw [Int.natCast_mul] at h1
    have h2 : (sraw : Int) = (h : Int) * (dr.pullS : Int) * (s.frameScale : Int) := by
      dsimp only [sraw]; rw [Int.natCast_mul, Int.natCast_mul]
    rw [h2] at h1
    have h3 := congrArg shoffOfInt h1
    rw [shoff_ofInt_mul, shoff_ofInt_mul, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt,
      ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt,
      ← shoff_ofNat_eq_ofInt] at h3
    exact h3
  have hWxR : shoffOfInt out.wx * shoffOfNat g =
      shoffOfInt dr.dNum * shoffOfNat s.frameScale * shoffOfInt dr.pullX +
      shoffOfInt dr.dDen * shoffOfNat dr.pullS * shoffOfInt s.wx := by
    have := congrArg shoffOfInt (shoff_sdiv_pos_of_dvd hgPos hDvdW.1)
    simpa [out, shoffDraftPlane, wxRaw, sc, ps, shoff_ofInt_add, shoff_ofInt_mul,
      ← shoff_ofNat_eq_ofInt] using this
  have hWyR : shoffOfInt out.wy * shoffOfNat g =
      shoffOfInt dr.dNum * shoffOfNat s.frameScale * shoffOfInt dr.pullY +
      shoffOfInt dr.dDen * shoffOfNat dr.pullS * shoffOfInt s.wy := by
    have := congrArg shoffOfInt (shoff_sdiv_pos_of_dvd hgPos hDvdW.2.1)
    simpa [out, shoffDraftPlane, wyRaw, sc, ps, shoff_ofInt_add, shoff_ofInt_mul,
      ← shoff_ofNat_eq_ofInt] using this
  have hWzR : shoffOfInt out.wz * shoffOfNat g =
      shoffOfInt dr.dNum * shoffOfNat s.frameScale * shoffOfInt dr.pullZ +
      shoffOfInt dr.dDen * shoffOfNat dr.pullS * shoffOfInt s.wz := by
    have := congrArg shoffOfInt (shoff_sdiv_pos_of_dvd hgPos hDvdW.2.2)
    simpa [out, shoffDraftPlane, wzRaw, sc, ps, shoff_ofInt_add, shoff_ofInt_mul,
      ← shoff_ofNat_eq_ofInt] using this
  have hWpullR : shoffOfInt s.wx * shoffOfInt dr.pullX + shoffOfInt s.wy * shoffOfInt dr.pullY +
      shoffOfInt s.wz * shoffOfInt dr.pullZ = 0 := by
    have := congrArg shoffOfInt hWpull
    simpa [shoff_ofInt_add, shoff_ofInt_mul, shoff_ofInt_zero] using this
  have hppR : shoffOfInt dr.pullX * shoffOfInt dr.pullX +
      shoffOfInt dr.pullY * shoffOfInt dr.pullY +
      shoffOfInt dr.pullZ * shoffOfInt dr.pullZ = shoffOfNat dr.pullS * shoffOfNat dr.pullS := by
    have := congrArg shoffOfInt hpp
    simpa [shoff_ofInt_add, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using this
  have hwwR : shoffOfInt s.wx * shoffOfInt s.wx + shoffOfInt s.wy * shoffOfInt s.wy +
      shoffOfInt s.wz * shoffOfInt s.wz = shoffOfNat s.frameScale * shoffOfNat s.frameScale := by
    have := congrArg shoffOfInt hww
    simpa [shoff_ofInt_add, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using this
  have hNdX := shoff_draft_unit_comp hfsNe hgNe hhNe hpsNe hscNe hS hWxR
  have hNdY := shoff_draft_unit_comp hfsNe hgNe hhNe hpsNe hscNe hS hWyR
  have hNdZ := shoff_draft_unit_comp hfsNe hgNe hhNe hpsNe hscNe hS hWzR
  have hDotVal : shoffDot3
      ((shoffOfNat out.frameScale)⁻¹ * shoffOfInt out.wx,
       (shoffOfNat out.frameScale)⁻¹ * shoffOfInt out.wy,
       (shoffOfNat out.frameScale)⁻¹ * shoffOfInt out.wz)
      ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX,
       (shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY,
       (shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) =
      shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ := by
    dsimp only [shoffDot3]
    rw [hNdX, hNdY, hNdZ]
    have hExp :
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX) +
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY) +
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) =
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹) *
          (((shoffOfNat dr.pullS)⁻¹ * (shoffOfNat dr.pullS)⁻¹) *
            (shoffOfInt dr.pullX * shoffOfInt dr.pullX + shoffOfInt dr.pullY * shoffOfInt dr.pullY +
             shoffOfInt dr.pullZ * shoffOfInt dr.pullZ)) +
        (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * (shoffOfNat s.frameScale)⁻¹ *
          (shoffOfNat dr.pullS)⁻¹) *
          (shoffOfInt s.wx * shoffOfInt dr.pullX + shoffOfInt s.wy * shoffOfInt dr.pullY +
           shoffOfInt s.wz * shoffOfInt dr.pullZ) := by
      clear hNdX hNdY hNdZ hppR hWpullR hwwR hS hWxR hWyR hWzR; grind
    rw [hExp, hppR, shoff_inv2_mul_sq hpsNe, CReal.mul_one, hWpullR, CReal.mul_zero, CReal.add_zero]
  refine ⟨hValOut, ?_, hDotVal, ?_, ?_⟩
  · intro p hOnS hOnPart
    have hOnS' : (p.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
        (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
        (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz = 0 := by
      unfold vkabSurfEvalReal at hOnS; rw [ite_eq_left hKindP] at hOnS; exact hOnS
    have hOnP' : (p.1 - shoffOfInt dr.partX) * shoffOfInt dr.pullX +
        (p.2.1 - shoffOfInt dr.partY) * shoffOfInt dr.pullY +
        (p.2.2 - shoffOfInt dr.partZ) * shoffOfInt dr.pullZ = 0 := by
      dsimp only [shoffDot3] at hOnPart
      rw [shoff_dot_scale_left] at hOnPart
      have hInvNe : (shoffOfNat dr.pullS)⁻¹ ≠ 0 := fun h0 => by
        have h1 := CReal.mul_inv_cancel hpsNe; rw [h0, CReal.mul_zero] at h1
        exact CReal.one_ne_zero h1.symm
      exact shoff_cancel_left hInvNe (by rw [hOnPart, CReal.mul_zero])
    let proj := (s.cx - dr.partX) * dr.pullX + (s.cy - dr.partY) * dr.pullY +
      (s.cz - dr.partZ) * dr.pullZ
    let ps2 := dr.pullS * dr.pullS
    have hPs2Ne : shoffOfNat dr.pullS * shoffOfNat dr.pullS ≠ 0 := shoff_mul_ne_zero hpsNe hpsNe
    have mkQ : ∀ pv : Int,
        shoffSDivPos (proj * pv) ps2 * (ps2 : Int) = proj * pv →
        shoffOfInt (shoffSDivPos (proj * pv) ps2) =
          shoffOfInt proj * (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt pv := by
      intro pv hpv
      have h1 := congrArg shoffOfInt hpv
      rw [shoff_ofInt_mul, shoff_ofInt_mul, Int.natCast_mul, shoff_ofInt_mul,
        ← shoff_ofNat_eq_ofInt] at h1
      have h2 := shoff_eq_of_mul_eq hPs2Ne h1
      rw [h2]; clear hpv h1 h2; grind
    have hqxR := mkQ dr.pullX hqx; have hqyR := mkQ dr.pullY hqy; have hqzR := mkQ dr.pullZ hqz
    have hProjR : shoffOfInt proj =
        (shoffOfInt s.cx - shoffOfInt dr.partX) * shoffOfInt dr.pullX +
        (shoffOfInt s.cy - shoffOfInt dr.partY) * shoffOfInt dr.pullY +
        (shoffOfInt s.cz - shoffOfInt dr.partZ) * shoffOfInt dr.pullZ := by
      dsimp only [proj]; simp only [shoff_ofInt_add, shoff_ofInt_sub, shoff_ofInt_mul]
    have hHingeW : (p.1 - shoffOfInt out.cx) * shoffOfInt s.wx +
        (p.2.1 - shoffOfInt out.cy) * shoffOfInt s.wy +
        (p.2.2 - shoffOfInt out.cz) * shoffOfInt s.wz = 0 := by
      dsimp only [out, shoffDraftPlane]
      rw [shoff_ofInt_sub, shoff_ofInt_sub, shoff_ofInt_sub, hqxR, hqyR, hqzR]
      have hSub : (p.1 - (shoffOfInt s.cx - shoffOfInt proj *
            (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX)) *
            shoffOfInt s.wx +
          (p.2.1 - (shoffOfInt s.cy - shoffOfInt proj *
            (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY)) *
            shoffOfInt s.wy +
          (p.2.2 - (shoffOfInt s.cz - shoffOfInt proj *
            (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ)) *
            shoffOfInt s.wz =
          ((p.1 - shoffOfInt s.cx) * shoffOfInt s.wx +
           (p.2.1 - shoffOfInt s.cy) * shoffOfInt s.wy +
           (p.2.2 - shoffOfInt s.cz) * shoffOfInt s.wz) +
          (shoffOfInt proj * (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹) *
            (shoffOfInt s.wx * shoffOfInt dr.pullX + shoffOfInt s.wy * shoffOfInt dr.pullY +
             shoffOfInt s.wz * shoffOfInt dr.pullZ) := by
        clear hOnS' hWpullR hqxR hqyR hqzR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal; grind
      rw [hSub, hOnS', hWpullR, CReal.mul_zero, CReal.add_zero]
    have hHingeP : (p.1 - shoffOfInt out.cx) * shoffOfInt dr.pullX +
        (p.2.1 - shoffOfInt out.cy) * shoffOfInt dr.pullY +
        (p.2.2 - shoffOfInt out.cz) * shoffOfInt dr.pullZ = 0 := by
      dsimp only [out, shoffDraftPlane]
      rw [shoff_ofInt_sub, shoff_ofInt_sub, shoff_ofInt_sub, hqxR, hqyR, hqzR]
      have hSub : (p.1 - (shoffOfInt s.cx - shoffOfInt proj *
            (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX)) *
            shoffOfInt dr.pullX +
          (p.2.1 - (shoffOfInt s.cy - shoffOfInt proj *
            (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY)) *
            shoffOfInt dr.pullY +
          (p.2.2 - (shoffOfInt s.cz - shoffOfInt proj *
            (shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ)) *
            shoffOfInt dr.pullZ =
          ((p.1 - shoffOfInt dr.partX) * shoffOfInt dr.pullX +
           (p.2.1 - shoffOfInt dr.partY) * shoffOfInt dr.pullY +
           (p.2.2 - shoffOfInt dr.partZ) * shoffOfInt dr.pullZ) -
          shoffOfInt proj +
          shoffOfInt proj * ((shoffOfNat dr.pullS * shoffOfNat dr.pullS)⁻¹ *
            (shoffOfInt dr.pullX * shoffOfInt dr.pullX + shoffOfInt dr.pullY * shoffOfInt dr.pullY +
             shoffOfInt dr.pullZ * shoffOfInt dr.pullZ)) := by
        rw [hProjR]
        clear hOnP' hppR hqxR hqyR hqzR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal hHingeW; grind
      rw [hSub, hOnP', hppR, shoff_inv_mul_self hPs2Ne, CReal.mul_one]
      clear hSub hOnP' hppR; grind
    have hOutK : out.kind = vkabSurfPlane := rfl
    unfold vkabSurfEvalReal; dsimp only; rw [ite_eq_left hOutK]
    apply shoff_cancel_right hgNe
    rw [CReal.zero_mul]
    change ((p.1 - shoffOfInt out.cx) * shoffOfInt out.wx +
        (p.2.1 - shoffOfInt out.cy) * shoffOfInt out.wy +
        (p.2.2 - shoffOfInt out.cz) * shoffOfInt out.wz) * shoffOfNat g = 0
    have hScaled : ((p.1 - shoffOfInt out.cx) * shoffOfInt out.wx +
        (p.2.1 - shoffOfInt out.cy) * shoffOfInt out.wy +
        (p.2.2 - shoffOfInt out.cz) * shoffOfInt out.wz) * shoffOfNat g =
        (p.1 - shoffOfInt out.cx) * (shoffOfInt out.wx * shoffOfNat g) +
        (p.2.1 - shoffOfInt out.cy) * (shoffOfInt out.wy * shoffOfNat g) +
        (p.2.2 - shoffOfInt out.cz) * (shoffOfInt out.wz * shoffOfNat g) := by
      clear hWxR hWyR hWzR hHingeP hHingeW; grind
    rw [hScaled, hWxR, hWyR, hWzR]
    have hSplit : (p.1 - shoffOfInt out.cx) *
          (shoffOfInt dr.dNum * shoffOfNat s.frameScale * shoffOfInt dr.pullX +
            shoffOfInt dr.dDen * shoffOfNat dr.pullS * shoffOfInt s.wx) +
        (p.2.1 - shoffOfInt out.cy) *
          (shoffOfInt dr.dNum * shoffOfNat s.frameScale * shoffOfInt dr.pullY +
            shoffOfInt dr.dDen * shoffOfNat dr.pullS * shoffOfInt s.wy) +
        (p.2.2 - shoffOfInt out.cz) *
          (shoffOfInt dr.dNum * shoffOfNat s.frameScale * shoffOfInt dr.pullZ +
            shoffOfInt dr.dDen * shoffOfNat dr.pullS * shoffOfInt s.wz) =
        (shoffOfInt dr.dNum * shoffOfNat s.frameScale) *
          ((p.1 - shoffOfInt out.cx) * shoffOfInt dr.pullX +
           (p.2.1 - shoffOfInt out.cy) * shoffOfInt dr.pullY +
           (p.2.2 - shoffOfInt out.cz) * shoffOfInt dr.pullZ) +
        (shoffOfInt dr.dDen * shoffOfNat dr.pullS) *
          ((p.1 - shoffOfInt out.cx) * shoffOfInt s.wx +
           (p.2.1 - shoffOfInt out.cy) * shoffOfInt s.wy +
           (p.2.2 - shoffOfInt out.cz) * shoffOfInt s.wz) := by
      clear hScaled hWxR hWyR hWzR hHingeP hHingeW hS hNdX hNdY hNdZ hDotVal; grind
    rw [hSplit, hHingeP, hHingeW, CReal.mul_zero, CReal.mul_zero, CReal.add_zero]
  · dsimp only [shoffNormSq3, shoffDot3, shoffCross3]
    rw [hNdX, hNdY, hNdZ]
    have hLag :
        (shoffOfInt s.wy * shoffOfInt dr.pullZ - shoffOfInt s.wz * shoffOfInt dr.pullY) *
          (shoffOfInt s.wy * shoffOfInt dr.pullZ - shoffOfInt s.wz * shoffOfInt dr.pullY) +
        (shoffOfInt s.wz * shoffOfInt dr.pullX - shoffOfInt s.wx * shoffOfInt dr.pullZ) *
          (shoffOfInt s.wz * shoffOfInt dr.pullX - shoffOfInt s.wx * shoffOfInt dr.pullZ) +
        (shoffOfInt s.wx * shoffOfInt dr.pullY - shoffOfInt s.wy * shoffOfInt dr.pullX) *
          (shoffOfInt s.wx * shoffOfInt dr.pullY - shoffOfInt s.wy * shoffOfInt dr.pullX) =
        (shoffOfInt s.wx * shoffOfInt s.wx + shoffOfInt s.wy * shoffOfInt s.wy +
          shoffOfInt s.wz * shoffOfInt s.wz) *
        (shoffOfInt dr.pullX * shoffOfInt dr.pullX + shoffOfInt dr.pullY * shoffOfInt dr.pullY +
          shoffOfInt dr.pullZ * shoffOfInt dr.pullZ) -
        (shoffOfInt s.wx * shoffOfInt dr.pullX + shoffOfInt s.wy * shoffOfInt dr.pullY +
          shoffOfInt s.wz * shoffOfInt dr.pullZ) *
        (shoffOfInt s.wx * shoffOfInt dr.pullX + shoffOfInt s.wy * shoffOfInt dr.pullY +
          shoffOfInt s.wz * shoffOfInt dr.pullZ) := by
      clear hwwR hppR hWpullR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal; grind
    have hSub0 : ∀ a : CReal, a - 0 = a := fun a => by
      rw [CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_zero]
    rw [hwwR, hppR, hWpullR, CReal.zero_mul, hSub0] at hLag
    let c := shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * (shoffOfNat s.frameScale)⁻¹ *
      (shoffOfNat dr.pullS)⁻¹
    have hc1 :
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) -
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY) =
        c * (shoffOfInt s.wy * shoffOfInt dr.pullZ - shoffOfInt s.wz * shoffOfInt dr.pullY) := by
      dsimp only [c]; clear hLag hwwR hppR hWpullR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal; grind
    have hc2 :
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wz)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX) -
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullZ) =
        c * (shoffOfInt s.wz * shoffOfInt dr.pullX - shoffOfInt s.wx * shoffOfInt dr.pullZ) := by
      dsimp only [c]; clear hc1 hLag hwwR hppR hWpullR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal;
      grind
    have hc3 :
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wx)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY) -
        (shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullY) +
          shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt s.wy)) *
          ((shoffOfNat dr.pullS)⁻¹ * shoffOfInt dr.pullX) =
        c * (shoffOfInt s.wx * shoffOfInt dr.pullY - shoffOfInt s.wy * shoffOfInt dr.pullX) := by
      dsimp only [c]; clear hc1 hc2 hLag hwwR hppR hWpullR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal
      grind
    rw [hc1, hc2, hc3, shoff_dot_scale_both, hLag]
    dsimp only [c]
    have hRearr :
        (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * (shoffOfNat s.frameScale)⁻¹ *
          (shoffOfNat dr.pullS)⁻¹ *
         (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹ * (shoffOfNat s.frameScale)⁻¹ *
          (shoffOfNat dr.pullS)⁻¹)) *
        (shoffOfNat s.frameScale * shoffOfNat s.frameScale *
          (shoffOfNat dr.pullS * shoffOfNat dr.pullS)) =
        (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹) * (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹) *
        (((shoffOfNat s.frameScale)⁻¹ * (shoffOfNat s.frameScale)⁻¹) *
          (shoffOfNat s.frameScale * shoffOfNat s.frameScale)) *
        (((shoffOfNat dr.pullS)⁻¹ * (shoffOfNat dr.pullS)⁻¹) *
          (shoffOfNat dr.pullS * shoffOfNat dr.pullS)) := by
      clear hc1 hc2 hc3 hLag hwwR hppR hWpullR hS hWxR hWyR hWzR hNdX hNdY hNdZ hDotVal; grind
    rw [hRearr, shoff_inv2_mul_sq hscNe, shoff_inv2_mul_sq hpsNe, CReal.mul_one, CReal.mul_one]
  · rw [hDotVal]
    have hInvHNe : (shoffOfNat h)⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel hhNe; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    rw [shoff_inv_mul_inv hddNe hInvHNe]
    calc shoffOfInt dr.dNum * (shoffOfNat h)⁻¹ * (((shoffOfNat h)⁻¹)⁻¹ * (shoffOfInt dr.dDen)⁻¹) =
        shoffOfInt dr.dNum * ((shoffOfNat h)⁻¹ * ((shoffOfNat h)⁻¹)⁻¹) *
          (shoffOfInt dr.dDen)⁻¹ := by
          clear hDotVal hInvHNe; grind
      _ = shoffOfInt dr.dNum * 1 * (shoffOfInt dr.dDen)⁻¹ := by rw [CReal.mul_inv_cancel hInvHNe]
      _ = shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹ := by rw [CReal.mul_one]

/-! ## 7. Export 6 Math: Cylindrical Boss/Hole-to-Cone Drafting -/

/-- Exact validity (`VkabSurfValid`) of the drafted conical surface (`shoffDraftCylToCone`). -/
public theorem shoff_draft_cyl_to_cone_valid {s : VkabSurfModel} {dr : ShoffDraftSpecModel}
    {hBot hTop : Int} (hOk : ShoffDraftCylToConeOk s dr hBot hTop) :
    VkabSurfValid (shoffDraftCylToCone s dr hBot hTop).cone := by
  rcases hOk with ⟨hVal, _, hDr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcx, hcy, hcz⟩
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨hid, _, hsc1, hsc2, _, _, _,
    hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, _, _,
    huu, hvv, hww, huv, hvw, hwu, hdet, _, _, _⟩
  rcases hDr with ⟨_, _, _, _, _, _, _, _, _, hdnB, hdnNe, hdd1, hdd2⟩
  dsimp only [shoffDraftCylToCone] at hcx hcy hcz ⊢
  have hr1B : vkabInCoord (dr.dNum.natAbs : Int) := by
    unfold shoffInDraft shoffDraftBound vkabInCoord vkabCoordBound at *; omega
  have hr2B : vkabInCoord dr.dDen := by
    unfold shoffDraftBound vkabInCoord vkabCoordBound at *; omega
  have hr1Pos : (0 : Int) < (dr.dNum.natAbs : Int) := by
    have := Int.natAbs_pos.mpr hdnNe; omega
  unfold VkabSurfValid
  by_cases hPos : 0 < dr.dNum
  · simp only [hPos, ↓reduceIte] at hcx hcy hcz ⊢
    have hNegF : ∀ a : Int, vkabInFrame a → vkabInFrame (-a) := by
      intro a ha; unfold vkabInFrame vkabFrameScaleMaxI at ha ⊢; omega
    have hNegVV : (-s.vx) * (-s.vx) + (-s.vy) * (-s.vy) + (-s.vz) * (-s.vz) =
        (s.frameScale : Int) * (s.frameScale : Int) := by
      simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hvv
    have hNegWW : (-s.wx) * (-s.wx) + (-s.wy) * (-s.wy) + (-s.wz) * (-s.wz) =
        (s.frameScale : Int) * (s.frameScale : Int) := by
      simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hww
    have hNegUV : s.ux * (-s.vx) + s.uy * (-s.vy) + s.uz * (-s.vz) = 0 := by
      simp only [Int.mul_neg]; omega
    have hNegVW : (-s.vx) * (-s.wx) + (-s.vy) * (-s.wy) + (-s.vz) * (-s.wz) = 0 := by
      simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hvw
    have hNegWU : (-s.wx) * s.ux + (-s.wy) * s.uy + (-s.wz) * s.uz = 0 := by
      simp only [Int.neg_mul]; omega
    have hNegDet : (s.uy * (-s.vz) - s.uz * (-s.vy)) * (-s.wx) +
        (s.uz * (-s.vx) - s.ux * (-s.vz)) * (-s.wy) +
        (s.ux * (-s.vy) - s.uy * (-s.vx)) * (-s.wz) =
        (s.frameScale : Int) * (s.frameScale : Int) * (s.frameScale : Int) := by
      have hEq : (s.uy * (-s.vz) - s.uz * (-s.vy)) * (-s.wx) +
          (s.uz * (-s.vx) - s.ux * (-s.vz)) * (-s.wy) +
          (s.ux * (-s.vy) - s.uy * (-s.vx)) * (-s.wz) =
          (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
          (s.ux * s.vy - s.uy * s.vx) * s.wz := by
        clear hdet huu hvv hww huv hvw hwu; grind
      rw [hEq]; exact hdet
    exact ⟨hid, by change vkabSurfCone ≤ vkabSurfTorus; decide, hsc1, hsc2, hcx, hcy, hcz,
      hux, huy, huz, hNegF _ hvx, hNegF _ hvy, hNegF _ hvz,
      hNegF _ hwx, hNegF _ hwy, hNegF _ hwz, hr1B, hr2B,
      huu, hNegVV, hNegWW, hNegUV, hNegVW, hNegWU, hNegDet,
      fun h => by rcases h with h | h <;> simp [vkabSurfCone, vkabSurfCylinder,
        vkabSurfSphere] at h,
      fun _ => ⟨hr1Pos, by omega⟩,
      fun h => by simp [vkabSurfCone, vkabSurfTorus] at h⟩
  · simp only [hPos, ↓reduceIte] at hcx hcy hcz ⊢
    exact ⟨hid, by change vkabSurfCone ≤ vkabSurfTorus; decide, hsc1, hsc2, hcx, hcy, hcz,
      hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, hr1B, hr2B,
      huu, hvv, hww, huv, hvw, hwu, hdet,
      fun h => by rcases h with h | h <;> simp [vkabSurfCone, vkabSurfCylinder,
        vkabSurfSphere] at h,
      fun _ => ⟨hr1Pos, by omega⟩,
      fun h => by simp [vkabSurfCone, vkabSurfTorus] at h⟩

/-- **[FLAGSHIP THEOREM 6]** Valid cylindrical boss/hole drafting produces a valid `Cone` such that:
1. Every point `p` on the parting-plane base circle (`h = 0`, `ρ² = R_cyl²`) satisfies
   `F_cone(p) = 0` identically in `CReal³`!
2. At EVERY height `h ∈ [hBot, hTop]` along the pull axis, the drafted cross-section radius
   `R(h) = R_cyl - h · (dNum / dDen)` is STRICTLY POSITIVE (`0 < R(h)`), and any point `p` at
   signed height `h` lies on `F_cone(p) = 0` iff its radial distance squared equals `R(h)²`! -/
public theorem shoff_draft_cyl_to_cone_exact
    {s : VkabSurfModel} {dr : ShoffDraftSpecModel} {hBot hTop : Int}
    (hOk : ShoffDraftCylToConeOk s dr hBot hTop) :
    let out := shoffDraftCylToCone s dr hBot hTop
    let sc := shoffOfNat s.frameScale
    let invSc := sc⁻¹
    let u : Pt3 := (invSc * shoffOfInt s.ux, invSc * shoffOfInt s.uy, invSc * shoffOfInt s.uz)
    let v : Pt3 := (invSc * shoffOfInt s.vx, invSc * shoffOfInt s.vy, invSc * shoffOfInt s.vz)
    let w : Pt3 := (invSc * shoffOfInt s.wx, invSc * shoffOfInt s.wy, invSc * shoffOfInt s.wz)
    let cPart : Pt3 := (shoffOfInt out.cPartX, shoffOfInt out.cPartY, shoffOfInt out.cPartZ)
    VkabSurfValid out.cone ∧ 0 < out.rBotNum ∧ 0 < out.rTopNum ∧
    (∀ p : Pt3,
      let d : Pt3 := (p.1 - cPart.1, p.2.1 - cPart.2.1, p.2.2 - cPart.2.2)
      let x := shoffDot3 d u
      let y := shoffDot3 d v
      let h := shoffDot3 d w
      (h = 0 → x * x + y * y = shoffOfInt s.r1 * shoffOfInt s.r1 →
        vkabSurfEvalReal out.cone p = 0) ∧
      (vkabSurfEvalReal out.cone p = 0 ↔
        x * x + y * y =
          (shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) *
          (shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)))) ∧
    (∀ h : CReal, shoffOfInt hBot ≤ h → h ≤ shoffOfInt hTop →
      (0 : CReal) < shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) := by
  have hValCone := shoff_draft_cyl_to_cone_valid hOk
  rcases hOk with ⟨hVal, _, hDr, _, _, _, hBotLt, hRbot, hRtop, _, _, _, _, _, _,
    hax, hay, haz, _, _, _⟩
  unfold VkabSurfValid at hVal; dsimp only at hVal
  rcases hVal with ⟨_, _, hsc1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hww, _, hvw, hwu, _, _, _, _⟩
  rcases hDr with ⟨_, _, _, _, _, _, _, _, _, _, hdnNe, hdd1, _⟩
  have hscNe : shoffOfNat s.frameScale ≠ 0 := shoff_ofNat_ne_zero (by omega)
  have hdnNeR : shoffOfInt dr.dNum ≠ 0 := shoff_ofInt_ne_zero hdnNe
  have hddNeR : shoffOfInt dr.dDen ≠ 0 := shoff_ofInt_ne_zero (by omega)
  have hddPos : (0 : CReal) < shoffOfInt dr.dDen := shoff_ofInt_pos (by omega)
  let out := shoffDraftCylToCone s dr hBot hTop
  let sgn : Int := if 0 < dr.dNum then 1 else -1
  let absDn : Nat := dr.dNum.natAbs
  let numA := sgn * s.r1 * dr.dDen
  let denA := absDn * s.frameScale
  let sc : CReal := shoffOfNat s.frameScale
  have hAbsDnNe : shoffOfNat absDn ≠ 0 := shoff_ofNat_ne_zero (Int.natAbs_ne_zero.mpr hdnNe)
  have hSgnMul : shoffOfInt sgn * shoffOfInt dr.dNum = shoffOfNat absDn := by
    have hInt : sgn * dr.dNum = (absDn : Int) := by
      dsimp only [sgn, absDn]; by_cases h : 0 < dr.dNum <;> simp only [h, ↓reduceIte] <;> omega
    have := congrArg shoffOfInt hInt
    simpa [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using this
  let hApex : CReal := shoffOfInt s.r1 * shoffOfInt dr.dDen * (shoffOfInt dr.dNum)⁻¹
  have mkA : ∀ w : Int,
      shoffSDivPos (numA * w) denA * (denA : Int) = numA * w →
      shoffOfInt (shoffSDivPos (numA * w) denA) = hApex * (sc⁻¹ * shoffOfInt w) := by
    intro w hw
    have h1 := congrArg shoffOfInt hw
    rw [shoff_ofInt_mul, shoff_ofInt_mul, Int.natCast_mul, shoff_ofInt_mul,
      ← shoff_ofNat_eq_ofInt, ← shoff_ofNat_eq_ofInt] at h1
    dsimp only [numA] at h1
    rw [shoff_ofInt_mul, shoff_ofInt_mul] at h1
    have h2 := shoff_eq_of_mul_eq (shoff_mul_ne_zero hAbsDnNe hscNe) h1
    rw [h2, shoff_inv_mul_inv hAbsDnNe hscNe]
    have hSgnEq : shoffOfInt sgn * (shoffOfNat absDn)⁻¹ = (shoffOfInt dr.dNum)⁻¹ := by
      apply shoff_cancel_right hAbsDnNe
      apply shoff_cancel_right hdnNeR
      calc shoffOfInt sgn * (shoffOfNat absDn)⁻¹ * shoffOfNat absDn * shoffOfInt dr.dNum =
          shoffOfInt sgn * ((shoffOfNat absDn)⁻¹ * shoffOfNat absDn) * shoffOfInt dr.dNum := by
            clear hSgnMul h1 h2; grind
        _ = shoffOfInt sgn * 1 * shoffOfInt dr.dNum := by rw [shoff_inv_mul_self hAbsDnNe]
        _ = shoffOfNat absDn := by rw [CReal.mul_one]; exact hSgnMul
        _ = ((shoffOfInt dr.dNum)⁻¹ * shoffOfInt dr.dNum) * shoffOfNat absDn := by
            rw [shoff_inv_mul_self hdnNeR, CReal.one_mul]
        _ = (shoffOfInt dr.dNum)⁻¹ * shoffOfNat absDn * shoffOfInt dr.dNum := by
            clear hSgnMul h1 h2; grind
    dsimp only [hApex, sc]
    calc shoffOfInt sgn * shoffOfInt s.r1 * shoffOfInt dr.dDen * shoffOfInt w *
          ((shoffOfNat s.frameScale)⁻¹ * (shoffOfNat absDn)⁻¹) =
        (shoffOfInt s.r1 * shoffOfInt dr.dDen * (shoffOfInt sgn * (shoffOfNat absDn)⁻¹)) *
          ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt w) := by clear hSgnEq h1 h2; grind
      _ = shoffOfInt s.r1 * shoffOfInt dr.dDen * (shoffOfInt dr.dNum)⁻¹ *
          ((shoffOfNat s.frameScale)⁻¹ * shoffOfInt w) := by rw [hSgnEq]
  have haxR := mkA s.wx hax; have hayR := mkA s.wy hay; have hazR := mkA s.wz haz
  have hAbsSq : shoffOfNat absDn * shoffOfNat absDn = shoffOfInt dr.dNum * shoffOfInt dr.dNum := by
    have hInt : (absDn : Int) * (absDn : Int) = dr.dNum * dr.dNum := by
      dsimp only [absDn]
      cases Int.natAbs_eq dr.dNum with
      | inl h => rw [← h]
      | inr h => have : (dr.dNum.natAbs : Int) = -dr.dNum := by omega
                 rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have := congrArg shoffOfInt hInt
    simpa [shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using this
  have hWu : shoffOfInt s.wx * shoffOfInt s.ux + shoffOfInt s.wy * shoffOfInt s.uy +
      shoffOfInt s.wz * shoffOfInt s.uz = 0 := by
    have := congrArg shoffOfInt hwu
    simpa [shoff_ofInt_add, shoff_ofInt_mul, shoff_ofInt_zero] using this
  have hWv : shoffOfInt s.wx * shoffOfInt s.vx + shoffOfInt s.wy * shoffOfInt s.vy +
      shoffOfInt s.wz * shoffOfInt s.vz = 0 := by
    have := congrArg shoffOfInt hvw
    have h0 : shoffOfInt s.vx * shoffOfInt s.wx + shoffOfInt s.vy * shoffOfInt s.wy +
        shoffOfInt s.vz * shoffOfInt s.wz = 0 := by
      simpa [shoff_ofInt_add, shoff_ofInt_mul, shoff_ofInt_zero] using this
    rw [CReal.mul_comm (shoffOfInt s.vx), CReal.mul_comm (shoffOfInt s.vy),
      CReal.mul_comm (shoffOfInt s.vz)] at h0; exact h0
  have hWw : shoffOfInt s.wx * shoffOfInt s.wx + shoffOfInt s.wy * shoffOfInt s.wy +
      shoffOfInt s.wz * shoffOfInt s.wz = sc * sc := by
    have := congrArg shoffOfInt hww
    simpa [shoff_ofInt_add, shoff_ofInt_mul, ← shoff_ofNat_eq_ofInt] using this
  have hCx : shoffOfInt out.cone.cx = shoffOfInt out.cPartX + hApex * (sc⁻¹ * shoffOfInt s.wx) := by
    dsimp only [out, shoffDraftCylToCone]; rw [shoff_ofInt_add, haxR]
  have hCy : shoffOfInt out.cone.cy = shoffOfInt out.cPartY + hApex * (sc⁻¹ * shoffOfInt s.wy) := by
    dsimp only [out, shoffDraftCylToCone]; rw [shoff_ofInt_add, hayR]
  have hCz : shoffOfInt out.cone.cz = shoffOfInt out.cPartZ + hApex * (sc⁻¹ * shoffOfInt s.wz) := by
    dsimp only [out, shoffDraftCylToCone]; rw [shoff_ofInt_add, hazR]
  refine ⟨hValCone, hRbot, hRtop, ?_, ?_⟩
  · intro p
    let invSc := sc⁻¹
    let u : Pt3 := (invSc * shoffOfInt s.ux, invSc * shoffOfInt s.uy, invSc * shoffOfInt s.uz)
    let v : Pt3 := (invSc * shoffOfInt s.vx, invSc * shoffOfInt s.vy, invSc * shoffOfInt s.vz)
    let w : Pt3 := (invSc * shoffOfInt s.wx, invSc * shoffOfInt s.wy, invSc * shoffOfInt s.wz)
    let d : Pt3 := (p.1 - shoffOfInt out.cPartX, p.2.1 - shoffOfInt out.cPartY,
      p.2.2 - shoffOfInt out.cPartZ)
    let x := shoffDot3 d u; let y := shoffDot3 d v; let h := shoffDot3 d w
    have hScDot : ∀ a1 a2 a3 : CReal,
        sc * (d.1 * (sc⁻¹ * a1) + d.2.1 * (sc⁻¹ * a2) + d.2.2 * (sc⁻¹ * a3)) =
        d.1 * a1 + d.2.1 * a2 + d.2.2 * a3 := by
      intro a1 a2 a3
      rw [shoff_dot_scale_left, ← CReal.mul_assoc, CReal.mul_inv_cancel hscNe, CReal.one_mul]
    have hLx : (p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.ux +
        (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.uy +
        (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.uz = sc * x := by
      dsimp only [x, u, shoffDot3, invSc]
      rw [hCx, hCy, hCz, hScDot]
      have hSub : (p.1 - (shoffOfInt out.cPartX + hApex * (sc⁻¹ * shoffOfInt s.wx))) *
            shoffOfInt s.ux +
          (p.2.1 - (shoffOfInt out.cPartY + hApex * (sc⁻¹ * shoffOfInt s.wy))) * shoffOfInt s.uy +
          (p.2.2 - (shoffOfInt out.cPartZ + hApex * (sc⁻¹ * shoffOfInt s.wz))) * shoffOfInt s.uz =
          d.1 * shoffOfInt s.ux + d.2.1 * shoffOfInt s.uy + d.2.2 * shoffOfInt s.uz -
          (hApex * sc⁻¹) * (shoffOfInt s.wx * shoffOfInt s.ux +
            shoffOfInt s.wy * shoffOfInt s.uy + shoffOfInt s.wz * shoffOfInt s.uz) := by
        dsimp only [d]; clear hWu hCx hCy hCz hScDot; grind
      rw [hSub, hWu, CReal.mul_zero, CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_zero]
    have hLy : (p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.vx +
        (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.vy +
        (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.vz = sc * y := by
      dsimp only [y, v, shoffDot3, invSc]
      rw [hCx, hCy, hCz, hScDot]
      have hSub : (p.1 - (shoffOfInt out.cPartX + hApex * (sc⁻¹ * shoffOfInt s.wx))) *
            shoffOfInt s.vx +
          (p.2.1 - (shoffOfInt out.cPartY + hApex * (sc⁻¹ * shoffOfInt s.wy))) * shoffOfInt s.vy +
          (p.2.2 - (shoffOfInt out.cPartZ + hApex * (sc⁻¹ * shoffOfInt s.wz))) * shoffOfInt s.vz =
          d.1 * shoffOfInt s.vx + d.2.1 * shoffOfInt s.vy + d.2.2 * shoffOfInt s.vz -
          (hApex * sc⁻¹) * (shoffOfInt s.wx * shoffOfInt s.vx +
            shoffOfInt s.wy * shoffOfInt s.vy + shoffOfInt s.wz * shoffOfInt s.vz) := by
        dsimp only [d]; clear hWv hCx hCy hCz hScDot hLx; grind
      rw [hSub, hWv, CReal.mul_zero, CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_zero]
    have hLz : (p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.wx +
        (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.wy +
        (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.wz = sc * (h - hApex) := by
      dsimp only [h, w, shoffDot3, invSc]
      rw [hCx, hCy, hCz, CReal.mul_sub, hScDot]
      have hSub : (p.1 - (shoffOfInt out.cPartX + hApex * (sc⁻¹ * shoffOfInt s.wx))) *
            shoffOfInt s.wx +
          (p.2.1 - (shoffOfInt out.cPartY + hApex * (sc⁻¹ * shoffOfInt s.wy))) * shoffOfInt s.wy +
          (p.2.2 - (shoffOfInt out.cPartZ + hApex * (sc⁻¹ * shoffOfInt s.wz))) * shoffOfInt s.wz =
          d.1 * shoffOfInt s.wx + d.2.1 * shoffOfInt s.wy + d.2.2 * shoffOfInt s.wz -
          (hApex * sc⁻¹) * (shoffOfInt s.wx * shoffOfInt s.wx +
            shoffOfInt s.wy * shoffOfInt s.wy + shoffOfInt s.wz * shoffOfInt s.wz) := by
        dsimp only [d]; clear hWw hCx hCy hCz hScDot hLx hLy; grind
      rw [hSub, hWw]
      have h2 : hApex * sc⁻¹ * (sc * sc) = sc * hApex := by
        calc hApex * sc⁻¹ * (sc * sc) = hApex * (sc⁻¹ * sc) * sc := by clear hSub hWw; grind
          _ = hApex * 1 * sc := by rw [shoff_inv_mul_self hscNe]
          _ = sc * hApex := by rw [CReal.mul_one, CReal.mul_comm]
      rw [h2]
    have hEval : vkabSurfEvalReal out.cone p =
        (sc * sc) * (shoffOfInt dr.dDen * shoffOfInt dr.dDen) *
        (x * x + y * y -
          (shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) *
          (shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹))) := by
      have hConeRaw : vkabSurfEvalReal out.cone p =
          (shoffOfInt dr.dDen * shoffOfInt dr.dDen) *
            ((sc * x) * (sc * x) + (sc * y) * (sc * y)) -
          (shoffOfNat absDn * shoffOfNat absDn) * ((sc * (h - hApex)) * (sc * (h - hApex))) := by
        have hK : out.cone.kind = vkabSurfCone := rfl
        have hU : out.cone.ux = s.ux ∧ out.cone.uy = s.uy ∧ out.cone.uz = s.uz := ⟨rfl, rfl, rfl⟩
        have hR : out.cone.r1 = (absDn : Int) ∧ out.cone.r2 = dr.dDen := ⟨rfl, rfl⟩
        unfold vkabSurfEvalReal
        rw [hK]
        simp only [show vkabSurfCone ≠ vkabSurfPlane by decide,
          show vkabSurfCone ≠ vkabSurfCylinder by decide, ↓reduceIte, hU.1, hU.2.1, hU.2.2,
          hR.1, hR.2]
        by_cases hPos : 0 < dr.dNum
        · have hVW : out.cone.vx = -s.vx ∧ out.cone.vy = -s.vy ∧ out.cone.vz = -s.vz ∧
              out.cone.wx = -s.wx ∧ out.cone.wy = -s.wy ∧ out.cone.wz = -s.wz := by
            dsimp only [out, shoffDraftCylToCone]; rw [ite_eq_left hPos]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          rw [hVW.1, hVW.2.1, hVW.2.2.1, hVW.2.2.2.1, hVW.2.2.2.2.1, hVW.2.2.2.2.2]
          change (shoffOfInt dr.dDen * shoffOfInt dr.dDen) *
              (((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.ux +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.uy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.uz) *
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.ux +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.uy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.uz) +
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt (-s.vx) +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt (-s.vy) +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt (-s.vz)) *
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt (-s.vx) +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt (-s.vy) +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt (-s.vz))) -
            (shoffOfNat absDn * shoffOfNat absDn) *
              (((p.1 - shoffOfInt out.cone.cx) * shoffOfInt (-s.wx) +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt (-s.wy) +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt (-s.wz)) *
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt (-s.wx) +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt (-s.wy) +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt (-s.wz))) = _
          simp only [shoff_ofInt_neg]
          have hLyN : (p.1 - shoffOfInt out.cone.cx) * -shoffOfInt s.vx +
              (p.2.1 - shoffOfInt out.cone.cy) * -shoffOfInt s.vy +
              (p.2.2 - shoffOfInt out.cone.cz) * -shoffOfInt s.vz = -(sc * y) := by
            rw [← hLy]; clear hLy hLx hLz; grind
          have hLzN : (p.1 - shoffOfInt out.cone.cx) * -shoffOfInt s.wx +
              (p.2.1 - shoffOfInt out.cone.cy) * -shoffOfInt s.wy +
              (p.2.2 - shoffOfInt out.cone.cz) * -shoffOfInt s.wz = -(sc * (h - hApex)) := by
            rw [← hLz]; clear hLy hLx hLz hLyN; grind
          have hNegSq : ∀ a : CReal, (-a) * (-a) = a * a := fun a => by
            rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
          rw [hLx, hLyN, hLzN, hNegSq, hNegSq]
        · have hVW : out.cone.vx = s.vx ∧ out.cone.vy = s.vy ∧ out.cone.vz = s.vz ∧
              out.cone.wx = s.wx ∧ out.cone.wy = s.wy ∧ out.cone.wz = s.wz := by
            dsimp only [out, shoffDraftCylToCone]; rw [ite_eq_right hPos]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          rw [hVW.1, hVW.2.1, hVW.2.2.1, hVW.2.2.2.1, hVW.2.2.2.2.1, hVW.2.2.2.2.2]
          change (shoffOfInt dr.dDen * shoffOfInt dr.dDen) *
              (((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.ux +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.uy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.uz) *
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.ux +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.uy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.uz) +
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.vx +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.vy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.vz) *
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.vx +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.vy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.vz)) -
            (shoffOfNat absDn * shoffOfNat absDn) *
              (((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.wx +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.wy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.wz) *
               ((p.1 - shoffOfInt out.cone.cx) * shoffOfInt s.wx +
                (p.2.1 - shoffOfInt out.cone.cy) * shoffOfInt s.wy +
                (p.2.2 - shoffOfInt out.cone.cz) * shoffOfInt s.wz)) = _
          rw [hLx, hLy, hLz]
      rw [hConeRaw, hAbsSq]
      exact shoff_cone_eval_alg hddNeR hdnNeR
    have hCoefNe : (sc * sc) * (shoffOfInt dr.dDen * shoffOfInt dr.dDen) ≠ 0 :=
      shoff_mul_ne_zero (shoff_mul_ne_zero hscNe hscNe) (shoff_mul_ne_zero hddNeR hddNeR)
    have hSub0 : ∀ a : CReal, a - 0 = a := fun a => by
      rw [CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_zero]
    have hSubSelf : ∀ a : CReal, a - a = 0 := fun a => by
      rw [CReal.sub_eq_add_neg, CReal.add_comm, CReal.neg_add_cancel]
    have hEqOfSub : ∀ a b : CReal, a - b = 0 → a = b := fun a b h0 => by
      have h1 := congrArg (· + b) h0
      rwa [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
        CReal.zero_add] at h1
    constructor
    · intro h0 hCirc
      rw [hEval]; change _ = 0
      have h0' : h = 0 := h0
      have hCirc' : x * x + y * y = shoffOfInt s.r1 * shoffOfInt s.r1 := hCirc
      rw [h0', hCirc', CReal.zero_mul, hSub0, hSubSelf, CReal.mul_zero]
    · rw [hEval]
      constructor
      · intro h0
        have hDiff : x * x + y * y -
            (shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) *
            (shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) = 0 :=
          shoff_cancel_left hCoefNe (by rw [h0, CReal.mul_zero])
        exact hEqOfSub _ _ hDiff
      · intro heq
        rw [heq, hSubSelf, CReal.mul_zero]
  · intro h hLo hHi
    have hRbotR : (0 : CReal) < shoffOfInt s.r1 * shoffOfInt dr.dDen -
        shoffOfInt hBot * shoffOfInt dr.dNum := by
      have := shoff_ofInt_pos hRbot
      simpa [shoffDraftCylToCone, shoff_ofInt_sub, shoff_ofInt_mul] using this
    have hRtopR : (0 : CReal) < shoffOfInt s.r1 * shoffOfInt dr.dDen -
        shoffOfInt hTop * shoffOfInt dr.dNum := by
      have := shoff_ofInt_pos hRtop
      simpa [shoffDraftCylToCone, shoff_ofInt_sub, shoff_ofInt_mul] using this
    have hNumPos : (0 : CReal) < shoffOfInt s.r1 * shoffOfInt dr.dDen - h * shoffOfInt dr.dNum := by
      by_cases hPos : 0 < dr.dNum
      · have hdPos : (0 : CReal) < shoffOfInt dr.dNum := shoff_ofInt_pos hPos
        have hMul : h * shoffOfInt dr.dNum ≤ shoffOfInt hTop * shoffOfInt dr.dNum := by
          have := CReal.mul_le_mul_of_nonneg_left hHi hdPos.1
          rwa [CReal.mul_comm, CReal.mul_comm (shoffOfInt dr.dNum)] at this
        have hSub : shoffOfInt s.r1 * shoffOfInt dr.dDen - shoffOfInt hTop * shoffOfInt dr.dNum ≤
            shoffOfInt s.r1 * shoffOfInt dr.dDen - h * shoffOfInt dr.dNum := by
          have := CReal.add_le_add_left (shoffOfInt s.r1 * shoffOfInt dr.dDen)
            (CReal.neg_le_neg hMul)
          rwa [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg] at this
        exact ⟨CReal.le_trans hRtopR.1 hSub, fun heq => hRtopR.2 (CReal.le_antisymm hRtopR.1
          (heq ▸ hSub))⟩
      · have hdNeg : (0 : CReal) < shoffOfInt (-dr.dNum) := shoff_ofInt_pos (by omega)
        rw [shoff_ofInt_neg] at hdNeg
        have hMul : shoffOfInt hBot * (-shoffOfInt dr.dNum) ≤ h * (-shoffOfInt dr.dNum) := by
          have := CReal.mul_le_mul_of_nonneg_left hLo hdNeg.1
          rwa [CReal.mul_comm, CReal.mul_comm (-shoffOfInt dr.dNum)] at this
        have hSub : shoffOfInt s.r1 * shoffOfInt dr.dDen - shoffOfInt hBot * shoffOfInt dr.dNum ≤
            shoffOfInt s.r1 * shoffOfInt dr.dDen - h * shoffOfInt dr.dNum := by
          have h1 := CReal.add_le_add_left (shoffOfInt s.r1 * shoffOfInt dr.dDen) hMul
          rwa [CReal.mul_neg, CReal.mul_neg, ← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg] at h1
        exact ⟨CReal.le_trans hRbotR.1 hSub, fun heq => hRbotR.2 (CReal.le_antisymm hRbotR.1
          (heq ▸ hSub))⟩
    have hEq :
        shoffOfInt s.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹) =
        (shoffOfInt s.r1 * shoffOfInt dr.dDen - h * shoffOfInt dr.dNum) *
          (shoffOfInt dr.dDen)⁻¹ := by
      rw [CReal.sub_mul, CReal.mul_assoc (shoffOfInt s.r1), CReal.mul_inv_cancel hddNeR,
        CReal.mul_one, CReal.mul_assoc]
    rw [hEq]
    exact shoff_mul_pos hNumPos (shoff_inv_pos hddPos)

#assert_std3 shoff_isqrt_spec
#assert_std3 shoff_sdiv_pos_mul_eq
#assert_std3 shoff_sdiv_pos_of_dvd
#assert_std3 shoff_sdiv_pos_bound
#assert_std3 shoff_i128_val_ofInt
#assert_std3 shoff_offset_surf_valid
#assert_std3 shoff_offset_surf_exact_dist
#assert_std3 shoff_offset_csg_valid_and_monotone
#assert_std3 shoff_wire_lcm_dvd
#assert_std3 shoff_wire_miter_exact_dist_and_noninvert
#assert_std3 shoff_shell_box_volume_exact
#assert_std3 shoff_draft_plane_valid
#assert_std3 shoff_draft_plane_hinge_and_slope_exact
#assert_std3 shoff_draft_cyl_to_cone_valid
#assert_std3 shoff_draft_cyl_to_cone_exact

end LeanQbe.T.Examples.BRep.Proofs
