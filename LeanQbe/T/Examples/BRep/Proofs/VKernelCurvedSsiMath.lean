/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Machine-Checked Mathematical Soundness Proofs for Stage V3 `NativeBRepVKernelCurvedSsi`
  (`BRep/Proofs/VKernelCurvedSsiMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `admit`, `0` ISA imports, `0` `Flint.Proofs.RealGrind`,
`0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`) mathematical proofs establishing all five
core Stage V3 theorems:
1. `vkSsi_chart_on_surface`: exact `CReal³` proof that our rational `(1,1,2)` / `(1,1,2)²` chart
   parametrization `vkSsiChartPtReal S u v` lies identically on `S` (`vkSsiImplicitReal S ... = 0`)
   for ALL `5` analytic surface kinds (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`).
2. `vkSsi_implicit_curve_exact`: exact `CReal³` proof that cleared bivariate SSI polynomial
   `F_{a,b}(u, v) = 0 ↔ F_{S_b}(S_a(u, v)) = 0` uniformly across ALL `25` ordered (`15` unordered)
   analytic surface pairs, plus explicit corollaries for plane–sphere, plane–cylinder, plane–cone,
   cylinder–cylinder (Steinmetz), cylinder–sphere (Viviani), and sphere–torus.
3. `vkSsi_monotone_arcs_smooth_and_disjoint`: on any critical-free open slab `(u0, u1)` where
   `lc_v(F) ≠ 0`, `Disc_v(F) ≠ 0`, `Res_v(F, ∂F/∂u) ≠ 0`, and pairwise `Res_v(F, G) ≠ 0` for two
   distinct curves `F, G`, branches of `F` have zero vertical poles/folds/cusps/extrema and
   continuous branches `v1` of `F` and `v2` of `G` preserve strict vertical order `v1(u) < v2(u)`.
4. `vkSsi_arrange_uv_dcel_all_ok` (composing `vkSsiAngleLt_iff_dcel2dAngleLt`, `vkSsiAngleLt_trans`,
   and `vkSsi_star_wiring_next_prev_bijection`): bridges a stage-level `VkSsiConstructedOk` witness
   (star-wired twins + `vkSsiAngleLt`-sorted vertex stars + Stage 3–4 cycle/face/Euler invariants)
   into full `Dcel2DAllOk`, deriving `Dcel2DTwinsOk` (`next`/`prev` mutual inverses),
   `Dcel2DCyclicOrderOk` (`dcel2dAngleLt` star order), `Dcel2DEulerOk`, and planar Euler–Poincaré.
5. `vkSsi_vertical_ray_hole_nesting_exact`: exact branch-rank vertical-ray upward jump & parity
   correctly determines hole enclosure / point-in-loop membership with zero floating-point error.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `RealGrind`) -/

private noncomputable def vkSsiPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkSsiPowNC x n

private noncomputable def vkSsiZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkSsiPowNC x n
  | .negSucc n => (vkSsiPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkSsiPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkSsiZPowNC⟩

private theorem vkSsi_zpow_neg (a : CReal) (n : Int) :
    vkSsiZPowNC a (-n) = (vkSsiZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkSsiPowNC a (j + 1))).symm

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
  pow_succ a n := CReal.mul_comm a (vkSsiPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkSsiPowNC a n)
  zpow_neg := vkSsi_zpow_neg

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
  lt_iff := vkAlg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkAlg_zero_lt_one
  mul_lt_mul_of_pos_left := vkAlg_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := vkAlg_mul_lt_of_pos_right

private theorem vkSsi_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x :=
  CReal.sq_nonneg x

private theorem vkSsi_one_add_sq_pos (x : CReal) : (0 : CReal) < (1 : CReal) + x * x := by
  have hx := vkSsi_sq_nonneg x
  have h1 := vkAlg_zero_lt_one
  grind

private theorem vkSsi_one_add_sq2_pos (x y : CReal) :
    (0 : CReal) < (1 : CReal) + x * x + y * y := by
  have hx := vkSsi_sq_nonneg x
  have hy := vkSsi_sq_nonneg y
  have h1 := vkAlg_zero_lt_one
  grind

private theorem vkSsi_intReal_dot3 (a1 a2 a3 b1 b2 b3 : Int) :
    vkSsiIntReal (vkSsiDot3 a1 a2 a3 b1 b2 b3) =
      vkSsiIntReal a1 * vkSsiIntReal b1 + vkSsiIntReal a2 * vkSsiIntReal b2 +
      vkSsiIntReal a3 * vkSsiIntReal b3 := by
  unfold vkSsiIntReal vkSsiDot3
  rw [vkAlg_ofInt_add, vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul]

private theorem vkSsi_intReal_mul (a b : Int) :
    vkSsiIntReal (a * b) = vkSsiIntReal a * vkSsiIntReal b :=
  vkAlg_ofInt_mul a b

private theorem vkSsi_intReal_zero : vkSsiIntReal 0 = (0 : CReal) := rfl

private theorem vkSsi_frameScale_pos {s : VkSsiSurfModel} (hs : VkSsiSurfValid s) :
    (0 : CReal) < vkSsiIntReal (s.frameScale : Int) := by
  unfold vkSsiIntReal
  exact vkAlg_ofInt_pos (by have := hs.2.2.1; omega)

private theorem vkSsi_w0_pos (s : VkSsiSurfModel) (u v : CReal) :
    (0 : CReal) < (vkSsiLocalChartHom s u v).2.2.2 := by
  unfold vkSsiLocalChartHom
  split
  · exact vkAlg_zero_lt_one
  · split
    · exact vkSsi_one_add_sq_pos u
    · split
      · exact vkSsi_one_add_sq_pos u
      · split
        · exact vkSsi_one_add_sq2_pos u v
        · have hu := vkSsi_one_add_sq_pos u
          have hv := vkSsi_one_add_sq_pos v
          have hm := vkAlg_mul_lt_of_pos_left hv hu
          rwa [CReal.mul_zero] at hm

private theorem vkSsi_ortho_proj_coord {a1 a2 a3 sc w0 ux uy uz vx vy vz wx wy wz bx by_ bz : CReal}
    (hsc : sc ≠ (0 : CReal)) (hw0 : w0 ≠ (0 : CReal))
    (h1 : ux * bx + uy * by_ + uz * bz = sc * sc)
    (h2 : vx * bx + vy * by_ + vz * bz = (0 : CReal))
    (h3 : wx * bx + wy * by_ + wz * bz = (0 : CReal)) :
    let W := sc * w0
    (((a1 * ux + a2 * vx + a3 * wx) / W) * bx +
     ((a1 * uy + a2 * vy + a3 * wy) / W) * by_ +
     ((a1 * uz + a2 * vz + a3 * wz) / W) * bz) / sc = a1 / w0 := by
  intro W
  have hW : W ≠ (0 : CReal) := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hsc hw0
  have hnum : (a1 * ux + a2 * vx + a3 * wx) * bx +
      (a1 * uy + a2 * vy + a3 * wy) * by_ +
      (a1 * uz + a2 * vz + a3 * wz) * bz = a1 * (sc * sc) := by
    have hlin : (a1 * ux + a2 * vx + a3 * wx) * bx +
        (a1 * uy + a2 * vy + a3 * wy) * by_ +
        (a1 * uz + a2 * vz + a3 * wz) * bz =
        a1 * (ux * bx + uy * by_ + uz * bz) +
        a2 * (vx * bx + vy * by_ + vz * bz) +
        a3 * (wx * bx + wy * by_ + wz * bz) := by grind
    rw [hlin, h1, h2, h3]; grind
  have hcomb : ((a1 * ux + a2 * vx + a3 * wx) / W) * bx +
      ((a1 * uy + a2 * vy + a3 * wy) / W) * by_ +
      ((a1 * uz + a2 * vz + a3 * wz) / W) * bz =
      ((a1 * ux + a2 * vx + a3 * wx) * bx +
       (a1 * uy + a2 * vy + a3 * wy) * by_ +
       (a1 * uz + a2 * vz + a3 * wz) * bz) / W := by grind
  rw [hcomb, hnum]; dsimp only [W]; grind

private theorem vkSsi_div_shift_sub (c lin W : CReal) (hW : W ≠ (0 : CReal)) :
    (c * W + lin) / W - c = lin / W := by
  grind

/-! ## 1. Exact `CReal³` Rational Chart & Analytic SSI Implicit Curve Theorems -/

/-- Exact positive denominator `W(u, v) = s.frameScale * w0(u, v) > 0` for every valid analytic
surface `s` and all `(u, v) ∈ CReal²` (zero poles, zero divisions by zero). -/
public theorem vkSsi_chart_den_pos (s : VkSsiSurfModel) (hs : VkSsiSurfValid s) (u v : CReal) :
    (0 : CReal) < (vkSsiChartHomReal s u v).2.2.2 := by
  unfold vkSsiChartHomReal
  dsimp only
  have hsc := vkSsi_frameScale_pos hs
  have hw0 := vkSsi_w0_pos s u v
  have hm := vkAlg_mul_lt_of_pos_left hw0 hsc
  rwa [CReal.mul_zero] at hm

/-- Exact local-frame pullback identity: evaluating `vkSsiLocalCoords s` at `vkSsiChartPtReal s u v`
recovers `(a1/w0, a2/w0, a3/w0)` identically for ALL `5` analytic surface kinds via integer
frame orthogonality (`U·U = V·V = W·W = sc²`, pairwise dots `= 0`). -/
public theorem vkSsi_localCoords_chartPt (s : VkSsiSurfModel) (hs : VkSsiSurfValid s)
    (u v : CReal) :
    let ch := vkSsiLocalChartHom s u v
    vkSsiLocalCoords s (vkSsiChartPtReal s u v) =
      (ch.1 / ch.2.2.2, ch.2.1 / ch.2.2.2, ch.2.2.1 / ch.2.2.2) := by
  have hscPos := vkSsi_frameScale_pos hs
  have hw0Pos := vkSsi_w0_pos s u v
  have hscNe : vkSsiIntReal (s.frameScale : Int) ≠ (0 : CReal) := hscPos.2.symm
  have hw0Ne : (vkSsiLocalChartHom s u v).2.2.2 ≠ (0 : CReal) := hw0Pos.2.symm
  have hWNe : vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2 ≠ (0 : CReal) :=
    fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hscNe hw0Ne
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hUU, hVV, hWW, hUV, hVW, hWU, _, _, _, _⟩
  have huu : vkSsiIntReal s.ux * vkSsiIntReal s.ux + vkSsiIntReal s.uy * vkSsiIntReal s.uy +
      vkSsiIntReal s.uz * vkSsiIntReal s.uz =
      vkSsiIntReal (s.frameScale : Int) * vkSsiIntReal (s.frameScale : Int) := by
    rw [← vkSsi_intReal_dot3, ← vkSsi_intReal_mul]; exact congrArg vkSsiIntReal hUU
  have hvv : vkSsiIntReal s.vx * vkSsiIntReal s.vx + vkSsiIntReal s.vy * vkSsiIntReal s.vy +
      vkSsiIntReal s.vz * vkSsiIntReal s.vz =
      vkSsiIntReal (s.frameScale : Int) * vkSsiIntReal (s.frameScale : Int) := by
    rw [← vkSsi_intReal_dot3, ← vkSsi_intReal_mul]; exact congrArg vkSsiIntReal hVV
  have hww : vkSsiIntReal s.wx * vkSsiIntReal s.wx + vkSsiIntReal s.wy * vkSsiIntReal s.wy +
      vkSsiIntReal s.wz * vkSsiIntReal s.wz =
      vkSsiIntReal (s.frameScale : Int) * vkSsiIntReal (s.frameScale : Int) := by
    rw [← vkSsi_intReal_dot3, ← vkSsi_intReal_mul]; exact congrArg vkSsiIntReal hWW
  have huv : vkSsiIntReal s.ux * vkSsiIntReal s.vx + vkSsiIntReal s.uy * vkSsiIntReal s.vy +
      vkSsiIntReal s.uz * vkSsiIntReal s.vz = (0 : CReal) := by
    rw [← vkSsi_intReal_dot3]; exact (congrArg vkSsiIntReal hUV).trans vkSsi_intReal_zero
  have hvu : vkSsiIntReal s.vx * vkSsiIntReal s.ux + vkSsiIntReal s.vy * vkSsiIntReal s.uy +
      vkSsiIntReal s.vz * vkSsiIntReal s.uz = (0 : CReal) := by grind
  have hvw : vkSsiIntReal s.vx * vkSsiIntReal s.wx + vkSsiIntReal s.vy * vkSsiIntReal s.wy +
      vkSsiIntReal s.vz * vkSsiIntReal s.wz = (0 : CReal) := by
    rw [← vkSsi_intReal_dot3]; exact (congrArg vkSsiIntReal hVW).trans vkSsi_intReal_zero
  have hwv : vkSsiIntReal s.wx * vkSsiIntReal s.vx + vkSsiIntReal s.wy * vkSsiIntReal s.vy +
      vkSsiIntReal s.wz * vkSsiIntReal s.vz = (0 : CReal) := by grind
  have hwu : vkSsiIntReal s.wx * vkSsiIntReal s.ux + vkSsiIntReal s.wy * vkSsiIntReal s.uy +
      vkSsiIntReal s.wz * vkSsiIntReal s.uz = (0 : CReal) := by
    rw [← vkSsi_intReal_dot3]; exact (congrArg vkSsiIntReal hWU).trans vkSsi_intReal_zero
  have huw : vkSsiIntReal s.ux * vkSsiIntReal s.wx + vkSsiIntReal s.uy * vkSsiIntReal s.wy +
      vkSsiIntReal s.uz * vkSsiIntReal s.wz = (0 : CReal) := by grind
  unfold vkSsiLocalCoords vkSsiChartPtReal vkSsiChartHomReal
  dsimp only
  have hdx : (vkSsiIntReal s.cx * (vkSsiIntReal (s.frameScale : Int) *
        (vkSsiLocalChartHom s u v).2.2.2) +
      (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
      (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx +
      (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx) /
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) -
      vkSsiIntReal s.cx =
      ((vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
       (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx +
       (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx) /
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) := by
    have := vkSsi_div_shift_sub (vkSsiIntReal s.cx)
      ((vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
       (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx +
       (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx)
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) hWNe
    grind
  have hdy : (vkSsiIntReal s.cy * (vkSsiIntReal (s.frameScale : Int) *
        (vkSsiLocalChartHom s u v).2.2.2) +
      (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
      (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy +
      (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy) /
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) -
      vkSsiIntReal s.cy =
      ((vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
       (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy +
       (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy) /
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) := by
    have := vkSsi_div_shift_sub (vkSsiIntReal s.cy)
      ((vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
       (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy +
       (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy)
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) hWNe
    grind
  have hdz : (vkSsiIntReal s.cz * (vkSsiIntReal (s.frameScale : Int) *
        (vkSsiLocalChartHom s u v).2.2.2) +
      (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
      (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz +
      (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz) /
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) -
      vkSsiIntReal s.cz =
      ((vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
       (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz +
       (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz) /
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) := by
    have := vkSsi_div_shift_sub (vkSsiIntReal s.cz)
      ((vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
       (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz +
       (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz)
      (vkSsiIntReal (s.frameScale : Int) * (vkSsiLocalChartHom s u v).2.2.2) hWNe
    grind
  rw [hdx, hdy, hdz]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact vkSsi_ortho_proj_coord hscNe hw0Ne huu hvu hwu
  · have h := vkSsi_ortho_proj_coord (a1 := (vkSsiLocalChartHom s u v).2.1)
      (a2 := (vkSsiLocalChartHom s u v).1) (a3 := (vkSsiLocalChartHom s u v).2.2.1)
      hscNe hw0Ne hvv huv hwv
    have hrw1 : (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx =
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx +
        (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx := by grind
    have hrw2 : (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy =
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy +
        (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy := by grind
    have hrw3 : (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz =
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz +
        (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz := by grind
    rw [hrw1, hrw2, hrw3]; exact h
  · have h := vkSsi_ortho_proj_coord (a1 := (vkSsiLocalChartHom s u v).2.2.1)
      (a2 := (vkSsiLocalChartHom s u v).1) (a3 := (vkSsiLocalChartHom s u v).2.1)
      hscNe hw0Ne hww huw hvw
    have hrw1 : (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx =
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wx +
        (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.ux +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vx := by grind
    have hrw2 : (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy =
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wy +
        (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uy +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vy := by grind
    have hrw3 : (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz +
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz =
        (vkSsiLocalChartHom s u v).2.2.1 * vkSsiIntReal s.wz +
        (vkSsiLocalChartHom s u v).1 * vkSsiIntReal s.uz +
        (vkSsiLocalChartHom s u v).2.1 * vkSsiIntReal s.vz := by grind
    rw [hrw1, hrw2, hrw3]; exact h

/-- **Theorem 1 (`vkSsi_chart_on_surface`)**:
For EVERY valid analytic surface `s` across all `5` kinds (`Plane`, `Cylinder`, `Cone`, `Sphere`,
`Torus`) and EVERY `(u, v) ∈ CReal²`, our rational stereographic / `(1,1,2)` / `(1,1,2)²` chart
point `vkSsiChartPtReal s u v` lies identically on `s`: `vkSsiImplicitReal s (S(u, v)) = 0`! -/
public theorem vkSsi_chart_on_surface (s : VkSsiSurfModel) (hs : VkSsiSurfValid s)
    (u v : CReal) :
    vkSsiImplicitReal s (vkSsiChartPtReal s u v) = (0 : CReal) := by
  unfold vkSsiImplicitReal
  rw [vkSsi_localCoords_chartPt s hs u v]
  have hw0Ne : (vkSsiLocalChartHom s u v).2.2.2 ≠ (0 : CReal) := (vkSsi_w0_pos s u v).2.symm
  unfold vkSsiLocalChartHom at hw0Ne ⊢
  by_cases h0 : s.kind = vkSsiSurfPlane
  · simp only [h0, ↓reduceIte] at hw0Ne ⊢; grind
  · simp only [h0, ↓reduceIte] at hw0Ne ⊢
    by_cases h1 : s.kind = vkSsiSurfCylinder
    · simp only [h1, ↓reduceIte] at hw0Ne ⊢; grind
    · simp only [h1, ↓reduceIte] at hw0Ne ⊢
      by_cases h2 : s.kind = vkSsiSurfCone
      · simp only [h2, ↓reduceIte] at hw0Ne ⊢; grind
      · simp only [h2, ↓reduceIte] at hw0Ne ⊢
        by_cases h3 : s.kind = vkSsiSurfSphere
        · simp only [h3, ↓reduceIte] at hw0Ne ⊢; grind
        · simp only [h3, ↓reduceIte] at hw0Ne ⊢
          have huNe : (1 : CReal) + u * u ≠ (0 : CReal) := (vkSsi_one_add_sq_pos u).2.symm
          have hvNe : (1 : CReal) + v * v ≠ (0 : CReal) := (vkSsi_one_add_sq_pos v).2.symm
          grind

private theorem vkSsi_hom_local_scale (X Y Z W cx cy cz bx by_ bz sc : CReal)
    (hW : W ≠ (0 : CReal)) (hsc : sc ≠ (0 : CReal)) :
    (X - cx * W) * bx + (Y - cy * W) * by_ + (Z - cz * W) * bz =
      (sc * W) * (((X / W - cx) * bx + (Y / W - cy) * by_ + (Z / W - cz) * bz) / sc) := by
  grind

/-- Exact scaling identity relating cleared bivariate polynomial `vkSsiProjectEvalReal sa sb u v`
to `vkSsiImplicitReal sb (vkSsiChartPtReal sa u v)` via positive factor `s_b^d * W(u,v)^d`. -/
public theorem vkSsi_project_eq_scaled_implicit (sa sb : VkSsiSurfModel)
    (ha : VkSsiSurfValid sa) (hb : VkSsiSurfValid sb) (u v : CReal) :
    let W := (vkSsiChartHomReal sa u v).2.2.2
    let scb := vkSsiIntReal (sb.frameScale : Int)
    let fac := scb * W
    vkSsiProjectEvalReal sa sb u v =
      (if sb.kind = vkSsiSurfPlane then fac
       else if sb.kind = vkSsiSurfTorus then fac * fac * fac * fac
       else fac * fac) * vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) := by
  have hWNe : (vkSsiChartHomReal sa u v).2.2.2 ≠ (0 : CReal) :=
    (vkSsi_chart_den_pos sa ha u v).2.symm
  have hscbNe : vkSsiIntReal (sb.frameScale : Int) ≠ (0 : CReal) :=
    (vkSsi_frameScale_pos hb).2.symm
  unfold vkSsiProjectEvalReal vkSsiImplicitReal vkSsiLocalCoords vkSsiChartPtReal
  dsimp only
  generalize hX : (vkSsiChartHomReal sa u v).1 = X
  generalize hY : (vkSsiChartHomReal sa u v).2.1 = Y
  generalize hZ : (vkSsiChartHomReal sa u v).2.2.1 = Z
  generalize hW : (vkSsiChartHomReal sa u v).2.2.2 = W at hWNe ⊢
  generalize hsc : vkSsiIntReal (sb.frameScale : Int) = scb at hscbNe ⊢
  have hL1 := vkSsi_hom_local_scale X Y Z W (vkSsiIntReal sb.cx) (vkSsiIntReal sb.cy)
    (vkSsiIntReal sb.cz) (vkSsiIntReal sb.ux) (vkSsiIntReal sb.uy) (vkSsiIntReal sb.uz)
    scb hWNe hscbNe
  have hL2 := vkSsi_hom_local_scale X Y Z W (vkSsiIntReal sb.cx) (vkSsiIntReal sb.cy)
    (vkSsiIntReal sb.cz) (vkSsiIntReal sb.vx) (vkSsiIntReal sb.vy) (vkSsiIntReal sb.vz)
    scb hWNe hscbNe
  have hL3 := vkSsi_hom_local_scale X Y Z W (vkSsiIntReal sb.cx) (vkSsiIntReal sb.cy)
    (vkSsiIntReal sb.cz) (vkSsiIntReal sb.wx) (vkSsiIntReal sb.wy) (vkSsiIntReal sb.wz)
    scb hWNe hscbNe
  rw [hL1, hL2, hL3]
  generalize (((X / W - vkSsiIntReal sb.cx) * vkSsiIntReal sb.ux +
    (Y / W - vkSsiIntReal sb.cy) * vkSsiIntReal sb.uy +
    (Z / W - vkSsiIntReal sb.cz) * vkSsiIntReal sb.uz) / scb) = xi
  generalize (((X / W - vkSsiIntReal sb.cx) * vkSsiIntReal sb.vx +
    (Y / W - vkSsiIntReal sb.cy) * vkSsiIntReal sb.vy +
    (Z / W - vkSsiIntReal sb.cz) * vkSsiIntReal sb.vz) / scb) = eta
  generalize (((X / W - vkSsiIntReal sb.cx) * vkSsiIntReal sb.wx +
    (Y / W - vkSsiIntReal sb.cy) * vkSsiIntReal sb.wy +
    (Z / W - vkSsiIntReal sb.cz) * vkSsiIntReal sb.wz) / scb) = zeta
  generalize vkSsiIntReal sb.r1 = r1
  generalize vkSsiIntReal sb.r2 = r2
  by_cases h0 : sb.kind = vkSsiSurfPlane
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : sb.kind = vkSsiSurfCylinder
    · simp only [h1, ↓reduceIte]
      have hnotT : vkSsiSurfCylinder ≠ vkSsiSurfTorus := by decide
      simp only [hnotT, ↓reduceIte]; grind
    · simp only [h1, ↓reduceIte]
      by_cases h2 : sb.kind = vkSsiSurfCone
      · simp only [h2, ↓reduceIte]
        have hnotT : vkSsiSurfCone ≠ vkSsiSurfTorus := by decide
        simp only [hnotT, ↓reduceIte]; grind
      · simp only [h2, ↓reduceIte]
        by_cases h3 : sb.kind = vkSsiSurfSphere
        · simp only [h3, ↓reduceIte]
          have hnotT : vkSsiSurfSphere ≠ vkSsiSurfTorus := by decide
          simp only [hnotT, ↓reduceIte]; grind
        · have h4 : sb.kind = vkSsiSurfTorus := by
            have hk := hb.2.1; unfold vkSsiSurfPlane vkSsiSurfCylinder vkSsiSurfCone
              vkSsiSurfSphere vkSsiSurfTorus at *; omega
          simp only [h4, ↓reduceIte]
          generalize hfac : scb * W = fac
          have hq : fac * xi * (fac * xi) + fac * eta * (fac * eta) +
              fac * zeta * (fac * zeta) + scb * scb * (r1 * r1 - r2 * r2) * (W * W) =
              (fac * fac) * (xi * xi + eta * eta + zeta * zeta + r1 * r1 - r2 * r2) := by
            rw [← hfac]; grind
          have hrho : fac * xi * (fac * xi) + fac * eta * (fac * eta) =
              (fac * fac) * (xi * xi + eta * eta) := by grind
          have hsr : scb * r1 * (scb * r1) * (W * W) = (fac * fac) * (r1 * r1) := by
            rw [← hfac]; grind
          rw [hq, hrho]
          rw [show (4 : CReal) * (scb * r1 * (scb * r1)) * (W * W) *
                (fac * fac * (xi * xi + eta * eta)) =
              (4 : CReal) * (scb * r1 * (scb * r1) * (W * W)) *
                (fac * fac * (xi * xi + eta * eta)) by grind, hsr]
          grind

/-- **Theorem 2 (`vkSsi_implicit_curve_exact`)**:
Uniformly across ALL `25` ordered (`15` unordered) analytic surface pairs `(sa, sb)` from
`{Plane, Cylinder, Cone, Sphere, Torus}²`, the exact cleared bivariate polynomial vanishes at
`(u, v) ∈ CReal²` IF AND ONLY IF the chart point `S_a(u, v)` lies on `S_b`! -/
public theorem vkSsi_implicit_curve_exact (sa sb : VkSsiSurfModel)
    (ha : VkSsiSurfValid sa) (hb : VkSsiSurfValid sb) (u v : CReal) :
    vkSsiProjectEvalReal sa sb u v = (0 : CReal) ↔
      vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = (0 : CReal) := by
  have hsc := vkSsi_project_eq_scaled_implicit sa sb ha hb u v
  dsimp only at hsc
  rw [hsc]
  have hWPos := vkSsi_chart_den_pos sa ha u v
  have hscbPos := vkSsi_frameScale_pos hb
  have hfacNe : vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2 ≠
      (0 : CReal) :=
    fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hscbPos.2.symm hWPos.2.symm
  have hpowNe : (if sb.kind = vkSsiSurfPlane then
      vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2
    else if sb.kind = vkSsiSurfTorus then
      (vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2) *
      (vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2) *
      (vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2) *
      (vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2)
    else
      (vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2) *
      (vkSsiIntReal (sb.frameScale : Int) * (vkSsiChartHomReal sa u v).2.2.2)) ≠ (0 : CReal) := by
    split
    · exact hfacNe
    · split
      · intro h0
        rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
        · rcases CReal.mul_eq_zero_iff.mp h1 with h3 | h4
          · rcases CReal.mul_eq_zero_iff.mp h3 with h5 | h6
            · exact hfacNe h5
            · exact hfacNe h6
          · exact hfacNe h4
        · exact hfacNe h2
      · intro h0
        exact (CReal.mul_eq_zero_iff.mp h0).elim hfacNe hfacNe
  constructor
  · intro h0
    rcases CReal.mul_eq_zero_iff.mp h0 with hl | hr
    · exact absurd hl hpowNe
    · exact hr
  · intro h0; rw [h0, CReal.mul_zero]

/-- Coincident self-intersection corollary: projecting any valid surface onto itself yields the
identically zero bivariate polynomial `F_{s,s}(u, v) = 0`. -/
public theorem vkSsi_project_self_zero (s : VkSsiSurfModel) (hs : VkSsiSurfValid s)
    (u v : CReal) :
    vkSsiProjectEvalReal s s u v = (0 : CReal) :=
  (vkSsi_implicit_curve_exact s s hs hs u v).mpr (vkSsi_chart_on_surface s hs u v)

/-- Specialized exact SSI projection corollaries for the `6` canonical curved pairs:
plane–sphere, plane–cylinder, plane–cone, cylinder–cylinder (Steinmetz), cylinder–sphere
(Viviani), and sphere–torus. -/
public theorem vkSsi_implicit_curve_exact_canonical_6 (sa sb : VkSsiSurfModel)
    (ha : VkSsiSurfValid sa) (hb : VkSsiSurfValid sb)
    (_hPair : (sa.kind = vkSsiSurfPlane ∧ sb.kind = vkSsiSurfSphere) ∨
              (sa.kind = vkSsiSurfPlane ∧ sb.kind = vkSsiSurfCylinder) ∨
              (sa.kind = vkSsiSurfPlane ∧ sb.kind = vkSsiSurfCone) ∨
              (sa.kind = vkSsiSurfCylinder ∧ sb.kind = vkSsiSurfCylinder) ∨
              (sa.kind = vkSsiSurfCylinder ∧ sb.kind = vkSsiSurfSphere) ∨
              (sa.kind = vkSsiSurfSphere ∧ sb.kind = vkSsiSurfTorus) ∨
              (sa.kind = vkSsiSurfTorus ∧ sb.kind = vkSsiSurfSphere))
    (u v : CReal) :
    vkSsiProjectEvalReal sa sb u v = (0 : CReal) ↔
      vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = (0 : CReal) :=
  vkSsi_implicit_curve_exact sa sb ha hb u v

/-! ## 2. Exact Monotone Critical-Free Slab Smoothness & Non-Crossing Ordering -/

/-- Exact non-singularity of every fiber root when `Disc_v(F)(u) = Res_v(F, ∂F/∂v)(u) ≠ 0`:
no folds, cusps, or double roots can occur on `(u0, u1)`. -/
public theorem vkSsi_disc_nonzero_no_folds {f : VkAlgPoly2} {dv : Nat} {u0 u1 : CReal}
    (hdv : 1 ≤ dv) (hfLen : f.length ≤ dv + 1)
    (hdiscNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f (vkAlgPoly2DerivV f) dv (dv - 1) u ≠ (0 : CReal)) :
    ∀ u v : CReal, u0 < u → u < u1 →
      vkAlgEvalPoly2Real f u v = (0 : CReal) →
      vkAlgEvalPoly2Real (vkAlgPoly2DerivV f) u v ≠ (0 : CReal) := by
  intro u v hu0 hu1 hf0 hfv0
  have hdvLen : (vkAlgPoly2DerivV f).length ≤ (dv - 1) + 1 := by
    have haux : ∀ (j : Nat) (xs : VkAlgPoly2), (vkAlgPoly2DerivVAux j xs).length = xs.length := by
      intro j xs; induction xs generalizing j with
      | nil => rfl
      | cons _ rest ih => simp [vkAlgPoly2DerivVAux, ih]
    cases f with
    | nil => simp [vkAlgPoly2DerivV]
    | cons _ rest =>
      simp only [vkAlgPoly2DerivV, haux]
      simp only [List.length_cons] at hfLen
      omega
  have hres0 := vkAlg_resultant_vanishes_on_common_root (dv1 := dv) (dv2 := dv - 1)
    (by omega) hfLen hdvLen hf0 hfv0
  exact hdiscNe u hu0 hu1 hres0

/-- Exact absence of interior horizontal extrema when `Res_v(F, ∂F/∂u)(u) ≠ 0`:
`∂F/∂u(u, v) ≠ 0` along every branch in `(u0, u1)`, guaranteeing strict monotonicity. -/
public theorem vkSsi_res_du_nonzero_no_extrema {f : VkAlgPoly2} {dv : Nat} {u0 u1 : CReal}
    (hdv : 1 ≤ dv) (hfLen : f.length ≤ dv + 1)
    (hresNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f (vkAlgPoly2DerivU f) dv dv u ≠ (0 : CReal)) :
    ∀ u v : CReal, u0 < u → u < u1 →
      vkAlgEvalPoly2Real f u v = (0 : CReal) →
      vkAlgEvalPoly2Real (vkAlgPoly2DerivU f) u v ≠ (0 : CReal) := by
  intro u v hu0 hu1 hf0 hfu0
  have hduLen : (vkAlgPoly2DerivU f).length ≤ dv + 1 := by
    unfold vkAlgPoly2DerivU; rw [List.length_map]; exact hfLen
  have hres0 := vkAlg_resultant_vanishes_on_common_root (dv1 := dv) (dv2 := dv)
    (by omega) hfLen hduLen hf0 hfu0
  exact hresNe u hu0 hu1 hres0

private theorem vkSsi_hasSign_neg {x : CReal} (h : vkAlgRealHasSign x (-1)) : x < (0 : CReal) := by
  rcases h with ⟨he, _⟩ | ⟨_, hx⟩ | ⟨he, _⟩
  · omega
  · exact hx
  · omega

private theorem vkSsi_hasSign_pos {x : CReal} (h : vkAlgRealHasSign x 1) : (0 : CReal) < x := by
  rcases h with ⟨_, hx⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · exact hx
  · omega
  · omega

private theorem vkSsi_hasSign_zero {x : CReal} (h : vkAlgRealHasSign x 0) : x = (0 : CReal) := by
  rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, hx⟩
  · omega
  · omega
  · exact hx

/-- Exact monotonicity sign correctness: whenever `dfDu` and `dfDv ≠ 0` match the exact real signs
of `∂F/∂u` and `∂F/∂v`, `vkSsiMonoSign dfDu dfDv` equals the exact sign of `-∂F/∂u / ∂F/∂v`. -/
public theorem vkSsi_monoSign_exact {fu fv : CReal} {dfDu dfDv : Int}
    (hfu : vkAlgRealHasSign fu (vkAlgIntSign dfDu))
    (hfv : vkAlgRealHasSign fv (vkAlgIntSign dfDv))
    (hdvNe : dfDv ≠ 0) :
    vkAlgRealHasSign (-(fu / fv)) (vkSsiMonoSign dfDu dfDv) := by
  unfold vkSsiMonoSign vkAlgIntSign at *
  by_cases hvNeg : dfDv < 0
  · simp only [hvNeg, ↓reduceIte] at hfv ⊢
    have hfvNeg : fv < (0 : CReal) := vkSsi_hasSign_neg hfv
    have hfvPos : (0 : CReal) < -fv := by grind
    have hfvNe : fv ≠ (0 : CReal) := hfvNeg.2
    have hmfvNe : -fv ≠ (0 : CReal) := by grind
    by_cases huNeg : dfDu < 0
    · simp only [huNeg, ↓reduceIte] at hfu ⊢
      have hfuPos : (0 : CReal) < -fu := by have := vkSsi_hasSign_neg hfu; grind
      have hdivPos : (0 : CReal) < (-fu) / (-fv) := vkAlg_div_pos hfuPos hfvPos
      have heq : -(fu / fv) = -((-fu) / (-fv)) := by grind
      right; left; exact ⟨by decide, by rw [heq]; grind⟩
    · by_cases huPos : 0 < dfDu
      · simp only [huNeg, huPos, ↓reduceIte] at hfu ⊢
        have hdivPos : (0 : CReal) < fu / (-fv) := vkAlg_div_pos (vkSsi_hasSign_pos hfu) hfvPos
        have heq : -(fu / fv) = fu / (-fv) := by grind
        left; exact ⟨by decide, by rw [heq]; exact hdivPos⟩
      · simp only [huNeg, huPos, ↓reduceIte] at hfu ⊢
        have hfu0 : fu = (0 : CReal) := vkSsi_hasSign_zero hfu
        right; right; exact ⟨by decide, by rw [hfu0]; grind⟩
  · have hvPos : 0 < dfDv := by omega
    simp only [hvNeg, hvPos, ↓reduceIte] at hfv ⊢
    have hfvPos : (0 : CReal) < fv := vkSsi_hasSign_pos hfv
    have hfvNe : fv ≠ (0 : CReal) := hfvPos.2.symm
    by_cases huNeg : dfDu < 0
    · simp only [huNeg, ↓reduceIte] at hfu ⊢
      have hfuPos : (0 : CReal) < -fu := by have := vkSsi_hasSign_neg hfu; grind
      have hdivPos : (0 : CReal) < (-fu) / fv := vkAlg_div_pos hfuPos hfvPos
      have heq : -(fu / fv) = (-fu) / fv := by grind
      left; exact ⟨by decide, by rw [heq]; exact hdivPos⟩
    · by_cases huPos : 0 < dfDu
      · simp only [huNeg, huPos, ↓reduceIte] at hfu ⊢
        have hdivPos : (0 : CReal) < fu / fv := vkAlg_div_pos (vkSsi_hasSign_pos hfu) hfvPos
        right; left; exact ⟨by decide, by grind⟩
      · simp only [huNeg, huPos, ↓reduceIte] at hfu ⊢
        have hfu0 : fu = (0 : CReal) := vkSsi_hasSign_zero hfu
        right; right; exact ⟨by decide, by rw [hfu0]; grind⟩

/-- **Theorem 3 (`vkSsi_monotone_arcs_smooth_and_disjoint`)**:
On any critical-point-free open slab `(u0, u1)` where `lc_v(F) ≠ 0`, `Disc_v(F) ≠ 0`,
`Res_v(F, ∂F/∂u) ≠ 0`, and pairwise `Res_v(F, G) ≠ 0`:
1. `lc_v(F)(u) ≠ 0` (zero vertical poles),
2. `∂F/∂v(u, v) ≠ 0` at every point `(u, v)` on `F = 0` (zero folds/cusps/double roots),
3. `∂F/∂u(u, v) ≠ 0` at every point `(u, v)` on `F = 0` (zero interior horizontal extrema),
4. For two distinct curves `f, g` with `Res_v(f, g)(u) ≠ 0`, continuous branches `v1` of `f` and
   `v2` of `g` separated at midpoint `uMid ∈ (u0, u1)` (`v1 uMid < v2 uMid`) whose difference
   `v2 - v1` satisfies IVT on `(u0, u1)` remain **strictly ordered `v1 u < v2 u` across ALL
   `u ∈ (u0, u1)`** (zero crossings!). -/
public theorem vkSsi_monotone_arcs_smooth_and_disjoint
    {f g : VkAlgPoly2} {dvf dvg : Nat} {u0 u1 uMid : CReal} {v1 v2 : CReal → CReal}
    (hdvf : 1 ≤ dvf) (hfLen : f.length ≤ dvf + 1) (hgLen : g.length ≤ dvg + 1)
    (hMid : u0 < uMid ∧ uMid < u1)
    (hlcNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgEvalPoly1Real (vkAlgPoly2LcV f) u ≠ (0 : CReal))
    (hdiscNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f (vkAlgPoly2DerivV f) dvf (dvf - 1) u ≠ (0 : CReal))
    (hresDuNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f (vkAlgPoly2DerivU f) dvf dvf u ≠ (0 : CReal))
    (hresPairNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f g dvf dvg u ≠ (0 : CReal))
    (hb1 : ∀ u : CReal, u0 < u → u < u1 → vkAlgEvalPoly2Real f u (v1 u) = (0 : CReal))
    (hb2 : ∀ u : CReal, u0 < u → u < u1 → vkAlgEvalPoly2Real g u (v2 u) = (0 : CReal))
    (hDiffIvt : ∀ a b : CReal, u0 < a → a < b → b < u1 →
      let h : CReal → CReal := fun u => v2 u - v1 u
      (h a < (0 : CReal) ∧ (0 : CReal) < h b) ∨ ((0 : CReal) < h a ∧ h b < (0 : CReal)) →
      ∃ c : CReal, a < c ∧ c < b ∧ h c = (0 : CReal))
    (hMidLt : v1 uMid < v2 uMid) :
    (∀ u : CReal, u0 < u → u < u1 →
      vkAlgEvalPoly1Real (vkAlgPoly2LcV f) u ≠ (0 : CReal)) ∧
    (∀ u v : CReal, u0 < u → u < u1 → vkAlgEvalPoly2Real f u v = (0 : CReal) →
      vkAlgEvalPoly2Real (vkAlgPoly2DerivV f) u v ≠ (0 : CReal) ∧
      vkAlgEvalPoly2Real (vkAlgPoly2DerivU f) u v ≠ (0 : CReal)) ∧
    (∀ u : CReal, u0 < u → u < u1 → v1 u < v2 u) := by
  have hNoFold := vkSsi_disc_nonzero_no_folds hdvf hfLen hdiscNe
  have hNoExt := vkSsi_res_du_nonzero_no_extrema hdvf hfLen hresDuNe
  have hDisj := vkAlg_alg_curves_disjoint_sound (by omega) hfLen hgLen hresPairNe
  refine ⟨hlcNe, fun u v hu0 hu1 hf0 => ⟨hNoFold u v hu0 hu1 hf0, hNoExt u v hu0 hu1 hf0⟩, ?_⟩
  intro u hu0 hu1
  have hne : v1 u ≠ v2 u := fun heq =>
    hDisj u (v1 u) hu0 hu1 ⟨hb1 u hu0 hu1, heq ▸ hb2 u hu0 hu1⟩
  rcases CReal.le_total (v1 u) (v2 u) with hle | hge
  · exact ⟨hle, hne⟩
  · exfalso
    have hgt : v2 u < v1 u := ⟨hge, hne.symm⟩
    have hneg : v2 u - v1 u < (0 : CReal) := by grind
    have hpos : (0 : CReal) < v2 uMid - v1 uMid := by grind
    rcases CReal.le_total u uMid with hleM | hleM
    · have hltM : u < uMid := ⟨hleM, fun heq => by rw [heq] at hgt; grind⟩
      obtain ⟨c, hc1, hc2, hch⟩ := hDiffIvt u uMid hu0 hltM hMid.2 (Or.inl ⟨hneg, hpos⟩)
      have heq : v1 c = v2 c := by grind
      exact hDisj c (v1 c) (by grind) (by grind)
        ⟨hb1 c (by grind) (by grind), heq ▸ hb2 c (by grind) (by grind)⟩
    · have hltM : uMid < u := ⟨hleM, fun heq => by rw [← heq] at hgt; grind⟩
      obtain ⟨c, hc1, hc2, hch⟩ := hDiffIvt uMid u hMid.1 hltM hu1 (Or.inr ⟨hpos, hneg⟩)
      have heq : v1 c = v2 c := by grind
      exact hDisj c (v1 c) (by grind) (by grind)
        ⟨hb1 c (by grind) (by grind), heq ▸ hb2 c (by grind) (by grind)⟩

/-! ## 3. Exact Strict Angular/Curvature Orders & 2D DCEL Construction Soundness -/

private theorem vkSsi_int_pos_of_pos_mul_pos {m x : Int} (hm : 0 < m) (h : 0 < m * x) :
    0 < x :=
  Classical.byContradiction fun hle => by
    have hx : x ≤ 0 := by omega
    have hmp : m * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m) hx
    omega

/-- Exact 2D Plücker half-plane cross-product transitivity on non-negative cross products
for three vectors in the same open-or-half-closed half-plane (`0 < y ∨ (y = 0 ∧ 0 < x)`). -/
private theorem vkSsi_halfPlane_cross_trans {x1 y1 x2 y2 x3 y3 : Int}
    (h1 : 0 < y1 ∨ (y1 = 0 ∧ 0 < x1))
    (h2 : 0 < y2 ∨ (y2 = 0 ∧ 0 < x2))
    (h3 : 0 < y3 ∨ (y3 = 0 ∧ 0 < x3))
    (hc12 : 0 ≤ x1 * y2 - y1 * x2) (hc23 : 0 ≤ x2 * y3 - y2 * x3)
    (hstrict : 0 < x1 * y2 - y1 * x2 ∨ 0 < x2 * y3 - y2 * x3) :
    0 < x1 * y3 - y1 * x3 := by
  have hIdY : y2 * (x1 * y3 - y1 * x3) =
      y1 * (x2 * y3 - y2 * x3) + y3 * (x1 * y2 - y1 * x2) := by grind
  rcases h2 with hy2p | ⟨hy20, hx2p⟩
  · have hpos1 : 0 ≤ y1 * (x2 * y3 - y2 * x3) := Int.mul_nonneg (by omega) hc23
    have hpos2 : 0 ≤ y3 * (x1 * y2 - y1 * x2) := Int.mul_nonneg (by omega) hc12
    rcases hstrict with hs12 | hs23
    · rcases h3 with hy3p | ⟨hy30, hx3p⟩
      · have hp := Int.mul_pos hy3p hs12
        exact vkSsi_int_pos_of_pos_mul_pos hy2p (by omega)
      · exfalso; rw [hy30] at hc23
        have : y2 * x3 ≤ 0 := by grind
        have := Int.mul_pos hy2p hx3p; omega
    · rcases h1 with hy1p | ⟨hy10, hx1p⟩
      · have hp := Int.mul_pos hy1p hs23
        exact vkSsi_int_pos_of_pos_mul_pos hy2p (by omega)
      · rw [hy10]; simp only [Int.zero_mul, Int.sub_zero]
        rcases h3 with hy3p | ⟨hy30, hx3p⟩
        · exact Int.mul_pos hx1p hy3p
        · exfalso; rw [hy30] at hs23
          have := Int.mul_pos hy2p hx3p; omega
  · have hy10 : y1 = 0 := by
      rcases h1 with hy1p | ⟨h0, _⟩
      · exfalso; rw [hy20] at hc12
        have : y1 * x2 ≤ 0 := by grind
        have := Int.mul_pos hy1p hx2p; omega
      · exact h0
    have hx1p : 0 < x1 := by rcases h1 with hy1p | ⟨_, hp⟩ <;> omega
    have hc12z : x1 * y2 - y1 * x2 = 0 := by rw [hy20, hy10]; grind
    have hs23 : 0 < x2 * y3 - y2 * x3 := by omega
    rw [hy20] at hs23
    have hy3p : 0 < y3 := by
      rcases h3 with hp | ⟨h0, _⟩
      · exact hp
      · rw [h0] at hs23; omega
    rw [hy10]; simp only [Int.zero_mul, Int.sub_zero]
    exact Int.mul_pos hx1p hy3p

/-- Exact equivalence between Stage V3 `vkSsiAngleLt` and `Dcel2D.dcel2dAngleLt`. -/
public theorem vkSsiAngleLt_iff_dcel2dAngleLt (a b : Dcel2DStarEntryModel) :
    vkSsiAngleLt a.tx a.ty a.kappa b.tx b.ty b.kappa ↔ dcel2dAngleLt a b := by
  rfl

public theorem vkSsiAngleLt_irrefl (tx ty k : Int) : ¬ vkSsiAngleLt tx ty k tx ty k := by
  unfold vkSsiAngleLt; grind

public theorem vkSsiAngleLt_asymm {tx1 ty1 k1 tx2 ty2 k2 : Int}
    (h : vkSsiAngleLt tx1 ty1 k1 tx2 ty2 k2) : ¬ vkSsiAngleLt tx2 ty2 k2 tx1 ty1 k1 := by
  unfold vkSsiAngleLt at *
  have hcr : tx2 * ty1 - ty2 * tx1 = -(tx1 * ty2 - ty1 * tx2) := by grind
  omega

/-- Exact strict transitivity of `vkSsiAngleLt` on nonzero 2D tangent+curvature jets. -/
public theorem vkSsiAngleLt_trans {tx1 ty1 k1 tx2 ty2 k2 tx3 ty3 k3 : Int}
    (hnz1 : tx1 ≠ 0 ∨ ty1 ≠ 0) (hnz2 : tx2 ≠ 0 ∨ ty2 ≠ 0) (hnz3 : tx3 ≠ 0 ∨ ty3 ≠ 0)
    (h12 : vkSsiAngleLt tx1 ty1 k1 tx2 ty2 k2)
    (h23 : vkSsiAngleLt tx2 ty2 k2 tx3 ty3 k3) :
    vkSsiAngleLt tx1 ty1 k1 tx3 ty3 k3 := by
  unfold vkSsiAngleLt at *
  dsimp only at *
  rcases h12 with hlt12 | ⟨heq12, hbody12⟩
  · rcases h23 with hlt23 | ⟨heq23, _⟩ <;> exact Or.inl (by omega)
  · rcases h23 with hlt23 | ⟨heq23, hbody23⟩
    · exact Or.inl (by omega)
    · right; refine ⟨heq12.trans heq23, ?_⟩
      rcases hbody12 with hc12 | ⟨hc12, hk12⟩ <;> rcases hbody23 with hc23 | ⟨hc23, hk23⟩
      · left
        by_cases hu : vkSsiHalfPlane tx1 ty1 = 0
        · have hp1 : 0 < ty1 ∨ (ty1 = 0 ∧ 0 < tx1) := by
            unfold vkSsiHalfPlane at hu; split at hu <;> first | assumption | omega
          have hp2 : 0 < ty2 ∨ (ty2 = 0 ∧ 0 < tx2) := by
            have hu2 : vkSsiHalfPlane tx2 ty2 = 0 := by omega
            unfold vkSsiHalfPlane at hu2; split at hu2 <;> first | assumption | omega
          have hp3 : 0 < ty3 ∨ (ty3 = 0 ∧ 0 < tx3) := by
            have hu3 : vkSsiHalfPlane tx3 ty3 = 0 := by omega
            unfold vkSsiHalfPlane at hu3; split at hu3 <;> first | assumption | omega
          exact vkSsi_halfPlane_cross_trans hp1 hp2 hp3 (by omega) (by omega) (Or.inl hc12)
        · have hp1 : 0 < -ty1 ∨ (-ty1 = 0 ∧ 0 < -tx1) := by
            unfold vkSsiHalfPlane at hu; split at hu <;> omega
          have hp2 : 0 < -ty2 ∨ (-ty2 = 0 ∧ 0 < -tx2) := by
            have hu2 : vkSsiHalfPlane tx2 ty2 ≠ 0 := by omega
            unfold vkSsiHalfPlane at hu2; split at hu2 <;> omega
          have hp3 : 0 < -ty3 ∨ (-ty3 = 0 ∧ 0 < -tx3) := by
            have hu3 : vkSsiHalfPlane tx3 ty3 ≠ 0 := by omega
            unfold vkSsiHalfPlane at hu3; split at hu3 <;> omega
          have h := vkSsi_halfPlane_cross_trans hp1 hp2 hp3
            (by grind) (by grind) (Or.inl (by grind))
          grind
      · left
        by_cases hu : vkSsiHalfPlane tx1 ty1 = 0
        · have hp1 : 0 < ty1 ∨ (ty1 = 0 ∧ 0 < tx1) := by
            unfold vkSsiHalfPlane at hu; split at hu <;> first | assumption | omega
          have hp2 : 0 < ty2 ∨ (ty2 = 0 ∧ 0 < tx2) := by
            have hu2 : vkSsiHalfPlane tx2 ty2 = 0 := by omega
            unfold vkSsiHalfPlane at hu2; split at hu2 <;> first | assumption | omega
          have hp3 : 0 < ty3 ∨ (ty3 = 0 ∧ 0 < tx3) := by
            have hu3 : vkSsiHalfPlane tx3 ty3 = 0 := by omega
            unfold vkSsiHalfPlane at hu3; split at hu3 <;> first | assumption | omega
          exact vkSsi_halfPlane_cross_trans hp1 hp2 hp3 (by omega) (by omega) (Or.inl hc12)
        · have hp1 : 0 < -ty1 ∨ (-ty1 = 0 ∧ 0 < -tx1) := by
            unfold vkSsiHalfPlane at hu; split at hu <;> omega
          have hp2 : 0 < -ty2 ∨ (-ty2 = 0 ∧ 0 < -tx2) := by
            have hu2 : vkSsiHalfPlane tx2 ty2 ≠ 0 := by omega
            unfold vkSsiHalfPlane at hu2; split at hu2 <;> omega
          have hp3 : 0 < -ty3 ∨ (-ty3 = 0 ∧ 0 < -tx3) := by
            have hu3 : vkSsiHalfPlane tx3 ty3 ≠ 0 := by omega
            unfold vkSsiHalfPlane at hu3; split at hu3 <;> omega
          have h := vkSsi_halfPlane_cross_trans hp1 hp2 hp3
            (by grind) (by grind) (Or.inl (by grind))
          grind
      · left
        by_cases hu : vkSsiHalfPlane tx1 ty1 = 0
        · have hp1 : 0 < ty1 ∨ (ty1 = 0 ∧ 0 < tx1) := by
            unfold vkSsiHalfPlane at hu; split at hu <;> first | assumption | omega
          have hp2 : 0 < ty2 ∨ (ty2 = 0 ∧ 0 < tx2) := by
            have hu2 : vkSsiHalfPlane tx2 ty2 = 0 := by omega
            unfold vkSsiHalfPlane at hu2; split at hu2 <;> first | assumption | omega
          have hp3 : 0 < ty3 ∨ (ty3 = 0 ∧ 0 < tx3) := by
            have hu3 : vkSsiHalfPlane tx3 ty3 = 0 := by omega
            unfold vkSsiHalfPlane at hu3; split at hu3 <;> first | assumption | omega
          exact vkSsi_halfPlane_cross_trans hp1 hp2 hp3 (by omega) (by omega) (Or.inr hc23)
        · have hp1 : 0 < -ty1 ∨ (-ty1 = 0 ∧ 0 < -tx1) := by
            unfold vkSsiHalfPlane at hu; split at hu <;> omega
          have hp2 : 0 < -ty2 ∨ (-ty2 = 0 ∧ 0 < -tx2) := by
            have hu2 : vkSsiHalfPlane tx2 ty2 ≠ 0 := by omega
            unfold vkSsiHalfPlane at hu2; split at hu2 <;> omega
          have hp3 : 0 < -ty3 ∨ (-ty3 = 0 ∧ 0 < -tx3) := by
            have hu3 : vkSsiHalfPlane tx3 ty3 ≠ 0 := by omega
            unfold vkSsiHalfPlane at hu3; split at hu3 <;> omega
          have h := vkSsi_halfPlane_cross_trans hp1 hp2 hp3
            (by grind) (by grind) (Or.inr (by grind))
          grind
      · right; refine ⟨?_, by omega⟩
        have h0x : tx2 * (tx1 * ty3 - ty1 * tx3) = 0 := by grind
        have h0y : ty2 * (tx1 * ty3 - ty1 * tx3) = 0 := by grind
        rcases hnz2 with htx2 | hty2
        · exact (Int.mul_eq_zero.mp h0x).resolve_left htx2
        · exact (Int.mul_eq_zero.mp h0y).resolve_left hty2

public theorem vkSsiRightAngleLt_irrefl (tx ty k : Int) :
    ¬ vkSsiRightAngleLt tx ty k tx ty k := by
  unfold vkSsiRightAngleLt; grind

public theorem vkSsiRightAngleLt_asymm {tx1 ty1 k1 tx2 ty2 k2 : Int}
    (h : vkSsiRightAngleLt tx1 ty1 k1 tx2 ty2 k2) :
    ¬ vkSsiRightAngleLt tx2 ty2 k2 tx1 ty1 k1 := by
  unfold vkSsiRightAngleLt at *
  have hcr : tx2 * ty1 - ty2 * tx1 = -(tx1 * ty2 - ty1 * tx2) := by grind
  omega

/-- Exact strict transitivity of the right-half-plane `[-π/2, +π/2]` extreme-vertex comparator
`vkSsiRightAngleLt` on vectors with `tx ≥ 0` and `(tx, ty) ≠ (0, 0)`. -/
public theorem vkSsiRightAngleLt_trans {tx1 ty1 k1 tx2 ty2 k2 tx3 ty3 k3 : Int}
    (hp1 : 0 ≤ tx1 ∧ (tx1 ≠ 0 ∨ ty1 ≠ 0))
    (hp2 : 0 ≤ tx2 ∧ (tx2 ≠ 0 ∨ ty2 ≠ 0))
    (hp3 : 0 ≤ tx3 ∧ (tx3 ≠ 0 ∨ ty3 ≠ 0))
    (h12 : vkSsiRightAngleLt tx1 ty1 k1 tx2 ty2 k2)
    (h23 : vkSsiRightAngleLt tx2 ty2 k2 tx3 ty3 k3) :
    vkSsiRightAngleLt tx1 ty1 k1 tx3 ty3 k3 := by
  unfold vkSsiRightAngleLt at *
  dsimp only at *
  rcases h12 with hlt12 | ⟨heq12, hbody12⟩
  · rcases h23 with hlt23 | ⟨heq23, _⟩ <;> exact Or.inl (by omega)
  · rcases h23 with hlt23 | ⟨heq23, hbody23⟩
    · exact Or.inl (by omega)
    · right; refine ⟨heq12.trans heq23, ?_⟩
      by_cases hr : vkSsiRightRank tx1 ty1 = 1
      · have htx1 : 0 < tx1 := by
          unfold vkSsiRightRank at hr; split at hr
          · omega
          · split at hr <;> first | assumption | omega
        have htx2 : 0 < tx2 := by
          have hr2 : vkSsiRightRank tx2 ty2 = 1 := by omega
          unfold vkSsiRightRank at hr2; split at hr2
          · omega
          · split at hr2 <;> first | assumption | omega
        have htx3 : 0 < tx3 := by
          have hr3 : vkSsiRightRank tx3 ty3 = 1 := by omega
          unfold vkSsiRightRank at hr3; split at hr3
          · omega
          · split at hr3 <;> first | assumption | omega
        have hIdX : tx2 * (tx1 * ty3 - ty1 * tx3) =
            tx1 * (tx2 * ty3 - ty2 * tx3) + tx3 * (tx1 * ty2 - ty1 * tx2) := by grind
        rcases hbody12 with hc12 | ⟨hc12, hk12⟩ <;> rcases hbody23 with hc23 | ⟨hc23, hk23⟩
        · left
          have h1 := Int.mul_pos htx1 hc23
          have h2 := Int.mul_pos htx3 hc12
          exact vkSsi_int_pos_of_pos_mul_pos htx2 (by omega)
        · left
          have h2 := Int.mul_pos htx3 hc12
          rw [hc23, Int.mul_zero, Int.zero_add] at hIdX
          exact vkSsi_int_pos_of_pos_mul_pos htx2 (by omega)
        · left
          have h1 := Int.mul_pos htx1 hc23
          rw [hc12, Int.mul_zero, Int.add_zero] at hIdX
          exact vkSsi_int_pos_of_pos_mul_pos htx2 (by omega)
        · right; refine ⟨?_, by omega⟩
          rw [hc12, hc23] at hIdX
          have h0 : tx2 * (tx1 * ty3 - ty1 * tx3) = 0 := by grind
          exact (Int.mul_eq_zero.mp h0).resolve_left (by omega)
      · have htx1 : tx1 = 0 := by
          unfold vkSsiRightRank at hr; split at hr
          · omega
          · split at hr <;> omega
        have htx2 : tx2 = 0 := by
          have hr2 : vkSsiRightRank tx2 ty2 ≠ 1 := by omega
          unfold vkSsiRightRank at hr2; split at hr2
          · omega
          · split at hr2 <;> omega
        have htx3 : tx3 = 0 := by
          have hr3 : vkSsiRightRank tx3 ty3 ≠ 1 := by omega
          unfold vkSsiRightRank at hr3; split at hr3
          · omega
          · split at hr3 <;> omega
        rw [htx1, htx2] at hbody12
        rw [htx2, htx3] at hbody23
        rw [htx1, htx3]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_self] at *
        have hk12 : k1 < k2 := by omega
        have hk23 : k2 < k3 := by omega
        exact Or.inr ⟨trivial, by omega⟩

/-- Exact star-wiring bijection lemma: if `twin` is a fixed-point-free involution on `Fin nHe`
and `succ` is any bijection on `Fin nHe` (the cyclic CCW next-outgoing-edge permutation around
every vertex star), then wiring `prev e = twin (succ e)` and `next h = succ⁻¹ (twin h)` makes
`next` and `prev` **exact mutual inverses** (`next (prev e) = e` and `prev (next h) = h`)! -/
public theorem vkSsi_star_wiring_next_prev_bijection {nHe : Nat}
    (twin succ succInv : Nat → Nat)
    (htwInv : ∀ e < nHe, twin (twin e) = e)
    (hsuccBnd : ∀ e < nHe, succ e < nHe)
    (htwBnd : ∀ e < nHe, twin e < nHe)
    (hLeft : ∀ e < nHe, succInv (succ e) = e)
    (hRight : ∀ e < nHe, succ (succInv e) = e) :
    let prevFn : Nat → Nat := fun e => twin (succ e)
    let nextFn : Nat → Nat := fun h => succInv (twin h)
    (∀ e < nHe, nextFn (prevFn e) = e) ∧ (∀ h < nHe, prevFn (nextFn h) = h) := by
  refine ⟨fun e he => ?_, fun h hh => ?_⟩
  · dsimp only
    rw [htwInv (succ e) (hsuccBnd e he), hLeft e he]
  · dsimp only
    rw [hRight (twin h) (htwBnd h hh), htwInv h hh]

private theorem vkSsi_starPartition_to_dcel2d (hes : List Dcel2DHeModel)
    (stars : List Dcel2DStarEntryModel) (nVerts : Nat) :
    ∀ fuel pos v,
      VkSsiStarPartitionFrom hes stars nVerts fuel pos v →
      Dcel2DStarPartitionFrom hes stars nVerts fuel pos v
  | 0, _, _, h => h
  | fuel + 1, pos, v, h => by
    unfold VkSsiStarPartitionFrom at h
    unfold Dcel2DStarPartitionFrom
    split at h <;> rename_i hpos
    · simp only [hpos, ↓reduceDIte]
      rcases h with ⟨hv, hStar, hRest⟩
      refine ⟨hv, ?_, vkSsi_starPartition_to_dcel2d hes stars nVerts fuel _ _ hRest⟩
      rcases hStar with ⟨hdeg, hlen, hk⟩
      refine ⟨hdeg, hlen, fun k hlt => ?_⟩
      rcases hk k hlt with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨h1, h2, h3, h4, h5, h6, fun hk0 => ?_, h8, h9⟩
      rcases h7 hk0 with ⟨hne, hang⟩
      exact ⟨hne, (vkSsiAngleLt_iff_dcel2dAngleLt _ _).mp hang⟩
    · simp only [hpos, ↓reduceDIte]; exact h

private theorem vkSsi_starWiredTwins_to_dcel2d {hes : List Dcel2DHeModel} {nVerts nFaces : Nat}
    (h : VkSsiStarWiredTwinsOk hes nVerts nFaces) :
    Dcel2DTwinsOk hes nVerts nFaces := by
  rcases h with ⟨hHe0, hHem, hHeEv, hV0, hVm, hF0, hFm,
    succ, succInv, hsuccB, hinvB, hLeft, hRight, hAll⟩
  let twinFn : Nat → Nat := fun e => (hes.getD e default).twin
  have htwBnd : ∀ e < hes.length, twinFn e < hes.length := by
    intro e he
    have hge : hes.getD e default = hes[e]'he := by simp [List.getD, he]
    dsimp only [twinFn]; rw [hge]
    exact (hAll e he).2.2.2.2.2.choose
  have htwInv : ∀ e < hes.length, twinFn (twinFn e) = e := by
    intro e he
    have hge : hes.getD e default = hes[e]'he := by simp [List.getD, he]
    obtain ⟨_, _, _, _, _, htw, _, _, _, hinv, _⟩ := hAll e he
    have hge2 : hes.getD (hes[e]'he).twin default = hes[(hes[e]'he).twin]'htw := by
      simp [List.getD, htw]
    dsimp only [twinFn]; rw [hge, hge2]; exact hinv
  obtain ⟨hNextPrev, hPrevNext⟩ :=
    vkSsi_star_wiring_next_prev_bijection twinFn succ succInv htwInv hsuccB htwBnd hLeft hRight
  refine ⟨hHe0, hHem, hHeEv, hV0, hVm, hF0, hFm, fun e he => ?_⟩
  rcases hAll e he with
    ⟨hvf, hvt, hneV, hfc, hact, htw, hnx, hpr,
     hneT, hinvT, htwVf, htwVt, htwCid, htwFl, hPrEq, hNxEq, hneNx, hnePr, hnxVf, hnxF, hprF⟩
  have hnxP : (hes[(hes[e]'he).next]'hnx).prev = e := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hNxPr, _⟩ := hAll (hes[e]'he).next hnx
    have hEq := hPrevNext e he
    dsimp only at hEq
    have hget : hes.getD e default = hes[e]'he := by simp [List.getD, he]
    rw [hNxPr]
    change twinFn (succ (hes[e]'he).next) = e
    rw [hNxEq, ← hget]; exact hEq
  have hprN : (hes[(hes[e]'he).prev]'hpr).next = e := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPrNx, _⟩ := hAll (hes[e]'he).prev hpr
    have hEq := hNextPrev e he
    dsimp only at hEq
    have hget : hes.getD (hes[e]'he).prev default = hes[(hes[e]'he).prev]'hpr := by
      simp [List.getD, hpr]
    rw [hPrNx, ← hget]
    change succInv (twinFn (hes[e]'he).prev) = e
    rw [hPrEq]; exact hEq
  exact ⟨hvf, hvt, hneV, hfc, hact, htw, hnx, hpr,
    hneT, hinvT, htwVf, htwVt, htwCid, htwFl, hneNx, hnePr, hnxP, hprN, hnxVf, hnxF, hprF⟩

/-- **Theorem 4 (`vkSsi_arrange_uv_dcel_all_ok`)**:
Compatibility & star-wiring bridge from a stage-level `VkSsiConstructedOk d` witness to full
`Dcel2DAllOk`: genuinely derives `Dcel2DTwinsOk` (proving `next[prev[e]] = e` and
`prev[next[e]] = e` via `vkSsi_star_wiring_next_prev_bijection`), `Dcel2DCyclicOrderOk` (bridging
`vkSsiAngleLt`-sorted vertex stars to `dcel2dAngleLt` via `vkSsiAngleLt_iff_dcel2dAngleLt`),
`Dcel2DEulerOk`, and planar Euler–Poincaré `V - E + F = 1 + C` while carrying Stage 3–4 cycle,
face-cycle, and coplanar-merge invariants directly into `Dcel2DAllOk`. -/
public theorem vkSsi_arrange_uv_dcel_all_ok (d : VkSsiArrangedDcel)
    (hc : VkSsiConstructedOk d) :
    Dcel2DAllOk d.eu d.hes d.cycles d.stars d.faces d.op ∧
    planarEulerHolds d.eu.nVerts (d.eu.nHe / 2) d.eu.nFaces d.eu.nComponents ∧
    planarCycleCountHolds d.eu.nCycles d.eu.nFaces d.eu.nComponents ∧
    (∀ (e : Nat) (he : e < d.hes.length),
      let h := d.hes[e]'he
      ∃ (htw : h.twin < d.hes.length) (hnx : h.next < d.hes.length) (hpr : h.prev < d.hes.length),
        h.twin ≠ e ∧ (d.hes[h.twin]'htw).twin = e ∧
        (d.hes[h.twin]'htw).vFrom = h.vTo ∧ (d.hes[h.twin]'htw).vTo = h.vFrom ∧
        (d.hes[h.next]'hnx).prev = e ∧ (d.hes[h.prev]'hpr).next = e) := by
  rcases hc with ⟨hop, hV0, hVm, hHe0, hHem, hHeEv, hF0, hFm, hC0, hCm, hHesL, hStL, hCycL,
    hFacL, hEul, hCycCnt, hWired, hCycles, hStarPart, hMerge, hFC, hCnt1, hCnt0⟩
  have hTwins : Dcel2DTwinsOk d.hes d.eu.nVerts d.eu.nFaces :=
    vkSsi_starWiredTwins_to_dcel2d hWired
  have hCyclic : Dcel2DCyclicOrderOk d.hes d.stars d.eu.nVerts :=
    ⟨by omega, by omega, by omega, hV0, hVm,
     vkSsi_starPartition_to_dcel2d d.hes d.stars d.eu.nVerts d.hes.length 0 0 hStarPart⟩
  have hEuOk : Dcel2DEulerOk d.eu d.cycles := by
    refine ⟨hV0, hVm, hHe0, hHem, hHeEv, hF0, hFm, hC0, hCm, hCycL, hEul, hCycCnt, ?_, hCnt1, hCnt0⟩
    intro c hc'
    have hspec := hCycles.2.2.2.2.2.2.2.2.2.1 c hc'
    have hfc' := hFC.2.2.2.2.1 c hc'
    rcases hfc' with ⟨_, hOri, _⟩
    exact ⟨hspec.1, hspec.2.1, hOri⟩
  have hAll : Dcel2DAllOk d.eu d.hes d.cycles d.stars d.faces d.op :=
    ⟨hEuOk, hHesL, hStL, hFacL, hTwins, hCycles, hCyclic, hMerge, hFC⟩
  have hPlanar : planarEulerHolds d.eu.nVerts (d.eu.nHe / 2) d.eu.nFaces d.eu.nComponents := by
    unfold planarEulerHolds; omega
  have hPcyc : planarCycleCountHolds d.eu.nCycles d.eu.nFaces d.eu.nComponents :=
    ⟨hF0, hCycCnt⟩
  refine ⟨hAll, hPlanar, hPcyc, ?_⟩
  intro e he
  have htw := hTwins.2.2.2.2.2.2.2 e he
  rcases htw.2.2.2.2.2 with ⟨htwB, hnxB, hprB, hne, hinv, hvf, hvt, _, _, _, _, hnxP, hprN, _⟩
  exact ⟨htwB, hnxB, hprB, hne, hinv, hvf, hvt, hnxP, hprN⟩

/-! ## 4. Exact Vertical-Ray Branch-Rank Hole Nesting & Parity Soundness -/

/-- Monotonicity invariant for the upward vertical-ray jump on a strictly sorted slab fiber:
every arc `e = fiber[r]` immediately above an open region belonging to ambient face `amb`
(`Option Nat`: `some f` if bounded face `f`, `none` if unbounded face `0`) satisfies:
- if `e.downOrient = 1`, `amb = some e.downFaceId` (hit the enclosing CCW outer boundary!),
- if `e.downOrient = 0`, jumping to `topRank = max(r, topRankOfCyc e.downCyc)` lands on an arc
  whose strictly-above region belongs to the EXACT SAME ambient face `amb` (sibling hole jump)! -/
@[expose] public def VkSsiFiberAmbientOk (fiber : List VkSsiFiberArcEntry)
    (topRankOfCyc : Nat → Nat)
    (ambientAbove : Nat → Option Nat) : Prop :=
  (∀ r, r + 1 = fiber.length → ambientAbove r = none) ∧
  (∀ r (hr : r + 1 < fiber.length),
    let e := fiber[r + 1]'hr
    (e.downOrient = 1 → ambientAbove r = some e.downFaceId) ∧
    (e.downOrient ≠ 1 →
      let nxt := if r + 1 ≤ topRankOfCyc e.downCyc then topRankOfCyc e.downCyc else r + 1
      nxt < fiber.length ∧ ambientAbove nxt = ambientAbove r))

private theorem vkSsi_verticalRayJump_aux (fiber : List VkSsiFiberArcEntry)
    (topRankOfCyc : Nat → Nat) (ambientAbove : Nat → Option Nat)
    (hInv : VkSsiFiberAmbientOk fiber topRankOfCyc ambientAbove) :
    ∀ (fuel idx : Nat), idx < fiber.length → fiber.length - idx ≤ fuel →
      vkSsiVerticalRayJump fiber topRankOfCyc fuel idx = ambientAbove idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hlt hle; omega
  | succ k ih =>
    intro idx hlt hle
    unfold vkSsiVerticalRayJump
    by_cases hnext : idx + 1 < fiber.length
    · rw [List.getElem?_eq_getElem hnext]
      dsimp only
      have hstep := hInv.2 idx hnext
      by_cases hori : (fiber[idx + 1]'hnext).downOrient = 1
      · simp only [hori, ↓reduceIte]
        exact (hstep.1 hori).symm
      · simp only [hori, ↓reduceIte]
        have hjump := hstep.2 hori
        dsimp only at hjump
        let nxt := if idx + 1 ≤ topRankOfCyc (fiber[idx + 1]'hnext).downCyc
                   then topRankOfCyc (fiber[idx + 1]'hnext).downCyc else idx + 1
        have hgt : idx < nxt := by dsimp only [nxt]; split <;> omega
        have hrec := ih nxt hjump.1 (by omega)
        exact hrec.trans hjump.2
    · rw [List.getElem?_eq_none (by omega)]
      exact (hInv.1 idx (by omega)).symm

/-- **Theorem 5 (`vkSsi_vertical_ray_hole_nesting_exact`)**:
1. On ANY strictly sorted slab fiber satisfying the planar ambient-face invariant, the bounded
   vertical-ray upward jump `vkSsiVerticalRayJump` terminates in `≤ fiber.length` steps and returns
   the **EXACT** immediate enclosing face (`some f` for a hole inside `f`, `none` for unbounded
   outer face `0`) with ZERO floating-point tolerances!
2. For any closed 2-branch loop `[rLo, rHi]` (`rLo < rHi`) on the slab fiber, exact branch-rank
   parity `vkSsiPointInLoopByRank [rLo, rHi] idx` holds IF AND ONLY IF `rLo ≤ idx ∧ idx < rHi`!
3. More generally, crossing a single vertical fiber arc at rank `r` toggles exact ray parity by `1`
   (`(count_below + 1) % 2 ≠ count_below % 2`). -/
public theorem vkSsi_vertical_ray_hole_nesting_exact (fiber : List VkSsiFiberArcEntry)
    (topRankOfCyc : Nat → Nat) (ambientAbove : Nat → Option Nat)
    (hInv : VkSsiFiberAmbientOk fiber topRankOfCyc ambientAbove) :
    (∀ idx, idx < fiber.length →
      vkSsiVerticalRayJump fiber topRankOfCyc fiber.length idx = ambientAbove idx) ∧
    (∀ rLo rHi idx : Nat, rLo < rHi →
      (vkSsiPointInLoopByRank [rLo, rHi] idx ↔ rLo ≤ idx ∧ idx < rHi)) ∧
    (∀ (ranks : List Nat) (r idx : Nat), idx < r →
      vkSsiLoopRayCrossCount (r :: ranks) idx = vkSsiLoopRayCrossCount ranks idx + 1) := by
  refine ⟨fun idx hlt => vkSsi_verticalRayJump_aux fiber topRankOfCyc ambientAbove hInv
      fiber.length idx hlt (by omega), ?_, ?_⟩
  · intro rLo rHi idx hlt
    unfold vkSsiPointInLoopByRank vkSsiLoopRayCrossCount
    simp only [List.filter_cons, List.filter_nil]
    by_cases h1 : idx < rLo <;> by_cases h2 : idx < rHi <;> simp [h1, h2] <;> omega
  · intro ranks r idx hlt
    unfold vkSsiLoopRayCrossCount
    simp [hlt]

/-! ## 5. Exact Bivariate Polynomial Grid, Derivative, Jet, UF, & Ray-Climb Bridges -/

/-- Exact finite sum `∑_{k=0}^{n-1} f k` over `CReal` (bivariate polynomial helper). -/
public noncomputable def vkSsiSumReal : Nat → (Nat → CReal) → CReal
  | 0, _ => (0 : CReal)
  | n + 1, f => vkSsiSumReal n f + f n

public theorem vkSsiSumReal_congr {n : Nat} {f g : Nat → CReal}
    (h : ∀ k, k < n → f k = g k) : vkSsiSumReal n f = vkSsiSumReal n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [vkSsiSumReal, ih (fun i hi => h i (by omega)), h k (by omega)]

public theorem vkSsiSumReal_zero (n : Nat) :
    vkSsiSumReal n (fun _ => (0 : CReal)) = (0 : CReal) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [vkSsiSumReal, ih, CReal.add_zero]

public theorem vkSsiSumReal_add (n : Nat) (f g : Nat → CReal) :
    vkSsiSumReal n (fun k => f k + g k) = vkSsiSumReal n f + vkSsiSumReal n g := by
  induction n with
  | zero => simp only [vkSsiSumReal, CReal.add_zero]
  | succ k ih => simp only [vkSsiSumReal, ih]; grind

public theorem vkSsiSumReal_mul_left (n : Nat) (c : CReal) (f : Nat → CReal) :
    vkSsiSumReal n (fun k => c * f k) = c * vkSsiSumReal n f := by
  induction n with
  | zero => simp only [vkSsiSumReal, CReal.mul_zero]
  | succ k ih => simp only [vkSsiSumReal, ih, CReal.mul_add]

public theorem vkSsiSumReal_mul_right (n : Nat) (f : Nat → CReal) (c : CReal) :
    vkSsiSumReal n (fun k => f k * c) = vkSsiSumReal n f * c := by
  induction n with
  | zero => simp only [vkSsiSumReal, CReal.zero_mul]
  | succ k ih => simp only [vkSsiSumReal, ih, CReal.add_mul]

public theorem vkSsiSumReal_succ_shift (n : Nat) (f : Nat → CReal) :
    vkSsiSumReal (n + 1) f = f 0 + vkSsiSumReal n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp only [vkSsiSumReal, CReal.zero_add, CReal.add_zero]
  | succ k ih =>
    change vkSsiSumReal (k + 1) f + f (k + 1) =
      f 0 + (vkSsiSumReal k (fun j => f (j + 1)) + f (k + 1))
    rw [ih, CReal.add_assoc]

public theorem vkSsiSumReal_extend_zero {m n : Nat} (hle : m ≤ n) (f : Nat → CReal)
    (hz : ∀ k, m ≤ k → k < n → f k = (0 : CReal)) :
    vkSsiSumReal n f = vkSsiSumReal m f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
  | succ k ih =>
    by_cases hmk : m ≤ k
    · simp only [vkSsiSumReal, hz k hmk (by omega), CReal.add_zero]
      exact ih hmk (fun i hi1 hi2 => hz i hi1 (by omega))
    · have hm : m = k + 1 := by omega
      rw [hm]

public theorem vkSsiSumReal_swap (m n : Nat) (f : Nat → Nat → CReal) :
    vkSsiSumReal m (fun i => vkSsiSumReal n (fun j => f i j)) =
      vkSsiSumReal n (fun j => vkSsiSumReal m (fun i => f i j)) := by
  induction m with
  | zero => simp only [vkSsiSumReal]; exact (vkSsiSumReal_zero n).symm
  | succ k ih =>
    simp only [vkSsiSumReal, ih, vkSsiSumReal_add]

public theorem vkSsi_realPow_add (x : CReal) (a b : Nat) :
    vkAlgRealPow x (a + b) = vkAlgRealPow x a * vkAlgRealPow x b := by
  induction a with
  | zero => simp only [Nat.zero_add, vkAlgRealPow, CReal.one_mul]
  | succ k ih => simp only [Nat.succ_add, vkAlgRealPow, ih, CReal.mul_assoc]

public theorem vkSsi_realPow_ofInt (z : Int) (n : Nat) :
    CReal.ofRat (((z ^ n : Int) : Rat)) = vkAlgRealPow (CReal.ofRat (z : Rat)) n := by
  induction n with
  | zero => simp only [Int.pow_zero, vkAlgRealPow]; rfl
  | succ k ih =>
    rw [Int.pow_succ, vkAlg_ofInt_mul, ih, vkAlgRealPow, CReal.mul_comm]

public theorem vkSsi_evalPoly1Real_eq_sum (cs : List Int) (u : CReal) :
    vkAlgEvalPoly1Real cs u =
      vkSsiSumReal cs.length fun i => CReal.ofRat (cs.getD i 0 : Rat) * vkAlgRealPow u i := by
  induction cs with
  | nil => simp [vkAlgEvalPoly1Real, vkSsiSumReal]
  | cons c rest ih =>
    simp only [vkAlgEvalPoly1Real, List.length_cons, ih]
    rw [vkSsiSumReal_succ_shift, ← vkSsiSumReal_mul_left]
    simp only [List.getD_cons_zero, List.getD_cons_succ, vkAlgRealPow, CReal.mul_one]
    congr 1
    apply vkSsiSumReal_congr
    intro k _; grind

public theorem vkSsi_evalPoly2Real_eq_doubleSum (f : VkAlgPoly2) (u v : CReal) :
    vkAlgEvalPoly2Real f u v =
      vkSsiSumReal f.length fun j =>
        vkAlgEvalPoly1Real (f.getD j []) u * vkAlgRealPow v j := by
  induction f with
  | nil => simp [vkAlgEvalPoly2Real, vkSsiSumReal]
  | cons row rest ih =>
    simp only [vkAlgEvalPoly2Real, List.length_cons, ih]
    rw [vkSsiSumReal_succ_shift, ← vkSsiSumReal_mul_left]
    simp only [List.getD_cons_zero, List.getD_cons_succ, vkAlgRealPow, CReal.mul_one]
    congr 1
    apply vkSsiSumReal_congr
    intro k _; grind

private theorem vkSsi_ofRat_zero : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
private theorem vkSsi_ofRat_one : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl

public theorem vkSsi_evalPoly2Real_eq_gridSum (f : VkAlgPoly2) {lenU lenV : Nat}
    (hlenV : f.length ≤ lenV) (hlenU : ∀ row ∈ f, row.length ≤ lenU) (u v : CReal) :
    vkAlgEvalPoly2Real f u v =
      vkSsiSumReal lenV fun j =>
        (vkSsiSumReal lenU fun i =>
          CReal.ofRat (vkSsiPoly2Coeff f j i : Rat) * vkAlgRealPow u i) *
        vkAlgRealPow v j := by
  rw [vkSsi_evalPoly2Real_eq_doubleSum]
  symm
  rw [vkSsiSumReal_extend_zero hlenV _ (fun j hj1 _ => by
    have hnil : f.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have h0 : vkSsiSumReal lenU (fun i =>
        CReal.ofRat (vkSsiPoly2Coeff f j i : Rat) * vkAlgRealPow u i) = (0 : CReal) := by
      have hc : ∀ i, i < lenU →
          CReal.ofRat (vkSsiPoly2Coeff f j i : Rat) * vkAlgRealPow u i = (0 : CReal) := by
        intro i _; unfold vkSsiPoly2Coeff
        rw [hnil, List.getD_nil, vkSsi_ofRat_zero, CReal.zero_mul]
      rw [vkSsiSumReal_congr hc, vkSsiSumReal_zero]
    rw [h0, CReal.zero_mul])]
  apply vkSsiSumReal_congr
  intro j hj
  congr 1
  have hrow : f.getD j [] = f[j]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hrl : (f.getD j []).length ≤ lenU := by rw [hrow]; exact hlenU _ (List.getElem_mem hj)
  rw [vkSsi_evalPoly1Real_eq_sum]
  exact vkSsiSumReal_extend_zero hrl
    (fun i => CReal.ofRat (vkSsiPoly2Coeff f j i : Rat) * vkAlgRealPow u i)
    (fun i hi1 _ => by
      unfold vkSsiPoly2Coeff
      have h0 : (f.getD j []).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h0, vkSsi_ofRat_zero, CReal.zero_mul])

private def vkSsiPoly2MaxRowLen (p : VkAlgPoly2) : Nat :=
  p.foldl (fun acc r => max acc r.length) 0

private theorem vkSsiPoly2MaxRowLen_ge (p : VkAlgPoly2) :
    ∀ r ∈ p, r.length ≤ vkSsiPoly2MaxRowLen p := by
  have hge : ∀ (l : VkAlgPoly2) (x : Nat), x ≤ l.foldl (fun acc z => max acc z.length) x := by
    intro l; induction l with
    | nil => intro x; exact Nat.le_refl x
    | cons b ts iht =>
      intro x; simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left x b.length) (iht _)
  have haux : ∀ (l : VkAlgPoly2) (init : Nat),
      ∀ r ∈ l, r.length ≤ l.foldl (fun acc z => max acc z.length) init := by
    intro l; induction l with
    | nil => intro _ _ hr; cases hr
    | cons a t ih =>
      intro init r hr; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hr with rfl | ht
      · exact Nat.le_trans (Nat.le_max_right init r.length) (hge t _)
      · exact ih _ r ht
  exact haux p 0

public theorem vkSsi_evalPoly2Real_ext {f g : VkAlgPoly2}
    (h : ∀ j i, vkSsiPoly2Coeff f j i = vkSsiPoly2Coeff g j i) (u v : CReal) :
    vkAlgEvalPoly2Real f u v = vkAlgEvalPoly2Real g u v := by
  let lv := max f.length g.length
  let lu := max (vkSsiPoly2MaxRowLen f) (vkSsiPoly2MaxRowLen g)
  rw [vkSsi_evalPoly2Real_eq_gridSum f (lenU := lu) (lenV := lv) (Nat.le_max_left _ _)
      (fun r hr => Nat.le_trans (vkSsiPoly2MaxRowLen_ge f r hr) (Nat.le_max_left _ _)) u v,
    vkSsi_evalPoly2Real_eq_gridSum g (lenU := lu) (lenV := lv) (Nat.le_max_right _ _)
      (fun r hr => Nat.le_trans (vkSsiPoly2MaxRowLen_ge g r hr) (Nat.le_max_right _ _)) u v]
  apply vkSsiSumReal_congr; intro j _
  congr 1; apply vkSsiSumReal_congr; intro i _
  rw [h j i]

public theorem vkSsi_evalPoly2Real_add_scale {f g h : VkAlgPoly2} {s : Int}
    (hc : ∀ j i, vkSsiPoly2Coeff h j i = vkSsiPoly2Coeff f j i + s * vkSsiPoly2Coeff g j i)
    (u v : CReal) :
    vkAlgEvalPoly2Real h u v =
      vkAlgEvalPoly2Real f u v + CReal.ofRat (s : Rat) * vkAlgEvalPoly2Real g u v := by
  let lv := max (max f.length g.length) h.length
  let lu := max (max (vkSsiPoly2MaxRowLen f) (vkSsiPoly2MaxRowLen g)) (vkSsiPoly2MaxRowLen h)
  rw [vkSsi_evalPoly2Real_eq_gridSum h (lenU := lu) (lenV := lv) (Nat.le_max_right _ _)
      (fun r hr => Nat.le_trans (vkSsiPoly2MaxRowLen_ge h r hr) (Nat.le_max_right _ _)) u v,
    vkSsi_evalPoly2Real_eq_gridSum f (lenU := lu) (lenV := lv)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      (fun r hr => Nat.le_trans (vkSsiPoly2MaxRowLen_ge f r hr)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) u v,
    vkSsi_evalPoly2Real_eq_gridSum g (lenU := lu) (lenV := lv)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (fun r hr => Nat.le_trans (vkSsiPoly2MaxRowLen_ge g r hr)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) u v]
  rw [← vkSsiSumReal_mul_left, ← vkSsiSumReal_add]
  apply vkSsiSumReal_congr; intro j _
  have hrow : (vkSsiSumReal lu fun i =>
      CReal.ofRat (vkSsiPoly2Coeff h j i : Rat) * vkAlgRealPow u i) =
      (vkSsiSumReal lu fun i =>
        CReal.ofRat (vkSsiPoly2Coeff f j i : Rat) * vkAlgRealPow u i) +
      CReal.ofRat (s : Rat) *
      (vkSsiSumReal lu fun i =>
        CReal.ofRat (vkSsiPoly2Coeff g j i : Rat) * vkAlgRealPow u i) := by
    rw [← vkSsiSumReal_mul_left, ← vkSsiSumReal_add]
    apply vkSsiSumReal_congr; intro i _
    rw [hc j i, vkAlg_ofInt_add, vkAlg_ofInt_mul]; grind
  rw [hrow]; grind

/-- Exact integer convolution sum for bivariate polynomial product `a * b` at `(j, i)`. -/
@[expose] public def vkSsiPoly2MulCoeff (a b : VkAlgPoly2) (aLu aLv bLu bLv j i : Nat) : Int :=
  (List.range aLv).foldl (fun accJ ja =>
    accJ + (List.range aLu).foldl (fun accI ia =>
      accI + (List.range bLv).foldl (fun accJb jb =>
        accJb + (List.range bLu).foldl (fun accIb ib =>
          if ja + jb = j ∧ ia + ib = i then
            accIb + vkSsiPoly2Coeff a ja ia * vkSsiPoly2Coeff b jb ib
          else accIb) 0) 0) 0) 0

private theorem vkSsi_foldl_range_ofInt (n : Nat) (f : Nat → Int) :
    CReal.ofRat ((((List.range n).foldl (fun acc k => acc + f k) 0 : Int) : Rat)) =
      vkSsiSumReal n (fun k => CReal.ofRat (f k : Rat)) := by
  have hgen : ∀ (n : Nat) (init : Int),
      CReal.ofRat ((((List.range n).foldl (fun acc k => acc + f k) init : Int) : Rat)) =
        CReal.ofRat (init : Rat) + vkSsiSumReal n (fun k => CReal.ofRat (f k : Rat)) := by
    intro n; induction n with
    | zero => intro init; simp [vkSsiSumReal, CReal.add_zero]
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        vkAlg_ofInt_add, ih, vkSsiSumReal, CReal.add_assoc]
  have h := hgen n 0
  rwa [vkSsi_ofRat_zero, CReal.zero_add] at h

public theorem vkSsi_evalPoly2Real_mul {a b h : VkAlgPoly2} {aLu aLv bLu bLv hLu hLv : Nat}
    (haV : a.length ≤ aLv) (haU : ∀ r ∈ a, r.length ≤ aLu)
    (hbV : b.length ≤ bLv) (hbU : ∀ r ∈ b, r.length ≤ bLu)
    (hhV : h.length ≤ hLv) (hhU : ∀ r ∈ h, r.length ≤ hLu)
    (hLuB : ∀ ia ib, ia < aLu → ib < bLu → ia + ib < hLu)
    (hLvB : ∀ ja jb, ja < aLv → jb < bLv → ja + jb < hLv)
    (hCoeff : ∀ j i, j < hLv → i < hLu →
      vkSsiPoly2Coeff h j i = vkSsiPoly2MulCoeff a b aLu aLv bLu bLv j i)
    (u v : CReal) :
    vkAlgEvalPoly2Real h u v = vkAlgEvalPoly2Real a u v * vkAlgEvalPoly2Real b u v := by
  have hSumDirac : ∀ (N k : Nat) (val : CReal), k < N →
      vkSsiSumReal N (fun x => if x = k then val else (0 : CReal)) = val := by
    intro N; induction N with
    | zero => intro _ _ hk; cases hk
    | succ m ih =>
      intro k val hk
      simp only [vkSsiSumReal]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte]
        have h0 : vkSsiSumReal k (fun x => if x = k then val else (0 : CReal)) = (0 : CReal) := by
          rw [vkSsiSumReal_congr (g := fun _ => (0 : CReal))
                (fun x hx => by simp [Nat.ne_of_lt hx]),
            vkSsiSumReal_zero]
        rw [h0, CReal.zero_add]
      · rw [ite_eq_right (fun h => absurd h (Ne.symm hkm)), CReal.add_zero]
        exact ih k val (by omega)
  have hFoldIte : ∀ (n : Nat) (p : Nat → Prop) [DecidablePred p] (g : Nat → Int),
      (List.range n).foldl (fun acc k => if p k then acc + g k else acc) 0 =
      (List.range n).foldl (fun acc k => acc + if p k then g k else 0) 0 := by
    intro n p _ g
    have hgen : ∀ (n : Nat) (init : Int),
        (List.range n).foldl (fun acc k => if p k then acc + g k else acc) init =
        (List.range n).foldl (fun acc k => acc + if p k then g k else 0) init := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih]
        split <;> simp
    exact hgen n 0
  rw [vkSsi_evalPoly2Real_eq_gridSum h hhV hhU u v,
    vkSsi_evalPoly2Real_eq_gridSum a haV haU u v,
    vkSsi_evalPoly2Real_eq_gridSum b hbV hbU u v]
  have hLhs : (vkSsiSumReal hLv fun j =>
      (vkSsiSumReal hLu fun i =>
        CReal.ofRat (vkSsiPoly2Coeff h j i : Rat) * vkAlgRealPow u i) * vkAlgRealPow v j) =
      vkSsiSumReal hLv fun j => vkSsiSumReal hLu fun i =>
        vkSsiSumReal aLv fun ja => vkSsiSumReal aLu fun ia =>
          vkSsiSumReal bLv fun jb => vkSsiSumReal bLu fun ib =>
            if ja + jb = j ∧ ia + ib = i then
              (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
                vkAlgRealPow v ja) *
              (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
                vkAlgRealPow v jb)
            else (0 : CReal) := by
    apply vkSsiSumReal_congr; intro j hj
    rw [← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro i hi
    rw [hCoeff j i hj hi]
    unfold vkSsiPoly2MulCoeff
    rw [vkSsi_foldl_range_ofInt, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro ja _
    rw [vkSsi_foldl_range_ofInt, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro ia _
    rw [vkSsi_foldl_range_ofInt, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro jb _
    rw [hFoldIte, vkSsi_foldl_range_ofInt, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro ib _
    split
    · rename_i hEq
      rcases hEq with ⟨rfl, rfl⟩
      rw [vkAlg_ofInt_mul, vkSsi_realPow_add, vkSsi_realPow_add]; grind
    · rw [vkSsi_ofRat_zero, CReal.zero_mul, CReal.zero_mul]
  rw [hLhs]
  have hSwap1 : (vkSsiSumReal hLv fun j => vkSsiSumReal hLu fun i =>
      vkSsiSumReal aLv fun ja => vkSsiSumReal aLu fun ia =>
        vkSsiSumReal bLv fun jb => vkSsiSumReal bLu fun ib =>
          if ja + jb = j ∧ ia + ib = i then
            (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
              vkAlgRealPow v ja) *
            (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
              vkAlgRealPow v jb)
          else (0 : CReal)) =
      vkSsiSumReal aLv fun ja => vkSsiSumReal hLv fun j => vkSsiSumReal hLu fun i =>
        vkSsiSumReal aLu fun ia => vkSsiSumReal bLv fun jb => vkSsiSumReal bLu fun ib =>
          if ja + jb = j ∧ ia + ib = i then
            (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
              vkAlgRealPow v ja) *
            (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
              vkAlgRealPow v jb)
          else (0 : CReal) := by
    rw [vkSsiSumReal_congr (fun j _ => vkSsiSumReal_swap hLu aLv _), vkSsiSumReal_swap hLv aLv]
  rw [hSwap1]
  have hPush : ∀ ja, ja < aLv →
      (vkSsiSumReal hLv fun j => vkSsiSumReal hLu fun i =>
        vkSsiSumReal aLu fun ia => vkSsiSumReal bLv fun jb => vkSsiSumReal bLu fun ib =>
          if ja + jb = j ∧ ia + ib = i then
            (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
              vkAlgRealPow v ja) *
            (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
              vkAlgRealPow v jb)
          else (0 : CReal)) =
      (vkSsiSumReal aLu fun ia =>
        CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia) * vkAlgRealPow v ja *
      (vkSsiSumReal bLv fun jb =>
        (vkSsiSumReal bLu fun ib =>
          CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib) *
        vkAlgRealPow v jb) := by
    intro ja hja
    have h1 : ∀ j, (vkSsiSumReal hLu fun i => vkSsiSumReal aLu fun ia =>
        vkSsiSumReal bLv fun jb => vkSsiSumReal bLu fun ib =>
          if ja + jb = j ∧ ia + ib = i then
            (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
              vkAlgRealPow v ja) *
            (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
              vkAlgRealPow v jb)
          else (0 : CReal)) =
        vkSsiSumReal aLu fun ia => vkSsiSumReal bLv fun jb => vkSsiSumReal bLu fun ib =>
          if ja + jb = j then
            (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
              vkAlgRealPow v ja) *
            (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
              vkAlgRealPow v jb)
          else (0 : CReal) := by
      intro j
      rw [vkSsiSumReal_swap hLu aLu]
      apply vkSsiSumReal_congr; intro ia hia
      rw [vkSsiSumReal_swap hLu bLv]
      apply vkSsiSumReal_congr; intro jb _
      rw [vkSsiSumReal_swap hLu bLu]
      apply vkSsiSumReal_congr; intro ib hib
      by_cases hje : ja + jb = j
      · simp only [hje, true_and, ↓reduceIte]
        let term : CReal :=
          (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
            vkAlgRealPow v ja) *
          (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
            vkAlgRealPow v jb)
        change (vkSsiSumReal hLu fun i => if ia + ib = i then term else (0 : CReal)) = term
        calc (vkSsiSumReal hLu fun i => if ia + ib = i then term else (0 : CReal))
            = (vkSsiSumReal hLu fun i => if i = ia + ib then term else (0 : CReal)) :=
              vkSsiSumReal_congr (fun i _ => by split <;> split <;> first | rfl | omega)
          _ = term := hSumDirac hLu (ia + ib) term (hLuB ia ib hia hib)
      · simp only [hje, false_and, ↓reduceIte, vkSsiSumReal_zero]
    rw [vkSsiSumReal_congr (fun j _ => h1 j), vkSsiSumReal_swap hLv aLu]
    rw [← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro ia _
    rw [vkSsiSumReal_swap hLv bLv, ← vkSsiSumReal_mul_left]
    apply vkSsiSumReal_congr; intro jb hjb
    rw [vkSsiSumReal_swap hLv bLu, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_left]
    apply vkSsiSumReal_congr; intro ib _
    let term : CReal :=
      (CReal.ofRat (vkSsiPoly2Coeff a ja ia : Rat) * vkAlgRealPow u ia *
        vkAlgRealPow v ja) *
      (CReal.ofRat (vkSsiPoly2Coeff b jb ib : Rat) * vkAlgRealPow u ib *
        vkAlgRealPow v jb)
    have h2 : (vkSsiSumReal hLv fun j => if ja + jb = j then term else (0 : CReal)) = term :=
      calc (vkSsiSumReal hLv fun j => if ja + jb = j then term else (0 : CReal))
          = (vkSsiSumReal hLv fun j => if j = ja + jb then term else (0 : CReal)) :=
            vkSsiSumReal_congr (fun j _ => by split <;> split <;> first | rfl | omega)
        _ = term := hSumDirac hLv (ja + jb) term (hLvB ja jb hja hjb)
    change (vkSsiSumReal hLv fun j => if ja + jb = j then term else (0 : CReal)) = _
    rw [h2]
  rw [vkSsiSumReal_congr hPush, vkSsiSumReal_mul_right]

public theorem vkSsi_evalImplicitOfHomReal_chart (sa sb : VkSsiSurfModel) (u v : CReal) :
    let ch := vkSsiChartHomReal sa u v
    vkSsiEvalImplicitOfHomReal sb ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 =
      vkSsiProjectEvalReal sa sb u v := rfl

/-! ### 5b. Exact Homogeneous Partial Derivative & Curvature-Jet Theorems -/

private theorem vkSsi_poly1Deriv_coeff (cs : List Int) (k : Nat) :
    (vkAlgPoly1Deriv cs).getD k 0 = ((k + 1 : Nat) : Int) * cs.getD (k + 1) 0 := by
  have hNormGetD : ∀ (l : List Int) (i : Nat), (vkAlgPoly1Norm l).getD i 0 = l.getD i 0 := by
    intro l
    have hrev : ∀ (xs : List Int),
        ∀ i, (xs.dropWhile (· == 0)).reverse.getD i 0 = xs.reverse.getD i 0 := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro i
        by_cases ha : a = 0
        · subst ha
          have hdw : ((0 : Int) :: rest).dropWhile (· == 0) = rest.dropWhile (· == 0) := by
            simp [List.dropWhile]
          rw [hdw, ih i, List.reverse_cons]
          by_cases hi : i < rest.reverse.length
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hi]
          · have h1 : rest.reverse.getD i 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h1, List.getD_eq_getElem?_getD]
            by_cases heq : i = rest.reverse.length
            · subst heq; rw [List.getElem?_append_right (Nat.le_refl _)]; simp
            · rw [List.getElem?_eq_none (by simp [List.length_reverse] at hi heq ⊢; omega)]; rfl
        · have hne : (a == (0 : Int)) = false := by simp [ha]
          have hdw : (a :: rest).dropWhile (· == 0) = a :: rest := by
            simp [List.dropWhile, hne]
          rw [hdw]
    intro i; unfold vkAlgPoly1Norm
    rw [hrev l.reverse i, List.reverse_reverse]
  have hAuxGetD : ∀ (idx : Nat) (xs : List Int) (k : Nat),
      (vkAlgPoly1DerivAux idx xs).getD k 0 = ((idx + k : Nat) : Int) * xs.getD k 0 := by
    intro idx xs; induction xs generalizing idx with
    | nil => intro k; simp [vkAlgPoly1DerivAux]
    | cons a rest ih =>
      intro k; cases k with
      | zero => simp [vkAlgPoly1DerivAux]
      | succ k' =>
        simp only [vkAlgPoly1DerivAux, List.getD_cons_succ, ih]
        rw [show idx + 1 + k' = idx + (k' + 1) by omega]
  cases cs with
  | nil => simp [vkAlgPoly1Deriv]
  | cons _ rest =>
    unfold vkAlgPoly1Deriv
    rw [hNormGetD, hAuxGetD 1 rest k]
    simp only [List.getD_cons_succ, show 1 + k = k + 1 by omega]

private theorem vkSsi_poly2DerivV_coeff (f : VkAlgPoly2) (j i : Nat) :
    vkSsiPoly2Coeff (vkAlgPoly2DerivV f) j i =
      ((j + 1 : Nat) : Int) * vkSsiPoly2Coeff f (j + 1) i := by
  have hScaleGetD : ∀ (s : Int) (row : List Int) (i : Nat),
      (vkAlgPoly1Scale s row).getD i 0 = s * row.getD i 0 := by
    intro s row; induction row with
    | nil => intro _; simp [vkAlgPoly1Scale]
    | cons a t ih =>
      intro i; cases i with
      | zero => simp [vkAlgPoly1Scale]
      | succ i' =>
        simp only [vkAlgPoly1Scale, List.map_cons, List.getD_cons_succ]
        exact ih i'
  have hAux : ∀ (idx : Nat) (xs : VkAlgPoly2) (j i : Nat),
      vkSsiPoly2Coeff (vkAlgPoly2DerivVAux idx xs) j i =
        ((idx + j : Nat) : Int) * vkSsiPoly2Coeff xs j i := by
    intro idx xs; induction xs generalizing idx with
    | nil => intro _ _; simp [vkAlgPoly2DerivVAux, vkSsiPoly2Coeff]
    | cons r rest ih =>
      intro j i; cases j with
      | zero =>
        simp only [vkAlgPoly2DerivVAux, vkSsiPoly2Coeff, List.getD_cons_zero, Nat.add_zero]
        exact hScaleGetD _ _ _
      | succ j' =>
        simp only [vkAlgPoly2DerivVAux, vkSsiPoly2Coeff, List.getD_cons_succ]
        rw [← vkSsiPoly2Coeff, ih, show idx + 1 + j' = idx + (j' + 1) by omega]; rfl
  cases f with
  | nil => simp [vkAlgPoly2DerivV, vkSsiPoly2Coeff]
  | cons _ rest =>
    unfold vkAlgPoly2DerivV
    rw [hAux 1 rest j i]
    simp only [vkSsiPoly2Coeff, List.getD_cons_succ, show 1 + j = j + 1 by omega]

private theorem vkSsi_poly2DerivU_coeff (f : VkAlgPoly2) (j i : Nat) :
    vkSsiPoly2Coeff (vkAlgPoly2DerivU f) j i =
      ((i + 1 : Nat) : Int) * vkSsiPoly2Coeff f j (i + 1) := by
  induction f generalizing j with
  | nil => simp [vkAlgPoly2DerivU, vkSsiPoly2Coeff]
  | cons row rest ih =>
    cases j with
    | zero =>
      simp only [vkAlgPoly2DerivU, List.map_cons, vkSsiPoly2Coeff, List.getD_cons_zero]
      exact vkSsi_poly1Deriv_coeff row i
    | succ j' =>
      simp only [vkAlgPoly2DerivU, List.map_cons, vkSsiPoly2Coeff, List.getD_cons_succ]
      exact ih j'

private theorem vkSsi_poly2Partial_coeff (f : VkAlgPoly2) {ou ov : Nat}
    (hou : ou ≤ 2) (hov : ov ≤ 2) (j i : Nat) :
    vkSsiPoly2Coeff (vkSsiPoly2Partial f ou ov) j i =
      vkSsiPoly2Coeff f (j + ov) (i + ou) *
        ((vkSsiFallFact (i + ou) ou * vkSsiFallFact (j + ov) ov : Nat) : Int) := by
  unfold vkSsiPoly2Partial
  have hU : ∀ (g : VkAlgPoly2) (ou : Nat), ou ≤ 2 → ∀ j i,
      vkSsiPoly2Coeff (vkSsiPoly2DerivUN ou g) j i =
        vkSsiPoly2Coeff g j (i + ou) * ((vkSsiFallFact (i + ou) ou : Nat) : Int) := by
    intro g ou hou j i
    have houC : ou = 0 ∨ ou = 1 ∨ ou = 2 := by omega
    rcases houC with rfl | rfl | rfl
    · simp [vkSsiPoly2DerivUN, vkSsiFallFact]
    · simp only [vkSsiPoly2DerivUN, vkSsi_poly2DerivU_coeff, vkSsiFallFact, ↓reduceIte]
      exact Int.mul_comm _ _
    · simp only [vkSsiPoly2DerivUN, vkSsi_poly2DerivU_coeff, vkSsiFallFact,
        show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      have h1 : i + 1 + 1 = i + 2 := by omega
      have h2 : i + 2 - 1 = i + 1 := by omega
      rw [h1, h2, Int.natCast_mul]; grind
  have hV : ∀ (g : VkAlgPoly2) (ov : Nat), ov ≤ 2 → ∀ j i,
      vkSsiPoly2Coeff (vkSsiPoly2DerivVN ov g) j i =
        vkSsiPoly2Coeff g (j + ov) i * ((vkSsiFallFact (j + ov) ov : Nat) : Int) := by
    intro g ov hov j i
    have hovC : ov = 0 ∨ ov = 1 ∨ ov = 2 := by omega
    rcases hovC with rfl | rfl | rfl
    · simp [vkSsiPoly2DerivVN, vkSsiFallFact]
    · simp only [vkSsiPoly2DerivVN, vkSsi_poly2DerivV_coeff, vkSsiFallFact, ↓reduceIte]
      exact Int.mul_comm _ _
    · simp only [vkSsiPoly2DerivVN, vkSsi_poly2DerivV_coeff, vkSsiFallFact,
        show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      have h1 : j + 1 + 1 = j + 2 := by omega
      have h2 : j + 2 - 1 = j + 1 := by omega
      rw [h1, h2, Int.natCast_mul]; grind
  rw [hU _ ou hou j i, hV _ ov hov j (i + ou), Int.natCast_mul]; grind

private theorem vkSsi_evalDerivHomRow_real (f : VkAlgPoly2) (lenU : Nat) (un ud : Int)
    (ou ov j : Nat) :
    ∀ k, k ≤ lenU →
      let (acc, upow) := vkSsiEvalDerivHomRow f lenU un ud ou ov j k
      CReal.ofRat (upow : Rat) = vkAlgRealPow (CReal.ofRat (ud : Rat)) k ∧
      CReal.ofRat (acc : Rat) =
        vkSsiSumReal k fun t =>
          CReal.ofRat (vkSsiPoly2Coeff f j (lenU - k + t) *
            ((vkSsiFallFact (lenU - k + t) ou * vkSsiFallFact j ov : Nat) : Int) : Rat) *
          vkAlgRealPow (CReal.ofRat (un : Rat)) t *
          vkAlgRealPow (CReal.ofRat (ud : Rat)) (k - 1 - t) := by
  intro k; induction k with
  | zero => intro _; exact ⟨vkSsi_ofRat_one, vkSsi_ofRat_zero⟩
  | succ m ih =>
    intro hle
    obtain ⟨hUp, hAcc⟩ := ih (by omega)
    simp only [vkSsiEvalDerivHomRow]
    constructor
    · rw [vkAlg_ofInt_mul, hUp, vkAlgRealPow, CReal.mul_comm]
    · rw [vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, hAcc, hUp]
      rw [vkSsiSumReal_succ_shift, ← vkSsiSumReal_mul_right]
      have h0 : lenU - (m + 1) + 0 = lenU - 1 - m := by omega
      have h1 : m + 1 - 1 - 0 = m := by omega
      rw [h0, h1, vkAlgRealPow, CReal.mul_one, CReal.add_comm]
      congr 1
      · rw [Rat.intCast_mul]
      · apply vkSsiSumReal_congr; intro t ht
        have h2 : lenU - (m + 1) + (t + 1) = lenU - m + t := by omega
        have h3 : m + 1 - 1 - (t + 1) = m - 1 - t := by omega
        rw [h2, h3, vkAlgRealPow]; grind

private theorem vkSsi_evalDerivHomOuter_real (f : VkAlgPoly2) (lenU lenV : Nat)
    (un ud vn vd : Int) (ou ov : Nat) :
    ∀ k, k ≤ lenV →
      let (acc, vpow) := vkSsiEvalDerivHomOuter f lenU lenV un ud vn vd ou ov k
      CReal.ofRat (vpow : Rat) = vkAlgRealPow (CReal.ofRat (vd : Rat)) k ∧
      CReal.ofRat (acc : Rat) =
        vkSsiSumReal k fun t =>
          CReal.ofRat ((vkSsiEvalDerivHomRow f lenU un ud ou ov (lenV - k + t) (lenU - ou)).1 :
            Rat) *
          vkAlgRealPow (CReal.ofRat (vn : Rat)) t *
          vkAlgRealPow (CReal.ofRat (vd : Rat)) (k - 1 - t) := by
  intro k; induction k with
  | zero => intro _; exact ⟨vkSsi_ofRat_one, vkSsi_ofRat_zero⟩
  | succ m ih =>
    intro hle
    obtain ⟨hVp, hAcc⟩ := ih (by omega)
    simp only [vkSsiEvalDerivHomOuter]
    constructor
    · rw [vkAlg_ofInt_mul, hVp, vkAlgRealPow, CReal.mul_comm]
    · rw [vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, hAcc, hVp]
      rw [vkSsiSumReal_succ_shift, ← vkSsiSumReal_mul_right]
      have h0 : lenV - (m + 1) + 0 = lenV - 1 - m := by omega
      have h1 : m + 1 - 1 - 0 = m := by omega
      rw [h0, h1, vkAlgRealPow, CReal.mul_one, CReal.add_comm]
      congr 1
      apply vkSsiSumReal_congr; intro t ht
      have h2 : lenV - (m + 1) + (t + 1) = lenV - m + t := by omega
      have h3 : m + 1 - 1 - (t + 1) = m - 1 - t := by omega
      rw [h2, h3, vkAlgRealPow]; grind

private theorem vkSsi_realPow_div (a b : CReal) (hb : b ≠ (0 : CReal)) (k : Nat) :
    vkAlgRealPow (a / b) k * vkAlgRealPow b k = vkAlgRealPow a k := by
  induction k with
  | zero => simp [vkAlgRealPow, CReal.mul_one]
  | succ m ih =>
    simp only [vkAlgRealPow]
    have h1 : (a / b * vkAlgRealPow (a / b) m) * (b * vkAlgRealPow b m) =
        (a / b * b) * (vkAlgRealPow (a / b) m * vkAlgRealPow b m) := by grind
    rw [h1, ih]; grind

private theorem vkSsi_dropWhile_len_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.dropWhile p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.dropWhile, List.length_cons]
    cases p a
    · exact Nat.le_refl _
    · exact Nat.le_trans ih (Nat.le_succ _)

/-- Exact real evaluation identity for `vkSsiEvalDerivHomInt`:
`vkSsiEvalDerivHomInt f lenU lenV un ud vn vd ou ov =
  u_d^{lenU - 1} * v_d^{lenV - 1} * (∂^{ou+ov} F / ∂u^{ou} ∂v^{ov})(u_n/u_d, v_n/v_d)`! -/
public theorem vkSsi_evalDerivHomInt_eq_real (f : VkAlgPoly2) (lenU lenV : Nat)
    (hlenV : f.length = lenV) (hlenU : ∀ row ∈ f, row.length = lenU)
    (un ud vn vd : Int) (hud : 0 < ud) (hvd : 0 < vd)
    (ou ov : Nat) (hou : ou ≤ 2) (hov : ov ≤ 2) :
    CReal.ofRat (vkSsiEvalDerivHomInt f lenU lenV un ud vn vd ou ov : Rat) =
      vkAlgRealPow (CReal.ofRat (ud : Rat)) (lenU - 1) *
      vkAlgRealPow (CReal.ofRat (vd : Rat)) (lenV - 1) *
      vkAlgEvalPoly2Real (vkSsiPoly2Partial f ou ov)
        (CReal.ofRat (un : Rat) / CReal.ofRat (ud : Rat))
        (CReal.ofRat (vn : Rat) / CReal.ofRat (vd : Rat)) := by
  have hPartLen : (vkSsiPoly2Partial f ou ov).length ≤ lenV - ov ∧
      ∀ row ∈ vkSsiPoly2Partial f ou ov, row.length ≤ lenU - ou := by
    have hDerivVLen : ∀ (g : VkAlgPoly2) (n : Nat),
        (vkSsiPoly2DerivVN n g).length ≤ g.length - n ∧
        (∀ r ∈ vkSsiPoly2DerivVN n g, ∃ r0 ∈ g, r.length = r0.length) := by
      intro g n; induction n generalizing g with
      | zero => exact ⟨by simp [vkSsiPoly2DerivVN], fun r hr => ⟨r, hr, rfl⟩⟩
      | succ k ih =>
        obtain ⟨hl, hr⟩ := ih g
        have hAuxL : ∀ (idx : Nat) (xs : VkAlgPoly2),
            (vkAlgPoly2DerivVAux idx xs).length = xs.length := by
          intro idx xs; induction xs generalizing idx with
          | nil => rfl | cons _ t ihx => simp [vkAlgPoly2DerivVAux, ihx]
        have hAuxR : ∀ (idx : Nat) (xs : VkAlgPoly2) (r : List Int),
            r ∈ vkAlgPoly2DerivVAux idx xs → ∃ r0 ∈ xs, r.length = r0.length := by
          intro idx xs; induction xs generalizing idx with
          | nil => intro _ hc; cases hc
          | cons a t ihx =>
            intro r hmem
            simp only [vkAlgPoly2DerivVAux, List.mem_cons] at hmem
            rcases hmem with rfl | ht
            · exact ⟨a, List.mem_cons_self .., by simp [vkAlgPoly1Scale]⟩
            · obtain ⟨r0, hr0, hlen⟩ := ihx (idx + 1) r ht
              exact ⟨r0, List.mem_cons_of_mem a hr0, hlen⟩
        cases hcur : vkSsiPoly2DerivVN k g with
        | nil =>
          simp only [vkSsiPoly2DerivVN, hcur, vkAlgPoly2DerivV, List.length_nil]
          exact ⟨Nat.zero_le _, fun _ hc => by cases hc⟩
        | cons a t =>
          simp only [vkSsiPoly2DerivVN, hcur, vkAlgPoly2DerivV, hAuxL]
          rw [hcur, List.length_cons] at hl
          refine ⟨by omega, fun r hmem => ?_⟩
          obtain ⟨r0, hr0, hlen0⟩ := hAuxR 1 t r hmem
          obtain ⟨r1, hr1, hlen1⟩ := hr r0 (by rw [hcur]; exact List.mem_cons_of_mem a hr0)
          exact ⟨r1, hr1, hlen0.trans hlen1⟩
    have hDerivULen : ∀ (g : VkAlgPoly2) (n M : Nat),
        (∀ r ∈ g, r.length ≤ M) →
        (vkSsiPoly2DerivUN n g).length = g.length ∧
        (∀ r ∈ vkSsiPoly2DerivUN n g, r.length ≤ M - n) := by
      intro g n; induction n with
      | zero => intro M hM; exact ⟨rfl, fun r hr => by simpa using hM r hr⟩
      | succ k ih =>
        intro M hM
        obtain ⟨hl, hr⟩ := ih M hM
        have hNormLen : ∀ l : List Int, (vkAlgPoly1Norm l).length ≤ l.length := by
          intro l; unfold vkAlgPoly1Norm
          calc (l.reverse.dropWhile (· == 0)).reverse.length
              = (l.reverse.dropWhile (· == 0)).length := List.length_reverse
            _ ≤ l.reverse.length := vkSsi_dropWhile_len_le _ l.reverse
            _ = l.length := List.length_reverse
        have hAuxLen : ∀ (idx : Nat) (xs : List Int),
            (vkAlgPoly1DerivAux idx xs).length = xs.length := by
          intro idx xs; induction xs generalizing idx with
          | nil => rfl | cons _ t ihx => simp [vkAlgPoly1DerivAux, ihx]
        refine ⟨by simp [vkSsiPoly2DerivUN, vkAlgPoly2DerivU, hl], fun r hmem => ?_⟩
        simp only [vkSsiPoly2DerivUN, vkAlgPoly2DerivU, List.mem_map] at hmem
        obtain ⟨r0, hr0, rfl⟩ := hmem
        have hle0 := hr r0 hr0
        cases r0 with
        | nil => simp [vkAlgPoly1Deriv]
        | cons _ t =>
          unfold vkAlgPoly1Deriv; dsimp only
          have h1 := hNormLen (vkAlgPoly1DerivAux 1 t)
          rw [hAuxLen] at h1
          simp only [List.length_cons] at hle0
          omega
    obtain ⟨hvl, hvr⟩ := hDerivVLen f ov
    obtain ⟨hul, hur⟩ := hDerivULen (vkSsiPoly2DerivVN ov f) ou lenU
      (fun r hr => let ⟨r0, hr0, hlen⟩ := hvr r hr; by rw [hlen, hlenU r0 hr0]; exact Nat.le_refl _)
    refine ⟨?_, hur⟩
    unfold vkSsiPoly2Partial; rw [hul, ← hlenV]; exact hvl
  unfold vkSsiEvalDerivHomInt
  by_cases hEarly : lenU ≤ ou ∨ lenV ≤ ov
  · simp only [hEarly, ↓reduceIte]
    have hZero : vkAlgEvalPoly2Real (vkSsiPoly2Partial f ou ov)
        (CReal.ofRat (un : Rat) / CReal.ofRat (ud : Rat))
        (CReal.ofRat (vn : Rat) / CReal.ofRat (vd : Rat)) = (0 : CReal) := by
      rw [vkSsi_evalPoly2Real_eq_gridSum _ hPartLen.1 hPartLen.2]
      rcases hEarly with hu | hv
      · have h0 : lenU - ou = 0 := by omega
        rw [h0]
        have hz : ∀ j, j < lenV - ov →
            (vkSsiSumReal 0 fun i =>
              CReal.ofRat (vkSsiPoly2Coeff (vkSsiPoly2Partial f ou ov) j i : Rat) *
              vkAlgRealPow (CReal.ofRat (un : Rat) / CReal.ofRat (ud : Rat)) i) *
            vkAlgRealPow (CReal.ofRat (vn : Rat) / CReal.ofRat (vd : Rat)) j = (0 : CReal) := by
          intro j _; simp [vkSsiSumReal, CReal.zero_mul]
        rw [vkSsiSumReal_congr hz, vkSsiSumReal_zero]
      · have h0 : lenV - ov = 0 := by omega
        rw [h0]; rfl
    rw [hZero, CReal.mul_zero]; exact vkSsi_ofRat_zero
  · simp only [hEarly, ↓reduceIte]
    have huLt : ou < lenU := by omega
    have hvLt : ov < lenV := by omega
    have hudNe : CReal.ofRat (ud : Rat) ≠ (0 : CReal) := vkAlg_ofInt_ne_zero (by omega)
    have hvdNe : CReal.ofRat (vd : Rat) ≠ (0 : CReal) := vkAlg_ofInt_ne_zero (by omega)
    rw [vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkSsi_realPow_ofInt, vkSsi_realPow_ofInt]
    rw [(vkSsi_evalDerivHomOuter_real f lenU lenV un ud vn vd ou ov (lenV - ov)
      (by omega)).2]
    rw [vkSsi_evalPoly2Real_eq_gridSum _ hPartLen.1 hPartLen.2]
    rw [← vkSsiSumReal_mul_left, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right]
    apply vkSsiSumReal_congr; intro t ht
    rw [show lenV - (lenV - ov) + t = t + ov by omega]
    rw [(vkSsi_evalDerivHomRow_real f lenU un ud ou ov (t + ov) (lenU - ou) (by omega)).2]
    rw [← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right,
      ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_right, ← vkSsiSumReal_mul_left]
    apply vkSsiSumReal_congr; intro s hs
    rw [show lenU - (lenU - ou) + s = s + ou by omega, vkSsi_poly2Partial_coeff f hou hov t s]
    have hPowU : vkAlgRealPow (CReal.ofRat (ud : Rat)) (lenU - 1) =
        vkAlgRealPow (CReal.ofRat (ud : Rat)) s *
        (vkAlgRealPow (CReal.ofRat (ud : Rat)) (lenU - ou - 1 - s) *
         vkAlgRealPow (CReal.ofRat (ud : Rat)) ou) := by
      rw [← vkSsi_realPow_add, ← vkSsi_realPow_add]; congr 1; omega
    have hPowV : vkAlgRealPow (CReal.ofRat (vd : Rat)) (lenV - 1) =
        vkAlgRealPow (CReal.ofRat (vd : Rat)) t *
        (vkAlgRealPow (CReal.ofRat (vd : Rat)) (lenV - ov - 1 - t) *
         vkAlgRealPow (CReal.ofRat (vd : Rat)) ov) := by
      rw [← vkSsi_realPow_add, ← vkSsi_realPow_add]; congr 1; omega
    have hDivU := vkSsi_realPow_div (CReal.ofRat (un : Rat)) (CReal.ofRat (ud : Rat)) hudNe s
    have hDivV := vkSsi_realPow_div (CReal.ofRat (vn : Rat)) (CReal.ofRat (vd : Rat)) hvdNe t
    rw [hPowU, hPowV]
    grind

private theorem vkSsi_gcd_div_gcd (a b : Nat) (h : 0 < Nat.gcd a b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  let d := Nat.gcd (a / g) (b / g)
  have hd1 : d * g ∣ a := by
    have h1 : d ∣ a / g := Nat.gcd_dvd_left _ _
    rcases h1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc a = (a / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
      _ = d * k * g := by rw [hk]
      _ = d * g * k := by rw [Nat.mul_assoc, Nat.mul_comm k g, ← Nat.mul_assoc]
  have hd2 : d * g ∣ b := by
    have h1 : d ∣ b / g := Nat.gcd_dvd_right _ _
    rcases h1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc b = (b / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
      _ = d * k * g := by rw [hk]
      _ = d * g * k := by rw [Nat.mul_assoc, Nat.mul_comm k g, ← Nat.mul_assoc]
  have hdg : d * g ∣ g := Nat.dvd_gcd hd1 hd2
  have hle : d * g ≤ g := Nat.le_of_dvd h hdg
  have hdPos : 0 < d := by
    by_cases ha : a / g = 0
    · have hb : b / g ≠ 0 := by
        intro hb0
        have ha0 : a = 0 := by rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left a b), ha, Nat.zero_mul]
        have hb0' : b = 0 := by rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right a b), hb0, Nat.zero_mul]
        have hg0 : g = 0 := by simp [g, ha0, hb0']
        omega
      exact Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
    · exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  have hdLe1 : d ≤ 1 := Classical.byContradiction fun hgt => by
    have : 2 * g ≤ d * g := Nat.mul_le_mul_right g (by omega)
    omega
  change d = 1; omega

/-- Exact tangent-orthogonality and coprimality theorem for `vkSsiEvalPoly2JetRef`:
`Fu * tanX + Fv * tanY = 0` unconditionally, and when `Fv ≠ 0`, `tanX ≥ 1` and
`gcd(|tanX|, |tanY|) = 1`! -/
public theorem vkSsi_jetRef_tangent_orthog (f : VkAlgPoly2) (lenU lenV : Nat)
    (pt : VkSsiPt2RatModel) :
    let un := pt.uNum; let ud : Int := (pt.uDen : Int)
    let vn := pt.vNum; let vd : Int := (pt.vDen : Int)
    let fu := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 1 0
    let fv := vkSsiEvalDerivHomInt f lenU lenV un ud vn vd 0 1
    let jet := vkSsiEvalPoly2JetRef f lenU lenV pt
    fu * jet.tanX + fv * jet.tanY = 0 ∧
    (fv ≠ 0 → 1 ≤ jet.tanX ∧ Nat.gcd jet.tanX.natAbs jet.tanY.natAbs = 1) := by
  dsimp only [vkSsiEvalPoly2JetRef]
  generalize vkSsiEvalDerivHomInt f lenU lenV
    pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int) 1 0 = fu
  generalize vkSsiEvalDerivHomInt f lenU lenV
    pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int) 0 1 = fv
  by_cases hfv : fv = 0
  · simp [hfv]
  · simp only [hfv, ↓reduceIte]
    have hfvPos : 0 < fv.natAbs := Int.natAbs_pos.mpr hfv
    let g := Nat.gcd fv.natAbs fu.natAbs
    have hgPos : 0 < g := Nat.gcd_pos_of_pos_left fu.natAbs hfvPos
    have hgdX : g ∣ fv.natAbs := Nat.gcd_dvd_left _ _
    have hgdY : g ∣ fu.natAbs := Nat.gcd_dvd_right _ _
    have hgx : (fv.natAbs / g) * g = fv.natAbs := Nat.div_mul_cancel hgdX
    have hgy : (fu.natAbs / g) * g = fu.natAbs := Nat.div_mul_cancel hgdY
    have htxPos : 1 ≤ fv.natAbs / g :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hgx; omega
    have hMag : fu.natAbs * (fv.natAbs / g) = fv.natAbs * (fu.natAbs / g) := by
      have h1 : fu.natAbs * (fv.natAbs / g) * g = fv.natAbs * (fu.natAbs / g) * g := by
        calc fu.natAbs * (fv.natAbs / g) * g
            = fu.natAbs * ((fv.natAbs / g) * g) := Nat.mul_assoc ..
          _ = fu.natAbs * fv.natAbs := by rw [hgx]
          _ = fv.natAbs * fu.natAbs := Nat.mul_comm ..
          _ = fv.natAbs * ((fu.natAbs / g) * g) := by rw [hgy]
          _ = fv.natAbs * (fu.natAbs / g) * g := (Nat.mul_assoc ..).symm
      exact Nat.eq_of_mul_eq_mul_right hgPos h1
    have hGcd1 : Nat.gcd (fv.natAbs / g) (fu.natAbs / g) = 1 :=
      vkSsi_gcd_div_gcd fv.natAbs fu.natAbs hgPos
    have hIntEq : ∀ z : Int, z = vkAlgIntSign z * (z.natAbs : Int) := by
      intro z; unfold vkAlgIntSign; split <;> (try split) <;> omega
    constructor
    · have hfuE := hIntEq fu
      have hfvE := hIntEq fv
      have hMagI : (fu.natAbs : Int) * ((fv.natAbs / g : Nat) : Int) =
          (fv.natAbs : Int) * ((fu.natAbs / g : Nat) : Int) := by exact_mod_cast hMag
      have hSq : vkAlgIntSign fv * vkAlgIntSign fv = 1 := by
        unfold vkAlgIntSign; split <;> (try split) <;> omega
      unfold vkSsiMonoSign
      have hL1 : fu * ((fv.natAbs / g : Nat) : Int) =
          vkAlgIntSign fu * ((fu.natAbs : Int) * ((fv.natAbs / g : Nat) : Int)) := by
        calc fu * ((fv.natAbs / g : Nat) : Int)
            = (vkAlgIntSign fu * (fu.natAbs : Int)) * ((fv.natAbs / g : Nat) : Int) := by
              rw [← hfuE]
          _ = vkAlgIntSign fu * ((fu.natAbs : Int) * ((fv.natAbs / g : Nat) : Int)) :=
              Int.mul_assoc ..
      have hL2 : fv * (-(vkAlgIntSign fu * vkAlgIntSign fv) * ((fu.natAbs / g : Nat) : Int)) =
          -(vkAlgIntSign fu * (vkAlgIntSign fv * vkAlgIntSign fv) *
            ((fv.natAbs : Int) * ((fu.natAbs / g : Nat) : Int))) := by
        have hf' : fv = vkAlgIntSign fv * (fv.natAbs : Int) := hfvE
        calc fv * (-(vkAlgIntSign fu * vkAlgIntSign fv) * ((fu.natAbs / g : Nat) : Int))
            = (vkAlgIntSign fv * (fv.natAbs : Int)) *
                (-(vkAlgIntSign fu * vkAlgIntSign fv) * ((fu.natAbs / g : Nat) : Int)) := by
              rw [← hf']
          _ = -(vkAlgIntSign fu * (vkAlgIntSign fv * vkAlgIntSign fv) *
                ((fv.natAbs : Int) * ((fu.natAbs / g : Nat) : Int))) := by grind
      change fu * ((fv.natAbs / g : Nat) : Int) +
          fv * (-(vkAlgIntSign fu * vkAlgIntSign fv) * ((fu.natAbs / g : Nat) : Int)) = 0
      rw [hL1, hL2, hSq, hMagI]; grind
    · intro _
      refine ⟨Int.ofNat_le.mpr htxPos, ?_⟩
      by_cases hfu : fu = 0
      · simp [hfu, vkSsiMonoSign, vkAlgIntSign, Nat.div_self hfvPos]
      · have hMonoAbs : (vkSsiMonoSign fu fv).natAbs = 1 := by
          unfold vkSsiMonoSign vkAlgIntSign
          by_cases huN : fu < 0 <;> by_cases hvN : fv < 0 <;> simp [huN, hvN]
          · have hvP : 0 < fv := by omega
            simp [hvP]
          · have huP : 0 < fu := by omega
            simp [huP]
          · have huP : 0 < fu := by omega
            have hvP : 0 < fv := by omega
            simp [huP, hvP]
        change Nat.gcd ((fv.natAbs / g : Nat) : Int).natAbs
          (vkSsiMonoSign fu fv * ((fu.natAbs / g : Nat) : Int)).natAbs = 1
        rw [Int.natAbs_natCast, Int.natAbs_mul, hMonoAbs, Nat.one_mul, Int.natAbs_natCast]
        exact hGcd1

/-! ### 5c. Union-Find Forest & DCEL Ray-Climb Theorems -/

public theorem vkSsiUfFindAux_lt {parent : List Nat} {nv : Nat} :
    ∀ fuel cur, cur < nv → vkSsiUfFindAux parent nv fuel cur < nv
  | 0, _, h => h
  | fuel + 1, cur, h => by
    unfold vkSsiUfFindAux; dsimp only
    split
    · exact h
    · rename_i hne
      exact vkSsiUfFindAux_lt fuel _ (by omega)

public theorem vkSsiUfRoot_lt {parent : List Nat} {nv x : Nat} (hnv : 0 < nv) :
    vkSsiUfRoot parent nv x < nv := by
  unfold vkSsiUfRoot; split
  · exact hnv
  · exact vkSsiUfFindAux_lt nv x (by omega)

private theorem vkSsiUfFindAux_fix_of_forest {parent : List Nat} {nv : Nat}
    (hf : VkSsiUfForest parent nv) :
    ∀ fuel cur, cur < nv → cur ≤ fuel →
      let r := vkSsiUfFindAux parent nv fuel cur
      r < nv ∧ parent.getD r nv = r := by
  intro fuel; induction fuel with
  | zero =>
    intro cur hlt hle
    have h0 : cur = 0 := by omega
    subst h0
    have hp := hf.2 0 hlt
    exact ⟨hlt, by unfold vkSsiUfFindAux; omega⟩
  | succ k ih =>
    intro cur hlt hle
    unfold vkSsiUfFindAux; dsimp only
    have hp := hf.2 cur hlt
    by_cases heq : parent.getD cur nv = cur
    · split
      · exact ⟨hlt, heq⟩
      · rename_i hnc; exact absurd (Or.inl heq) hnc
    · have hltP : parent.getD cur nv < cur := by omega
      have hcond : ¬ (parent.getD cur nv = cur ∨ nv ≤ parent.getD cur nv) := by omega
      simp only [hcond, ↓reduceIte]
      exact ih (parent.getD cur nv) (by omega) (by omega)

public theorem vkSsiUfRoot_fix_of_forest {parent : List Nat} {nv x : Nat}
    (hf : VkSsiUfForest parent nv) (hx : x < nv) :
    let r := vkSsiUfRoot parent nv x
    r < nv ∧ parent.getD r nv = r ∧ vkSsiUfRoot parent nv r = r := by
  have hnot : ¬ nv ≤ x := by omega
  have h1 := vkSsiUfFindAux_fix_of_forest hf nv x hx (by omega)
  dsimp only [vkSsiUfRoot]
  simp only [hnot, ↓reduceIte]
  refine ⟨h1.1, h1.2, ?_⟩
  have hnot2 : ¬ nv ≤ vkSsiUfFindAux parent nv nv x := by omega
  simp only [hnot2, ↓reduceIte]
  cases nv with
  | zero => omega
  | succ m =>
    rw [vkSsiUfFindAux]; dsimp only
    split
    · rfl
    · rename_i hnc; exact absurd (Or.inl h1.2) hnc

public theorem vkSsiUfForest_link {parent : List Nat} {nv r1 r2 : Nat}
    (hf : VkSsiUfForest parent nv) (_hr1 : r1 < nv) (hr2 : r2 < nv) (hlt : r1 < r2) :
    VkSsiUfForest (parent.set r2 r1) nv := by
  refine ⟨by simp [hf.1], fun i hi => ?_⟩
  by_cases hir : i = r2
  · subst hir
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; have := hf.1; omega),
      Option.getD_some, List.getElem_set_self]; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; have := hf.1; omega),
      Option.getD_some, List.getElem_set_ne (Ne.symm hir)]
    have h0 := hf.2 i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := hf.1; omega),
      Option.getD_some] at h0

public theorem vkSsiRatLtB_iff (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) :
    vkSsiRatLtB n1 d1 n2 d2 = true ↔ vkSsiRatLt n1 d1 n2 d2 := by
  unfold vkSsiRatLtB vkSsiRatLt; simp

public theorem vkSsiRightAngleLtB_iff (tx1 ty1 k1 tx2 ty2 k2 : Int) :
    vkSsiRightAngleLtB tx1 ty1 k1 tx2 ty2 k2 = true ↔
      vkSsiRightAngleLt tx1 ty1 k1 tx2 ty2 k2 := by
  unfold vkSsiRightAngleLtB vkSsiRightAngleLt; simp

private theorem vkSsiRayClimbStep_sound (arcs : List VkSsiArcModel)
    (cycles : List Dcel2DCycleModel) (heCyc : List Nat) (slab minA : Nat) :
    ∀ fuel curA fid,
      vkSsiRayClimbStep arcs cycles heCyc slab minA fuel curA = some fid →
      fid = 0 ∨ ∃ (cUp : Nat) (hUp : cUp < cycles.length),
        (cycles[cUp]'hUp).orient = 1 ∧ (cycles[cUp]'hUp).faceId = fid := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; simp [vkSsiRayClimbStep] at h
  | succ k ih =>
    intro curA fid h
    unfold vkSsiRayClimbStep at h
    cases hna : vkSsiRayNextAboveAux arcs slab curA minA arcs.length with
    | none => rw [hna] at h; simp at h
    | some opt =>
      rw [hna] at h
      cases opt with
      | none => simp at h; exact Or.inl h.symm
      | some bestA =>
        dsimp only at h
        split at h
        · rename_i hUp
          split at h
          · rename_i hori
            simp only [Option.some.injEq] at h
            exact Or.inr ⟨_, hUp, hori, h⟩
          · exact ih _ fid h
        · simp at h

/-- Exact soundness of `vkSsiRayClimbCwRef`: whenever it returns `some fid`, either `fid = 0`
(unbounded outer face) or `fid = cycles[cUp].faceId` for an enclosing CCW cycle `cUp` with
`cycles[cUp].orient = 1`! -/
public theorem vkSsiRayClimbCwRef_sound (arcs : List VkSsiArcModel) (c : Nat)
    (cycles : List Dcel2DCycleModel) (heCyc : List Nat) (fid : Nat)
    (h : vkSsiRayClimbCwRef arcs c cycles heCyc = some fid) :
    fid = 0 ∨ ∃ (cUp : Nat) (hUp : cUp < cycles.length),
      (cycles[cUp]'hUp).orient = 1 ∧ (cycles[cUp]'hUp).faceId = fid := by
  unfold vkSsiRayClimbCwRef at h
  cases hs : vkSsiRayFindSeedAux arcs heCyc c arcs.length with
  | none => rw [hs] at h; simp at h
  | some seedA =>
    rw [hs] at h; dsimp only at h
    exact vkSsiRayClimbStep_sound arcs cycles heCyc _ _ arcs.length _ fid h

#assert_std3 vkSsiSumReal
#assert_std3 vkSsiSumReal_congr
#assert_std3 vkSsiSumReal_zero
#assert_std3 vkSsiSumReal_add
#assert_std3 vkSsiSumReal_mul_left
#assert_std3 vkSsiSumReal_mul_right
#assert_std3 vkSsiSumReal_succ_shift
#assert_std3 vkSsiSumReal_extend_zero
#assert_std3 vkSsiSumReal_swap
#assert_std3 vkSsi_realPow_add
#assert_std3 vkSsi_realPow_ofInt
#assert_std3 vkSsi_evalPoly1Real_eq_sum
#assert_std3 vkSsi_evalPoly2Real_eq_doubleSum
#assert_std3 vkSsi_evalPoly2Real_eq_gridSum
#assert_std3 vkSsi_evalPoly2Real_ext
#assert_std3 vkSsi_evalPoly2Real_add_scale
#assert_std3 vkSsiPoly2MulCoeff
#assert_std3 vkSsi_evalPoly2Real_mul
#assert_std3 vkSsi_evalImplicitOfHomReal_chart
#assert_std3 vkSsi_evalDerivHomInt_eq_real
#assert_std3 vkSsi_jetRef_tangent_orthog
#assert_std3 vkSsiUfFindAux_lt
#assert_std3 vkSsiUfRoot_lt
#assert_std3 vkSsiUfRoot_fix_of_forest
#assert_std3 vkSsiUfForest_link
#assert_std3 vkSsiRatLtB_iff
#assert_std3 vkSsiRightAngleLtB_iff
#assert_std3 vkSsiRayClimbCwRef_sound

#assert_std3 vkSsi_chart_den_pos
#assert_std3 vkSsi_localCoords_chartPt
#assert_std3 vkSsi_chart_on_surface
#assert_std3 vkSsi_project_eq_scaled_implicit
#assert_std3 vkSsi_implicit_curve_exact
#assert_std3 vkSsi_project_self_zero
#assert_std3 vkSsi_implicit_curve_exact_canonical_6
#assert_std3 vkSsi_disc_nonzero_no_folds
#assert_std3 vkSsi_res_du_nonzero_no_extrema
#assert_std3 vkSsi_monoSign_exact
#assert_std3 vkSsi_monotone_arcs_smooth_and_disjoint
#assert_std3 vkSsiAngleLt_iff_dcel2dAngleLt
#assert_std3 vkSsiAngleLt_irrefl
#assert_std3 vkSsiAngleLt_asymm
#assert_std3 vkSsiAngleLt_trans
#assert_std3 vkSsiRightAngleLt_irrefl
#assert_std3 vkSsiRightAngleLt_asymm
#assert_std3 vkSsiRightAngleLt_trans
#assert_std3 vkSsi_star_wiring_next_prev_bijection
#assert_std3 vkSsi_arrange_uv_dcel_all_ok
#assert_std3 VkSsiFiberAmbientOk
#assert_std3 vkSsi_vertical_ray_hole_nesting_exact

end LeanQbe.T.Examples.BRep.Proofs
