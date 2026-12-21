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
public def VkSsiFiberAmbientOk (fiber : List VkSsiFiberArcEntry) (topRankOfCyc : Nat → Nat)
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
