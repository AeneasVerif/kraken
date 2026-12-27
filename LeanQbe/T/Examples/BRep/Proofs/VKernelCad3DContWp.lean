/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Function `18` (`brep_vkcad3d_check_convex_containment`) WP Proof (100% Tier-1)
  (`BRep/Proofs/VKernelCad3DContWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local macro "ct_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))

/-! ## 1. `i64` Overflow & Combinatorial Helpers for Function `18` -/

private theorem ct_dot_frame_inI64 {x1 y1 z1 x2 y2 z2 : Int}
    (hx1 : vkabInFrame x1) (hy1 : vkabInFrame y1) (hz1 : vkabInFrame z1)
    (hx2 : vkabInFrame x2) (hy2 : vkabInFrame y2) (hz2 : vkabInFrame z2) :
    vkCad3dInI64 (x1 * x2 + y1 * y2 + z1 * z2) := by
  unfold vkabInFrame at *
  have := vkCad3d_surf_prod_bound (A := 1024) (B := 1024) hx1 hx2
  have := vkCad3d_surf_prod_bound (A := 1024) (B := 1024) hy1 hy2
  have := vkCad3d_surf_prod_bound (A := 1024) (B := 1024) hz1 hz2
  unfold vkCad3dInI64; omega

private theorem ct_scale2_inI64 {s : Nat} (hs : s ≤ vkabFrameScaleMax) :
    vkCad3dInI64 ((s : Int) * (s : Int)) := by
  unfold vkabFrameScaleMax at hs
  have := vkCad3d_surf_prod_bound (A := 1024) (B := 1024) (a := (s : Int)) (b := (s : Int))
    (by omega) (by omega)
  unfold vkCad3dInI64; omega

private theorem ct_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)

private theorem ct_abs_le_of_sq_le {x s : Int} (hs : 0 ≤ s) (h : x * x ≤ s * s) :
    -s ≤ x ∧ x ≤ s := by
  constructor
  · exact Classical.byContradiction fun hN => by
      have h1 : s < -x := by omega
      have h2 : s * s ≤ s * (-x) := Int.mul_le_mul_of_nonneg_left (by omega) hs
      have h3 : s * (-x) < (-x) * (-x) := Int.mul_lt_mul_of_pos_right h1 (by omega)
      rw [Int.neg_mul_neg] at h3; omega
  · exact Classical.byContradiction fun hN => by
      have h1 : s < x := by omega
      have h2 : s * s ≤ s * x := Int.mul_le_mul_of_nonneg_left (by omega) hs
      have h3 : s * x < x * x := Int.mul_lt_mul_of_pos_right h1 (by omega)
      omega

private theorem ct_cyl_end_bounds {b : VkCad3dPrimDescModel}
    (hbC : vkCad3dPrimCoordsBounded b)
    (_hwx : vkabInFrame b.wx) (_hwy : vkabInFrame b.wy) (_hwz : vkabInFrame b.wz)
    (hW2 : b.wx * b.wx + b.wy * b.wy + b.wz * b.wz = (b.frameScale : Int) * (b.frameScale : Int)) :
    let sb : Int := (b.frameScale : Int)
    (-(32768 * sb) ≤ sb * b.cx + b.z0 * b.wx ∧ sb * b.cx + b.z0 * b.wx ≤ 32768 * sb) ∧
    (-(32768 * sb) ≤ sb * b.cy + b.z0 * b.wy ∧ sb * b.cy + b.z0 * b.wy ≤ 32768 * sb) ∧
    (-(32768 * sb) ≤ sb * b.cz + b.z0 * b.wz ∧ sb * b.cz + b.z0 * b.wz ≤ 32768 * sb) ∧
    (-(32768 * sb) ≤ sb * b.cx + b.z1 * b.wx ∧ sb * b.cx + b.z1 * b.wx ≤ 32768 * sb) ∧
    (-(32768 * sb) ≤ sb * b.cy + b.z1 * b.wy ∧ sb * b.cy + b.z1 * b.wy ≤ 32768 * sb) ∧
    (-(32768 * sb) ≤ sb * b.cz + b.z1 * b.wz ∧ sb * b.cz + b.z1 * b.wz ≤ 32768 * sb) := by
  unfold vkCad3dPrimCoordsBounded vkCad3dInCoord vkCad3dCoordBound vkabFrameScaleMax at hbC
  have hS0 : (0 : Int) ≤ (b.frameScale : Int) := by omega
  have hWxLe := ct_abs_le_of_sq_le (x := b.wx) hS0
    (by have := ct_sq_nonneg b.wy; have := ct_sq_nonneg b.wz; omega)
  have hWyLe := ct_abs_le_of_sq_le (x := b.wy) hS0
    (by have := ct_sq_nonneg b.wx; have := ct_sq_nonneg b.wz; omega)
  have hWzLe := ct_abs_le_of_sq_le (x := b.wz) hS0
    (by have := ct_sq_nonneg b.wx; have := ct_sq_nonneg b.wy; omega)
  have hStep : ∀ c z w : Int, -16384 ≤ c ∧ c ≤ 16384 → -16384 ≤ z ∧ z ≤ 16384 →
      -(b.frameScale : Int) ≤ w ∧ w ≤ (b.frameScale : Int) →
      -(32768 * (b.frameScale : Int)) ≤ (b.frameScale : Int) * c + z * w ∧
      (b.frameScale : Int) * c + z * w ≤ 32768 * (b.frameScale : Int) := fun c z w hc hz hw => by
    have h1 : -(16384 * (b.frameScale : Int)) ≤ (b.frameScale : Int) * c ∧
        (b.frameScale : Int) * c ≤ 16384 * (b.frameScale : Int) := by
      have hP := vkCad3d_surf_prod_bound (A := (b.frameScale : Int)) (B := 16384)
        (a := (b.frameScale : Int)) (b := c) (by omega) hc
      rw [Int.mul_comm (b.frameScale : Int) 16384] at hP; exact hP
    have h2 : -(16384 * (b.frameScale : Int)) ≤ z * w ∧
        z * w ≤ 16384 * (b.frameScale : Int) := by
      exact vkCad3d_surf_prod_bound (A := 16384) (B := (b.frameScale : Int)) hz hw
    omega
  exact ⟨hStep _ _ _ hbC.2.2.1 hbC.2.2.2.2.2.2.2.1 hWxLe,
    hStep _ _ _ hbC.2.2.2.1 hbC.2.2.2.2.2.2.2.1 hWyLe,
    hStep _ _ _ hbC.2.2.2.2.1 hbC.2.2.2.2.2.2.2.1 hWzLe,
    hStep _ _ _ hbC.2.2.1 hbC.2.2.2.2.2.2.2.2.1 hWxLe,
    hStep _ _ _ hbC.2.2.2.1 hbC.2.2.2.2.2.2.2.2.1 hWyLe,
    hStep _ _ _ hbC.2.2.2.2.1 hbC.2.2.2.2.2.2.2.2.1 hWzLe⟩

private theorem ct_bbox_cone_inI64 {b : VkCad3dPrimDescModel}
    (hbC : vkCad3dPrimCoordsBounded b)
    (hwx : vkabInFrame b.wx) (hwy : vkabInFrame b.wy) (hwz : vkabInFrame b.wz) :
    let sb : Int := (b.frameScale : Int)
    let rNum := if b.kind = vkCad3dPrimCone then b.r1 * max (Int.natAbs b.z0) (Int.natAbs b.z1)
                else b.r1
    let rDen := if b.kind = vkCad3dPrimCone then b.r2 else 1
    let lxmin := min (b.z0 * b.wx) (b.z1 * b.wx); let lxmax := max (b.z0 * b.wx) (b.z1 * b.wx)
    let lymin := min (b.z0 * b.wy) (b.z1 * b.wy); let lymax := max (b.z0 * b.wy) (b.z1 * b.wy)
    let lzmin := min (b.z0 * b.wz) (b.z1 * b.wz); let lzmax := max (b.z0 * b.wz) (b.z1 * b.wz)
    vkCad3dInI64 (b.z0 * b.wx) ∧ vkCad3dInI64 (b.z1 * b.wx) ∧
    vkCad3dInI64 (b.z0 * b.wy) ∧ vkCad3dInI64 (b.z1 * b.wy) ∧
    vkCad3dInI64 (b.z0 * b.wz) ∧ vkCad3dInI64 (b.z1 * b.wz) ∧
    vkCad3dInI64 (sb * rDen * (b.bminX - b.cx)) ∧ vkCad3dInI64 (rDen * lxmin - sb * rNum) ∧
    vkCad3dInI64 (sb * rDen * (b.bmaxX - b.cx)) ∧ vkCad3dInI64 (rDen * lxmax + sb * rNum) ∧
    vkCad3dInI64 (sb * rDen * (b.bminY - b.cy)) ∧ vkCad3dInI64 (rDen * lymin - sb * rNum) ∧
    vkCad3dInI64 (sb * rDen * (b.bmaxY - b.cy)) ∧ vkCad3dInI64 (rDen * lymax + sb * rNum) ∧
    vkCad3dInI64 (sb * rDen * (b.bminZ - b.cz)) ∧ vkCad3dInI64 (rDen * lzmin - sb * rNum) ∧
    vkCad3dInI64 (sb * rDen * (b.bmaxZ - b.cz)) ∧ vkCad3dInI64 (rDen * lzmax + sb * rNum) := by
  unfold vkCad3dPrimCoordsBounded vkCad3dInCoord vkCad3dCoordBound vkabFrameScaleMax at hbC
  unfold vkabInFrame at hwx hwy hwz
  have hZw : ∀ z w : Int, -16384 ≤ z ∧ z ≤ 16384 → -1024 ≤ w ∧ w ≤ 1024 →
      -16777216 ≤ z * w ∧ z * w ≤ 16777216 := fun z w hz hw =>
    vkCad3d_surf_prod_bound (A := 16384) (B := 1024) hz hw
  have hx0 := hZw _ _ hbC.2.2.2.2.2.2.2.1 hwx; have hx1 := hZw _ _ hbC.2.2.2.2.2.2.2.2.1 hwx
  have hy0 := hZw _ _ hbC.2.2.2.2.2.2.2.1 hwy; have hy1 := hZw _ _ hbC.2.2.2.2.2.2.2.2.1 hwy
  have hz0 := hZw _ _ hbC.2.2.2.2.2.2.2.1 hwz; have hz1 := hZw _ _ hbC.2.2.2.2.2.2.2.2.1 hwz
  let rNum := if b.kind = vkCad3dPrimCone then b.r1 * max (Int.natAbs b.z0) (Int.natAbs b.z1)
              else b.r1
  let rDen := if b.kind = vkCad3dPrimCone then b.r2 else 1
  have hRn : -268435456 ≤ rNum ∧ rNum ≤ 268435456 := by
    dsimp only [rNum]; split
    · have hzm : (0 : Int) ≤ (max b.z0.natAbs b.z1.natAbs : Int) ∧
          (max b.z0.natAbs b.z1.natAbs : Int) ≤ 16384 := by omega
      exact vkCad3d_surf_prod_bound (A := 16384) (B := 16384) hbC.2.2.2.2.2.1 (by omega)
    · omega
  have hRd : -16384 ≤ rDen ∧ rDen ≤ 16384 := by dsimp only [rDen]; split <;> omega
  have hSbRd : -16777216 ≤ (b.frameScale : Int) * rDen ∧ (b.frameScale : Int) * rDen ≤ 16777216 :=
    vkCad3d_surf_prod_bound (A := 1024) (B := 16384) (by omega) hRd
  have hSbRn : -274877906944 ≤ (b.frameScale : Int) * rNum ∧
      (b.frameScale : Int) * rNum ≤ 274877906944 :=
    vkCad3d_surf_prod_bound (A := 1024) (B := 268435456) (by omega) hRn
  have hL : ∀ d : Int, -32768 ≤ d ∧ d ≤ 32768 →
      vkCad3dInI64 ((b.frameScale : Int) * rDen * d) := fun d hd => by
    have := vkCad3d_surf_prod_bound (A := 16777216) (B := 32768) hSbRd hd
    unfold vkCad3dInI64; omega
  have hR : ∀ l : Int, -16777216 ≤ l ∧ l ≤ 16777216 →
      vkCad3dInI64 (rDen * l - (b.frameScale : Int) * rNum) ∧
      vkCad3dInI64 (rDen * l + (b.frameScale : Int) * rNum) := fun l hl => by
    have := vkCad3d_surf_prod_bound (A := 16384) (B := 16777216) hRd hl
    unfold vkCad3dInI64; exact ⟨by omega, by omega⟩
  have hRx0 := hR (min (b.z0 * b.wx) (b.z1 * b.wx)) (by omega)
  have hRx1 := hR (max (b.z0 * b.wx) (b.z1 * b.wx)) (by omega)
  have hRy0 := hR (min (b.z0 * b.wy) (b.z1 * b.wy)) (by omega)
  have hRy1 := hR (max (b.z0 * b.wy) (b.z1 * b.wy)) (by omega)
  have hRz0 := hR (min (b.z0 * b.wz) (b.z1 * b.wz)) (by omega)
  have hRz1 := hR (max (b.z0 * b.wz) (b.z1 * b.wz)) (by omega)
  exact ⟨by unfold vkCad3dInI64; omega, by unfold vkCad3dInI64; omega,
    by unfold vkCad3dInI64; omega, by unfold vkCad3dInI64; omega,
    by unfold vkCad3dInI64; omega, by unfold vkCad3dInI64; omega,
    hL _ (by omega), hRx0.1, hL _ (by omega), hRx1.2,
    hL _ (by omega), hRy0.1, hL _ (by omega), hRy1.2,
    hL _ (by omega), hRz0.1, hL _ (by omega), hRz1.2⟩

private theorem ct_all8_of_masks {a b : VkCad3dPrimDescModel} {eps : Int}
    (h : ∀ m : Nat, m < 8 →
      vkCad3dPtInConvexPrimBool a
        (if m % 2 = 1 then b.bmaxX else b.bminX)
        (if (m / 2) % 2 = 1 then b.bmaxY else b.bminY)
        (if (m / 4) % 2 = 1 then b.bmaxZ else b.bminZ) eps 1 = true) :
    vkCad3dAll8CornersIn a b eps := by
  intro ix iy iz
  cases ix <;> cases iy <;> cases iz
  · exact h 0 (by decide)
  · exact h 4 (by decide)
  · exact h 2 (by decide)
  · exact h 6 (by decide)
  · exact h 1 (by decide)
  · exact h 5 (by decide)
  · exact h 3 (by decide)
  · exact h 7 (by decide)

private theorem ct_mask_bit_ne0 (mask : BitVec 64) (hLt : mask.toNat < 8) :
    ((mask &&& 1#64) ≠ 0#64 ↔ mask.toNat % 2 = 1) ∧
    ((mask &&& 2#64) ≠ 0#64 ↔ (mask.toNat / 2) % 2 = 1) ∧
    ((mask &&& 4#64) ≠ 0#64 ↔ (mask.toNat / 4) % 2 = 1) := by
  have hEq : mask = BitVec.ofNat 64 mask.toNat :=
    BitVec.eq_of_toNat_eq (vkCad3d_bv64_ofNat_toNat mask.isLt).symm
  rcases (by omega : mask.toNat = 0 ∨ mask.toNat = 1 ∨ mask.toNat = 2 ∨ mask.toNat = 3 ∨
      mask.toNat = 4 ∨ mask.toNat = 5 ∨ mask.toNat = 6 ∨ mask.toNat = 7) with
    h | h | h | h | h | h | h | h <;> (rw [hEq, h]; decide)

private theorem ct_fail_not_contained {a b : VkCad3dPrimDescModel} {eps : Int}
    (h : VkCad3dConvexContained a b eps) :
    (0 ≤ eps ∧ eps ≤ vkCad3dCoordBound) ∧ vkCad3dPrimValidA a ∧ vkCad3dPrimCoordsBounded b ∧
    b.kind ≤ vkCad3dPrimTorus := ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem ct_all8_fail {a b : VkCad3dPrimDescModel} {eps : Int} {mask : Nat}
    (_hLt : mask < 8)
    (hBad : vkCad3dPtInConvexPrimBool a
      (if mask % 2 = 1 then b.bmaxX else b.bminX)
      (if (mask / 2) % 2 = 1 then b.bmaxY else b.bminY)
      (if (mask / 4) % 2 = 1 then b.bmaxZ else b.bminZ) eps 1 = false) :
    ¬ vkCad3dAll8CornersIn a b eps := fun hAll => by
  have hT := hAll (decide (mask % 2 = 1)) (decide ((mask / 2) % 2 = 1))
    (decide ((mask / 4) % 2 = 1))
  simp only [decide_eq_true_eq] at hT; rw [hBad] at hT; exact absurd hT (by decide)

/-! ## 2. Function `18a0`: `vkCad3d_check_prim_coords_wp` -/

/-- 18a0. Internal `brep_vkcad3d_check_prim_coords`: single-primitive scale & scalar coords. -/
public theorem vkCad3d_check_prim_coords_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dCheckPrimCoordsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_prim_coords.body xs m Q X := by
  dsimp only [brep_vkcad3d_check_prim_coords, vkCad3dCheckPrimCoordsSpec]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hPNe, p, hP, hQ⟩)
  · unfold Func.wp brep_vkcad3d_check_prim_coords_body
    c0_hfast_nogrp <;> first | exact hQ0 | exact absurd hc (by decide)
  · dsimp only at hPNe hP hQ
    let ok := vkCad3dPrimCoordsBounded p
    have hHold : VkCad3dHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ ok) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkCad3dHold (¬ ok → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
        (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    have hOk1 : VkCad3dHold (ok → Q (1#64, ()) m) :=
      ⟨fun hO => hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hO, fun _ => rfl⟩⟩
    rcases hP with ⟨_, hs64, hcxR, hcyR, hczR, _, _, _, _, _, _, _, _, _,
      hr1R, hr2R, hz0R, hz1R, hbmxR, hbmyR, hbmzR, hbMxR, hbMyR, hbMzR,
      _, ls, lcx, lcy, lcz, _, _, _, _, _, _, _, _, _,
      lr1, lr2, lz0, lz1, lbmx, lbmy, lbmz, lbMx, lbMy, lbMz⟩
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    have h1024 : (1024 : BitVec 64).toNat = 1024 := rfl
    have hsN := vkCad3d_bv64_ofNat_toNat hs64
    unfold Func.wp brep_vkcad3d_check_prim_coords_body
    c0_hfast_nogrp
    · exact absurd hc hPNe
    apply vkCad3d_wp_load64 ls; c0_hfast_nogrp
    · exact hF3.val fun h => by
        have := congrArg BitVec.toNat hc; rw [hsN, h0N] at this; have := h.1; omega
    apply vkCad3d_wp_load64 ls; c0_hfast_nogrp
    · exact hF3.val fun h => by
        have := h.2.1; unfold vkabFrameScaleMax at this
        rw [h1024, Nat.mod_eq_of_lt hs64] at hc; omega
    rename_i hsNe0
    have hs1 : 1 ≤ p.frameScale := by
      have hne : p.frameScale ≠ 0 := fun h0 => hsNe0 (by rw [h0]; rfl); omega
    have hsM : p.frameScale ≤ vkabFrameScaleMax := by
      unfold vkabFrameScaleMax; rw [h1024, Nat.mod_eq_of_lt hs64] at hc; omega
    apply vkCad3d_wp_load64 lcx; c0_hfast_nogrp
    · exact hF3.val fun h => vkCad3d_bv64_shift_fail hcxR (B := 16384) (by decide) hc h.2.2.1
    have hcxB := vkCad3d_bv64_shift_ok hcxR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lcy; c0_hfast_nogrp
    · exact hF3.val fun h => vkCad3d_bv64_shift_fail hcyR (B := 16384) (by decide) hc h.2.2.2.1
    have hcyB := vkCad3d_bv64_shift_ok hcyR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lcz; c0_hfast_nogrp
    · exact hF3.val fun h => vkCad3d_bv64_shift_fail hczR (B := 16384) (by decide) hc h.2.2.2.2.1
    have hczB := vkCad3d_bv64_shift_ok hczR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lr1; c0_hfast_nogrp
    · exact hF3.val fun h => vkCad3d_bv64_shift_fail hr1R (B := 16384) (by decide) hc h.2.2.2.2.2.1
    have hr1B := vkCad3d_bv64_shift_ok hr1R (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lr2; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hr2R (B := 16384) (by decide) hc h.2.2.2.2.2.2.1
    have hr2B := vkCad3d_bv64_shift_ok hr2R (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lz0; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hz0R (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.1
    have hz0B := vkCad3d_bv64_shift_ok hz0R (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lz1; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hz1R (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.1
    have hz1B := vkCad3d_bv64_shift_ok hz1R (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lbmx; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hbmxR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.1
    have hbmxB := vkCad3d_bv64_shift_ok hbmxR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lbMx; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hbMxR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.1
    have hbMxB := vkCad3d_bv64_shift_ok hbMxR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lbmy; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hbmyR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.1
    have hbmyB := vkCad3d_bv64_shift_ok hbmyR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lbMy; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hbMyR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbMyB := vkCad3d_bv64_shift_ok hbMyR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lbmz; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hbmzR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbmzB := vkCad3d_bv64_shift_ok hbmzR (B := 16384) (by decide) hc
    apply vkCad3d_wp_load64 lbMz; c0_hfast_nogrp
    · exact hF3.val fun h =>
        vkCad3d_bv64_shift_fail hbMzR (B := 16384) (by decide) hc h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hbMzB := vkCad3d_bv64_shift_ok hbMzR (B := 16384) (by decide) hc
    exact hOk1.val ⟨hs1, hsM, hcxB, hcyB, hczB, hr1B, hr2B, hz0B, hz1B,
      hbmxB, hbMxB, hbmyB, hbMyB, hbmzB, hbMzB⟩

#assert_std3 vkCad3d_check_prim_coords_wp

/-! ## 2b. Function `18a`: `vkCad3d_check_prim_bounds_wp` -/

/-- 18a. Internal `brep_vkcad3d_check_prim_bounds`: primitive bounds & ortho-frame validator. -/
public theorem vkCad3d_check_prim_bounds_wp (Γ : Env)
    (hCoords : Γ.Has "brep_vkcad3d_check_prim_coords" vkCad3dCheckPrimCoordsSpec) :
    ∀ xs m Q X, vkCad3dCheckPrimBoundsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_prim_bounds.body xs m Q X := by
  dsimp only [brep_vkcad3d_check_prim_bounds, vkCad3dCheckPrimBoundsSpec]
  rintro ⟨aPtr, bPtr, epsBv, ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | ⟨hANe, hBNe, a, b, hA, hB, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_check_prim_bounds_body
    rcases hNull with rfl | rfl <;>
      (c0_hfast_nogrp <;> first | exact hQ0 | exact absurd rfl hc | simp_all)
  · dsimp only at hANe hBNe hA hB hQ
    let ok := 0 ≤ epsBv.toInt ∧ epsBv.toInt ≤ vkCad3dCoordBound ∧
      vkCad3dPrimValidA a ∧ vkCad3dPrimCoordsBounded b ∧ b.kind ≤ vkCad3dPrimTorus
    have hHold : VkCad3dHold (∀ rc : BitVec 64, (rc = 1#64 ∨ rc = 3#64) →
        (rc = 1#64 ↔ ok) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF3 : VkCad3dHold (¬ ok → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
        (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    have hOk1 : VkCad3dHold (ok → Q (1#64, ()) m) :=
      ⟨fun hO => hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hO, fun _ => rfl⟩⟩
    have hAro : VkCad3dPrimDescRoAt aPtr a m := hA
    have hBro : VkCad3dPrimDescRoAt bPtr b m := hB
    rcases hA with ⟨hka64, hsa64, _, _, _, hauxR, hauyR, hauzR, havxR, havyR, havzR,
      hawxR, hawyR, hawzR, har1R, _, haz0R, haz1R, habmxR, habmyR, habmzR, habMxR, habMyR,
      habMzR, lka, lsa, _, _, _, laux, lauy, lauz, lavx, lavy, lavz, lawx, lawy, lawz,
      lar1, _, laz0, laz1, labmx, labmy, labmz, labMx, labMy, labMz⟩
    rcases hB with ⟨hkb64, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      lkb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
    have h16kR : vkCad3dInI64 16384 := ⟨by decide, by decide⟩
    have hEpsR : vkCad3dInI64 epsBv.toInt := by
      have := epsBv.le_toInt; have := epsBv.toInt_lt; unfold vkCad3dInI64; omega
    have hEpsEq : BitVec.ofInt 64 epsBv.toInt = epsBv := @BitVec.ofInt_toInt 64 epsBv
    have hkaN := vkCad3d_bv64_ofNat_toNat hka64; have hkbN := vkCad3d_bv64_ofNat_toNat hkb64
    have h4N : (4 : BitVec 64).toNat = 4 := rfl
    have hKeA : ∀ k : Nat, k < 2 ^ 64 → (BitVec.ofNat 64 a.kind = BitVec.ofNat 64 k ↔ a.kind = k) :=
      fun k hk => ⟨fun h => by have := congrArg BitVec.toNat h
                               rw [hkaN, vkCad3d_bv64_ofNat_toNat hk] at this; exact this,
                   fun h => by rw [h]⟩
    unfold Func.wp brep_vkcad3d_check_prim_bounds_body
    c0_hfast_nogrp
    · exact absurd hc hANe
    · exact absurd hc hBNe
    · rw [← hEpsEq] at hc
      exact hF3.val fun h => by have := (vkCad3d_bv64_slt_iff hEpsR h0R).mp hc; have := h.1; omega
    · rw [← hEpsEq] at hc
      exact hF3.val fun h => by
        have := (vkCad3d_bv64_slt_iff h16kR hEpsR).mp hc; have := h.2.1
        unfold vkCad3dCoordBound at this; omega
    rename_i _ _ hEpsGe0
    have hEps0 : 0 ≤ epsBv.toInt := by
      rw [← hEpsEq] at hEpsGe0; have := vkCad3d_bv64_slt_false hEpsR h0R hEpsGe0; omega
    have hEpsM : epsBv.toInt ≤ vkCad3dCoordBound := by
      rw [← hEpsEq] at hc; have := vkCad3d_bv64_slt_false h16kR hEpsR hc
      unfold vkCad3dCoordBound; omega
    apply vkCad3d_wp_load64 lka
    apply vkCad3d_wp_load64 lkb; c0_hfast_nogrp
    -- Join after `ka != 0 && ka != 1 && ka != 3`
    apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
      (a.kind = vkCad3dPrimBox ∨ a.kind = vkCad3dPrimCylinder ∨ a.kind = vkCad3dPrimSphere))
    · rintro _Jka ⟨⟩ _ ⟨rfl, hKaValid⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      · exact hF3.val fun h => by
          have := h.2.2.2.2; unfold vkCad3dPrimTorus at this
          rw [h4N, Nat.mod_eq_of_lt hkb64] at hc; omega
      have hKbLe : b.kind ≤ vkCad3dPrimTorus := by
        unfold vkCad3dPrimTorus; rw [h4N, Nat.mod_eq_of_lt hkb64] at hc; omega
      apply wp_call_of_spec; apply hCoords
      dsimp only [vals, Arg.val, vkCad3dCheckPrimCoordsSpec]
      refine Or.inr ⟨hANe, a, hAro, fun rca _ hIffA => ?_⟩
      c0_hfast_nogrp
      · exact hF3.val fun h => hc (hIffA.mpr h.2.2.1.1)
      have haCb : vkCad3dPrimCoordsBounded a := hIffA.mp hc
      have hsaM : a.frameScale ≤ vkabFrameScaleMax := haCb.2.1
      apply wp_call_of_spec; apply hCoords
      dsimp only [vals, Arg.val, vkCad3dCheckPrimCoordsSpec]
      refine Or.inr ⟨hBNe, b, hBro, fun rcb _ hIffB => ?_⟩
      c0_hfast_nogrp
      · exact hF3.val fun h => hc (hIffB.mpr h.2.2.2.1)
      have hbCb : vkCad3dPrimCoordsBounded b := hIffB.mp hc
      -- Per-`ka` validity checks (`BOX`, `SPHERE`, `CYLINDER`)
      apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
        (a.kind = vkCad3dPrimBox → a.bminX < a.bmaxX ∧ a.bminY < a.bmaxY ∧ a.bminZ < a.bmaxZ))
      · rintro _Jabx ⟨⟩ _ ⟨rfl, haBoxOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
          (a.kind = vkCad3dPrimSphere → 0 < a.r1))
        · rintro _Jasp ⟨⟩ _ ⟨rfl, haSphOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
            (a.kind = vkCad3dPrimCylinder → 0 < a.r1 ∧ a.z0 < a.z1 ∧ vkCad3dPrimFrameOrtho a))
          · rintro _Jacyl ⟨⟩ _ ⟨rfl, haCylOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            have haVal : vkCad3dPrimValidA a := ⟨haCb, by
              rcases hKaValid with h | h | h
              · exact Or.inl ⟨h, haBoxOk h⟩
              · exact Or.inr (Or.inr ⟨h, haCylOk h⟩)
              · exact Or.inr (Or.inl ⟨h, haSphOk h⟩)⟩
            exact hOk1.val ⟨hEps0, hEpsM, haVal, hbCb, hKbLe⟩
          · -- `ka == CYLINDER` validation
            intro _Jacyl hJacyl; c0_hfast_nogrp
            · have hka1 : a.kind = vkCad3dPrimCylinder := (hKeA 1 (by decide)).mp hc
              have hCylA : ok → 0 < a.r1 ∧ a.z0 < a.z1 ∧ vkCad3dPrimFrameOrtho a := fun h => by
                rcases h.2.2.1.2 with h1 | h1 | h1
                · rw [hka1] at h1; exact absurd h1.1 (by decide)
                · rw [hka1] at h1; exact absurd h1.1 (by decide)
                · exact h1.2
              have hSaBv : BitVec.ofNat 64 a.frameScale =
                  BitVec.ofInt 64 (a.frameScale : Int) := rfl
              have hSa2R := ct_scale2_inI64 hsaM
              ct_l64 lsa; ct_l64 lar1
              · have hLe0 := (vkCad3d_bv64_sle_iff har1R h0R).mp hc
                exact hF3.val fun h => by have := (hCylA h).1; omega
              ct_l64 laz0; ct_l64 laz1
              · have hGe := (vkCad3d_bv64_sle_iff haz1R haz0R).mp hc
                exact hF3.val fun h => by have := (hCylA h).2.1; omega
              rename_i hR1Pos0
              have hR1Pos : 0 < a.r1 := by
                have := mt (vkCad3d_bv64_sle_iff har1R h0R).mpr
                  (fun h => Bool.noConfusion (h.symm.trans hR1Pos0)); omega
              have hZlt : a.z0 < a.z1 := by
                have := mt (vkCad3d_bv64_sle_iff haz1R haz0R).mpr
                  (fun h => Bool.noConfusion (h.symm.trans hc)); omega
              ct_l64 laux
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail hauxR (B := 1024) (by decide) hc (hCylA h).2.2.1
              have huxB : vkabInFrame a.ux := vkCad3d_bv64_shift_ok hauxR (B := 1024) (by decide) hc
              ct_l64 lauy
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail hauyR (B := 1024) (by decide) hc (hCylA h).2.2.2.1
              have huyB : vkabInFrame a.uy := vkCad3d_bv64_shift_ok hauyR (B := 1024) (by decide) hc
              ct_l64 lauz
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail hauzR (B := 1024) (by decide) hc (hCylA h).2.2.2.2.1
              have huzB : vkabInFrame a.uz := vkCad3d_bv64_shift_ok hauzR (B := 1024) (by decide) hc
              ct_l64 lavx
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail havxR (B := 1024) (by decide) hc (hCylA h).2.2.2.2.2.1
              have hvxB : vkabInFrame a.vx := vkCad3d_bv64_shift_ok havxR (B := 1024) (by decide) hc
              ct_l64 lavy
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail havyR (B := 1024) (by decide) hc (hCylA h).2.2.2.2.2.2.1
              have hvyB : vkabInFrame a.vy := vkCad3d_bv64_shift_ok havyR (B := 1024) (by decide) hc
              ct_l64 lavz
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail havzR (B := 1024) (by decide) hc (hCylA h).2.2.2.2.2.2.2.1
              have hvzB : vkabInFrame a.vz := vkCad3d_bv64_shift_ok havzR (B := 1024) (by decide) hc
              ct_l64 lawx
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail hawxR (B := 1024) (by decide) hc
                    (hCylA h).2.2.2.2.2.2.2.2.1
              have hwxB : vkabInFrame a.wx := vkCad3d_bv64_shift_ok hawxR (B := 1024) (by decide) hc
              ct_l64 lawy
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail hawyR (B := 1024) (by decide) hc
                    (hCylA h).2.2.2.2.2.2.2.2.2.1
              have hwyB : vkabInFrame a.wy := vkCad3d_bv64_shift_ok hawyR (B := 1024) (by decide) hc
              ct_l64 lawz
              · exact hF3.val fun h =>
                  vkCad3d_bv64_shift_fail hawzR (B := 1024) (by decide) hc
                    (hCylA h).2.2.2.2.2.2.2.2.2.2.1
              have hwzB : vkabInFrame a.wz := vkCad3d_bv64_shift_ok hawzR (B := 1024) (by decide) hc
              have huuR := ct_dot_frame_inI64 huxB huyB huzB huxB huyB huzB
              have hvvR := ct_dot_frame_inI64 hvxB hvyB hvzB hvxB hvyB hvzB
              have hwwR := ct_dot_frame_inI64 hwxB hwyB hwzB hwxB hwyB hwzB
              have huvR := ct_dot_frame_inI64 huxB huyB huzB hvxB hvyB hvzB
              have hvwR := ct_dot_frame_inI64 hvxB hvyB hvzB hwxB hwyB hwzB
              have hwuR := ct_dot_frame_inI64 hwxB hwyB hwzB huxB huyB huzB
              ct_l64 laux; ct_l64 laux; ct_l64 lauy; ct_l64 lauy; ct_l64 lauz; ct_l64 lauz
              · rw [hSaBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => hc ((vkCad3d_bv64_ofInt_eq_iff huuR hSa2R).mpr
                  (hCylA h).2.2.2.2.2.2.2.2.2.2.2.1)
              have huuEq : a.ux * a.ux + a.uy * a.uy + a.uz * a.uz =
                  (a.frameScale : Int) * (a.frameScale : Int) := by
                rw [hSaBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact (vkCad3d_bv64_ofInt_eq_iff huuR hSa2R).mp hc
              ct_l64 lavx; ct_l64 lavx; ct_l64 lavy; ct_l64 lavy; ct_l64 lavz; ct_l64 lavz
              · rw [hSaBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hvvR hSa2R).mpr
                  (hCylA h).2.2.2.2.2.2.2.2.2.2.2.2.1)
              have hvvEq : a.vx * a.vx + a.vy * a.vy + a.vz * a.vz =
                  (a.frameScale : Int) * (a.frameScale : Int) := by
                rw [hSaBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact (vkCad3d_bv64_ofInt_eq_iff hvvR hSa2R).mp hc
              ct_l64 lawx; ct_l64 lawx; ct_l64 lawy; ct_l64 lawy; ct_l64 lawz; ct_l64 lawz
              · rw [hSaBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hwwR hSa2R).mpr
                  (hCylA h).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              have hwwEq : a.wx * a.wx + a.wy * a.wy + a.wz * a.wz =
                  (a.frameScale : Int) * (a.frameScale : Int) := by
                rw [hSaBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact (vkCad3d_bv64_ofInt_eq_iff hwwR hSa2R).mp hc
              ct_l64 laux; ct_l64 lavx; ct_l64 lauy; ct_l64 lavy; ct_l64 lauz; ct_l64 lavz
              · simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => hc ((vkCad3d_bv64_ofInt_eq_iff huvR h0R).mpr
                  (hCylA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              have huvEq : a.ux * a.vx + a.uy * a.vy + a.uz * a.vz = 0 := by
                simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact (vkCad3d_bv64_ofInt_eq_iff huvR h0R).mp hc
              ct_l64 lavx; ct_l64 lawx; ct_l64 lavy; ct_l64 lawy; ct_l64 lavz; ct_l64 lawz
              · simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hvwR h0R).mpr
                  (hCylA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              have hvwEq : a.vx * a.wx + a.vy * a.wy + a.vz * a.wz = 0 := by
                simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact (vkCad3d_bv64_ofInt_eq_iff hvwR h0R).mp hc
              ct_l64 lawx; ct_l64 laux; ct_l64 lawy; ct_l64 lauy; ct_l64 lawz; ct_l64 lauz
              · simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => hc ((vkCad3d_bv64_ofInt_eq_iff hwuR h0R).mpr
                  (hCylA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              have hwuEq : a.wx * a.ux + a.wy * a.uy + a.wz * a.uz = 0 := by
                simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact (vkCad3d_bv64_ofInt_eq_iff hwuR h0R).mp hc
              exact hJacyl _ _ ⟨rfl, fun _ => ⟨hR1Pos, hZlt, huxB, huyB, huzB, hvxB, hvyB, hvzB,
                hwxB, hwyB, hwzB, huuEq, hvvEq, hwwEq, huvEq, hvwEq, hwuEq⟩⟩
            · exact hJacyl _ _ ⟨rfl, fun h => absurd ((hKeA 1 (by decide)).mpr h) hc⟩
        · -- `ka == SPHERE` validation
          intro _Jasp hJasp; c0_hfast_nogrp
          · have hka3 : a.kind = vkCad3dPrimSphere := (hKeA 3 (by decide)).mp hc
            apply vkCad3d_wp_load64 lar1; c0_hfast_nogrp
            · have hLe0 := (vkCad3d_bv64_sle_iff har1R h0R).mp hc
              exact hF3.val fun h => by
                rcases h.2.2.1.2 with h1 | h1 | h1
                · rw [hka3] at h1; exact absurd h1.1 (by decide)
                · omega
                · rw [hka3] at h1; exact absurd h1.1 (by decide)
            · have hPos : 0 < a.r1 := by
                have := mt (vkCad3d_bv64_sle_iff har1R h0R).mpr
                  (fun h => Bool.noConfusion (h.symm.trans hc)); omega
              exact hJasp _ _ ⟨rfl, fun _ => hPos⟩
          · exact hJasp _ _ ⟨rfl, fun h => absurd ((hKeA 3 (by decide)).mpr h) hc⟩
      · -- `ka == BOX` validation
        intro _Jabx hJabx; c0_hfast_nogrp
        · have hka0 : a.kind = vkCad3dPrimBox := (hKeA 0 (by decide)).mp hc
          have hBoxA : ok → a.bminX < a.bmaxX ∧ a.bminY < a.bmaxY ∧ a.bminZ < a.bmaxZ := fun h => by
            rcases h.2.2.1.2 with h1 | h1 | h1
            · exact h1.2
            · rw [hka0] at h1; exact absurd h1.1 (by decide)
            · rw [hka0] at h1; exact absurd h1.1 (by decide)
          ct_l64 labmx; ct_l64 labMx
          · have hGe := (vkCad3d_bv64_sle_iff habMxR habmxR).mp hc
            exact hF3.val fun h => by have := (hBoxA h).1; omega
          ct_l64 labmy; ct_l64 labMy
          · have hGe := (vkCad3d_bv64_sle_iff habMyR habmyR).mp hc
            exact hF3.val fun h => by have := (hBoxA h).2.1; omega
          ct_l64 labmz; ct_l64 labMz
          · have hGe := (vkCad3d_bv64_sle_iff habMzR habmzR).mp hc
            exact hF3.val fun h => by have := (hBoxA h).2.2; omega
          rename_i ax0 ay0
          have hX := mt (vkCad3d_bv64_sle_iff habMxR habmxR).mpr (by rw [ax0]; decide)
          have hY := mt (vkCad3d_bv64_sle_iff habMyR habmyR).mpr (by rw [ay0]; decide)
          have hZ := mt (vkCad3d_bv64_sle_iff habMzR habmzR).mpr (by rw [hc]; decide)
          exact hJabx _ _ ⟨rfl, fun _ => ⟨by omega, by omega, by omega⟩⟩
        · exact hJabx _ _ ⟨rfl, fun h => absurd ((hKeA 0 (by decide)).mpr h) hc⟩
    · intro _Jka hJka; c0_hfast_nogrp
      · rename_i hN0 hN1
        exact hF3.val fun h => by
          rcases h.2.2.1.2 with h1 | h1 | h1
          · exact hN0 ((hKeA 0 (by decide)).mpr h1.1)
          · exact hc ((hKeA 3 (by decide)).mpr h1.1)
          · exact hN1 ((hKeA 1 (by decide)).mpr h1.1)
      · exact hJka _ _ ⟨rfl, Or.inr (Or.inr ((hKeA 3 (by decide)).mp hc))⟩
      · exact hJka _ _ ⟨rfl, Or.inr (Or.inl ((hKeA 1 (by decide)).mp hc))⟩
      · exact hJka _ _ ⟨rfl, Or.inl ((hKeA 0 (by decide)).mp hc)⟩

#assert_std3 vkCad3d_check_prim_bounds_wp

/-! ## 3. Function `18`: `vkCad3d_check_convex_containment_wp` -/

private theorem ct_ke {k c : Nat} (hk64 : k < 2 ^ 64) (hc64 : c < 2 ^ 64) :
    BitVec.ofNat 64 k = BitVec.ofNat 64 c ↔ k = c :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rw [vkCad3d_bv64_ofNat_toNat hk64, vkCad3d_bv64_ofNat_toNat hc64] at this; exact this,
   fun h => by rw [h]⟩

private theorem ct_sle_false_lt {x y : Int} (hx : vkCad3dInI64 x) (hy : vkCad3dInI64 y)
    (h : BitVec.sle (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) = false) : y < x := by
  have := mt (vkCad3d_bv64_sle_iff hx hy).mpr (fun ht => Bool.noConfusion (ht.symm.trans h)); omega

private theorem ct_bool_true_of_ne0 {b : Bool}
    (hc : (if b = true then (1#64 : BitVec 64) else 0#64) = 1#64) : b = true := by
  cases b
  · exact absurd hc (by decide)
  · rfl

private theorem ct_bool_false_of_eq0 {b : Bool}
    (hc : (if b = true then (1#64 : BitVec 64) else 0#64) ≠ 1#64) : b = false := by
  cases b
  · rfl
  · exact absurd rfl hc

private theorem ct_need_all8 {a b : VkCad3dPrimDescModel} {eps : Int}
    (hkbNe3 : b.kind ≠ vkCad3dPrimSphere)
    (hbTorOk : b.kind = vkCad3dPrimTorus →
      0 < b.r2 ∧ b.r2 < b.r1 ∧ a.kind ≠ vkCad3dPrimSphere ∧ vkCad3dPrimBBoxEncloses b)
    (hbCcOk : (b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone) →
      0 < b.r1 ∧ b.z0 < b.z1 ∧ (b.kind = vkCad3dPrimCone → 0 < b.r2) ∧
      vkabInFrame b.wx ∧ vkabInFrame b.wy ∧ vkabInFrame b.wz ∧
      b.wx * b.wx + b.wy * b.wy + b.wz * b.wz = (b.frameScale : Int) * (b.frameScale : Int) ∧
      ¬ (b.kind = vkCad3dPrimCylinder ∧ a.kind ≠ vkCad3dPrimBox) ∧ vkCad3dPrimBBoxEncloses b)
    (h : VkCad3dConvexContained a b eps) : vkCad3dAll8CornersIn a b eps := by
  have hB' := h.2.2.2.2.2
  by_cases h0 : b.kind = vkCad3dPrimBox
  · simp only [h0, ↓reduceIte] at hB'; exact hB'.2.2.2
  · by_cases h4 : b.kind = vkCad3dPrimTorus
    · have hTor := hbTorOk h4
      simp only [h4, show vkCad3dPrimTorus ≠ vkCad3dPrimBox by decide,
        show vkCad3dPrimTorus ≠ vkCad3dPrimSphere by decide, hTor.2.2.1, ↓reduceIte] at hB'
      exact hB'.2.2.2
    · have hIsCC : b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone := by
        have := h.2.2.2.2.1
        unfold vkCad3dPrimBox vkCad3dPrimCylinder vkCad3dPrimCone vkCad3dPrimSphere
          vkCad3dPrimTorus at *; omega
      have hCc := hbCcOk hIsCC
      simp only [h0, hkbNe3, h4, hCc.2.2.2.2.2.2.2.1, ↓reduceIte] at hB'
      exact hB'.2.2.2.2.2.2.2.2

private theorem ct_finish_all8_ok {a b : VkCad3dPrimDescModel} {eps : Int}
    (hEps0 : 0 ≤ eps) (hEpsM : eps ≤ vkCad3dCoordBound)
    (haVal : vkCad3dPrimValidA a) (hbCb : vkCad3dPrimCoordsBounded b)
    (hKbLe : b.kind ≤ vkCad3dPrimTorus) (hkbNe3 : b.kind ≠ vkCad3dPrimSphere)
    (hbBoxOk : b.kind = vkCad3dPrimBox → b.bminX < b.bmaxX ∧ b.bminY < b.bmaxY ∧ b.bminZ < b.bmaxZ)
    (hbTorOk : b.kind = vkCad3dPrimTorus →
      0 < b.r2 ∧ b.r2 < b.r1 ∧ a.kind ≠ vkCad3dPrimSphere ∧ vkCad3dPrimBBoxEncloses b)
    (hbCcOk : (b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone) →
      0 < b.r1 ∧ b.z0 < b.z1 ∧ (b.kind = vkCad3dPrimCone → 0 < b.r2) ∧
      vkabInFrame b.wx ∧ vkabInFrame b.wy ∧ vkabInFrame b.wz ∧
      b.wx * b.wx + b.wy * b.wy + b.wz * b.wz = (b.frameScale : Int) * (b.frameScale : Int) ∧
      ¬ (b.kind = vkCad3dPrimCylinder ∧ a.kind ≠ vkCad3dPrimBox) ∧ vkCad3dPrimBBoxEncloses b)
    (hAll8 : vkCad3dAll8CornersIn a b eps) : VkCad3dConvexContained a b eps := by
  refine ⟨hEps0, hEpsM, haVal, hbCb, hKbLe, ?_⟩
  by_cases h0 : b.kind = vkCad3dPrimBox
  · simp only [h0, ↓reduceIte]
    exact ⟨(hbBoxOk h0).1, (hbBoxOk h0).2.1, (hbBoxOk h0).2.2, hAll8⟩
  · by_cases h4 : b.kind = vkCad3dPrimTorus
    · have hT := hbTorOk h4
      simp only [h4, show vkCad3dPrimTorus ≠ vkCad3dPrimBox by decide,
        show vkCad3dPrimTorus ≠ vkCad3dPrimSphere by decide, hT.2.2.1, ↓reduceIte]
      exact ⟨hT.1, hT.2.1, hT.2.2.2, hAll8⟩
    · have hIsCC : b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone := by
        unfold vkCad3dPrimBox vkCad3dPrimCylinder vkCad3dPrimCone vkCad3dPrimSphere
          vkCad3dPrimTorus at *; omega
      have hC := hbCcOk hIsCC
      simp only [h0, hkbNe3, h4, hC.2.2.2.2.2.2.2.1, ↓reduceIte]
      exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2, hAll8⟩

private theorem ct_minmax_lt {x y : Int} (hx : vkCad3dInI64 x) (hy : vkCad3dInI64 y)
    (hc : BitVec.slt (BitVec.ofInt 64 y) (BitVec.ofInt 64 x) = true) :
    BitVec.ofInt 64 y = BitVec.ofInt 64 (min x y) ∧
    BitVec.ofInt 64 x = BitVec.ofInt 64 (max x y) := by
  have hLt := (vkCad3d_bv64_slt_iff hy hx).mp hc
  exact ⟨by rw [Int.min_eq_right (by omega)], by rw [Int.max_eq_left (by omega)]⟩

private theorem ct_minmax_ge {x y : Int} (hx : vkCad3dInI64 x) (hy : vkCad3dInI64 y)
    (hc : BitVec.slt (BitVec.ofInt 64 y) (BitVec.ofInt 64 x) = false) :
    BitVec.ofInt 64 x = BitVec.ofInt 64 (min x y) ∧
    BitVec.ofInt 64 y = BitVec.ofInt 64 (max x y) := by
  have hGe := vkCad3d_bv64_slt_false hy hx hc
  exact ⟨by rw [Int.min_eq_left (by omega)], by rw [Int.max_eq_right (by omega)]⟩

private theorem ct_tor_radB {b : VkCad3dPrimDescModel} (hb : vkCad3dPrimCoordsBounded b) :
    vkCad3dInI64 (b.cx - (b.r1 + b.r2)) ∧ vkCad3dInI64 (b.cx + (b.r1 + b.r2)) ∧
    vkCad3dInI64 (b.cy - (b.r1 + b.r2)) ∧ vkCad3dInI64 (b.cy + (b.r1 + b.r2)) ∧
    vkCad3dInI64 (b.cz - (b.r1 + b.r2)) ∧ vkCad3dInI64 (b.cz + (b.r1 + b.r2)) := by
  rcases hb with ⟨_, _, hx, hy, hz, hr1, hr2, _⟩
  unfold vkCad3dInCoord vkCad3dCoordBound at hx hy hz hr1 hr2; unfold vkCad3dInI64
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem ct_cyl_end_inI64 {b : VkCad3dPrimDescModel}
    (hbCb : vkCad3dPrimCoordsBounded b) (hx : vkabInFrame b.wx) (hy : vkabInFrame b.wy)
    (hz : vkabInFrame b.wz)
    (hW2 : b.wx * b.wx + b.wy * b.wy + b.wz * b.wz = (b.frameScale : Int) * (b.frameScale : Int)) :
    let sb : Int := b.frameScale
    vkCad3dInI64 (sb * b.cx + b.z0 * b.wx) ∧ vkCad3dInI64 (sb * b.cy + b.z0 * b.wy) ∧
    vkCad3dInI64 (sb * b.cz + b.z0 * b.wz) ∧ vkCad3dInI64 (sb * b.cx + b.z1 * b.wx) ∧
    vkCad3dInI64 (sb * b.cy + b.z1 * b.wy) ∧ vkCad3dInI64 (sb * b.cz + b.z1 * b.wz) := by
  have hEndB := ct_cyl_end_bounds hbCb hx hy hz hW2
  have hsbM := hbCb.2.1; unfold vkabFrameScaleMax at hsbM; unfold vkCad3dInI64
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem ct_cone_max_bv {z0 z1 : Int} (h0 : vkCad3dInCoord z0) (h1 : vkCad3dInCoord z1) :
    (BitVec.slt (BitVec.ofInt 64 (z0.natAbs : Int)) (BitVec.ofInt 64 (z1.natAbs : Int)) = true →
      BitVec.ofInt 64 (z1.natAbs : Int) = BitVec.ofInt 64 (max z0.natAbs z1.natAbs : Int)) ∧
    (BitVec.slt (BitVec.ofInt 64 (z0.natAbs : Int)) (BitVec.ofInt 64 (z1.natAbs : Int)) = false →
      BitVec.ofInt 64 (z0.natAbs : Int) = BitVec.ofInt 64 (max z0.natAbs z1.natAbs : Int)) := by
  have hA0 : vkCad3dInI64 (z0.natAbs : Int) := by
    unfold vkCad3dInCoord vkCad3dCoordBound at h0; unfold vkCad3dInI64; omega
  have hA1 : vkCad3dInI64 (z1.natAbs : Int) := by
    unfold vkCad3dInCoord vkCad3dCoordBound at h1; unfold vkCad3dInI64; omega
  exact ⟨fun hc => by have := (vkCad3d_bv64_slt_iff hA0 hA1).mp hc; congr 1; omega,
         fun hc => by have := vkCad3d_bv64_slt_false hA0 hA1 hc; congr 1; omega⟩

private theorem ct_abs_bv {z : Int} (hz : vkCad3dInI64 z) :
    (BitVec.slt (BitVec.ofInt 64 z) 0#64 = true →
      0#64 - BitVec.ofInt 64 z = BitVec.ofInt 64 (z.natAbs : Int)) ∧
    (BitVec.slt (BitVec.ofInt 64 z) 0#64 = false →
      BitVec.ofInt 64 z = BitVec.ofInt 64 (z.natAbs : Int)) := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  exact ⟨fun hc => by
    have := (vkCad3d_bv64_slt_iff hz h0R).mp hc
    rw [show (0#64 : BitVec 64) = 0 from rfl, vkCad3d_bv64_neg_ofInt]; congr 1; omega,
   fun hc => by have := vkCad3d_bv64_slt_false hz h0R hc; congr 1; omega⟩

private theorem ct_cc_bbox_of_false {b : VkCad3dPrimDescModel}
    (hbCb : vkCad3dPrimCoordsBounded b) (hx : vkabInFrame b.wx) (hy : vkabInFrame b.wy)
    (hz : vkabInFrame b.wz) (hNotTor : b.kind ≠ vkCad3dPrimTorus)
    (hCC : b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone) :
    let rNum := if b.kind = vkCad3dPrimCone then b.r1 * max b.z0.natAbs b.z1.natAbs else b.r1
    let rDen := if b.kind = vkCad3dPrimCone then b.r2 else 1
    let sb := BitVec.ofNat 64 b.frameScale
    let rd := BitVec.ofInt 64 rDen; let rn := BitVec.ofInt 64 rNum
    let mnx := BitVec.ofInt 64 (min (b.z0 * b.wx) (b.z1 * b.wx))
    let mxx := BitVec.ofInt 64 (max (b.z0 * b.wx) (b.z1 * b.wx))
    let mny := BitVec.ofInt 64 (min (b.z0 * b.wy) (b.z1 * b.wy))
    let mxy := BitVec.ofInt 64 (max (b.z0 * b.wy) (b.z1 * b.wy))
    let mnz := BitVec.ofInt 64 (min (b.z0 * b.wz) (b.z1 * b.wz))
    let mxz := BitVec.ofInt 64 (max (b.z0 * b.wz) (b.z1 * b.wz))
    (BitVec.slt (rd * mnx - sb * rn)
       (sb * rd * (BitVec.ofInt 64 b.bminX - BitVec.ofInt 64 b.cx)) = false ∧
     BitVec.slt (sb * rd * (BitVec.ofInt 64 b.bmaxX - BitVec.ofInt 64 b.cx))
       (rd * mxx + sb * rn) = false ∧
     BitVec.slt (rd * mny - sb * rn)
       (sb * rd * (BitVec.ofInt 64 b.bminY - BitVec.ofInt 64 b.cy)) = false ∧
     BitVec.slt (sb * rd * (BitVec.ofInt 64 b.bmaxY - BitVec.ofInt 64 b.cy))
       (rd * mxy + sb * rn) = false ∧
     BitVec.slt (rd * mnz - sb * rn)
       (sb * rd * (BitVec.ofInt 64 b.bminZ - BitVec.ofInt 64 b.cz)) = false ∧
     BitVec.slt (sb * rd * (BitVec.ofInt 64 b.bmaxZ - BitVec.ofInt 64 b.cz))
       (rd * mxz + sb * rn) = false) ↔
    vkCad3dPrimBBoxEncloses b := by
  have hBB := ct_bbox_cone_inI64 hbCb hx hy hz
  have hSbBv : BitVec.ofNat 64 b.frameScale = BitVec.ofInt 64 (b.frameScale : Int) := rfl
  dsimp only; rw [hSbBv]
  simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
  unfold vkCad3dPrimBBoxEncloses; simp only [hNotTor, hCC, ↓reduceIte]
  have i0 := vkCad3d_bv64_slt_iff hBB.2.2.2.2.2.2.2.1 hBB.2.2.2.2.2.2.1
  have i1 := vkCad3d_bv64_slt_iff hBB.2.2.2.2.2.2.2.2.1 hBB.2.2.2.2.2.2.2.2.2.1
  have i2 := vkCad3d_bv64_slt_iff hBB.2.2.2.2.2.2.2.2.2.2.2.1 hBB.2.2.2.2.2.2.2.2.2.2.1
  have i3 := vkCad3d_bv64_slt_iff hBB.2.2.2.2.2.2.2.2.2.2.2.2.1 hBB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i4 := vkCad3d_bv64_slt_iff hBB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hBB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have i5 := vkCad3d_bv64_slt_iff hBB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hBB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have s0 : ∀ (x y : BitVec 64), (BitVec.slt x y = false) ↔ ¬ (BitVec.slt x y = true) := by
    intro x y; cases BitVec.slt x y <;> simp
  simp only [s0, i0, i1, i2, i3, i4, i5]
  constructor <;> (intro h; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)

private theorem ct_tor_bbox_of_false {b : VkCad3dPrimDescModel}
    (hbCb : vkCad3dPrimCoordsBounded b) (hkb4 : b.kind = vkCad3dPrimTorus)
    (hbbmxR : vkCad3dInI64 b.bminX) (hbbMxR : vkCad3dInI64 b.bmaxX)
    (hbbmyR : vkCad3dInI64 b.bminY) (hbbMyR : vkCad3dInI64 b.bmaxY)
    (hbbmzR : vkCad3dInI64 b.bminZ) (hbbMzR : vkCad3dInI64 b.bmaxZ) :
    let rad := BitVec.ofInt 64 b.r1 + BitVec.ofInt 64 b.r2
    (BitVec.slt (BitVec.ofInt 64 b.cx - rad) (BitVec.ofInt 64 b.bminX) = false ∧
     BitVec.slt (BitVec.ofInt 64 b.bmaxX) (BitVec.ofInt 64 b.cx + rad) = false ∧
     BitVec.slt (BitVec.ofInt 64 b.cy - rad) (BitVec.ofInt 64 b.bminY) = false ∧
     BitVec.slt (BitVec.ofInt 64 b.bmaxY) (BitVec.ofInt 64 b.cy + rad) = false ∧
     BitVec.slt (BitVec.ofInt 64 b.cz - rad) (BitVec.ofInt 64 b.bminZ) = false ∧
     BitVec.slt (BitVec.ofInt 64 b.bmaxZ) (BitVec.ofInt 64 b.cz + rad) = false) ↔
    vkCad3dPrimBBoxEncloses b := by
  obtain ⟨hRx1, hRx2, hRy1, hRy2, hRz1, hRz2⟩ := ct_tor_radB hbCb
  dsimp only; simp only [vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_sub]
  unfold vkCad3dPrimBBoxEncloses; simp only [hkb4, ↓reduceIte]
  have s0 : ∀ (x y : BitVec 64), (BitVec.slt x y = false) ↔ ¬ (BitVec.slt x y = true) := by
    intro x y; cases BitVec.slt x y <;> simp
  simp only [s0, vkCad3d_bv64_slt_iff hRx1 hbbmxR, vkCad3d_bv64_slt_iff hbbMxR hRx2,
    vkCad3d_bv64_slt_iff hRy1 hbbmyR, vkCad3d_bv64_slt_iff hbbMyR hRy2,
    vkCad3d_bv64_slt_iff hRz1 hbbmzR, vkCad3d_bv64_slt_iff hbbMzR hRz2]
  constructor <;> (intro h; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)

local macro "ct_mm_branch " h1:term:max h2:term:max hj:ident : tactic =>
  `(tactic| (
    c0_hfast_nogrp
    focus (
      rename_i hc; simp only [vkCad3d_bv64_ofInt_mul] at hc ⊢
      exact $hj _ _ ⟨rfl, ct_minmax_lt $h1 $h2 hc⟩)
    focus (
      rename_i hc; simp only [vkCad3d_bv64_ofInt_mul] at hc ⊢
      exact $hj _ _ ⟨rfl, ct_minmax_ge $h1 $h2 hc⟩)))

/-- 18. `brep_vkcad3d_check_convex_containment`: exact closed-form `B ⊂ int(A)` check. -/
public theorem vkCad3d_check_convex_containment_wp (Γ : Env)
    (hPtIn : Γ.Has "brep_vkcad3d_pt_in_convex_prim" vkCad3dPtInConvexPrimSpec)
    (hBnds : Γ.Has "brep_vkcad3d_check_prim_bounds" vkCad3dCheckPrimBoundsSpec) :
    ∀ xs m Q X, vkCad3dCheckConvexContainmentSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_convex_containment.body xs m Q X := by
  dsimp only [brep_vkcad3d_check_convex_containment, vkCad3dCheckConvexContainmentSpec]
  rintro ⟨aPtr, bPtr, epsBv, ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | ⟨hANe, hBNe, a, b, hA, hB, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_check_convex_containment_body
    apply wp_call_of_spec; apply hBnds; dsimp only [vals, Arg.val, vkCad3dCheckPrimBoundsSpec]
    refine Or.inl ⟨hNull, ?_⟩
    c0_hfast_nogrp <;> first | exact hQ0 | exact absurd hc (by decide)
  · dsimp only at hANe hBNe hA hB hQ
    let ok := VkCad3dConvexContained a b epsBv.toInt
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    have hF3 : VkCad3dHold (¬ ok → Q (3#64, ()) m) := ⟨fun hN => hHold.val 3#64 (Or.inr rfl)
      (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)⟩
    have hOk1 : VkCad3dHold (ok → Q (1#64, ()) m) :=
      ⟨fun hO => hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hO, fun _ => rfl⟩⟩
    unfold Func.wp brep_vkcad3d_check_convex_containment_body
    apply wp_call_of_spec; apply hBnds; dsimp only [vals, Arg.val, vkCad3dCheckPrimBoundsSpec]
    refine Or.inr ⟨hANe, hBNe, a, b, hA, hB, fun rc hrc hIff => ?_⟩
    c0_hfast_nogrp
    · exact hF3.val fun h => hc (hIff.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    obtain ⟨hEps0, hEpsM, haVal, hbCb, hKbLe⟩ := hIff.mp hc
    clear hBnds hrc hIff hc
    have hAro : VkCad3dPrimDescRoAt aPtr a m := hA
    rcases hA with ⟨hka64, hsa64, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      lka, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hB with ⟨hkb64, hsb64, hbcxR, hbcyR, hbczR, _, _, _, _, _, _,
      hbwxR, hbwyR, hbwzR, hbr1R, hbr2R, hbz0R, hbz1R, hbbmxR, hbbmyR, hbbmzR, hbbMxR, hbbMyR,
      hbbMzR, lkb, lsb, lbcx, lbcy, lbcz, _, _, _, _, _, _, lbwx, lbwy, lbwz,
      lbr1, lbr2, lbz0, lbz1, lbbmx, lbbmy, lbbmz, lbbMx, lbbMy, lbbMz⟩
    have ⟨hsb1, hsbM, hbcxB, hbcyB, hbczB, hbr1B, hbr2B, hbz0B, hbz1B,
      hbbmxB, hbbMxB, hbbmyB, hbbMyB, hbbmzB, hbbMzB⟩ := hbCb
    have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
    have h16kR : vkCad3dInI64 16384 := ⟨by decide, by decide⟩
    have hEpsEq : BitVec.ofInt 64 epsBv.toInt = epsBv := @BitVec.ofInt_toInt 64 epsBv
    have hsbN := vkCad3d_bv64_ofNat_toNat hsb64
    have hKeA := fun k hk => ct_ke hka64 (c := k) hk
    have hKeB := fun k hk => ct_ke hkb64 (c := k) hk
    apply vkCad3d_wp_load64 lka; ct_l64 lkb
    apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
      (b.kind = vkCad3dPrimBox → b.bminX < b.bmaxX ∧ b.bminY < b.bmaxY ∧ b.bminZ < b.bmaxZ))
    · rintro _Jbbx ⟨⟩ _ ⟨rfl, hbBoxOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      · -- `kb == SPHERE` returns early
        have hkb3 : b.kind = vkCad3dPrimSphere := (hKeB 3 (by decide)).mp hc
        ct_l64 lbr1
        · have hLe0 := (vkCad3d_bv64_sle_iff hbr1R h0R).mp hc
          exact hF3.val fun h => by
            have hB' := h.2.2.2.2.2; simp only [hkb3, show vkCad3dPrimSphere ≠ vkCad3dPrimBox
              by decide, ↓reduceIte] at hB'; omega
        have hR1Pos : 0 < b.r1 := ct_sle_false_lt hbr1R h0R hc
        ct_l64 lbcx; ct_l64 lbcy; ct_l64 lbcz; ct_l64 lbr1
        have hMsumR : vkCad3dInI64 (b.r1 + epsBv.toInt) := by
          unfold vkCad3dCoordBound at hEpsM; unfold vkCad3dInCoord vkCad3dCoordBound at hbr1B
          unfold vkCad3dInI64; omega
        apply wp_call_of_spec; apply hPtIn; dsimp only [vals, Arg.val, vkCad3dPtInConvexPrimSpec]
        refine ⟨a, hAro, haVal, fun _ _ => ?_, ?_⟩
        · rw [vkCad3d_bv64_ofInt_toInt hbcxR, vkCad3d_bv64_ofInt_toInt hbcyR,
            vkCad3d_bv64_ofInt_toInt hbczR, show (1 : BitVec 64).toNat = 1 from rfl]
          unfold vkCad3dInCoord vkCad3dCoordBound at hbcxB hbcyB hbczB; omega
        · rw [← hEpsEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_toInt hbcxR,
            vkCad3d_bv64_ofInt_toInt hbcyR, vkCad3d_bv64_ofInt_toInt hbczR,
            vkCad3d_bv64_ofInt_toInt hMsumR, show (1 : BitVec 64).toNat = 1 from rfl]
          c0_hfast_nogrp
          · exact hOk1.val ⟨hEps0, hEpsM, haVal, hbCb, hKbLe, by
              simp only [hkb3, show vkCad3dPrimSphere ≠ vkCad3dPrimBox by decide, ↓reduceIte]
              exact ⟨hR1Pos, ct_bool_true_of_ne0 hc⟩⟩
          · exact hF3.val fun h => by
              have hB' := h.2.2.2.2.2
              simp only [hkb3, show vkCad3dPrimSphere ≠ vkCad3dPrimBox by decide, ↓reduceIte] at hB'
              rw [ct_bool_false_of_eq0 hc] at hB'; exact absurd hB'.2 (by decide)
      -- `kb != SPHERE`
      have hkbNe3 : b.kind ≠ vkCad3dPrimSphere := fun h => hc ((hKeB 3 (by decide)).mpr h)
      apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
        (b.kind = vkCad3dPrimTorus →
          0 < b.r2 ∧ b.r2 < b.r1 ∧ a.kind ≠ vkCad3dPrimSphere ∧ vkCad3dPrimBBoxEncloses b))
      · rintro _Jbtor ⟨⟩ _ ⟨rfl, hbTorOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
          ((b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone) →
            0 < b.r1 ∧ b.z0 < b.z1 ∧ (b.kind = vkCad3dPrimCone → 0 < b.r2) ∧
            vkabInFrame b.wx ∧ vkabInFrame b.wy ∧ vkabInFrame b.wz ∧
            b.wx * b.wx + b.wy * b.wy + b.wz * b.wz =
              (b.frameScale : Int) * (b.frameScale : Int) ∧
            ¬ (b.kind = vkCad3dPrimCylinder ∧ a.kind ≠ vkCad3dPrimBox) ∧
            vkCad3dPrimBBoxEncloses b))
        · rintro _Jbcc ⟨⟩ _ ⟨rfl, hbCcOk⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
          have hNeedAll8 := ct_need_all8 (eps := epsBv.toInt) hkbNe3 hbTorOk hbCcOk
          floop_inv
            (inv := fun (mask, ()) ml => ml = m ∧ mask.toNat ≤ 8 ∧
              ∀ k : Nat, k < mask.toNat →
                vkCad3dPtInConvexPrimBool a
                  (if k % 2 = 1 then b.bmaxX else b.bminX)
                  (if (k / 2) % 2 = 1 then b.bmaxY else b.bminY)
                  (if (k / 4) % 2 = 1 then b.bmaxZ else b.bminZ) epsBv.toInt 1 = true)
            (μ := fun (mask, ()) => 8 - mask.toNat)
          · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
          · rename_i ihM hmLe hMprev; c0_hfast_nogrp
            · have hmLt : mask.toNat < 8 := by have : (8 : BitVec 64).toNat = 8 := rfl; omega
              have hm1 := vkCad3d_bv64_add1_toNat (x := mask) (by omega)
              have hBits := ct_mask_bit_ne0 mask hmLt
              let pxI := if mask.toNat % 2 = 1 then b.bmaxX else b.bminX
              let pyI := if (mask.toNat / 2) % 2 = 1 then b.bmaxY else b.bminY
              let pzI := if (mask.toNat / 4) % 2 = 1 then b.bmaxZ else b.bminZ
              have hpxR : vkCad3dInI64 pxI := by dsimp only [pxI]; split <;> assumption
              have hpyR : vkCad3dInI64 pyI := by dsimp only [pyI]; split <;> assumption
              have hpzR : vkCad3dInI64 pzI := by dsimp only [pzI]; split <;> assumption
              ct_l64 lbbmx
              apply wp_join_group (ts := [i64])
                (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 pxI)
              · rintro _Jpx ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                c0_hfast_nogrp; ct_l64 lbbmy
                apply wp_join_group (ts := [i64])
                  (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 pyI)
                · rintro _Jpy ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                  c0_hfast_nogrp; ct_l64 lbbmz
                  apply wp_join_group (ts := [i64])
                    (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 pzI)
                  · rintro _Jpz ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    apply wp_call_of_spec; apply hPtIn
                    dsimp only [vals, Arg.val, vkCad3dPtInConvexPrimSpec]
                    refine ⟨a, hAro, haVal, fun _ _ => ?_, ?_⟩
                    · rw [vkCad3d_bv64_ofInt_toInt hpxR, vkCad3d_bv64_ofInt_toInt hpyR,
                        vkCad3d_bv64_ofInt_toInt hpzR,
                        show ((1 : BitVec 64).toNat : Int) = 1 from rfl]
                      unfold vkCad3dInCoord vkCad3dCoordBound
                        at hbbmxB hbbMxB hbbmyB hbbMyB hbbmzB hbbMzB
                      dsimp only [pxI, pyI, pzI]; split <;> split <;> split <;> omega
                    · rw [vkCad3d_bv64_ofInt_toInt hpxR, vkCad3d_bv64_ofInt_toInt hpyR,
                        vkCad3d_bv64_ofInt_toInt hpzR, show (1 : BitVec 64).toNat = 1 from rfl]
                      c0_hfast_nogrp
                      · exact hF3.val fun h =>
                          ct_all8_fail hmLt (ct_bool_false_of_eq0 hc) (hNeedAll8 h)
                      · apply ihM _ _ (by dsimp only; omega); dsimp only
                        refine ⟨rfl, by omega, fun k hk => ?_⟩
                        by_cases hkm : k = mask.toNat; subst hkm; exact ct_bool_true_of_ne0 hc
                        exact hMprev k (by omega)
                  · intro _Jpz hJpz; c0_hfast_nogrp
                    · ct_l64 lbbMz; exact hJpz _ _ ⟨rfl, by simp [pzI, hBits.2.2.mp hc]⟩
                    · exact hJpz _ _ ⟨rfl, by
                        simp [pzI, show _ ≠ 1 from fun h => hBits.2.2.mpr h hc]⟩
                · intro _Jpy hJpy; c0_hfast_nogrp
                  · ct_l64 lbbMy; exact hJpy _ _ ⟨rfl, by simp [pyI, hBits.2.1.mp hc]⟩
                  · exact hJpy _ _ ⟨rfl, by simp [pyI, show _ ≠ 1 from fun h => hBits.2.1.mpr h hc]⟩
              · intro _Jpx hJpx; c0_hfast_nogrp
                · ct_l64 lbbMx; exact hJpx _ _ ⟨rfl, by simp [pxI, hBits.1.mp hc]⟩
                · exact hJpx _ _ ⟨rfl, by simp [pxI, show _ ≠ 1 from fun h => hBits.1.mpr h hc]⟩
            · have hm8 : mask.toNat = 8 := by have : (8 : BitVec 64).toNat = 8 := rfl; omega
              exact hOk1.val (ct_finish_all8_ok hEps0 hEpsM haVal hbCb hKbLe hkbNe3 hbBoxOk hbTorOk
                hbCcOk (ct_all8_of_masks fun k hk => hMprev k (by omega)))
        · -- `kb == CYLINDER || kb == CONE`
          intro _Jbcc hJbcc
          apply wp_join_group (ts := []) (P := fun () ml =>
            m = ml ∧ (b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone))
          · rintro _JccOr ⟨⟩ _ ⟨rfl, hCC⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            have hNotBox : b.kind ≠ vkCad3dPrimBox := by rcases hCC with h | h <;> rw [h] <;> decide
            have hNotTor : b.kind ≠ vkCad3dPrimTorus := by
              rcases hCC with h | h <;> rw [h] <;> decide
            have hSbBv : BitVec.ofNat 64 b.frameScale = BitVec.ofInt 64 (b.frameScale : Int) := rfl
            have hSb2R := ct_scale2_inI64 hsbM
            ct_l64 lsb; ct_l64 lbr1
            · have hLe0 := (vkCad3d_bv64_sle_iff hbr1R h0R).mp hc
              exact hF3.val fun h => by
                have hB' := h.2.2.2.2.2
                simp only [hNotBox, hkbNe3, hNotTor, ↓reduceIte] at hB'; omega
            ct_l64 lbz0; ct_l64 lbz1
            · have hGe := (vkCad3d_bv64_sle_iff hbz1R hbz0R).mp hc
              exact hF3.val fun h => by
                have hB' := h.2.2.2.2.2
                simp only [hNotBox, hkbNe3, hNotTor, ↓reduceIte] at hB'; omega
            rename_i hR1Pos0
            have hR1Pos : 0 < b.r1 := ct_sle_false_lt hbr1R h0R hR1Pos0
            have hZlt : b.z0 < b.z1 := ct_sle_false_lt hbz1R hbz0R hc
            apply wp_join_group (ts := [])
              (P := fun () ml => m = ml ∧ (b.kind = vkCad3dPrimCone → 0 < b.r2))
            · rintro _Jcn ⟨⟩ _ ⟨rfl, hCnR2⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
              have hWF := fun {w : Int} (hwR : vkCad3dInI64 w)
                  (hSel : ok → vkabInFrame w) (hBad) =>
                hF3.val fun h => vkCad3d_bv64_shift_fail hwR (B := 1024) (by decide) hBad (hSel h)
              have hCCok : ok → vkabInFrame b.wx ∧ vkabInFrame b.wy ∧ vkabInFrame b.wz := fun h =>
                by have hB' := h.2.2.2.2.2; simp only [hNotBox, hkbNe3, hNotTor, ↓reduceIte] at hB'
                   exact ⟨hB'.2.2.2.1, hB'.2.2.2.2.1, hB'.2.2.2.2.2.1⟩
              ct_l64 lbwx; · exact hWF hbwxR (fun h => (hCCok h).1) hc
              have hbwxB := vkCad3d_bv64_shift_ok hbwxR (B := 1024) (by decide) hc
              ct_l64 lbwy; · exact hWF hbwyR (fun h => (hCCok h).2.1) hc
              have hbwyB := vkCad3d_bv64_shift_ok hbwyR (B := 1024) (by decide) hc
              ct_l64 lbwz; · exact hWF hbwzR (fun h => (hCCok h).2.2) hc
              have hbwzB := vkCad3d_bv64_shift_ok hbwzR (B := 1024) (by decide) hc
              have hW2R := ct_dot_frame_inI64 hbwxB hbwyB hbwzB hbwxB hbwyB hbwzB
              ct_l64 lbwx; ct_l64 lbwx; ct_l64 lbwy; ct_l64 lbwy; ct_l64 lbwz; ct_l64 lbwz
              · rw [hSbBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
                exact hF3.val fun h => by
                  have hB' := h.2.2.2.2.2; simp only [hNotBox, hkbNe3, hNotTor, ↓reduceIte] at hB'
                  exact hc ((vkCad3d_bv64_ofInt_eq_iff hW2R hSb2R).mpr hB'.2.2.2.2.2.2.1)
              rw [hSbBv] at hc; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add] at hc
              have hW2Eq : b.wx * b.wx + b.wy * b.wy + b.wz * b.wz =
                  (b.frameScale : Int) * (b.frameScale : Int) :=
                (vkCad3d_bv64_ofInt_eq_iff hW2R hSb2R).mp hc
              apply wp_join_group (ts := []) (P := fun () ml =>
                m = ml ∧ ¬ (b.kind = vkCad3dPrimCylinder ∧ a.kind ≠ vkCad3dPrimBox))
              · rintro _Jcnb ⟨⟩ _ ⟨rfl, hNotCylNB⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                ct_l64 lbr1
                let rNum := if b.kind = vkCad3dPrimCone then
                  b.r1 * max (Int.natAbs b.z0) (Int.natAbs b.z1) else b.r1
                let rDen := if b.kind = vkCad3dPrimCone then b.r2 else 1
                have hBB := ct_bbox_cone_inI64 hbCb hbwxB hbwyB hbwzB
                apply wp_join_group (ts := [i64, i64]) (P := fun (rn, rd, ()) ml =>
                  m = ml ∧ rn = BitVec.ofInt 64 rNum ∧ rd = BitVec.ofInt 64 rDen)
                · rintro _Jrn ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  ct_l64 lbz0; ct_l64 lbwx; ct_l64 lbz1; ct_l64 lbwx
                  apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                    m = ml ∧ mn = BitVec.ofInt 64 (min (b.z0 * b.wx) (b.z1 * b.wx)) ∧
                    mx = BitVec.ofInt 64 (max (b.z0 * b.wx) (b.z1 * b.wx)))
                  · rintro _Jlx ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                    dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    ct_l64 lbz0; ct_l64 lbwy; ct_l64 lbz1; ct_l64 lbwy
                    apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                      m = ml ∧ mn = BitVec.ofInt 64 (min (b.z0 * b.wy) (b.z1 * b.wy)) ∧
                      mx = BitVec.ofInt 64 (max (b.z0 * b.wy) (b.z1 * b.wy)))
                    · rintro _Jly ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                      dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      ct_l64 lbz0; ct_l64 lbwz; ct_l64 lbz1; ct_l64 lbwz
                      apply wp_join_group (ts := [i64, i64]) (P := fun (mn, mx, ()) ml =>
                        m = ml ∧ mn = BitVec.ofInt 64 (min (b.z0 * b.wz) (b.z1 * b.wz)) ∧
                        mx = BitVec.ofInt 64 (max (b.z0 * b.wz) (b.z1 * b.wz)))
                      · rintro _Jlz ⟨_, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
                        dsimp only [Blocks.get_here]; c0_hfast_nogrp
                        have hBBoxIff := ct_cc_bbox_of_false hbCb hbwxB hbwyB hbwzB hNotTor hCC
                        have hBf := fun {x : Bool} (hf : vkCad3dPrimBBoxEncloses b → x = false)
                            (ht : x = true) => hF3.val fun h => by
                          have hB' := h.2.2.2.2.2
                          simp only [hNotBox, hkbNe3, hNotTor, hNotCylNB, ↓reduceIte] at hB'
                          exact Bool.noConfusion (ht.symm.trans (hf hB'.2.2.2.2.2.2.2.1))
                        ct_l64 lbbmx; ct_l64 lbcx
                        · exact hBf (fun h => (hBBoxIff.mpr h).1) hc
                        ct_l64 lbbMx; ct_l64 lbcx
                        · exact hBf (fun h => (hBBoxIff.mpr h).2.1) hc
                        ct_l64 lbbmy; ct_l64 lbcy
                        · exact hBf (fun h => (hBBoxIff.mpr h).2.2.1) hc
                        ct_l64 lbbMy; ct_l64 lbcy
                        · exact hBf (fun h => (hBBoxIff.mpr h).2.2.2.1) hc
                        ct_l64 lbbmz; ct_l64 lbcz
                        · exact hBf (fun h => (hBBoxIff.mpr h).2.2.2.2.1) hc
                        ct_l64 lbbMz; ct_l64 lbcz
                        · exact hBf (fun h => (hBBoxIff.mpr h).2.2.2.2.2) hc
                        rename_i c0 c1 c2 c3 c4
                        exact hJbcc _ _ ⟨rfl, fun _ => ⟨hR1Pos, hZlt, hCnR2, hbwxB, hbwyB, hbwzB,
                          hW2Eq, hNotCylNB, hBBoxIff.mp ⟨c0, c1, c2, c3, c4, hc⟩⟩⟩
                      · intro _Jlz hJlz; ct_mm_branch hBB.2.2.2.2.1 hBB.2.2.2.2.2.1 hJlz
                    · intro _Jly hJly; ct_mm_branch hBB.2.2.1 hBB.2.2.2.1 hJly
                  · intro _Jlx hJlx; ct_mm_branch hBB.1 hBB.2.1 hJlx
                · intro _Jrn hJrn; c0_hfast_nogrp
                  · have hkb2 : b.kind = vkCad3dPrimCone := (hKeB 2 (by decide)).mp hc; ct_l64 lbz0
                    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
                      m = ml ∧ v = BitVec.ofInt 64 (b.z0.natAbs : Int))
                    · rintro _Jaz0 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                      c0_hfast_nogrp; ct_l64 lbz1
                      apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
                        m = ml ∧ v = BitVec.ofInt 64 (b.z1.natAbs : Int))
                      · rintro _Jaz1 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                        c0_hfast_nogrp
                        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
                          m = ml ∧ v = BitVec.ofInt 64 (max b.z0.natAbs b.z1.natAbs : Int))
                        · rintro _Jzm ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                          c0_hfast_nogrp; ct_l64 lbr1; ct_l64 lbr2
                          exact hJrn _ _ ⟨rfl, by dsimp only [rNum]; simp only [hkb2, ↓reduceIte]
                                                  rw [vkCad3d_bv64_ofInt_mul]; congr 2; omega,
                            by dsimp only [rDen]; simp only [hkb2, ↓reduceIte]⟩
                        · intro _Jzm hJzm; c0_hfast_nogrp
                          · exact hJzm _ _ ⟨rfl, (ct_cone_max_bv hbz0B hbz1B).1 hc⟩
                          · exact hJzm _ _ ⟨rfl, (ct_cone_max_bv hbz0B hbz1B).2 hc⟩
                      · intro _Jaz1 hJaz1; c0_hfast_nogrp
                        · exact hJaz1 _ _ ⟨rfl, (ct_abs_bv hbz1R).1 hc⟩
                        · exact hJaz1 _ _ ⟨rfl, (ct_abs_bv hbz1R).2 hc⟩
                    · intro _Jaz0 hJaz0; c0_hfast_nogrp
                      · exact hJaz0 _ _ ⟨rfl, (ct_abs_bv hbz0R).1 hc⟩
                      · exact hJaz0 _ _ ⟨rfl, (ct_abs_bv hbz0R).2 hc⟩
                  · have hkbNe2 : b.kind ≠ vkCad3dPrimCone :=
                      fun h => hc ((hKeB 2 (by decide)).mpr h)
                    exact hJrn _ _ ⟨rfl, by dsimp only [rNum]; simp only [hkbNe2, ↓reduceIte],
                      by dsimp only [rDen]; simp only [hkbNe2, ↓reduceIte]; rfl⟩
              · -- `kb == CYL && ka != BOX`: exact 2-endpoint sphere-enlarged check!
                intro _Jcnb hJcnb; c0_hfast_nogrp
                · rename_i hkb1'
                  have hkb1 : b.kind = vkCad3dPrimCylinder := (hKeB 1 (by decide)).mp hkb1'
                  have hkaNe0 : a.kind ≠ vkCad3dPrimBox := fun h => hc ((hKeA 0 (by decide)).mpr h)
                  have hEndB := ct_cyl_end_bounds hbCb hbwxB hbwyB hbwzB hW2Eq
                  have hEndI := ct_cyl_end_inI64 hbCb hbwxB hbwyB hbwzB hW2Eq
                  let sb : Int := (b.frameScale : Int)
                  have hMsumR : vkCad3dInI64 (b.r1 + epsBv.toInt) := by
                    unfold vkCad3dCoordBound at hEpsM
                    unfold vkCad3dInCoord vkCad3dCoordBound at hbr1B; unfold vkCad3dInI64; omega
                  have hNe0 : (a.kind = vkCad3dPrimBox) = False := eq_false hkaNe0
                  have hCylF : ¬ (b.r1 + epsBv.toInt ≤ vkCad3dCoordBound ∧
                      vkCad3dPtInConvexPrimBool a (sb * b.cx + b.z0 * b.wx)
                        (sb * b.cy + b.z0 * b.wy) (sb * b.cz + b.z0 * b.wz)
                        (b.r1 + epsBv.toInt) b.frameScale = true ∧
                      vkCad3dPtInConvexPrimBool a (sb * b.cx + b.z1 * b.wx)
                        (sb * b.cy + b.z1 * b.wy) (sb * b.cz + b.z1 * b.wz)
                        (b.r1 + epsBv.toInt) b.frameScale = true) → Q (3#64, ()) m :=
                    fun hBad => hF3.val fun h => by
                      have hB' := h.2.2.2.2.2
                      simp only [hkb1, ne_eq, hNe0, not_false_eq_true, and_self, ↓reduceIte] at hB'
                      exact hBad hB'.2.2.2.2.2.2.2
                  ct_l64 lbcx; ct_l64 lbz0; ct_l64 lbwx; ct_l64 lbcy; ct_l64 lbz0; ct_l64 lbwy
                  ct_l64 lbcz; ct_l64 lbz0; ct_l64 lbwz; ct_l64 lbcx; ct_l64 lbz1; ct_l64 lbwx
                  ct_l64 lbcy; ct_l64 lbz1; ct_l64 lbwy; ct_l64 lbcz; ct_l64 lbz1; ct_l64 lbwz
                  ct_l64 lbr1
                  · rw [← hEpsEq, vkCad3d_bv64_ofInt_add] at hc
                    have hMle := (vkCad3d_bv64_sle_iff hMsumR h16kR).mp hc
                    ct_l64 lsb; apply wp_call_of_spec; apply hPtIn
                    dsimp only [vals, Arg.val, vkCad3dPtInConvexPrimSpec]
                    refine ⟨a, hAro, haVal, fun _ _ => ?_, ?_⟩
                    · rw [hsbN, hSbBv]; simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
                      rw [vkCad3d_bv64_ofInt_toInt hEndI.1, vkCad3d_bv64_ofInt_toInt hEndI.2.1,
                        vkCad3d_bv64_ofInt_toInt hEndI.2.2.1]
                      exact ⟨hEndB.1.1, hEndB.1.2, hEndB.2.1.1, hEndB.2.1.2,
                        hEndB.2.2.1.1, hEndB.2.2.1.2⟩
                    · rw [hsbN, hSbBv, ← hEpsEq]
                      simp only [vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
                      rw [vkCad3d_bv64_ofInt_toInt hEndI.1, vkCad3d_bv64_ofInt_toInt hEndI.2.1,
                        vkCad3d_bv64_ofInt_toInt hEndI.2.2.1, vkCad3d_bv64_ofInt_toInt hMsumR]
                      c0_hfast_nogrp
                      · have hIn0 := ct_bool_true_of_ne0 hc
                        ct_l64 lsb; apply wp_call_of_spec; apply hPtIn
                        dsimp only [vals, Arg.val, vkCad3dPtInConvexPrimSpec]
                        refine ⟨a, hAro, haVal, fun _ _ => ?_, ?_⟩
                        · rw [hsbN, vkCad3d_bv64_ofInt_toInt hEndI.2.2.2.1,
                            vkCad3d_bv64_ofInt_toInt hEndI.2.2.2.2.1,
                            vkCad3d_bv64_ofInt_toInt hEndI.2.2.2.2.2]
                          exact ⟨hEndB.2.2.2.1.1, hEndB.2.2.2.1.2, hEndB.2.2.2.2.1.1,
                            hEndB.2.2.2.2.1.2, hEndB.2.2.2.2.2.1, hEndB.2.2.2.2.2.2⟩
                        · rw [hsbN, vkCad3d_bv64_ofInt_toInt hEndI.2.2.2.1,
                            vkCad3d_bv64_ofInt_toInt hEndI.2.2.2.2.1,
                            vkCad3d_bv64_ofInt_toInt hEndI.2.2.2.2.2,
                            vkCad3d_bv64_ofInt_toInt hMsumR]
                          c0_hfast_nogrp
                          · exact hOk1.val ⟨hEps0, hEpsM, haVal, hbCb, hKbLe, by
                              simp only [hkb1, ne_eq, hNe0, not_false_eq_true, and_self, ↓reduceIte]
                              exact ⟨hR1Pos, hZlt, fun h => absurd h (by decide), hbwxB, hbwyB,
                                hbwzB, hW2Eq, hMle, hIn0, ct_bool_true_of_ne0 hc⟩⟩
                          · exact hCylF fun h => by
                              rw [ct_bool_false_of_eq0 hc] at h; exact absurd h.2.2 (by decide)
                      · exact hCylF fun h => by
                          rw [ct_bool_false_of_eq0 hc] at h; exact absurd h.2.1 (by decide)
                  · rw [← hEpsEq, vkCad3d_bv64_ofInt_add] at hc
                    have hMGt := ct_sle_false_lt hMsumR h16kR hc
                    exact hCylF fun h => by have := h.1; unfold vkCad3dCoordBound at this; omega
                · exact hJcnb _ _ ⟨rfl, fun h => h.2 ((hKeA 0 (by decide)).mp hc)⟩
                · exact hJcnb _ _ ⟨rfl, fun h => hc ((hKeB 1 (by decide)).mpr h.1)⟩
            · intro _Jcn hJcn; c0_hfast_nogrp
              · have hkb2 : b.kind = vkCad3dPrimCone := (hKeB 2 (by decide)).mp hc; ct_l64 lbr2
                · have hLe0 := (vkCad3d_bv64_sle_iff hbr2R h0R).mp hc
                  exact hF3.val fun h => by
                    have hB' := h.2.2.2.2.2
                    simp only [hNotBox, hkbNe3, hNotTor, ↓reduceIte] at hB'
                    have := hB'.2.2.1 hkb2; omega
                · exact hJcn _ _ ⟨rfl, fun _ => ct_sle_false_lt hbr2R h0R hc⟩
              · exact hJcn _ _ ⟨rfl, fun h => absurd ((hKeB 2 (by decide)).mpr h) hc⟩
          · intro _JccOr hJccOr; c0_hfast_nogrp
            · exact hJccOr _ _ ⟨rfl, Or.inl ((hKeB 1 (by decide)).mp hc)⟩
            · exact hJccOr _ _ ⟨rfl, Or.inr ((hKeB 2 (by decide)).mp hc)⟩
            · rename_i hN1
              exact hJbcc _ _ ⟨rfl, fun h => False.elim (h.elim
                (fun h1 => hN1 ((hKeB 1 (by decide)).mpr h1))
                (fun h2 => hc ((hKeB 2 (by decide)).mpr h2)))⟩
      · -- `kb == TORUS` (`4`)
        intro _Jbtor hJbtor; c0_hfast_nogrp
        · have hkb4 : b.kind = vkCad3dPrimTorus := (hKeB 4 (by decide)).mp hc
          have hTne0 : vkCad3dPrimTorus ≠ vkCad3dPrimBox := by decide
          have hTne3 : vkCad3dPrimTorus ≠ vkCad3dPrimSphere := by decide
          ct_l64 lbr2
          · have hLe0 := (vkCad3d_bv64_sle_iff hbr2R h0R).mp hc
            exact hF3.val fun h => by
              have hB' := h.2.2.2.2.2; simp only [hkb4, hTne0, hTne3, ↓reduceIte] at hB'; omega
          ct_l64 lbr2; ct_l64 lbr1
          · have hGe := (vkCad3d_bv64_sle_iff hbr1R hbr2R).mp hc
            exact hF3.val fun h => by
              have hB' := h.2.2.2.2.2; simp only [hkb4, hTne0, hTne3, ↓reduceIte] at hB'; omega
          · rename_i hR2Pos0 hR2Lt0
            have hR2Pos : 0 < b.r2 := ct_sle_false_lt hbr2R h0R hR2Pos0
            have hR2Lt : b.r2 < b.r1 := ct_sle_false_lt hbr1R hbr2R hR2Lt0
            have hka3 : a.kind = vkCad3dPrimSphere := (hKeA 3 (by decide)).mp hc
            have hMsumR : vkCad3dInI64 (b.r1 + b.r2 + epsBv.toInt) := by
              unfold vkCad3dCoordBound at hEpsM
              unfold vkCad3dInCoord vkCad3dCoordBound at hbr1B hbr2B; unfold vkCad3dInI64; omega
            ct_l64 lbr1; ct_l64 lbr2
            · rw [← hEpsEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_add] at hc
              have hMle := (vkCad3d_bv64_sle_iff hMsumR h16kR).mp hc
              ct_l64 lbcx; ct_l64 lbcy; ct_l64 lbcz
              apply wp_call_of_spec; apply hPtIn
              dsimp only [vals, Arg.val, vkCad3dPtInConvexPrimSpec]
              refine ⟨a, hAro, haVal, fun _ _ => ?_, ?_⟩
              · rw [vkCad3d_bv64_ofInt_toInt hbcxR, vkCad3d_bv64_ofInt_toInt hbcyR,
                  vkCad3d_bv64_ofInt_toInt hbczR, show (1 : BitVec 64).toNat = 1 from rfl]
                unfold vkCad3dInCoord vkCad3dCoordBound at hbcxB hbcyB hbczB; omega
              · rw [← hEpsEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_add,
                  vkCad3d_bv64_ofInt_toInt hbcxR, vkCad3d_bv64_ofInt_toInt hbcyR,
                  vkCad3d_bv64_ofInt_toInt hbczR, vkCad3d_bv64_ofInt_toInt hMsumR,
                  show (1 : BitVec 64).toNat = 1 from rfl]
                c0_hfast_nogrp
                · exact hOk1.val ⟨hEps0, hEpsM, haVal, hbCb, hKbLe, by
                    simp only [hkb4, hTne0, hTne3, hka3, ↓reduceIte]
                    exact ⟨hR2Pos, hR2Lt, hMle, ct_bool_true_of_ne0 hc⟩⟩
                · exact hF3.val fun h => by
                    have hB' := h.2.2.2.2.2; simp only [hkb4, hTne0, hTne3, hka3, ↓reduceIte] at hB'
                    rw [ct_bool_false_of_eq0 hc] at hB'; exact absurd hB'.2.2.2 (by decide)
            · rw [← hEpsEq, vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_add] at hc
              have hMGt := ct_sle_false_lt hMsumR h16kR hc
              exact hF3.val fun h => by
                have hB' := h.2.2.2.2.2; simp only [hkb4, hTne0, hTne3, hka3, ↓reduceIte] at hB'
                have := hB'.2.2.1; unfold vkCad3dCoordBound at this; omega
          · rename_i hR2Pos0 hR2Lt0
            have hR2Pos : 0 < b.r2 := ct_sle_false_lt hbr2R h0R hR2Pos0
            have hR2Lt : b.r2 < b.r1 := ct_sle_false_lt hbr1R hbr2R hR2Lt0
            have hkaNe3 : a.kind ≠ vkCad3dPrimSphere := fun h => hc ((hKeA 3 (by decide)).mpr h)
            have hTIff := ct_tor_bbox_of_false hbCb hkb4 hbbmxR hbbMxR hbbmyR hbbMyR hbbmzR hbbMzR
            have hTf := fun {x : Bool} (hf : vkCad3dPrimBBoxEncloses b → x = false)
                (ht : x = true) => hF3.val fun h => by
              have hB' := h.2.2.2.2.2; simp only [hkb4, hTne0, hTne3, hkaNe3, ↓reduceIte] at hB'
              exact Bool.noConfusion (ht.symm.trans (hf hB'.2.2.1))
            ct_l64 lbr1; ct_l64 lbr2; ct_l64 lbbmx; ct_l64 lbcx
            · exact hTf (fun h => (hTIff.mpr h).1) hc
            ct_l64 lbbMx; ct_l64 lbcx; · exact hTf (fun h => (hTIff.mpr h).2.1) hc
            ct_l64 lbbmy; ct_l64 lbcy; · exact hTf (fun h => (hTIff.mpr h).2.2.1) hc
            ct_l64 lbbMy; ct_l64 lbcy; · exact hTf (fun h => (hTIff.mpr h).2.2.2.1) hc
            ct_l64 lbbmz; ct_l64 lbcz; · exact hTf (fun h => (hTIff.mpr h).2.2.2.2.1) hc
            ct_l64 lbbMz; ct_l64 lbcz; · exact hTf (fun h => (hTIff.mpr h).2.2.2.2.2) hc
            rename_i t0 t1 t2 t3 t4
            exact hJbtor _ _ ⟨rfl, fun _ =>
              ⟨hR2Pos, hR2Lt, hkaNe3, hTIff.mp ⟨t0, t1, t2, t3, t4, hc⟩⟩⟩
        · exact hJbtor _ _ ⟨rfl, fun h => absurd ((hKeB 4 (by decide)).mpr h) hc⟩
    · -- `kb == BOX` check
      intro _Jbbx hJbbx; c0_hfast_nogrp
      · have hkb0 : b.kind = vkCad3dPrimBox := (hKeB 0 (by decide)).mp hc
        have hBxF := fun (hN : ¬ (b.bminX < b.bmaxX ∧ b.bminY < b.bmaxY ∧ b.bminZ < b.bmaxZ)) =>
          hF3.val fun h => by
            have hB' := h.2.2.2.2.2; simp only [hkb0, ↓reduceIte] at hB'
            exact hN ⟨hB'.1, hB'.2.1, hB'.2.2.1⟩
        ct_l64 lbbmx; ct_l64 lbbMx
        · exact hBxF fun h => by have := (vkCad3d_bv64_sle_iff hbbMxR hbbmxR).mp hc; omega
        ct_l64 lbbmy; ct_l64 lbbMy
        · exact hBxF fun h => by have := (vkCad3d_bv64_sle_iff hbbMyR hbbmyR).mp hc; omega
        ct_l64 lbbmz; ct_l64 lbbMz
        · exact hBxF fun h => by have := (vkCad3d_bv64_sle_iff hbbMzR hbbmzR).mp hc; omega
        rename_i bx0 by0; exact hJbbx _ _ ⟨rfl, fun _ => ⟨ct_sle_false_lt hbbMxR hbbmxR bx0,
          ct_sle_false_lt hbbMyR hbbmyR by0, ct_sle_false_lt hbbMzR hbbmzR hc⟩⟩
      · exact hJbbx _ _ ⟨rfl, fun h => absurd ((hKeB 0 (by decide)).mpr h) hc⟩
#assert_std3 vkCad3d_check_convex_containment_wp

end LeanQbe.T.Examples.BRep.Proofs
