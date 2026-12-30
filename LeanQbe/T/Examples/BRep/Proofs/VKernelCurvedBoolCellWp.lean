/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolConicWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCurveWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCsgWp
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
# FrameCalc V2.10 Layer 3 UV Cell Lift & Classify WP Proof (`12`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedBoolCellWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `100%` `#assert_std3`) WP proof for Fn `12`:
12. `vkcb_lift_uv_and_classify_cells_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. UV Lift & Read-Only Frame Helpers -/

private theorem wp_while_nat {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {init : Tup (Arg Val) ts}
    (I : Tup Val ts → Mem 64 → Prop) (V : Tup Val ts → Mem 64 → Nat)
    (hInit : I (vals init) m)
    (hStep : ∀ (J : Cont ts) (xs : Tup Val ts) (ml : Mem 64), I xs ml →
      (∀ ys ml', I ys ml' ∧ V ys ml' < V xs ml → J ys ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) ml) :
    wp Γ Q X (Expr.group (sig := [ts]) bodies (fun Js => Expr.jump Js.1 init)) m :=
  LeanQbe.T.FC.Ext.wp_loop_inv I V
    (fun _ hJ => hJ (vals init) m hInit)
    (fun J xs ml hi ih => hStep J xs ml hi fun ys ml' ⟨hi', hlt⟩ => ih ys ml' hlt hi')

private theorem vkcb_wp_passthru4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64, i64, i64, i64]}
    {body : Tup Cont [[i64, i64, i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64, i64, i64, i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()))
        Blocks.nil) body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkcb_plane_uv_shift_ok {x : Int} {q : Nat} (hx : vkcbInI64 x) (hq1 : 1 ≤ q)
    (hq8 : q ≤ 8)
    (h : ¬ BitVec.toNat (4096#64) * (q % 2 ^ 64) % 2 ^ 64 * BitVec.toNat (2#64) % 2 ^ 64 <
      ((BitVec.ofInt 64 x).toNat + BitVec.toNat (4096#64) * (q % 2 ^ 64)) % 2 ^ 64) :
    -(4096 * (q : Int)) ≤ x ∧ x ≤ 4096 * (q : Int) := by
  have hB : 4096 * q < 2 ^ 60 := by omega
  have h4096 : BitVec.toNat (4096#64) = 4096 := rfl
  have h2 : BitVec.toNat (2#64) = 2 := rfl
  rw [h4096, h2, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4096 * q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4096 * q * 2 < 2 ^ 64)] at h
  have h' : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * (4096 * q))) <
      ((BitVec.ofInt 64 x).toNat + BitVec.toNat (BitVec.ofNat 64 (4096 * q))) % 2 ^ 64 := by
    rw [vkcb_bv64_ofNat_toNat (by omega), vkcb_bv64_ofNat_toNat (by omega)]; omega
  have hRes := vkcb_bv64_shift_ok hx hB h'; omega

private theorem vkcb_plane_uv_shift_fail {x : Int} {q : Nat} (hx : vkcbInI64 x) (hq1 : 1 ≤ q)
    (hq8 : q ≤ 8)
    (h : BitVec.toNat (4096#64) * (q % 2 ^ 64) % 2 ^ 64 * BitVec.toNat (2#64) % 2 ^ 64 <
      ((BitVec.ofInt 64 x).toNat + BitVec.toNat (4096#64) * (q % 2 ^ 64)) % 2 ^ 64) :
    ¬ (-(4096 * (q : Int)) ≤ x ∧ x ≤ 4096 * (q : Int)) := by
  have hB : 4096 * q < 2 ^ 60 := by omega
  have h4096 : BitVec.toNat (4096#64) = 4096 := rfl
  have h2 : BitVec.toNat (2#64) = 2 := rfl
  rw [h4096, h2, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4096 * q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4096 * q * 2 < 2 ^ 64)] at h
  have h' : BitVec.toNat (BitVec.ofNat 64 (2 * (4096 * q))) <
      ((BitVec.ofInt 64 x).toNat + BitVec.toNat (BitVec.ofNat 64 (4096 * q))) % 2 ^ 64 := by
    rw [vkcb_bv64_ofNat_toNat (by omega), vkcb_bv64_ofNat_toNat (by omega)]; omega
  have hRes := vkcb_bv64_shift_fail hx hB h'
  intro hIn; exact hRes ⟨by omega, by omega⟩

private theorem vkcb_sol_ro_frame {solPtr : BitVec 64} {sol : VkabSolidDescModel}
    {mR mRest : Mem 64} {P : Mem 64 → Prop}
    (hEqR : (Eq mR ⋆ P) mRest) (hSolRo : VkcbSolidDescRoAt solPtr sol mR) :
    VkcbSolidDescRoAt solPtr sol mRest := by
  rcases hSolRo with ⟨sp, np, a1, a2, a3, a4, l1, l2, l3, l4, hS, hN⟩
  refine ⟨sp, np, a1, a2, a3, a4, loadVal_frame hEqR l1, loadVal_frame hEqR l2,
    loadVal_frame hEqR l3, loadVal_frame hEqR l4, ?_, ?_⟩
  · intro i hi
    exact ⟨(hS i hi).1, vkcb_surfRoAt_of_eq (fperm% hEqR : (P ⋆ Eq mR) mRest) (hS i hi).2⟩
  · intro i hi
    rcases hN i hi with ⟨b1, b2, b3, b4, b5, b6, m1, m2, m3, m4, m5, m6⟩
    exact ⟨b1, b2, b3, b4, b5, b6, loadVal_frame hEqR m1, loadVal_frame hEqR m2,
      loadVal_frame hEqR m3, loadVal_frame hEqR m4, loadVal_frame hEqR m5, loadVal_frame hEqR m6⟩

private theorem vkcb_lift_kind_eq {k m : Nat}
    (hkZ : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k)
    (hc : BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 m)
    (hm64 : m < 2 ^ 64 := by decide) : k = m := by
  have e := congrArg BitVec.toNat hc
  rw [hkZ, vkcb_bv64_ofNat_toNat hm64] at e; exact e

private theorem vkcb_lift_torus_kind {k : Nat} (hkLe : k ≤ vkabSurfTorus)
    (hkZ : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k)
    (h0 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 0#64)
    (h1 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 1#64)
    (h2 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 2#64)
    (h3 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 3#64) : k = vkabSurfTorus := by
  have hn0 : k ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  have hn1 : k ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  have hn2 : k ≠ 2 := fun e => h2 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  have hn3 : k ≠ 3 := fun e => h3 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  unfold vkabSurfTorus at hkLe ⊢; omega

private theorem vkcb_lift_uv_hom_bounds {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hS : VkabSurfValid s) (hq1 : 1 ≤ c.qUv) (hqMax : c.qUv ≤ 8)
    (hUvB :
      if s.kind = vkabSurfPlane then
        (let b : Int := vkcbUvPlaneBound * (c.qUv : Int);
         -b ≤ c.uNum ∧ c.uNum ≤ b ∧ -b ≤ c.vNum ∧ c.vNum ≤ b)
      else if s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfCone then
        -vkcbUvAngleBound ≤ c.uNum ∧ c.uNum ≤ vkcbUvAngleBound ∧
        -vkcbUvAxialBound ≤ c.vNum ∧ c.vNum ≤ vkcbUvAxialBound
      else
        -vkcbUvAngleBound ≤ c.uNum ∧ c.uNum ≤ vkcbUvAngleBound ∧
        -vkcbUvAngleBound ≤ c.vNum ∧ c.vNum ≤ vkcbUvAngleBound) :
    (vkcbLiftUvHom s c).2.2.2 < 2 ^ 64 ∧
    vkcbInI64 (vkcbLiftUvHom s c).1 ∧
    vkcbInI64 (vkcbLiftUvHom s c).2.1 ∧
    vkcbInI64 (vkcbLiftUvHom s c).2.2.1 := by
  rcases hS with ⟨_, _, hsc1, hscM, hcx, hcy, hcz, hux, huy, huz, hvx, hvy, hvz,
    hwx, hwy, hwz, hr1, hr2, _, _, _, _, _, _, _, _, _, _⟩
  unfold vkabInCoord vkabInFrame vkabCoordBound vkabFrameScaleMax vkabFrameScaleMaxI
    vkcbUvPlaneBound vkcbUvAngleBound vkcbUvAxialBound at *
  have hComb : ∀ (a1 a2 a3 : Int) (w0 : Nat),
      (-(2 ^ 42 : Int) ≤ a1 ∧ a1 ≤ 2 ^ 42) → (-(2 ^ 42 : Int) ≤ a2 ∧ a2 ≤ 2 ^ 42) →
      (-(2 ^ 42 : Int) ≤ a3 ∧ a3 ≤ 2 ^ 42) → w0 ≤ 4160 * 4160 →
      w0 * s.frameScale < 2 ^ 64 ∧
      vkcbInI64 (((w0 * s.frameScale : Nat) : Int) * s.cx + a1 * s.ux + a2 * s.vx + a3 * s.wx) ∧
      vkcbInI64 (((w0 * s.frameScale : Nat) : Int) * s.cy + a1 * s.uy + a2 * s.vy + a3 * s.wy) ∧
      vkcbInI64 (((w0 * s.frameScale : Nat) : Int) * s.cz + a1 * s.uz + a2 * s.vz + a3 * s.wz) := by
    intro a1 a2 a3 w0 ha1 ha2 ha3 hw0
    have hq3Le : w0 * s.frameScale ≤ 4160 * 4160 * 1024 := Nat.mul_le_mul hw0 hscM
    have hq3B : -(4160 * 4160 * 1024 : Int) ≤ ((w0 * s.frameScale : Nat) : Int) ∧
        ((w0 * s.frameScale : Nat) : Int) ≤ 4160 * 4160 * 1024 := ⟨by omega, by omega⟩
    have := vkcb_surf_prod_bound hq3B hcx; have := vkcb_surf_prod_bound ha1 hux
    have := vkcb_surf_prod_bound ha2 hvx; have := vkcb_surf_prod_bound ha3 hwx
    have := vkcb_surf_prod_bound hq3B hcy; have := vkcb_surf_prod_bound ha1 huy
    have := vkcb_surf_prod_bound ha2 hvy; have := vkcb_surf_prod_bound ha3 hwy
    have := vkcb_surf_prod_bound hq3B hcz; have := vkcb_surf_prod_bound ha1 huz
    have := vkcb_surf_prod_bound ha2 hvz; have := vkcb_surf_prod_bound ha3 hwz
    exact ⟨by omega, by unfold vkcbInI64; omega, by unfold vkcbInI64; omega,
      by unfold vkcbInI64; omega⟩
  have hq2B : -(64 : Int) ≤ (c.qUv : Int) * (c.qUv : Int) ∧ (c.qUv : Int) * (c.qUv : Int) ≤ 64 :=
    vkcb_surf_prod_bound (A := 8) (B := 8) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  unfold vkcbLiftUvHom
  by_cases h0 : s.kind = vkabSurfPlane
  · simp only [h0, ↓reduceIte] at hUvB ⊢
    exact hComb _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  · simp only [h0, ↓reduceIte] at hUvB ⊢
    by_cases h1 : s.kind = vkabSurfCylinder
    · simp only [h1, true_or, ↓reduceIte] at hUvB ⊢
      have hu2 := vkcb_surf_prod_bound (A := 64) (B := 64) ⟨hUvB.1, hUvB.2.1⟩ ⟨hUvB.1, hUvB.2.1⟩
      have ha1 := vkcb_surf_prod_bound (vkcb_surf_prod_bound hr1 (b := (c.qUv : Int)) (B := 8)
        ⟨by omega, by omega⟩) (b := (c.qUv : Int) * (c.qUv : Int) - c.uNum * c.uNum) (B := 4160)
        ⟨by omega, by omega⟩
      have ha2 := vkcb_surf_prod_bound (vkcb_surf_prod_bound (a := 2 * s.r1) (A := 32768)
        ⟨by omega, by omega⟩ hq2B) (B := 64) ⟨hUvB.1, hUvB.2.1⟩
      have ha3 := vkcb_surf_prod_bound (A := 4096) (b := (c.qUv : Int) * (c.qUv : Int) +
        c.uNum * c.uNum) (B := 4160) ⟨hUvB.2.2.1, hUvB.2.2.2⟩ ⟨by omega, by omega⟩
      have hw0 : c.qUv * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat ≤ 8 * 4160 :=
        Nat.mul_le_mul hqMax (by omega)
      exact hComb _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · simp only [h1, false_or, ↓reduceIte] at hUvB ⊢
      by_cases h2 : s.kind = vkabSurfCone
      · simp only [h2, ↓reduceIte] at hUvB ⊢
        have hu2 := vkcb_surf_prod_bound (A := 64) (B := 64) ⟨hUvB.1, hUvB.2.1⟩ ⟨hUvB.1, hUvB.2.1⟩
        have hr1v := vkcb_surf_prod_bound hr1 (B := 4096) ⟨hUvB.2.2.1, hUvB.2.2.2⟩
        have hr2v := vkcb_surf_prod_bound hr2 (B := 4096) ⟨hUvB.2.2.1, hUvB.2.2.2⟩
        have ha1 := vkcb_surf_prod_bound hr1v (b := (c.qUv : Int) * (c.qUv : Int) -
          c.uNum * c.uNum) (B := 4160) ⟨by omega, by omega⟩
        have ha2 := vkcb_surf_prod_bound (vkcb_surf_prod_bound (a := 2 * (s.r1 * c.vNum))
          (A := 2 * (16384 * 4096)) ⟨by omega, by omega⟩ (b := (c.qUv : Int)) (B := 8)
          ⟨by omega, by omega⟩) (B := 64) ⟨hUvB.1, hUvB.2.1⟩
        have ha3 := vkcb_surf_prod_bound hr2v (b := (c.qUv : Int) * (c.qUv : Int) +
          c.uNum * c.uNum) (B := 4160) ⟨by omega, by omega⟩
        have hw0 : c.qUv * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat ≤ 8 * 4160 :=
          Nat.mul_le_mul hqMax (by omega)
        have hEq2 : 2 * s.r1 * c.vNum * (c.qUv : Int) * c.uNum =
            2 * (s.r1 * c.vNum) * (c.qUv : Int) * c.uNum := by grind
        rw [hEq2]
        exact hComb _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ (by omega)
      · simp only [h2, ↓reduceIte] at hUvB ⊢
        have hu2 := vkcb_surf_prod_bound (A := 64) (B := 64) ⟨hUvB.1, hUvB.2.1⟩ ⟨hUvB.1, hUvB.2.1⟩
        have hv2 := vkcb_surf_prod_bound (A := 64) (B := 64)
          ⟨hUvB.2.2.1, hUvB.2.2.2⟩ ⟨hUvB.2.2.1, hUvB.2.2.2⟩
        by_cases h3 : s.kind = vkabSurfSphere
        · simp only [h3, ↓reduceIte]
          have ha1 := vkcb_surf_prod_bound (vkcb_surf_prod_bound (a := 2 * s.r1) (A := 32768)
            ⟨by omega, by omega⟩ (b := (c.qUv : Int)) (B := 8) ⟨by omega, by omega⟩)
            (B := 64) ⟨hUvB.1, hUvB.2.1⟩
          have ha2 := vkcb_surf_prod_bound (vkcb_surf_prod_bound (a := 2 * s.r1) (A := 32768)
            ⟨by omega, by omega⟩ (b := (c.qUv : Int)) (B := 8) ⟨by omega, by omega⟩)
            (B := 64) ⟨hUvB.2.2.1, hUvB.2.2.2⟩
          have ha3 := vkcb_surf_prod_bound hr1 (b := (c.qUv : Int) * (c.qUv : Int) -
            c.uNum * c.uNum - c.vNum * c.vNum) (B := 8256) ⟨by omega, by omega⟩
          exact hComb _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            (by omega)
        · simp only [h3, ↓reduceIte]
          have hr1p := vkcb_surf_prod_bound hr1 (b := (c.qUv : Int) * (c.qUv : Int) +
            c.vNum * c.vNum) (B := 4160) ⟨by omega, by omega⟩
          have hr2m := vkcb_surf_prod_bound hr2 (b := (c.qUv : Int) * (c.qUv : Int) -
            c.vNum * c.vNum) (B := 4160) ⟨by omega, by omega⟩
          have hreff : -(2 * (16384 * 4160)) ≤ s.r1 * ((c.qUv : Int) * (c.qUv : Int) +
              c.vNum * c.vNum) + s.r2 * ((c.qUv : Int) * (c.qUv : Int) - c.vNum * c.vNum) ∧
              s.r1 * ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum) +
              s.r2 * ((c.qUv : Int) * (c.qUv : Int) - c.vNum * c.vNum) ≤ 2 * (16384 * 4160) := by
            omega
          have ha1 := vkcb_surf_prod_bound hreff (b := (c.qUv : Int) * (c.qUv : Int) -
            c.uNum * c.uNum) (B := 4160) ⟨by omega, by omega⟩
          have h2qu := vkcb_surf_prod_bound (a := 2 * (c.qUv : Int)) (A := 16) ⟨by omega, by omega⟩
            (B := 64) ⟨hUvB.1, hUvB.2.1⟩
          have ha2 := vkcb_surf_prod_bound hreff h2qu
          have h2qv := vkcb_surf_prod_bound (a := 2 * (c.qUv : Int)) (A := 16) ⟨by omega, by omega⟩
            (B := 64) ⟨hUvB.2.2.1, hUvB.2.2.2⟩
          have ha3 := vkcb_surf_prod_bound (vkcb_surf_prod_bound hr2 h2qv)
            (b := (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum) (B := 4160) ⟨by omega, by omega⟩
          have hw0 : ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat *
              ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum).toNat ≤ 4160 * 4160 :=
            Nat.mul_le_mul (by omega) (by omega)
          exact hComb _ _ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw0

private def vkcbUvInRange (s : VkabSurfModel) (c : VkcbUvCellModel) : Prop :=
  if s.kind = vkabSurfPlane then
    (let b : Int := vkcbUvPlaneBound * (c.qUv : Int);
     -b ≤ c.uNum ∧ c.uNum ≤ b ∧ -b ≤ c.vNum ∧ c.vNum ≤ b)
  else if s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfCone then
    -vkcbUvAngleBound ≤ c.uNum ∧ c.uNum ≤ vkcbUvAngleBound ∧
    -vkcbUvAxialBound ≤ c.vNum ∧ c.vNum ≤ vkcbUvAxialBound
  else
    -vkcbUvAngleBound ≤ c.uNum ∧ c.uNum ≤ vkcbUvAngleBound ∧
    -vkcbUvAngleBound ≤ c.vNum ∧ c.vNum ≤ vkcbUvAngleBound

private def vkcbLiftMatch (s : VkabSurfModel) (c : VkcbUvCellModel)
    (a1Bv a2Bv a3Bv w0Bv : BitVec 64) : Prop :=
  let hom := vkcbLiftUvHom s c
  vkcbUvInRange s c ∧
  w0Bv * BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64 hom.2.2.2 ∧
  (w0Bv * BitVec.ofNat 64 s.frameScale) * BitVec.ofInt 64 s.cx +
    a1Bv * BitVec.ofInt 64 s.ux + a2Bv * BitVec.ofInt 64 s.vx +
    a3Bv * BitVec.ofInt 64 s.wx = BitVec.ofInt 64 hom.1 ∧
  (w0Bv * BitVec.ofNat 64 s.frameScale) * BitVec.ofInt 64 s.cy +
    a1Bv * BitVec.ofInt 64 s.uy + a2Bv * BitVec.ofInt 64 s.vy +
    a3Bv * BitVec.ofInt 64 s.wy = BitVec.ofInt 64 hom.2.1 ∧
  (w0Bv * BitVec.ofNat 64 s.frameScale) * BitVec.ofInt 64 s.cz +
    a1Bv * BitVec.ofInt 64 s.uz + a2Bv * BitVec.ofInt 64 s.vz +
    a3Bv * BitVec.ofInt 64 s.wz = BitVec.ofInt 64 hom.2.2.1

private theorem vkcb_lift_match_of_int {s : VkabSurfModel} {c : VkcbUvCellModel}
    {a1 a2 a3 : Int} {w0Bv : BitVec 64} {q3 : Nat}
    (hUv : vkcbUvInRange s c)
    (hW : w0Bv * BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64 q3)
    (hQ : (vkcbLiftUvHom s c).2.2.2 = q3)
    (hX : (vkcbLiftUvHom s c).1 = (q3 : Int) * s.cx + a1 * s.ux + a2 * s.vx + a3 * s.wx)
    (hY : (vkcbLiftUvHom s c).2.1 = (q3 : Int) * s.cy + a1 * s.uy + a2 * s.vy + a3 * s.wy)
    (hZ : (vkcbLiftUvHom s c).2.2.1 = (q3 : Int) * s.cz + a1 * s.uz + a2 * s.vz + a3 * s.wz) :
    vkcbLiftMatch s c (BitVec.ofInt 64 a1) (BitVec.ofInt 64 a2) (BitVec.ofInt 64 a3) w0Bv := by
  refine ⟨hUv, hQ ▸ hW, ?_, ?_, ?_⟩
  · rw [hW, hX, ← BitVec.ofInt_natCast]; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
  · rw [hW, hY, ← BitVec.ofInt_natCast]; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
  · rw [hW, hZ, ← BitVec.ofInt_natCast]; simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]

private theorem vkcb_toNat_bv64 {x : Int} (h0 : 0 ≤ x) (hx : x < 2 ^ 63) :
    BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  rw [← BitVec.ofInt_natCast]; congr 1; omega

private theorem vkcb_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega); grind

private theorem vkcb_lift_cyl_ok {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfCylinder) (hq1 : 1 ≤ c.qUv) (hqM : c.qUv ≤ 8)
    (hun : -64 ≤ c.uNum ∧ c.uNum ≤ 64) (hvn : -4096 ≤ c.vNum ∧ c.vNum ≤ 4096) :
    vkcbLiftMatch s c
      (BitVec.ofInt 64 (s.r1 * (c.qUv : Int) * ((c.qUv : Int) * (c.qUv : Int) - c.uNum * c.uNum)))
      (BitVec.ofInt 64 (2 * s.r1 * ((c.qUv : Int) * (c.qUv : Int)) * c.uNum))
      (BitVec.ofInt 64 (c.vNum * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum)))
      (BitVec.ofInt 64 ((c.qUv : Int) * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum))) := by
  have hq2 := vkcb_surf_prod_bound (A := 8) (B := 8) (a := (c.qUv : Int)) (b := (c.qUv : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hu2 := vkcb_surf_prod_bound hun hun
  have hnn : 0 ≤ (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum :=
    Int.add_nonneg (vkcb_sq_nonneg _) (vkcb_sq_nonneg _)
  have hw0 : BitVec.ofInt 64 ((c.qUv : Int) * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum)) *
      BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64
      (c.qUv * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat * s.frameScale) := by
    rw [← vkcb_bv64_ofInt_mul, show BitVec.ofInt 64 (c.qUv : Int) = BitVec.ofNat 64 c.qUv from rfl,
      vkcb_toNat_bv64 hnn (by omega), ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
  exact vkcb_lift_match_of_int
    (by unfold vkcbUvInRange; simp [hk, vkabSurfPlane, vkabSurfCylinder]
        exact ⟨hun.1, hun.2, hvn.1, hvn.2⟩) hw0
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder])

private theorem vkcb_lift_cone_ok {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfCone) (hq1 : 1 ≤ c.qUv) (hqM : c.qUv ≤ 8)
    (hun : -64 ≤ c.uNum ∧ c.uNum ≤ 64) (hvn : -4096 ≤ c.vNum ∧ c.vNum ≤ 4096) :
    vkcbLiftMatch s c
      (BitVec.ofInt 64 (s.r1 * c.vNum * ((c.qUv : Int) * (c.qUv : Int) - c.uNum * c.uNum)))
      (BitVec.ofInt 64 (2 * s.r1 * c.vNum * (c.qUv : Int) * c.uNum))
      (BitVec.ofInt 64 (s.r2 * c.vNum * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum)))
      (BitVec.ofInt 64 ((c.qUv : Int) * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum))) := by
  have hq2 := vkcb_surf_prod_bound (A := 8) (B := 8) (a := (c.qUv : Int)) (b := (c.qUv : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hu2 := vkcb_surf_prod_bound hun hun
  have hnn : 0 ≤ (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum :=
    Int.add_nonneg (vkcb_sq_nonneg _) (vkcb_sq_nonneg _)
  have hw0 : BitVec.ofInt 64 ((c.qUv : Int) * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum)) *
      BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64
      (c.qUv * ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat * s.frameScale) := by
    rw [← vkcb_bv64_ofInt_mul, show BitVec.ofInt 64 (c.qUv : Int) = BitVec.ofNat 64 c.qUv from rfl,
      vkcb_toNat_bv64 hnn (by omega), ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
  exact vkcb_lift_match_of_int
    (by unfold vkcbUvInRange; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone]
        exact ⟨hun.1, hun.2, hvn.1, hvn.2⟩) hw0
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone])

private theorem vkcb_lift_sph_ok {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfSphere) (hq1 : 1 ≤ c.qUv) (hqM : c.qUv ≤ 8)
    (hun : -64 ≤ c.uNum ∧ c.uNum ≤ 64) (hvn : -64 ≤ c.vNum ∧ c.vNum ≤ 64) :
    vkcbLiftMatch s c
      (BitVec.ofInt 64 (2 * s.r1 * (c.qUv : Int) * c.uNum))
      (BitVec.ofInt 64 (2 * s.r1 * (c.qUv : Int) * c.vNum))
      (BitVec.ofInt 64 (s.r1 * ((c.qUv : Int) * (c.qUv : Int) - c.uNum * c.uNum - c.vNum * c.vNum)))
      (BitVec.ofInt 64 ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum + c.vNum * c.vNum)) := by
  have hq2 := vkcb_surf_prod_bound (A := 8) (B := 8) (a := (c.qUv : Int)) (b := (c.qUv : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hu2 := vkcb_surf_prod_bound hun hun; have hv2 := vkcb_surf_prod_bound hvn hvn
  have hnn : 0 ≤ (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum + c.vNum * c.vNum :=
    Int.add_nonneg (Int.add_nonneg (vkcb_sq_nonneg _) (vkcb_sq_nonneg _)) (vkcb_sq_nonneg _)
  have hw0 : BitVec.ofInt 64 ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum + c.vNum * c.vNum) *
      BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64
      (((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum + c.vNum * c.vNum).toNat *
        s.frameScale) := by
    rw [vkcb_toNat_bv64 hnn (by omega), ← BitVec.ofNat_mul]
  exact vkcb_lift_match_of_int
    (by unfold vkcbUvInRange
        simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere]
        exact ⟨hun.1, hun.2, hvn.1, hvn.2⟩) hw0
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere])

private theorem vkcb_lift_tor_ok {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfTorus) (hq1 : 1 ≤ c.qUv) (hqM : c.qUv ≤ 8)
    (hun : -64 ≤ c.uNum ∧ c.uNum ≤ 64) (hvn : -64 ≤ c.vNum ∧ c.vNum ≤ 64) :
    vkcbLiftMatch s c
      (BitVec.ofInt 64 ((s.r1 * ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum) +
        s.r2 * ((c.qUv : Int) * (c.qUv : Int) - c.vNum * c.vNum)) *
        ((c.qUv : Int) * (c.qUv : Int) - c.uNum * c.uNum)))
      (BitVec.ofInt 64 ((s.r1 * ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum) +
        s.r2 * ((c.qUv : Int) * (c.qUv : Int) - c.vNum * c.vNum)) *
        (2 * (c.qUv : Int) * c.uNum)))
      (BitVec.ofInt 64 (s.r2 * (2 * (c.qUv : Int) * c.vNum) *
        ((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum)))
      (BitVec.ofInt 64 (((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum) *
        ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum))) := by
  have hq2 := vkcb_surf_prod_bound (A := 8) (B := 8) (a := (c.qUv : Int)) (b := (c.qUv : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hu2 := vkcb_surf_prod_bound hun hun; have hv2 := vkcb_surf_prod_bound hvn hvn
  have hpuNN : 0 ≤ (c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum :=
    Int.add_nonneg (vkcb_sq_nonneg _) (vkcb_sq_nonneg _)
  have hpvNN : 0 ≤ (c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum :=
    Int.add_nonneg (vkcb_sq_nonneg _) (vkcb_sq_nonneg _)
  have hw0 : BitVec.ofInt 64 (((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum) *
      ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum)) * BitVec.ofNat 64 s.frameScale =
      BitVec.ofNat 64 (((c.qUv : Int) * (c.qUv : Int) + c.uNum * c.uNum).toNat *
      ((c.qUv : Int) * (c.qUv : Int) + c.vNum * c.vNum).toNat * s.frameScale) := by
    rw [← vkcb_bv64_ofInt_mul, vkcb_toNat_bv64 hpuNN (by omega), vkcb_toNat_bv64 hpvNN (by omega),
      ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]
  exact vkcb_lift_match_of_int
    (by unfold vkcbUvInRange
        simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfTorus]
        exact ⟨hun.1, hun.2, hvn.1, hvn.2⟩) hw0
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere, vkabSurfTorus])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere, vkabSurfTorus])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere, vkabSurfTorus])
    (by unfold vkcbLiftUvHom; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
      vkabSurfSphere, vkabSurfTorus])

private theorem vkcb_lift_csg_err2_contra {sol : VkabSolidDescModel} {px py pz : Int} {q cap : Nat}
    {rcC : BitVec 64} (hCapGe : sol.nodes.length ≤ cap) (hc : rcC = 2#64)
    (hVb : 1 ≤ q ∧ q ≤ vkcbMaxQ ∧ vkcbInScaledQ q px ∧ vkcbInScaledQ q py ∧
      vkcbInScaledQ q pz ∧ VkcbSolidDescValidForQ sol q)
    (hOkC : (1 ≤ q ∧ q ≤ vkcbMaxQ ∧ vkcbInScaledQ q px ∧ vkcbInScaledQ q py ∧
      vkcbInScaledQ q pz ∧ VkcbSolidDescValidForQ sol q) ∧ sol.nodes.length ≤ cap →
      rcC = BitVec.ofInt 64 (vkcbClassifyCsgQ sol px py pz q)) : False := by
  have hRng := vkcb_classify_csg_q_range sol px py pz q
  have hEq := hOkC ⟨hVb, hCapGe⟩; rw [hc] at hEq
  have hToI := congrArg BitVec.toInt hEq
  rw [vkcb_bv64_ofInt_toInt (by unfold vkcbInI64; omega)] at hToI
  change (2 : Int) = _ at hToI; omega

private theorem vkcb_lift_csg_err5_contra {sol : VkabSolidDescModel} {px py pz : Int} {q cap : Nat}
    {rcC : BitVec 64} (hCapGe : sol.nodes.length ≤ cap) (hc : rcC = 5#64)
    (hOkC : (1 ≤ q ∧ q ≤ vkcbMaxQ ∧ vkcbInScaledQ q px ∧ vkcbInScaledQ q py ∧
      vkcbInScaledQ q pz ∧ VkcbSolidDescValidForQ sol q) ∧ sol.nodes.length ≤ cap →
      rcC = BitVec.ofInt 64 (vkcbClassifyCsgQ sol px py pz q))
    (hErrC : ¬ (1 ≤ q ∧ q ≤ vkcbMaxQ ∧ vkcbInScaledQ q px ∧ vkcbInScaledQ q py ∧
      vkcbInScaledQ q pz ∧ VkcbSolidDescValidForQ sol q) ∧
      ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
         0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) →
      rcC = BitVec.ofInt 64 vkcbEvalErr) : False := by
  by_cases hVb : 1 ≤ q ∧ q ≤ vkcbMaxQ ∧ vkcbInScaledQ q px ∧ vkcbInScaledQ q py ∧
      vkcbInScaledQ q pz ∧ VkcbSolidDescValidForQ sol q
  · have hRng := vkcb_classify_csg_q_range sol px py pz q
    have hEq := hOkC ⟨hVb, hCapGe⟩; rw [hc] at hEq
    have hToI := congrArg BitVec.toInt hEq
    rw [vkcb_bv64_ofInt_toInt (by unfold vkcbInI64; omega)] at hToI
    change (5 : Int) = _ at hToI; omega
  · have hEq := hErrC ⟨hVb, fun h => by omega⟩; rw [hc] at hEq; cases hEq

private theorem vkcb_uv_shift_fail_contra {s : VkabSurfModel} {sol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {k : Nat} (hk : k < cells.length)
    (hBad : ¬ vkcbUvInRange s (cells[k]'hk)) : ¬ VkcbLiftClassifyValid s sol cells :=
  fun h => hBad (h.2.2.2.2.2.2.2 k hk).2.2.1

private theorem vkcb_uv_angle_u_bad {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind ≠ vkabSurfPlane) (hunR : vkcbInI64 c.uNum)
    (hc : BitVec.toNat (128#64) <
      ((BitVec.ofInt 64 c.uNum).toNat + BitVec.toNat (64#64)) % 2 ^ 64) :
    ¬ vkcbUvInRange s c := by
  intro hU; unfold vkcbUvInRange vkcbUvAngleBound at hU; simp only [hk, ↓reduceIte] at hU
  by_cases h1 : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfCone
  · simp only [h1, ↓reduceIte] at hU
    exact vkcb_bv64_shift_fail hunR (B := 64) (by decide) hc ⟨hU.1, hU.2.1⟩
  · simp only [h1, ↓reduceIte] at hU
    exact vkcb_bv64_shift_fail hunR (B := 64) (by decide) hc ⟨hU.1, hU.2.1⟩

private theorem vkcb_uv_axial_v_bad {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfCone) (hvnR : vkcbInI64 c.vNum)
    (hc : BitVec.toNat (8192#64) <
      ((BitVec.ofInt 64 c.vNum).toNat + BitVec.toNat (4096#64)) % 2 ^ 64) :
    ¬ vkcbUvInRange s c := by
  intro hU; unfold vkcbUvInRange vkcbUvAxialBound at hU
  have hne : s.kind ≠ vkabSurfPlane := by rcases hk with h | h <;> simp [h, vkabSurfPlane]
  simp only [hne, hk, ↓reduceIte] at hU
  exact vkcb_bv64_shift_fail hvnR (B := 4096) (by decide) hc ⟨hU.2.2.1, hU.2.2.2⟩

private theorem vkcb_uv_angle_v_bad {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfSphere ∨ s.kind = vkabSurfTorus) (hvnR : vkcbInI64 c.vNum)
    (hc : BitVec.toNat (128#64) <
      ((BitVec.ofInt 64 c.vNum).toNat + BitVec.toNat (64#64)) % 2 ^ 64) :
    ¬ vkcbUvInRange s c := by
  intro hU; unfold vkcbUvInRange vkcbUvAngleBound at hU
  have hne : s.kind ≠ vkabSurfPlane ∧ ¬ (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfCone) := by
    rcases hk with h | h <;>
      simp [h, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere, vkabSurfTorus]
  simp only [hne.1, hne.2, ↓reduceIte] at hU
  exact vkcb_bv64_shift_fail hvnR (B := 64) (by decide) hc ⟨hU.2.2.1, hU.2.2.2⟩

private theorem vkcb_lift_err_pack {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {outPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {mR : Mem 64} {Q : Post [i64]} (hRmR : R mR)
    (hQ : ∀ rc m',
      (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate ∨ rc = BitVec.ofNat 64 vkcbErrCapacity) →
      (rc = 1#64 ↔ VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap) →
      (if rc = 1#64 then
          (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol cells) ⋆
            VkcbWord64Slots bufPtr cap ⋆ R) m'
        else (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ R) m') →
      Q (rc, ()) m') :
    (∀ m', (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) m' →
      ¬ (VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap) →
      Q (3#64, ()) m') ∧
    (∀ m', (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) m' →
      cap < otherSol.nodes.length → Q (5#64, ()) m') :=
  ⟨fun m' hm' hN => hQ 3#64 m' (Or.inr (Or.inl rfl))
    (vkcb_fail_iff (k := 3) (by decide) (by decide) hN)
    (by simp only [show (3#64 = 1#64) ↔ False by decide, ↓reduceIte]
        have hW := vkcb_sep_eq_weaken (fperm% hm' :
          ((VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap) ⋆ Eq mR) m') hRmR
        fperm hW),
   fun m' hm' hCap => hQ 5#64 m' (Or.inr (Or.inr rfl))
    (vkcb_fail_iff (k := 5) (by decide) (by decide) fun h => by omega)
    (by simp only [show (5#64 = 1#64) ↔ False by decide, ↓reduceIte]
        have hW := vkcb_sep_eq_weaken (fperm% hm' :
          ((VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap) ⋆ Eq mR) m') hRmR
        fperm hW)⟩

private theorem vkcb_lift_store_out_at {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {outPtr bufPtr kBv : BitVec 64} {cap : Nat}
    {mR ml2 : Mem 64} (hkLt : kBv.toNat < cells.length) (hLen58 : cells.length < 2 ^ 58)
    (hMl2 : (VkcbWord64Slots bufPtr cap ⋆
      (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol (cells.take kBv.toNat)) ⋆
       VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat)) (cells.length - kBv.toNat) ⋆
       Eq mR)) ml2) :
    let v := vkcbClassifyUvCell faceSurf otherSol (cells[kBv.toNat]'hkLt)
    storeOk ml2 i64 (outPtr + kBv * 8#64) ∧
    (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol
      (cells.take (kBv + 1).toNat)) ⋆
     VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * (kBv + 1).toNat))
       (cells.length - (kBv + 1).toNat) ⋆
     VkcbWord64Slots bufPtr cap ⋆ Eq mR)
      (storeMem ml2 i64 (outPtr + kBv * 8#64) (BitVec.ofInt 64 v)) := by
  intro v
  have hClsIn64 : vkcbInI64 v := by
    have := vkcb_classify_csg_q_range otherSol (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).1
      (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).2.1
      (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).2.2.1
      (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).2.2.2
    change vkcbInI64 (vkcbClassifyCsgQ otherSol (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).1
      (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).2.1
      (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).2.2.1
      (vkcbLiftUvHom faceSurf (cells[kBv.toNat]'hkLt)).2.2.2)
    unfold vkcbInI64; omega
  have hPrefLen : (vkcbLiftAndClassifyAll faceSurf otherSol (cells.take kBv.toNat)).length =
      kBv.toNat := by simp [vkcbLiftAndClassifyAll]; omega
  have hRem : cells.length - kBv.toNat = (cells.length - (kBv.toNat + 1)) + 1 := by omega
  have hMl2' : (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol
      (cells.take kBv.toNat)) ⋆
      VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * (vkcbLiftAndClassifyAll faceSurf otherSol
        (cells.take kBv.toNat)).length)) ((cells.length - (kBv.toNat + 1)) + 1) ⋆
      (VkcbWord64Slots bufPtr cap ⋆ Eq mR)) ml2 := by
    rw [hPrefLen, ← hRem]; fperm hMl2
  obtain ⟨hOkSt, hSt⟩ := vkcb_word64Slots_store_i64_at hClsIn64 hMl2'
  have hAddrO := vkcb_bv64_mul_off outPtr kBv 8
  have hk1 := vkcb_bv64_add1_toNat (x := kBv) (by omega)
  rw [hPrefLen] at hOkSt hSt; rw [← hAddrO] at hOkSt
  refine ⟨hOkSt, ?_⟩
  rw [hk1, List.take_succ_eq_append_getElem hkLt]
  unfold vkcbLiftAndClassifyAll at hSt ⊢
  rw [List.map_append, List.map_singleton]; rw [hAddrO]; fperm hSt

private theorem vkcb_lift_csg_split {solPtr scrPtr outPtr bufPtr kBv : BitVec 64}
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel} {cells : List VkcbUvCellModel}
    {cap : Nat} {mR ml : Mem 64}
    (hSolRo : VkcbSolidDescRoAt solPtr otherSol mR) (hcap60 : cap < 2 ^ 60)
    (lBuf : loadVal mR i64 scrPtr = some bufPtr)
    (lCap : loadVal mR i64 (scrPtr + 8#64) = some (BitVec.ofNat 64 cap))
    (hMl : (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol
       (cells.take kBv.toNat)) ⋆
       VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat)) (cells.length - kBv.toNat) ⋆
       VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml) :
    ∃ mRest,
      (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol (cells.take kBv.toNat)) ⋆
       VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat)) (cells.length - kBv.toNat) ⋆
       Eq mR) mRest ∧
      VkcbSolidDescRoAt solPtr otherSol mRest ∧
      VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mRest ∧
      (VkcbWord64Slots bufPtr cap ⋆ Eq mRest) ml := by
  obtain ⟨mBuf, mRest, huB, hdjB, hBufM, hRestM⟩ := sep_iff.mp (fperm% hMl :
    (VkcbWord64Slots bufPtr cap ⋆
      (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol (cells.take kBv.toNat)) ⋆
       VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat)) (cells.length - kBv.toNat) ⋆
       Eq mR)) ml)
  have hEqR : (Eq mR ⋆
      (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol (cells.take kBv.toNat)) ⋆
       VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat)) (cells.length - kBv.toNat)))
      mRest := by fperm hRestM
  exact ⟨mRest, hRestM, vkcb_sol_ro_frame hEqR hSolRo,
    ⟨hcap60, loadVal_frame hEqR lBuf, loadVal_frame hEqR lCap⟩,
    sep_iff.mpr ⟨mBuf, mRest, huB, hdjB, hBufM, rfl⟩⟩

private theorem vkcb_lift_plane_ok {s : VkabSurfModel} {c : VkcbUvCellModel}
    (hk : s.kind = vkabSurfPlane)
    (hun : -(4096 * (c.qUv : Int)) ≤ c.uNum ∧ c.uNum ≤ 4096 * (c.qUv : Int))
    (hvn : -(4096 * (c.qUv : Int)) ≤ c.vNum ∧ c.vNum ≤ 4096 * (c.qUv : Int)) :
    vkcbLiftMatch s c (BitVec.ofInt 64 c.uNum) (BitVec.ofInt 64 c.vNum) 0#64
      (BitVec.ofNat 64 c.qUv) := by
  have hUvP : vkcbUvInRange s c := by
    unfold vkcbUvInRange vkcbUvPlaneBound; simp only [hk, ↓reduceIte]; omega
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl]
  exact vkcb_lift_match_of_int hUvP (by rw [← BitVec.ofNat_mul])
    (by unfold vkcbLiftUvHom; simp [hk])
    (by unfold vkcbLiftUvHom; simp [hk, Int.natCast_mul])
    (by unfold vkcbLiftUvHom; simp [hk, Int.natCast_mul])
    (by unfold vkcbLiftUvHom; simp [hk, Int.natCast_mul])

private theorem vkcb_lift_eq0 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (C ⋆ (A ⋆ B)) m := by fperm h

private theorem vkcb_lift_mem0_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : ((A ⋆ B) ⋆ C) m := by fperm h

private theorem vkcb_lift_ml_eq {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (D ⋆ (A ⋆ B ⋆ C)) m := by fperm h

private theorem vkcb_lift_ml_slots {outPtr bufPtr : BitVec 64} {xs : List Int}
    {n cap : Nat} {mR ml : Mem 64} (hkLe : xs.length ≤ n)
    (h : (VkcbI64ArrayAt outPtr xs ⋆
          VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * xs.length)) (n - xs.length) ⋆
          VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml) :
    (VkcbWord64Slots outPtr n ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml := by
  have h1 := vkcb_i64Array_join_slots (rem := n - xs.length) (by fperm h)
  rw [Nat.add_sub_cancel' hkLe] at h1; fperm h1

private theorem vkcb_lift_ml2_slots {outPtr bufPtr : BitVec 64} {xs : List Int}
    {n cap : Nat} {mR ml : Mem 64} (hkLe : xs.length ≤ n)
    (h : (VkcbWord64Slots bufPtr cap ⋆
          (VkcbI64ArrayAt outPtr xs ⋆
           VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * xs.length)) (n - xs.length) ⋆
           Eq mR)) ml) :
    (VkcbWord64Slots outPtr n ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml :=
  vkcb_lift_ml_slots hkLe (by fperm h)

private theorem vkcb_lift_ne0_pos {x : Nat} (hne : BitVec.ofNat 64 x ≠ 0#64) :
    0 < x := by
  have h0 : x ≠ 0 := fun e => hne (by rw [e]); omega

private theorem vkcb_cell_q3_guard {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {w0 sc : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h0 : w0 * sc = 0#64 → Q (3#64, ()) m)
    (hHi : 4096 < (w0 * sc).toNat → Q (3#64, ()) m)
    (hk : w0 * sc ≠ 0#64 → (w0 * sc).toNat ≤ 4096 → wp Γ Q X (k (w0 * sc, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var w0, .var sc, ())) fun p =>
       .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var p.1, .imm 0#64, ())) fun c0 =>
       .jnz (.var c0.1) (.ret (.imm 3#64, ()))
         (.let_ (Op.mk (OpCode.cmp .ugt i64 .bool rfl) (.var p.1, .imm 4096#64, ())) fun c1 =>
          .jnz (.var c1.1) (.ret (.imm 3#64, ())) (k p))) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, liftCmp, CmpOp.evalBits, Arg.val]
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  refine ⟨fun h => h0 (of_decide_eq_true h), fun hne => ⟨fun h => hHi (by
      have := BitVec.ult_iff_toNat_lt.mp h; rwa [h4096] at this), fun hle =>
    hk (of_decide_eq_false hne) (Classical.byContradiction fun hgt => by
      have hlt : (4096#64 : BitVec 64).toNat < (w0 * sc).toNat := by
        rw [h4096]; exact Nat.lt_of_not_le hgt
      have := BitVec.ult_iff_toNat_lt.mpr hlt
      rw [this] at hle; exact nomatch hle)⟩⟩

private theorem vkcb_cell_cls_guard {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cls : BitVec 64} {k : Expr Val Cont [i64]}
    (h2 : cls = 2#64 → Q (3#64, ()) m) (h5 : cls = 5#64 → Q (5#64, ()) m)
    (hk : cls ≠ 2#64 → cls ≠ 5#64 → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var cls, .imm 2#64, ())) fun c2 =>
       .jnz (.var c2.1) (.ret (.imm 3#64, ()))
         (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var cls, .imm 5#64, ())) fun c5 =>
          .jnz (.var c5.1) (.ret (.imm 5#64, ())) k)) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => h2 (of_decide_eq_true h), fun hne2 =>
    ⟨fun h => h5 (of_decide_eq_true h), fun hne5 =>
      hk (of_decide_eq_false hne2) (of_decide_eq_false hne5)⟩⟩

private theorem vkcb_cell_uv_guard {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {un vn bu su bv sv : BitVec 64} {k : Expr Val Cont [i64]}
    (hU : su.toNat < (un + bu).toNat → Q (3#64, ()) m)
    (hV : sv.toNat < (vn + bv).toNat → Q (3#64, ()) m)
    (hk : ¬ su.toNat < (un + bu).toNat → ¬ sv.toNat < (vn + bv).toNat → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.add i64) (.var un, .imm bu, ())) fun u1 =>
       .let_ (Op.mk (OpCode.cmp .ugt i64 .bool rfl) (.var u1.1, .imm su, ())) fun cu =>
       .jnz (.var cu.1) (.ret (.imm 3#64, ()))
         (.let_ (Op.mk (OpCode.add i64) (.var vn, .imm bv, ())) fun v1 =>
          .let_ (Op.mk (OpCode.cmp .ugt i64 .bool rfl) (.var v1.1, .imm sv, ())) fun cv =>
          .jnz (.var cv.1) (.ret (.imm 3#64, ())) k)) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hU (BitVec.ult_iff_toNat_lt.mp h), fun hu =>
    ⟨fun h => hV (BitVec.ult_iff_toNat_lt.mp h), fun hv => hk
      (fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at hu; exact nomatch hu)
      (fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at hv; exact nomatch hv)⟩⟩

private theorem vkcb_cell_store_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr kBv v : BitVec 64} {J : Cont [i64]}
    (hOk : storeOk m i64 (outPtr + kBv * 8#64))
    (hJ : J (kBv + 1, ()) (storeMem m i64 (outPtr + kBv * 8#64) v)) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var kBv, .imm 8#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var outPtr, .var p.1, ())) fun a =>
       .store (t := i64) (.var v) (.var a.1)
         (.let_ (Op.mk (OpCode.add i64) (.var kBv, .imm 1#64, ())) fun k1 =>
          .jump J (.var k1.1, ()))) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨hOk, hJ⟩

private theorem vkcb_lift_le_of_not_gt {x b : Nat} (hx64 : x < 2 ^ 64)
    (h : ¬ b < x % 2 ^ 64) : x ≤ b := by
  rw [Nat.mod_eq_of_lt hx64] at h; omega

private theorem vkcb_lift_gt_contra {x b : Nat} (hx64 : x < 2 ^ 64)
    (h : b < x % 2 ^ 64) (hle : x ≤ b) : False := by
  rw [Nat.mod_eq_of_lt hx64] at h; omega

private theorem vkcb_lift_eq0_contra {x : Nat} (hx64 : x < 2 ^ 64)
    (h : BitVec.ofNat 64 x = 0#64) (hpos : 0 < x) : False := by
  have e := congrArg BitVec.toNat h; rw [vkcb_bv64_ofNat_toNat hx64] at e
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl; omega

private theorem vkcb_cell_ld32_idx0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base idx v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 32#64) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 32#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .load i64 (.var q.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkcb_cell_ld32_idx_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base idx off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 32#64 + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 32#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .let_ (Op.mk (OpCode.add i64) (.var q.1, .imm off, ())) fun a =>
       .load i64 (.var a.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkcb_cell_jnz_eq_zext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {x : BitVec 64} {imm : BitVec 32} {t e : Expr Val Cont rs}
    (hT : x = BitVec.ofNat 64 imm.toNat → wp Γ Q X t m)
    (hF : x ≠ BitVec.ofNat 64 imm.toNat → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.zext 32 64) (.imm imm, ())) fun z =>
       .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .var z.1, ())) fun p =>
       .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  have hZ : BitVec.setWidth 64 imm = BitVec.ofNat 64 imm.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hZ]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkcb_cell_wp_lift_coord {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {fsPtr oc ou ov ow q3Bv a1Bv a2Bv a3Bv vc vu vv vw : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : loadVal m i64 (fsPtr + oc) = some vc) (hu : loadVal m i64 (fsPtr + ou) = some vu)
    (hv : loadVal m i64 (fsPtr + ov) = some vv) (hw : loadVal m i64 (fsPtr + ow) = some vw)
    (hk : wp Γ Q X (k (q3Bv * vc + a1Bv * vu + a2Bv * vv + a3Bv * vw, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.add i64) (.var fsPtr, .imm oc, ())) fun ac =>
       .load i64 (.var ac.1) fun rc =>
       .let_ (Op.mk (OpCode.mul i64) (.var q3Bv, .var rc, ())) fun mc =>
       .let_ (Op.mk (OpCode.add i64) (.var fsPtr, .imm ou, ())) fun au =>
       .load i64 (.var au.1) fun ru =>
       .let_ (Op.mk (OpCode.mul i64) (.var a1Bv, .var ru, ())) fun mu =>
       .let_ (Op.mk (OpCode.add i64) (.var mc.1, .var mu.1, ())) fun s1 =>
       .let_ (Op.mk (OpCode.add i64) (.var fsPtr, .imm ov, ())) fun av =>
       .load i64 (.var av.1) fun rv =>
       .let_ (Op.mk (OpCode.mul i64) (.var a2Bv, .var rv, ())) fun mv =>
       .let_ (Op.mk (OpCode.add i64) (.var s1.1, .var mv.1, ())) fun s2 =>
       .let_ (Op.mk (OpCode.add i64) (.var fsPtr, .imm ow, ())) fun aw =>
       .load i64 (.var aw.1) fun rw_ =>
       .let_ (Op.mk (OpCode.mul i64) (.var a3Bv, .var rw_, ())) fun mw =>
       .let_ (Op.mk (OpCode.add i64) (.var s2.1, .var mw.1, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  exact ⟨vc, hc, vu, hu, vv, hv, vw, hw, hk⟩

/-! ## 2. Function `12`: `brep_vkcb_lift_uv_and_classify_cells` WP Proof -/

/-- 12. `brep_vkcb_lift_uv_and_classify_cells`: exact 5-surface Weierstrass lift & CSG classify. -/
public theorem vkcb_lift_uv_and_classify_cells_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec)
    (hCsg : Γ.Has "brep_vkcb_classify_csg_q" vkcbClassifyCsgQSpec) :
    ∀ xs m Q X, vkcbLiftUvAndClassifyCellsSpec xs m Q X →
      Func.wp Γ brep_vkcb_lift_uv_and_classify_cells.body xs m Q X := by
  dsimp [brep_vkcb_lift_uv_and_classify_cells, vkcbLiftUvAndClassifyCellsSpec]
  rintro ⟨fsPtr, solPtr, cellsPtr, nCellsBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hFsNe, hSolNe, hCNe, hONe, hScrNe, faceSurf, otherSol, cells, bufPtr, cap,
      R, mR, hBufNe, hRmR, hnCells, hLen58, hFsRo, hSolRo, hScrRo, hCellsRo, hMem0, hQ⟩)
  · change wp Γ Q X (brep_vkcb_lift_uv_and_classify_cells_body Val Cont
      (fsPtr, solPtr, cellsPtr, nCellsBv, outPtr, scrPtr, ())) m
    rw [brep_vkcb_lift_uv_and_classify_cells_body.eq_def]
    rcases hNull with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => hQ0, fun hc => nomatch hc⟩
    · exact ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun hc => nomatch hc⟩⟩
    · exact ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun hc => nomatch hc⟩⟩⟩
    · exact ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun _ =>
        ⟨fun _ => hQ0, fun hc => nomatch hc⟩⟩⟩⟩
    · exact ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun _ =>
        ⟨fun _ => hQ0, fun _ => ⟨fun _ => hQ0, fun hc => nomatch hc⟩⟩⟩⟩⟩
  change nCellsBv.toNat = cells.length at hnCells
  dsimp only at hQ
  have hHold : VkcbHold _ := ⟨hQ⟩; have hErrP := vkcb_lift_err_pack hRmR hHold.val; clear hQ
  have hF3 : VkcbHold _ := ⟨hErrP.1⟩; have hF5 : VkcbHold _ := ⟨hErrP.2⟩; clear hErrP
  have hCellsH : VkcbHold _ := ⟨hCellsRo⟩; clear hCellsRo
  have hEq0 : (Eq mR ⋆
      (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap)) m :=
    vkcb_lift_eq0 hMem0
  rcases hScrRo with ⟨hcap60, lBuf, lCap⟩
  have hSolRoH : VkcbHold _ := ⟨hSolRo⟩
  rcases hSolRo with ⟨sPtr, nPtr, _, _, hns56, hnn57, lSurfs, lNS, lNodes, lNN, _, _⟩
  have hFsM := vkcb_surfRoAt_of_eq (vkcb_lift_mem0_r hMem0) hFsRo
  have hns64 : otherSol.surfs.length < 2 ^ 64 := by omega
  have hnn64 : otherSol.nodes.length < 2 ^ 64 := by omega
  have hcap64 : cap < 2 ^ 64 := by omega
  have hnsN := vkcb_bv64_ofNat_toNat hns64; have hnnN := vkcb_bv64_ofNat_toNat hnn64
  have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16384 : (16384 : BitVec 64).toNat = 16384 := rfl
  have h256 : (256 : BitVec 64).toNat = 256 := rfl
  have h8n : (8 : BitVec 64).toNat = 8 := rfl; have h0n : (0 : BitVec 64).toNat = 0 := rfl
  delta Func.wp brep_vkcb_lift_uv_and_classify_cells_body
  sym =>
    fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lBuf)
    fsteps_nogrp
    · ftactic =>
        exact hF3.val m hMem0 fun h => by
          have := h.1.2.2.2.2.2.1; subst hc; simp at hnCells; omega
    · ftactic =>
        exact hF3.val m hMem0 fun h => by
          have := h.1.2.2.2.2.2.2.1; unfold vkcbMaxCells at this; rw [h4096, hnCells] at hc; omega
    ftactic =>
      rename_i hncNe0
      have hNcPos : 0 < cells.length := by
        have : cells.length ≠ 0 := fun e => hncNe0 (BitVec.eq_of_toNat_eq (by rw [hnCells, e]; rfl))
        omega
      have hNcMax : cells.length ≤ vkcbMaxCells := by
        unfold vkcbMaxCells; rw [h4096, hnCells] at hc; omega
      apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, vkcbCheckSurfSpec]
      refine Or.inr ⟨hFsNe, faceSurf, hFsM, fun rc1 _ hIff1 => ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic => exact hF3.val m hMem0 fun h => hc (hIff1.mpr h.1.1)
        ftactic =>
          have hFsV : VkabSurfValid faceSurf := hIff1.mp hc
          sym =>
            fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNN)
            fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNS)
            fsteps_nogrp
            · ftactic =>
                exact hF3.val m hMem0 fun h => vkcb_lift_eq0_contra hns64 hc h.1.2.1
            · ftactic =>
                exact hF3.val m hMem0 fun h =>
                  vkcb_lift_gt_contra hns64 (by simpa only [h16384] using hc) h.1.2.2.1
            · ftactic =>
                exact hF3.val m hMem0 fun h => vkcb_lift_eq0_contra hnn64 hc h.1.2.2.2.1
            · ftactic =>
                exact hF3.val m hMem0 fun h =>
                  vkcb_lift_gt_contra hnn64 (by simpa only [h256] using hc) h.1.2.2.2.2.1
            ftactic =>
              rename_i hnsNe0 hnsLe hnnNe0
              have ⟨hNsPos, hNsMax, hNnPos, hNnMax⟩ :=
                vkcb_csg_hdr_bounds hns64 hnn64 hnsNe0 hnsLe hnnNe0 hc
              sym =>
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lSurfs)
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNodes)
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lCap)
                fsteps_nogrp
                · ftactic =>
                    rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hc
                    exact hF5.val m hMem0 hc
                ftactic =>
                  rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hc
                  have hCapGe : otherSol.nodes.length ≤ cap := by omega
                  rcases hFsRo with ⟨⟨_, hk32, hsc64, _⟩, _, lfk, lfsc, lfcx, lfcy, lfcz,
                    lfux, lfuy, lfuz, lfvx, lfvy, lfvz, lfwx, lfwy, lfwz, lfr1, lfr2⟩
                  have hkZ := vkcb_bv32_zext64_toNat faceSurf.kind hk32
                  sym =>
                    fsteps_nogrp; ftactic => apply vkcb_wp_load32 (loadVal_frame hEq0 lfk)
                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lfsc)
                    fsteps_nogrp; ftactic =>
                      apply wp_while_nat (ts := [i64])
                        (I := fun (kBv, ()) ml => kBv.toNat ≤ cells.length ∧
                          (∀ (j : Nat) (hj : j < kBv.toNat) (hjL : j < cells.length),
                            VkcbUvCellValid faceSurf otherSol (cells[j]'hjL)) ∧
                          (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol
                            (cells.take kBv.toNat)) ⋆
                           VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat))
                             (cells.length - kBv.toNat) ⋆
                           VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml)
                        (V := fun (kBv, ()) _ => cells.length - kBv.toNat)
                      · refine ⟨Nat.zero_le _, fun _ hj _ => by simp [Arg.val] at hj, ?_⟩
                        simp only [Arg.val, show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                          vkcbLiftAndClassifyAll, List.map_nil, VkcbI64ArrayAt,
                          Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                        fperm hMem0
                      rintro _Jl ⟨kBv, ⟨⟩⟩ ml ⟨hkLe, hPrevV, hMl⟩ _hJl
                      have hPrevH : VkcbHold _ := ⟨hPrevV⟩; clear hPrevV
                      have hPrefLen : (vkcbLiftAndClassifyAll faceSurf otherSol
                          (cells.take kBv.toNat)).length = kBv.toNat := by
                        simp [vkcbLiftAndClassifyAll]; omega
                      have hMlSlots : (VkcbWord64Slots outPtr cells.length ⋆
                          VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml :=
                        vkcb_lift_ml_slots (by rw [hPrefLen]; exact hkLe)
                          (by rw [hPrefLen]; exact hMl)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hkLt : kBv.toNat < cells.length := by omega
                          have hEqMl : (Eq mR ⋆
                              (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol
                                (cells.take kBv.toNat)) ⋆
                               VkcbWord64Slots (outPtr + BitVec.ofNat 64 (8 * kBv.toNat))
                                 (cells.length - kBv.toNat) ⋆
                               VkcbWord64Slots bufPtr cap)) ml := vkcb_lift_ml_eq hMl
                          have hAddrC := vkcb_bv64_mul_off cellsPtr kBv 32
                          have hCellRo := hCellsH.val kBv.toNat hkLt; rw [← hAddrC] at hCellRo
                          rcases hCellRo with ⟨hunR, hvnR, hqu64, _, lun, lvn, lqu, _⟩
                          let cell := cells[kBv.toNat]'hkLt
                          have hquN := vkcb_bv64_ofNat_toNat hqu64
                          apply vkcb_cell_ld32_idx_off (loadVal_frame hEqMl lqu)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hF3.val ml hMlSlots fun h =>
                                  vkcb_lift_eq0_contra hqu64 hc (h.1.2.2.2.2.2.2.2 kBv.toNat hkLt).1
                            · ftactic =>
                                exact hF3.val ml hMlSlots fun h =>
                                  vkcb_lift_gt_contra hqu64
                                    (by simpa only [h8n] using hc)
                                    (h.1.2.2.2.2.2.2.2 kBv.toNat hkLt).2.1
                            ftactic =>
                              rename_i hquNe0
                              have hqu1 : 1 ≤ cell.qUv := vkcb_lift_ne0_pos hquNe0
                              have hquMax : cell.qUv ≤ 8 :=
                                vkcb_lift_le_of_not_gt hqu64
                                  (by simpa only [h8n] using hc)
                              apply vkcb_cell_ld32_idx0 (loadVal_frame hEqMl lun)
                              apply vkcb_cell_ld32_idx_off (loadVal_frame hEqMl lvn)
                              let hom := vkcbLiftUvHom faceSurf cell
                              let pxI := hom.1; let pyI := hom.2.1
                              let pzI := hom.2.2.1; let q3I := hom.2.2.2
                              apply wp_join_group (ts := [i64, i64, i64, i64])
                                (P := fun (a1, a2, a3, w0, ()) ml1 =>
                                  ml1 = ml ∧ vkcbLiftMatch faceSurf cell a1 a2 a3 w0)
                              · rintro _J ⟨a1Bv, a2Bv, a3Bv, w0Bv, ⟨⟩⟩ ml
                                  ⟨rfl, hUvOk, hq3Eq, hpxEq, hpyEq, hpzEq⟩
                                have ⟨hq364, hpxIn, hpyIn, hpzIn⟩ :=
                                  vkcb_lift_uv_hom_bounds hFsV hqu1 hquMax hUvOk
                                have hq3N := vkcb_bv64_ofNat_toNat hq364
                                have hq3ToNat : (w0Bv.toNat * (faceSurf.frameScale % 2 ^ 64)) %
                                    2 ^ 64 = q3I := by
                                  have h1 := congrArg BitVec.toNat hq3Eq
                                  rw [BitVec.toNat_mul, hq3N] at h1
                                  simpa [BitVec.toNat_ofNat] using h1
                                apply vkcb_cell_q3_guard
                                  (fun hc => by
                                    rw [hq3Eq] at hc
                                    exact hF3.val ml hMlSlots fun h =>
                                      vkcb_lift_eq0_contra hq364 hc
                                        (h.1.2.2.2.2.2.2.2 kBv.toNat hkLt).2.2.2.1)
                                  (fun hc => hF3.val ml hMlSlots fun h => by
                                    have hV : q3I ≤ 4096 :=
                                      (h.1.2.2.2.2.2.2.2 kBv.toNat hkLt).2.2.2.2.1
                                    rw [hq3Eq, hq3N] at hc; exact Nat.not_le.mpr hc hV)
                                intro _ _
                                have lf := fun {a v} (h : loadVal mR i64 a = some v) =>
                                  loadVal_frame hEqMl h
                                apply vkcb_cell_wp_lift_coord (lf lfcx) (lf lfux) (lf lfvx)
                                  (lf lfwx)
                                apply vkcb_cell_wp_lift_coord (lf lfcy) (lf lfuy) (lf lfvy)
                                  (lf lfwy)
                                apply vkcb_cell_wp_lift_coord (lf lfcz) (lf lfuz) (lf lfvz)
                                  (lf lfwz)
                                rw [hpxEq, hpyEq, hpzEq, hq3Eq]
                                apply wp_call_of_spec; apply hCsg
                                dsimp only [vals, Arg.val, vkcbClassifyCsgQSpec]
                                obtain ⟨mRest, hRestM, hSolR, hScrR, hMemC⟩ :=
                                  vkcb_lift_csg_split hSolRoH.val hcap60 lBuf lCap hMl
                                refine Or.inr ⟨hSolNe, hScrNe, otherSol, bufPtr, cap, _,
                                  mRest, hBufNe, hRestM, hSolR, hScrR, hMemC,
                                  fun rcC ml2 ⟨hMl2, hOkC, _, hErrC⟩ => ?_⟩
                                rw [vkcb_bv64_ofInt_toInt hpxIn,
                                  vkcb_bv64_ofInt_toInt hpyIn,
                                  vkcb_bv64_ofInt_toInt hpzIn, hq3N] at hOkC hErrC
                                have hMl2Slots : (VkcbWord64Slots outPtr cells.length ⋆
                                    VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml2 :=
                                  vkcb_lift_ml2_slots (by rw [hPrefLen]; exact hkLe)
                                    (by rw [hPrefLen]; exact hMl2)
                                apply vkcb_cell_cls_guard
                                  (fun hc => hF3.val ml2 hMl2Slots fun h => by
                                    rcases h.1.2.2.2.2.2.2.2 kBv.toNat hkLt with
                                      ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩
                                    exact vkcb_lift_csg_err2_contra hCapGe hc
                                      ⟨h1, h2, h3, h4, h5, h6⟩ hOkC)
                                  (fun hc => hF5.val ml2 hMl2Slots
                                    (False.elim (vkcb_lift_csg_err5_contra hCapGe hc hOkC hErrC)))
                                intro hne2 _
                                have hVb : 1 ≤ q3I ∧ q3I ≤ vkcbMaxQ ∧
                                    vkcbInScaledQ q3I pxI ∧ vkcbInScaledQ q3I pyI ∧
                                    vkcbInScaledQ q3I pzI ∧
                                    VkcbSolidDescValidForQ otherSol q3I :=
                                  Classical.byContradiction fun hN =>
                                    hne2 (hErrC ⟨hN, fun h => by omega⟩)
                                have hRcEq : rcC = BitVec.ofInt 64
                                    (vkcbClassifyCsgQ otherSol pxI pyI pzI q3I) :=
                                  hOkC ⟨hVb, hCapGe⟩
                                subst hRcEq
                                obtain ⟨hOkSt, hSt⟩ :=
                                  vkcb_lift_store_out_at hkLt hLen58 hMl2
                                have hk1 := vkcb_bv64_add1_toNat (x := kBv) (by omega)
                                apply vkcb_cell_store_jump hOkSt
                                apply _hJl (kBv + 1, ()) _
                                dsimp only
                                refine ⟨⟨by omega, fun j hj hjL => ?_, hSt⟩, by omega⟩
                                by_cases hjeq : j = kBv.toNat
                                · subst hjeq
                                  exact ⟨hqu1, hquMax, hUvOk, hVb.1, hVb.2.1,
                                    hVb.2.2.1, hVb.2.2.2.1, hVb.2.2.2.2.1, hVb.2.2.2.2.2⟩
                                · exact hPrevH.val j (by omega) hjL
                              intro _J _hJ
                              have hquInt : BitVec.ofNat 64 cell.qUv =
                                BitVec.ofInt 64 (cell.qUv : Int) := rfl
                              have h2I : (2 : BitVec 64) = BitVec.ofInt 64 2 := rfl
                              have lfr1M := loadVal_frame hEqMl lfr1
                              have lfr2M := loadVal_frame hEqMl lfr2
                              apply vkcb_cell_jnz_eq_zext
                              · intro hkEq0
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hk0 := vkcb_lift_kind_eq hkZ hkEq0
                                      exact hF3.val ml hMlSlots fun h =>
                                        vkcb_uv_shift_fail_contra hkLt (by
                                          intro hU; unfold vkcbUvInRange vkcbUvPlaneBound at hU
                                          simp only [hk0] at hU
                                          exact vkcb_plane_uv_shift_fail hunR hqu1 hquMax hc
                                            ⟨hU.1, hU.2.1⟩) h.1
                                  · ftactic =>
                                      have hk0 := vkcb_lift_kind_eq hkZ hkEq0
                                      exact hF3.val ml hMlSlots fun h =>
                                        vkcb_uv_shift_fail_contra hkLt (by
                                          intro hU; unfold vkcbUvInRange vkcbUvPlaneBound at hU
                                          simp only [hk0] at hU
                                          exact vkcb_plane_uv_shift_fail hvnR hqu1 hquMax hc
                                            ⟨hU.2.2.1, hU.2.2.2⟩) h.1
                                  · ftactic =>
                                      rename_i hunO
                                      have hk0 := vkcb_lift_kind_eq hkZ hkEq0
                                      have hunB := vkcb_plane_uv_shift_ok hunR hqu1 hquMax hunO
                                      have hvnB := vkcb_plane_uv_shift_ok hvnR hqu1 hquMax hc
                                      exact ⟨rfl, vkcb_lift_plane_ok hk0 hunB hvnB⟩
                              · intro hne0
                                have hneP : faceSurf.kind ≠ vkabSurfPlane := fun e =>
                                  hne0 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
                                apply vkcb_wp_passthru4 _hJ; intro _J1 _hJ1
                                apply vkcb_cell_jnz_eq_zext
                                · intro hkEq1
                                  apply vkcb_cell_uv_guard
                                    (fun hc => hF3.val ml hMlSlots fun h =>
                                      vkcb_uv_shift_fail_contra hkLt
                                        (vkcb_uv_angle_u_bad hneP hunR hc) h.1)
                                    (fun hc => hF3.val ml hMlSlots fun h =>
                                      vkcb_uv_shift_fail_contra hkLt (vkcb_uv_axial_v_bad
                                        (Or.inl (vkcb_lift_kind_eq hkZ hkEq1)) hvnR hc) h.1)
                                  intro hunO hc
                                  have hk1 := vkcb_lift_kind_eq hkZ hkEq1
                                  have hunB := vkcb_bv64_shift_ok hunR (B := 64) (by decide) hunO
                                  have hvnB := vkcb_bv64_shift_ok hvnR (B := 4096) (by decide) hc
                                  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                  refine ⟨_, lfr1M, _, lfr1M, ?_⟩
                                  apply _hJ1 _ ml
                                  rw [hquInt, h2I]; simp only [vkcb_bv64_ofInt_mul,
                                    vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_sub]
                                  exact ⟨trivial, vkcb_lift_cyl_ok hk1 hqu1 hquMax hunB hvnB⟩
                                · intro hne1
                                  apply vkcb_wp_passthru4 _hJ1; intro _J2 _hJ2
                                  apply vkcb_cell_jnz_eq_zext
                                  · intro hkEq2
                                    apply vkcb_cell_uv_guard
                                      (fun hc => hF3.val ml hMlSlots fun h =>
                                        vkcb_uv_shift_fail_contra hkLt
                                          (vkcb_uv_angle_u_bad hneP hunR hc) h.1)
                                      (fun hc => hF3.val ml hMlSlots fun h =>
                                        vkcb_uv_shift_fail_contra hkLt (vkcb_uv_axial_v_bad
                                          (Or.inr (vkcb_lift_kind_eq hkZ hkEq2)) hvnR hc) h.1)
                                    intro hunO hc
                                    have hk2 := vkcb_lift_kind_eq hkZ hkEq2
                                    have hunB := vkcb_bv64_shift_ok hunR (B := 64) (by decide) hunO
                                    have hvnB := vkcb_bv64_shift_ok hvnR (B := 4096) (by decide) hc
                                    dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                    refine ⟨_, lfr1M, _, lfr1M, _, lfr2M, ?_⟩
                                    apply _hJ2 _ ml
                                    rw [hquInt, h2I]
                                    simp only [vkcb_bv64_ofInt_mul,
                                      vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_sub]
                                    exact ⟨trivial, vkcb_lift_cone_ok hk2 hqu1 hquMax hunB hvnB⟩
                                  · intro hne2
                                    apply vkcb_wp_passthru4 _hJ2; intro _J3 _hJ3
                                    apply vkcb_cell_jnz_eq_zext
                                    · intro hkEq3
                                      apply vkcb_cell_uv_guard
                                        (fun hc => hF3.val ml hMlSlots fun h =>
                                          vkcb_uv_shift_fail_contra hkLt
                                            (vkcb_uv_angle_u_bad hneP hunR hc) h.1)
                                        (fun hc => hF3.val ml hMlSlots fun h =>
                                          vkcb_uv_shift_fail_contra hkLt (vkcb_uv_angle_v_bad
                                            (Or.inl (vkcb_lift_kind_eq hkZ hkEq3)) hvnR hc) h.1)
                                      intro hunO hc
                                      have hk3 := vkcb_lift_kind_eq hkZ hkEq3
                                      have hunB := vkcb_bv64_shift_ok hunR (B := 64) (by decide)
                                        hunO
                                      have hvnB := vkcb_bv64_shift_ok hvnR (B := 64) (by decide) hc
                                      dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                      refine ⟨_, lfr1M, _, lfr1M, _, lfr1M, ?_⟩
                                      apply _hJ3 _ ml
                                      rw [hquInt, h2I]
                                      simp only [vkcb_bv64_ofInt_mul,
                                        vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_sub]
                                      exact ⟨trivial, vkcb_lift_sph_ok hk3 hqu1 hquMax hunB hvnB⟩
                                    · intro hne3
                                      apply vkcb_cell_uv_guard
                                        (fun hc => hF3.val ml hMlSlots fun h =>
                                          vkcb_uv_shift_fail_contra hkLt
                                            (vkcb_uv_angle_u_bad hneP hunR hc) h.1)
                                        (fun hc => hF3.val ml hMlSlots fun h =>
                                          vkcb_uv_shift_fail_contra hkLt (vkcb_uv_angle_v_bad
                                            (Or.inr (vkcb_lift_torus_kind hFsV.2.1 hkZ
                                              hne0 hne1 hne2 hne3)) hvnR hc) h.1)
                                      intro hunO hc
                                      have hk4 := vkcb_lift_torus_kind hFsV.2.1 hkZ
                                        hne0 hne1 hne2 hne3
                                      have hunB := vkcb_bv64_shift_ok hunR (B := 64) (by decide)
                                        hunO
                                      have hvnB := vkcb_bv64_shift_ok hvnR (B := 64) (by decide) hc
                                      dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                      refine ⟨_, lfr1M, _, lfr2M, _, lfr2M, ?_⟩
                                      apply _hJ3 _ ml
                                      rw [hquInt, h2I]
                                      simp only [vkcb_bv64_ofInt_mul,
                                        vkcb_bv64_ofInt_add, vkcb_bv64_ofInt_sub]
                                      exact ⟨trivial, vkcb_lift_tor_ok hk4 hqu1 hquMax hunB hvnB⟩
                        · ftactic =>
                            have hkEq : kBv.toNat = cells.length := by omega
                            rw [hkEq, List.take_length, Nat.sub_self] at hMl
                            simp only [VkcbWord64Slots] at hMl
                            have hValid : VkcbLiftClassifyValid faceSurf otherSol cells :=
                              ⟨hFsV, hNsPos, hNsMax, hNnPos, hNnMax, hNcPos, hNcMax,
                               fun j hj => hPrevH.val j (by omega) hj⟩
                            apply hHold.val 1#64 ml (Or.inl rfl)
                              ⟨fun _ => ⟨hValid, hCapGe⟩, fun _ => rfl⟩
                            simp only [↓reduceIte]
                            have hW := vkcb_sep_eq_weaken (fperm% hMl :
                              ((VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol
                                cells) ⋆ VkcbWord64Slots bufPtr cap) ⋆ Eq mR) ml) hRmR
                            fperm hW

#assert_std3 vkcb_lift_uv_and_classify_cells_wp

end LeanQbe.T.Examples.BRep.Proofs
