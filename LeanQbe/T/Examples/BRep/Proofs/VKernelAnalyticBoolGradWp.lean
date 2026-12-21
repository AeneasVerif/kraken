/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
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
# FrameCalc V2.10 Layer-1 Gradient & Point-in-Solid WP Proofs (`8`–`10`)
  (`BRep/Proofs/VKernelAnalyticBoolGradWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proofs for:
8. `vkab_eval_surf_grad_wp`: exact sign + exact 128-bit outward gradient across all 5 surfaces.
9. `vkab_classify_point_csg_wp`: exact non-recursive bottom-up CSG DAG point-in-solid classifier.
10. `vkab_ray_classify_point_wp`: exact algebraic ray-casting parity & 128-bit transversality.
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Opaque Postcondition Wrapper & Shared 128-Bit / Surface Helpers -/

/-- Strictly opaque wrapper so `fsteps_nogrp` never prematurely applies a postcondition. -/
public structure VkabHold (P : Prop) : Prop where
  val : P

private theorem vkab_grad_mul_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem vkab_grad_local_dot (px py pz : BitVec 64) (cx cy cz ax ay az : Int) :
    (px - BitVec.ofInt 64 cx) * BitVec.ofInt 64 ax +
    (py - BitVec.ofInt 64 cy) * BitVec.ofInt 64 ay +
    (pz - BitVec.ofInt 64 cz) * BitVec.ofInt 64 az =
    BitVec.ofInt 64 ((px.toInt - cx) * ax + (py.toInt - cy) * ay + (pz.toInt - cz) * az) := by
  conv =>
    lhs
    rw [← BitVec.ofInt_toInt (x := px), ← BitVec.ofInt_toInt (x := py),
        ← BitVec.ofInt_toInt (x := pz)]
  simp only [vkab_bv64_ofInt_sub, vkab_bv64_ofInt_mul, vkab_bv64_ofInt_add]

private theorem vkab_grad_neg_ofInt (v : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v)
  rw [vkab_bv64_ofInt_sub, Int.zero_sub]

private theorem vkab_i64_sext_i128 {v : Int} (hv : vkabInI64 v) :
    let alo := BitVec.ofInt 64 v
    let ahi : BitVec 64 := if alo.slt (0 : BitVec 64) then (0 : BitVec 64) - 1 else 0
    ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int) = v := by
  dsimp only
  have hti : (BitVec.ofInt 64 v).toInt = v := vkab_bv64_ofInt_toInt hv
  have hlt : (BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0 := by
    rw [BitVec.slt_iff_toInt_lt, hti]; rfl
  have hnat : ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond] at hti
    have hlt64 := (BitVec.ofInt 64 v).isLt
    unfold vkabInI64 at hv; split at hti <;> split <;> omega
  rcases h1 : (BitVec.ofInt 64 v).slt (0 : BitVec 64)
  · have hnn : 0 ≤ v := by have := mt hlt.mpr (by rw [h1]; decide); omega
    simp only [Bool.false_eq_true, ↓reduceIte, hnat, hnn]
    change (0 : Int) * _ + _ = _; omega
  · have hneg : v < 0 := hlt.mp h1
    have hnn : ¬ (0 ≤ v) := by omega
    simp only [↓reduceIte, hnat, hnn]
    have hm1 : ((0 : BitVec 64) - 1).toInt = -1 := rfl
    rw [hm1]; omega

private theorem vkab_mul128_pair_val (a b : BitVec 64) :
    (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)).toInt * (2 ^ 64 : Int) +
      ((a * b).toNat : Int) = a.toInt * b.toInt := by
  have hr := (vkab_mul128_hi_exact a b).2
  have hhi : (BitVec.ofInt 64 (vkabMul128Hi a.toInt b.toInt)).toInt =
      (a.toInt * b.toInt) / (2 ^ 64 : Int) := vkab_bv64_ofInt_toInt hr
  have hlo : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
    have hm : a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    rw [hm, BitVec.toNat_ofInt]; omega
  rw [hhi, hlo]; omega

private theorem vkab_grad_zero_slot {outPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabGradOutSlot outPtr ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      (cell64 outPtr w0 ⋆ cell64 (outPtr + 8#64) w1 ⋆
       cell64 (outPtr + 16#64) w2 ⋆ cell64 (outPtr + 24#64) w3 ⋆
       cell64 (outPtr + 32#64) w4 ⋆ cell64 (outPtr + 40#64) w5 ⋆
       cell64 (outPtr + 48#64) w6 ⋆ cell64 (outPtr + 56#64) w7 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, harr⟩, hRm⟩ := sep_iff.mp hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ |
      ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, ws'⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  cases ws' with
  | cons _ _ => simp at hlen
  | nil =>
    simp only [array64] at harr
    have h8 : (8 : BitVec 64) = 8#64 := rfl
    have ha1 : outPtr + 8#64 + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : outPtr + 16#64 + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : outPtr + 24#64 + 8#64 = outPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : outPtr + 32#64 + 8#64 = outPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : outPtr + 40#64 + 8#64 = outPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : outPtr + 48#64 + 8#64 = outPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [h8, ha1, ha2, ha3, ha4, ha5, ha6] at harr
    have hJoin : ((cell64 outPtr w0 ⋆ cell64 (outPtr + 8#64) w1 ⋆
        cell64 (outPtr + 16#64) w2 ⋆ cell64 (outPtr + 24#64) w3 ⋆
        cell64 (outPtr + 32#64) w4 ⋆ cell64 (outPtr + 40#64) w5 ⋆
        cell64 (outPtr + 48#64) w6 ⋆ cell64 (outPtr + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, by fperm harr, hRm⟩
    exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, by fperm hJoin⟩

private theorem vkab_grad_local_bounds {s : VkabSurfModel} {px py pz : Int}
    (hs : VkabSurfValid s) (hx : vkabInCoord px) (hy : vkabInCoord py) (hz : vkabInCoord pz) :
    let (lx, ly, lz) := vkabSurfLocalCoords s px py pz
    let sc : Int := (s.frameScale : Int)
    let sr1 := sc * s.r1; let sr2 := sc * s.r2
    let d2 := lx * lx + ly * ly + lz * lz
    let qxy := d2 - sr1 * sr1 - sr2 * sr2
    let qz := d2 + sr1 * sr1 - sr2 * sr2
    let glx : Int :=
      if s.kind = vkabSurfPlane then 0
      else if s.kind = vkabSurfCylinder then lx
      else if s.kind = vkabSurfCone then s.r2 * s.r2 * lx
      else if s.kind = vkabSurfSphere then lx
      else lx * qxy
    let gly : Int :=
      if s.kind = vkabSurfPlane then 0
      else if s.kind = vkabSurfCylinder then ly
      else if s.kind = vkabSurfCone then s.r2 * s.r2 * ly
      else if s.kind = vkabSurfSphere then ly
      else ly * qxy
    let glz : Int :=
      if s.kind = vkabSurfPlane then 1
      else if s.kind = vkabSurfCylinder then 0
      else if s.kind = vkabSurfCone then -(s.r1 * s.r1 * lz)
      else if s.kind = vkabSurfSphere then lz
      else lz * qz
    vkabInI64 lx ∧ vkabInI64 ly ∧ vkabInI64 lz ∧
    vkabInI64 (s.r2 * s.r2 * lx) ∧ vkabInI64 (s.r2 * s.r2 * ly) ∧
    vkabInI64 (-(s.r1 * s.r1 * lz)) ∧ vkabInI64 qxy ∧ vkabInI64 qz ∧
    (-2 ^ 90 ≤ glx ∧ glx ≤ 2 ^ 90) ∧ (-2 ^ 90 ≤ gly ∧ gly ≤ 2 ^ 90) ∧
    (-2 ^ 90 ≤ glz ∧ glz ≤ 2 ^ 90) := by
  have hb := vkab_surf_local_bounds hs hx hy hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr1, hr2, _⟩ := hs
  unfold vkabInCoord vkabCoordBound vkabInI64 at *
  dsimp only [vkabSurfLocalCoords] at hb ⊢
  obtain ⟨_, _, _, hlx, hly, hlz, hrho2, hlz2, hsr1, hsr2⟩ := hb
  have hr1_2 := vkab_grad_mul_bound hr1 hr1; have hr2_2 := vkab_grad_mul_bound hr2 hr2
  have hcx := vkab_grad_mul_bound hr2_2 hlx; have hcy := vkab_grad_mul_bound hr2_2 hly
  have hcz := vkab_grad_mul_bound hr1_2 hlz
  have hs1_2 := vkab_grad_mul_bound hsr1 hsr1; have hs2_2 := vkab_grad_mul_bound hsr2 hsr2
  have hqxyB : -(2 ^ 58 : Int) ≤
      (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
       ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) -
      (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
      (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ∧
      (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
       ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) -
      (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
      (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ≤ 2 ^ 58 := by omega
  have hqzB : -(2 ^ 58 : Int) ≤
      (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
       ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) +
      (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
      (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ∧
      (((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) *
       ((px - s.cx) * s.ux + (py - s.cy) * s.uy + (pz - s.cz) * s.uz) +
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) *
       ((px - s.cx) * s.vx + (py - s.cy) * s.vy + (pz - s.cz) * s.vz) +
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz) *
       ((px - s.cx) * s.wx + (py - s.cy) * s.wy + (pz - s.cz) * s.wz)) +
      (s.frameScale : Int) * s.r1 * ((s.frameScale : Int) * s.r1) -
      (s.frameScale : Int) * s.r2 * ((s.frameScale : Int) * s.r2) ≤ 2 ^ 58 := by omega
  have htx := vkab_grad_mul_bound hlx hqxyB
  have hty := vkab_grad_mul_bound hly hqxyB
  have htz := vkab_grad_mul_bound hlz hqzB
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_, ?_⟩ <;>
    repeat (first | split | exact ⟨by omega, by omega⟩)

private theorem vkab_grad_dot3_bounds {g1 g2 g3 c1 c2 c3 : Int}
    (hg1 : -2 ^ 90 ≤ g1 ∧ g1 ≤ 2 ^ 90) (hg2 : -2 ^ 90 ≤ g2 ∧ g2 ≤ 2 ^ 90)
    (hg3 : -2 ^ 90 ≤ g3 ∧ g3 ≤ 2 ^ 90)
    (hc1 : -1024 ≤ c1 ∧ c1 ≤ 1024) (hc2 : -1024 ≤ c2 ∧ c2 ≤ 1024)
    (hc3 : -1024 ≤ c3 ∧ c3 ≤ 1024) :
    (-(2 ^ 127 : Int) ≤ g1 * c1 ∧ g1 * c1 < 2 ^ 127) ∧
    (-(2 ^ 127 : Int) ≤ g1 * c1 + g2 * c2 ∧ g1 * c1 + g2 * c2 < 2 ^ 127) ∧
    (-(2 ^ 127 : Int) ≤ g1 * c1 + g2 * c2 + g3 * c3 ∧ g1 * c1 + g2 * c2 + g3 * c3 < 2 ^ 127) := by
  have := vkab_grad_mul_bound hg1 hc1
  have := vkab_grad_mul_bound hg2 hc2
  have := vkab_grad_mul_bound hg3 hc3
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem vkab_grad_hi_mul_bound {g c : Int} {alo ahi : BitVec 64}
    (hVal : ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int) = g)
    (hg : -2 ^ 90 ≤ g ∧ g ≤ 2 ^ 90) (hc : -1024 ≤ c ∧ c ≤ 1024) :
    -(2 ^ 63 : Int) ≤ ahi.toInt * c ∧ ahi.toInt * c < 2 ^ 63 := by
  have hlo : (0 : Int) ≤ (alo.toNat : Int) ∧ (alo.toNat : Int) < 2 ^ 64 :=
    ⟨by omega, by have := alo.isLt; omega⟩
  have hhi : -(2 ^ 27 : Int) ≤ ahi.toInt ∧ ahi.toInt ≤ 2 ^ 27 := by omega
  have := vkab_grad_mul_bound hhi hc; omega

private theorem vkab_i128_zero_at (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ R) m) :
    (VkabI128At p { lo := 0, hi := 0 } ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hC, hR⟩ :=
    sep_iff.mp (fperm% h : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨by decide, ⟨by decide, by decide⟩, hC⟩, hR⟩

private theorem vkab_i128_eq_zero_iff {v : Int} (hlo : -(2 ^ 127 : Int) ≤ v) (hhi : v < 2 ^ 127) :
    (BitVec.ofNat 64 (vkabI128OfInt v).lo = 0#64 ∧
     BitVec.ofInt 64 (vkabI128OfInt v).hi = 0#64) ↔ v = 0 := by
  have hOf := vkab_i128OfInt_val hlo hhi
  have hv := hOf.1; dsimp only [vkabI128Val] at hv
  constructor
  · rintro ⟨h1, h2⟩
    have hl : (vkabI128OfInt v).lo = 0 := by
      have := congrArg BitVec.toNat h1; rw [vkab_bv64_ofNat_toNat hOf.2.1] at this; exact this
    have hh : (vkabI128OfInt v).hi = 0 :=
      (vkab_bv64_ofInt_eq_iff hOf.2.2 ⟨by decide, by decide⟩).mp h2
    rw [hl, hh] at hv; omega
  · intro h0; subst h0; exact ⟨rfl, rfl⟩

/-- Reusable helper for 1-step `brep_vkab_i128_add_mul64` accumulation in `grad` and `ray`. -/
public theorem vkab_fma1_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {accPtr alo ahi cBv : BitVec 64} {accVal g c : Int} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFma : Γ.Has "brep_vkab_i128_add_mul64" vkabI128AddMul64Spec)
    (hm : (VkabI128At accPtr (vkabI128OfInt accVal) ⋆ R) m)
    (hAccLo : -(2 ^ 127 : Int) ≤ accVal) (hAccHi : accVal < 2 ^ 127)
    (hVal : ahi.toInt * (2 ^ 64 : Int) + (alo.toNat : Int) = g)
    (hC : cBv.toInt = c)
    (hTotLo : -(2 ^ 127 : Int) ≤ accVal + g * c) (hTotHi : accVal + g * c < 2 ^ 127)
    (hAhLo : -(2 ^ 63 : Int) ≤ ahi.toInt * c) (hAhHi : ahi.toInt * c < 2 ^ 63)
    (hk : ∀ m' : Mem 64, (VkabI128At accPtr (vkabI128OfInt (accVal + g * c)) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
      (Arg.var accPtr, Arg.var alo, Arg.var ahi, Arg.var cBv, ()) k) m := by
  apply wp_call_of_spec; apply hFma
  dsimp only [vals, Arg.val, vkabI128AddMul64Spec]
  have hAccV := (vkab_i128OfInt_val hAccLo hAccHi).1
  refine ⟨vkabI128OfInt accVal, R, hm, ?_, ?_, ?_, ?_, fun m' hm' => ?_⟩
  · rw [hAccV, hVal, hC]; exact hTotLo
  · rw [hAccV, hVal, hC]; exact hTotHi
  · rw [hC]; exact hAhLo
  · rw [hC]; exact hAhHi
  · rw [hAccV, hVal, hC] at hm'; exact hk m' hm'

/-- Reusable helper for `if (v < 0LL) hi = 0LL - 1LL;` sign-extension join group. -/
private theorem vkab_sext_hi_group_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {vBv : BitVec 64} {v : Int}
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hvEq : vBv = BitVec.ofInt 64 v) (hvR : vkabInI64 v)
    (hBody : ∀ hi : BitVec 64, hi.toInt * (2 ^ 64 : Int) + (BitVec.ofInt 64 v).toNat = v →
      wp Γ Q X (body (hi, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _Js => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var vBv, Arg.imm 0, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.imm 0, Arg.imm 1, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ()))
            (Expr.jump Js.fst (Arg.imm 0, ())))) m := by
  subst hvEq
  have hs := vkab_i64_sext_i128 hvR
  apply wp_join_group (ts := [i64])
    (P := fun (hi, ()) ml => m = ml ∧ hi.toInt * (2 ^ 64 : Int) + (BitVec.ofInt 64 v).toNat = v)
  · rintro _J ⟨hi, ⟨⟩⟩ _ ⟨rfl, hV⟩; exact hBody hi hV
  · intro _J _hJ
    dsimp only at hs
    sym =>
      fsteps_nogrp
      · ftactic => rw [hc] at hs; simp only [↓reduceIte] at hs; exact ⟨rfl, hs⟩
      · ftactic => rw [hc] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact ⟨rfl, hs⟩

private theorem vkab_grad_load_i128 {a : BitVec 64} {x : VkabI128Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkabI128At a x ⋆ R) m) :
    loadVal m i64 a = some (BitVec.ofNat 64 x.lo) ∧
    loadVal m i64 (a + 8#64) = some (BitVec.ofInt 64 x.hi) := by
  obtain ⟨ma, mb, hua, hdja, ⟨_, _, hC⟩, hRb⟩ := sep_iff.mp hm
  have hJ : (cell64 a (BitVec.ofNat 64 x.lo) ⋆ cell64 (a + 8#64) (BitVec.ofInt 64 x.hi) ⋆ R) m := by
    have h1 : ((cell64 a (BitVec.ofNat 64 x.lo) ⋆ cell64 (a + 8#64) (BitVec.ofInt 64 x.hi)) ⋆ R)
        m := sep_iff.mpr ⟨ma, mb, hua, hdja, hC, hRb⟩
    fperm h1
  exact ⟨loadVal_cell64 (fperm% hJ : (cell64 a _ ⋆ _) m),
         loadVal_cell64 (fperm% hJ : (cell64 (a + 8#64) _ ⋆ _) m)⟩

private theorem vkab_grad_emit_world_wp {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {outPtr sgn gxLo gxHi gyLo gyHi gzLo gzHi : BitVec 64}
    {s : VkabSurfModel} {px py pz : BitVec 64} {glx gly glz : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hFma : Γ.Has "brep_vkab_i128_add_mul64" vkabI128AddMul64Spec)
    (hVal : VkabSurfValid s)
    (_hPxB : vkabInCoord px.toInt) (_hPyB : vkabInCoord py.toInt) (_hPzB : vkabInCoord pz.toInt)
    (hSgnEq : sgn = BitVec.ofInt 64 (vkabIntSign (vkabSurfEvalRaw s px.toInt py.toInt pz.toInt)))
    (hGlEq : (glx * s.ux + gly * s.vx + glz * s.wx,
              glx * s.uy + gly * s.vy + glz * s.wy,
              glx * s.uz + gly * s.vz + glz * s.wz) =
             vkabSurfGradVec s px.toInt py.toInt pz.toInt)
    (hGlxB : -2 ^ 90 ≤ glx ∧ glx ≤ 2 ^ 90)
    (hGlyB : -2 ^ 90 ≤ gly ∧ gly ≤ 2 ^ 90)
    (hGlzB : -2 ^ 90 ≤ glz ∧ glz ≤ 2 ^ 90)
    (hGxV : gxHi.toInt * (2 ^ 64 : Int) + (gxLo.toNat : Int) = glx)
    (hGyV : gyHi.toInt * (2 ^ 64 : Int) + (gyLo.toNat : Int) = gly)
    (hGzV : gzHi.toInt * (2 ^ 64 : Int) + (gzLo.toNat : Int) = glz)
    (hSlot : (VkabGradOutSlot outPtr ⋆ R) m)
    (hFin : VkabHold (∀ m' : Mem 64,
      (VkabGradOutAt outPtr (vkabComputeGradOut s px.toInt py.toInt pz.toInt) ⋆ R) m' →
      Q (1#64, ()) m')) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm 0) (Arg.var outPtr)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 8, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 24, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 40, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
       (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var outPtr, Arg.var gxLo, Arg.var gxHi,
           Arg.var (BitVec.ofInt 64 s.ux), ()) fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var outPtr, Arg.var gyLo, Arg.var gyHi,
           Arg.var (BitVec.ofInt 64 s.vx), ()) fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var outPtr, Arg.var gzLo, Arg.var gzHi,
           Arg.var (BitVec.ofInt 64 s.wx), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var p.fst, Arg.var gxLo, Arg.var gxHi,
           Arg.var (BitVec.ofInt 64 s.uy), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var p.fst, Arg.var gyLo, Arg.var gyHi,
           Arg.var (BitVec.ofInt 64 s.vy), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 16, ()) } fun p =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var p.fst, Arg.var gzLo, Arg.var gzHi,
           Arg.var (BitVec.ofInt 64 s.wy), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var p.fst, Arg.var gxLo, Arg.var gxHi,
           Arg.var (BitVec.ofInt 64 s.uz), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var p.fst, Arg.var gyLo, Arg.var gyHi,
           Arg.var (BitVec.ofInt 64 s.vz), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 32, ()) } fun p =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkab_i128_add_mul64"
          (Arg.var p.fst, Arg.var gzLo, Arg.var gzHi,
           Arg.var (BitVec.ofInt 64 s.wz), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var outPtr, Arg.imm 48, ()) } fun p =>
        Expr.store (t := i64) (Arg.var sgn) (Arg.var p.fst)
        (Expr.group (sig := [[i64]])
          (fun _Js => Blocks.cons (fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 56, ()) } fun p2 =>
            Expr.store (t := i64) (Arg.var p.fst) (Arg.var p2.fst)
              (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
          (fun Js =>
            Expr.load i64 (Arg.var outPtr) fun ld0 =>
            Expr.let_ { sig := [i64, i64],
                        code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                        args := (Arg.var ld0, Arg.imm 0, ()) } fun b0 =>
            Expr.jnz (Arg.var b0.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outPtr, Arg.imm 8, ()) } fun p1 =>
             Expr.load i64 (Arg.var p1.fst) fun ld1 =>
             Expr.let_ { sig := [i64, i64],
                         code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                         args := (Arg.var ld1, Arg.imm 0, ()) } fun b1 =>
             Expr.jnz (Arg.var b1.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 16, ()) } fun p2 =>
              Expr.load i64 (Arg.var p2.fst) fun ld2 =>
              Expr.let_ { sig := [i64, i64],
                          code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                          args := (Arg.var ld2, Arg.imm 0, ()) } fun b2 =>
              Expr.jnz (Arg.var b2.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 24, ()) } fun p3 =>
               Expr.load i64 (Arg.var p3.fst) fun ld3 =>
               Expr.let_ { sig := [i64, i64],
                           code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                           args := (Arg.var ld3, Arg.imm 0, ()) } fun b3 =>
               Expr.jnz (Arg.var b3.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outPtr, Arg.imm 32, ()) } fun p4 =>
                Expr.load i64 (Arg.var p4.fst) fun ld4 =>
                Expr.let_ { sig := [i64, i64],
                            code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                            args := (Arg.var ld4, Arg.imm 0, ()) } fun b4 =>
                Expr.jnz (Arg.var b4.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var outPtr, Arg.imm 40, ()) } fun p5 =>
                 Expr.load i64 (Arg.var p5.fst) fun ld5 =>
                 Expr.let_ { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                             args := (Arg.var ld5, Arg.imm 0, ()) } fun b5 =>
                 Expr.jnz (Arg.var b5.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                   (Expr.jump Js.fst (Arg.imm 0, ())))))))))))))))) m := by
  obtain ⟨_, _, _, _, _, _, _, huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB, _⟩ := hVal
  have hSgnInI64 : vkabInI64 (vkabIntSign (vkabSurfEvalRaw s px.toInt py.toInt pz.toInt)) := by
    unfold vkabIntSign vkabInI64; split <;> (try split) <;> omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmS⟩ := vkab_grad_zero_slot hSlot
  obtain ⟨st0, hm0⟩ := store_cell64 0#64 (fperm% hmS : (cell64 outPtr w0 ⋆ _) m)
  obtain ⟨st1, hm1⟩ := store_cell64 0#64 (fperm% hm0 : (cell64 (outPtr + 8#64) w1 ⋆ _) _)
  obtain ⟨st2, hm2⟩ := store_cell64 0#64 (fperm% hm1 : (cell64 (outPtr + 16#64) w2 ⋆ _) _)
  obtain ⟨st3, hm3⟩ := store_cell64 0#64 (fperm% hm2 : (cell64 (outPtr + 24#64) w3 ⋆ _) _)
  obtain ⟨st4, hm4⟩ := store_cell64 0#64 (fperm% hm3 : (cell64 (outPtr + 32#64) w4 ⋆ _) _)
  obtain ⟨st5, hm5⟩ := store_cell64 0#64 (fperm% hm4 : (cell64 (outPtr + 40#64) w5 ⋆ _) _)
  let m0 := storeMem m i64 outPtr 0#64
  let m1 := storeMem m0 i64 (outPtr + 8#64) 0#64
  let m2 := storeMem m1 i64 (outPtr + 16#64) 0#64
  let m3 := storeMem m2 i64 (outPtr + 24#64) 0#64
  let m4 := storeMem m3 i64 (outPtr + 32#64) 0#64
  let m5 := storeMem m4 i64 (outPtr + 40#64) 0#64
  have hZ0 : (VkabI128At outPtr (vkabI128OfInt 0) ⋆
      VkabI128At (outPtr + 16#64) (vkabI128OfInt 0) ⋆
      VkabI128At (outPtr + 32#64) (vkabI128OfInt 0) ⋆
      cell64 (outPtr + 48#64) w6 ⋆ cell64 (outPtr + 56#64) w7 ⋆ R) m5 := by
    have hZeq : ({ lo := 0, hi := 0 } : VkabI128Model) = vkabI128OfInt 0 := rfl
    have h1 := vkab_i128_zero_at outPtr
      (fperm% hm5 : (cell64 outPtr 0#64 ⋆ cell64 (outPtr + 8#64) 0#64 ⋆ _) m5)
    have h2 := vkab_i128_zero_at (outPtr + 16#64)
      (by have ha : outPtr + 16#64 + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha]; fperm h1)
    have h3 := vkab_i128_zero_at (outPtr + 32#64)
      (by have ha : outPtr + 32#64 + 8#64 = outPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha]; fperm h2)
    rw [hZeq] at h3; fperm h3
  have hToI : ∀ v : Int, vkabInFrame v → (BitVec.ofInt 64 v).toInt = v := fun v hv =>
    vkab_bv64_ofInt_toInt ⟨by unfold vkabInFrame vkabFrameScaleMaxI at hv; omega,
      by unfold vkabInFrame vkabFrameScaleMaxI at hv; omega⟩
  have hBx := vkab_grad_dot3_bounds hGlxB hGlyB hGlzB huxB hvxB hwxB
  have hBy := vkab_grad_dot3_bounds hGlxB hGlyB hGlzB huyB hvyB hwyB
  have hBz := vkab_grad_dot3_bounds hGlxB hGlyB hGlzB huzB hvzB hwzB
  clear hmS hm0 hm1 hm2 hm3 hm4 hm5 w0 w1 w2 w3 w4 w5 hSlot
  apply vkab_wp_store64_arg st0
  sym =>
    fsteps_nogrp; ftactic => apply vkab_wp_store64_arg st1
    fsteps_nogrp; ftactic => apply vkab_wp_store64_arg st2
    fsteps_nogrp; ftactic => apply vkab_wp_store64_arg st3
    fsteps_nogrp; ftactic => apply vkab_wp_store64_arg st4
    fsteps_nogrp; ftactic => apply vkab_wp_store64_arg st5
    fsteps_nogrp
    ftactic =>
      apply vkab_fma1_wp hFma (fperm% hZ0 : (VkabI128At outPtr _ ⋆ _) _) (by omega) (by omega)
        hGxV (hToI _ huxB) (by simpa using hBx.1.1) (by simpa using hBx.1.2)
        (vkab_grad_hi_mul_bound hGxV hGlxB huxB).1 (vkab_grad_hi_mul_bound hGxV hGlxB huxB).2
      intro mx1 hmx1; rw [Int.zero_add] at hmx1
      apply vkab_fma1_wp hFma (fperm% hmx1 : (VkabI128At outPtr _ ⋆ _) _) hBx.1.1 hBx.1.2
        hGyV (hToI _ hvxB) hBx.2.1.1 hBx.2.1.2
        (vkab_grad_hi_mul_bound hGyV hGlyB hvxB).1 (vkab_grad_hi_mul_bound hGyV hGlyB hvxB).2
      intro mx2 hmx2
      apply vkab_fma1_wp hFma (fperm% hmx2 : (VkabI128At outPtr _ ⋆ _) _) hBx.2.1.1 hBx.2.1.2
        hGzV (hToI _ hwxB) hBx.2.2.1 hBx.2.2.2
        (vkab_grad_hi_mul_bound hGzV hGlzB hwxB).1 (vkab_grad_hi_mul_bound hGzV hGlzB hwxB).2
      intro mx3 hmx3
      sym =>
        fsteps_nogrp; ftactic =>
        apply vkab_fma1_wp hFma (fperm% hmx3 : (VkabI128At (outPtr + 16#64) _ ⋆ _) _)
          (by omega) (by omega) hGxV (hToI _ huyB) (by simpa using hBy.1.1) (by simpa using hBy.1.2)
          (vkab_grad_hi_mul_bound hGxV hGlxB huyB).1 (vkab_grad_hi_mul_bound hGxV hGlxB huyB).2
        intro my1 hmy1; rw [Int.zero_add] at hmy1
        sym =>
          fsteps_nogrp; ftactic =>
          apply vkab_fma1_wp hFma (fperm% hmy1 : (VkabI128At (outPtr + 16#64) _ ⋆ _) _)
            hBy.1.1 hBy.1.2 hGyV (hToI _ hvyB) hBy.2.1.1 hBy.2.1.2
            (vkab_grad_hi_mul_bound hGyV hGlyB hvyB).1 (vkab_grad_hi_mul_bound hGyV hGlyB hvyB).2
          intro my2 hmy2
          sym =>
            fsteps_nogrp; ftactic =>
            apply vkab_fma1_wp hFma (fperm% hmy2 : (VkabI128At (outPtr + 16#64) _ ⋆ _) _)
              hBy.2.1.1 hBy.2.1.2 hGzV (hToI _ hwyB) hBy.2.2.1 hBy.2.2.2
              (vkab_grad_hi_mul_bound hGzV hGlzB hwyB).1 (vkab_grad_hi_mul_bound hGzV hGlzB hwyB).2
            intro my3 hmy3
            sym =>
              fsteps_nogrp; ftactic =>
              apply vkab_fma1_wp hFma (fperm% hmy3 : (VkabI128At (outPtr + 32#64) _ ⋆ _) _)
                (by omega) (by omega) hGxV (hToI _ huzB)
                (by simpa using hBz.1.1) (by simpa using hBz.1.2)
                (vkab_grad_hi_mul_bound hGxV hGlxB huzB).1
                (vkab_grad_hi_mul_bound hGxV hGlxB huzB).2
              intro mz1 hmz1; rw [Int.zero_add] at hmz1
              sym =>
                fsteps_nogrp; ftactic =>
                apply vkab_fma1_wp hFma (fperm% hmz1 : (VkabI128At (outPtr + 32#64) _ ⋆ _) _)
                  hBz.1.1 hBz.1.2 hGyV (hToI _ hvzB) hBz.2.1.1 hBz.2.1.2
                  (vkab_grad_hi_mul_bound hGyV hGlyB hvzB).1
                  (vkab_grad_hi_mul_bound hGyV hGlyB hvzB).2
                intro mz2 hmz2
                sym =>
                  fsteps_nogrp; ftactic =>
                  apply vkab_fma1_wp hFma (fperm% hmz2 : (VkabI128At (outPtr + 32#64) _ ⋆ _) _)
                    hBz.2.1.1 hBz.2.1.2 hGzV (hToI _ hwzB) hBz.2.2.1 hBz.2.2.2
                    (vkab_grad_hi_mul_bound hGzV hGlzB hwzB).1
                    (vkab_grad_hi_mul_bound hGzV hGlzB hwzB).2
                  intro mz3 hmz3
                  let gxv := glx * s.ux + gly * s.vx + glz * s.wx
                  let gyv := glx * s.uy + gly * s.vy + glz * s.wy
                  let gzv := glx * s.uz + gly * s.vz + glz * s.wz
                  obtain ⟨stSgn, hms⟩ := store_cell64 sgn
                    (fperm% hmz3 : (cell64 (outPtr + 48#64) w6 ⋆ _) mz3)
                  have lxL := vkab_grad_load_i128 (fperm% hms : (VkabI128At outPtr _ ⋆ _) _)
                  have lyL := vkab_grad_load_i128
                    (fperm% hms : (VkabI128At (outPtr + 16#64) _ ⋆ _) _)
                  have lzL := vkab_grad_load_i128
                    (fperm% hms : (VkabI128At (outPtr + 32#64) _ ⋆ _) _)
                  have hA24 : outPtr + 16#64 + 8#64 = outPtr + 24#64 := by
                    rw [BitVec.add_assoc]; rfl
                  have hA40 : outPtr + 32#64 + 8#64 = outPtr + 40#64 := by
                    rw [BitVec.add_assoc]; rfl
                  rw [hA24] at lyL; rw [hA40] at lzL
                  have hZgx := vkab_i128_eq_zero_iff hBx.2.2.1 hBx.2.2.2
                  have hZgy := vkab_i128_eq_zero_iff hBy.2.2.1 hBy.2.2.2
                  have hZgz := vkab_i128_eq_zero_iff hBz.2.2.1 hBz.2.2.2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let nzVal : Nat := if gxv ≠ 0 ∨ gyv ≠ 0 ∨ gzv ≠ 0 then 1 else 0
                      apply wp_join_group (ts := [i64])
                        (P := fun (nz, ()) ml =>
                          storeMem mz3 i64 (outPtr + 48#64) sgn = ml ∧
                          nz = BitVec.ofNat 64 nzVal)
                      · rintro _Jnz ⟨nz, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i mFin hmf
                            apply hFin.val
                            have hGradEq :
                                vkabComputeGradOut s px.toInt py.toInt pz.toInt =
                                { gx := vkabI128OfInt gxv, gy := vkabI128OfInt gyv
                                  gz := vkabI128OfInt gzv
                                  sign := vkabIntSign (vkabSurfEvalRaw s px.toInt py.toInt pz.toInt)
                                  flags := nzVal } := by
                              unfold vkabComputeGradOut; rw [← hGlEq]
                            rw [hGradEq]
                            have hPack :
                                (VkabI128At outPtr (vkabI128OfInt gxv) ⋆
                                 VkabI128At (outPtr + 16#64) (vkabI128OfInt gyv) ⋆
                                 VkabI128At (outPtr + 32#64) (vkabI128OfInt gzv) ⋆
                                 cell64 (outPtr + 48#64) sgn ⋆
                                 cell64 (outPtr + 56#64) (BitVec.ofNat 64 nzVal) ⋆ R) mFin := by
                              fperm hmf
                            rw [hSgnEq] at hPack
                            obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hPack :
                              ((VkabI128At outPtr _ ⋆ VkabI128At (outPtr + 16#64) _ ⋆
                                VkabI128At (outPtr + 32#64) _ ⋆ cell64 (outPtr + 48#64) _ ⋆
                                cell64 (outPtr + 56#64) _) ⋆ R) _)
                            exact sep_iff.mpr ⟨ma, mb, hua, hdja,
                              ⟨hSgnInI64, by dsimp only [nzVal]; split <;> decide, hCa⟩, hRb⟩
                      · intro _Jnz _hJnz
                        sym =>
                          fsteps_nogrp; ftactic => apply vkab_wp_load64 lxL.1
                          fsteps_nogrp
                          · ftactic =>
                              have hne : gxv ≠ 0 := fun h0 => hc (hZgx.mpr h0).1
                              exact ⟨rfl, by dsimp only [nzVal]; simp [hne]⟩
                          · ftactic =>
                              sym =>
                                fsteps_nogrp; ftactic => apply vkab_wp_load64 lxL.2
                                fsteps_nogrp
                                · ftactic =>
                                    have hne : gxv ≠ 0 := fun h0 => hc (hZgx.mpr h0).2
                                    exact ⟨rfl, by dsimp only [nzVal]; simp [hne]⟩
                                · ftactic =>
                                    rename_i hxl0; have hgx0 : gxv = 0 := hZgx.mp ⟨hxl0, hc⟩
                                    sym =>
                                      fsteps_nogrp; ftactic => apply vkab_wp_load64 lyL.1
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hne : gyv ≠ 0 := fun h0 => hc (hZgy.mpr h0).1
                                          exact ⟨rfl, by dsimp only [nzVal]; simp [hne]⟩
                                      · ftactic =>
                                          sym =>
                                            fsteps_nogrp; ftactic => apply vkab_wp_load64 lyL.2
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hne : gyv ≠ 0 := fun h0 => hc (hZgy.mpr h0).2
                                                exact ⟨rfl, by dsimp only [nzVal]; simp [hne]⟩
                                            · ftactic =>
                                                rename_i hyl0
                                                have hgy0 : gyv = 0 := hZgy.mp ⟨hyl0, hc⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => apply vkab_wp_load64 lzL.1
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hne : gzv ≠ 0 :=
                                                        fun h0 => hc (hZgz.mpr h0).1
                                                      exact ⟨rfl, by dsimp only [nzVal]; simp [hne]⟩
                                                  · ftactic =>
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic => apply vkab_wp_load64 lzL.2
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hne : gzv ≠ 0 :=
                                                              fun h0 => hc (hZgz.mpr h0).2
                                                            exact ⟨rfl, by dsimp only [nzVal]
                                                                           simp [hne]⟩
                                                        · ftactic =>
                                                            rename_i hzl0
                                                            have hgz0 : gzv = 0 :=
                                                              hZgz.mp ⟨hzl0, hc⟩
                                                            exact ⟨rfl, by dsimp only [nzVal]
                                                                           simp [hgx0, hgy0, hgz0]⟩

/-- 8. `brep_vkab_eval_surf_grad`: exact sign + exact 128-bit world-space outward gradient. -/
public theorem vkab_eval_surf_grad_wp (Γ : Env)
    (hSign : Γ.Has "brep_vkab_eval_surf_sign" vkabEvalSurfSignSpec)
    (hMulHi : Γ.Has "brep_vkab_mul128_hi" vkabMul128HiSpec)
    (hFma : Γ.Has "brep_vkab_i128_add_mul64" vkabI128AddMul64Spec) :
    ∀ xs m Q X, vkabEvalSurfGradSpec xs m Q X →
      Func.wp Γ brep_vkab_eval_surf_grad.body xs m Q X := by
  dsimp [brep_vkab_eval_surf_grad, vkabEvalSurfGradSpec]
  rintro ⟨sPtr, px, py, pz, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hOutNe, hSNe, s, R, hSlot, hS, _, hQ⟩)
  · rcases hNull with rfl | rfl
    · unfold Func.wp brep_vkab_eval_surf_grad_body; sym => fsteps_nogrp
    · unfold Func.wp brep_vkab_eval_surf_grad_body
      sym =>
        fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSign
        dsimp only [vals, Arg.val, vkabEvalSurfSignSpec]
        exact Or.inl ⟨rfl, by sym => fsteps_nogrp⟩
  · have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
        let ok := VkabSurfValid s ∧ vkabInCoord px.toInt ∧ vkabInCoord py.toInt ∧
          vkabInCoord pz.toInt
        (ok → rc = BitVec.ofNat 64 vkabOk ∧
          (VkabGradOutAt outPtr (vkabComputeGradOut s px.toInt py.toInt pz.toInt) ⋆ R) m') →
        (¬ ok → rc = BitVec.ofNat 64 vkabErrDegenerate ∧ m' = m) →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hS0 := hS
    unfold Func.wp brep_vkab_eval_surf_grad_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSign
        dsimp only [vals, Arg.val, vkabEvalSurfSignSpec]
        refine Or.inr ⟨hSNe, s, hS0, fun sgn hOkS hErrS => ?_⟩
        have h0N : (0 : BitVec 64).toNat = 0 := rfl
        rw [h0N] at hOkS hErrS
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNotOk : ¬ (VkabSurfValid s ∧ vkabInCoord px.toInt ∧
                  vkabInCoord py.toInt ∧ vkabInCoord pz.toInt) := fun h => by
                have hs := hOkS ⟨by decide, h⟩; rw [hc] at hs
                have hsg : vkabSurfEvalSign s px.toInt py.toInt pz.toInt 0 = 2 := by
                  have hR : vkabInI64 (vkabSurfEvalSign s px.toInt py.toInt pz.toInt 0) := by
                    dsimp only [vkabSurfEvalSign, vkabIntSign]; simp only [↓reduceIte]
                    unfold vkabInI64; split <;> (try split) <;> omega
                  change BitVec.ofInt 64 2 = _ at hs
                  exact ((vkab_bv64_ofInt_eq_iff ⟨by decide, by decide⟩ hR).mp hs).symm
                dsimp only [vkabSurfEvalSign, vkabIntSign] at hsg; simp only [↓reduceIte] at hsg
                split at hsg <;> (try split at hsg) <;> omega
              exact hHold.val 3#64 m (fun h => absurd h hNotOk) (fun _ => ⟨rfl, rfl⟩)
          · ftactic =>
              have hOk : VkabSurfValid s ∧ vkabInCoord px.toInt ∧
                  vkabInCoord py.toInt ∧ vkabInCoord pz.toInt := by
                apply Classical.byContradiction; intro hN
                exact hc (hErrS fun h => hN h.2)
              have hSgnEq : sgn =
                  BitVec.ofInt 64 (vkabIntSign (vkabSurfEvalRaw s px.toInt py.toInt pz.toInt)) := by
                have := hOkS ⟨by decide, hOk⟩; simpa [vkabSurfEvalSign] using this
              have hFin : VkabHold (∀ m' : Mem 64,
                  (VkabGradOutAt outPtr
                    (vkabComputeGradOut s px.toInt py.toInt pz.toInt) ⋆ R) m' →
                  Q (1#64, ()) m') :=
                ⟨fun m' hm' => hHold.val 1#64 m' (fun _ => ⟨rfl, hm'⟩) (fun hN => absurd hOk hN)⟩
              rcases hS with ⟨⟨_, hk32, hsc64, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
                _lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz,
                lwx, lwy, lwz, lr1, lr2⟩
              have hkZ := vkab_bv32_zext64_toNat s.kind hk32
              have hKindEq : ∀ k : Nat, k < 2 ^ 64 →
                  (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 k ↔
                   s.kind = k) := fun k hk64 => by
                constructor
                · intro h; have := congrArg BitVec.toNat h
                  rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this; exact this
                · intro h; apply BitVec.eq_of_toNat_eq
                  rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact h
              obtain ⟨hlxR, hlyR, hlzR, hcxR, hcyR, hczR, hqxyR, hqzR, hglxB, hglyB, hglzB⟩ :=
                vkab_grad_local_bounds hOk.1 hOk.2.1 hOk.2.2.1 hOk.2.2.2
              have hLx := vkab_grad_local_dot px py pz s.cx s.cy s.cz s.ux s.uy s.uz
              have hLy := vkab_grad_local_dot px py pz s.cx s.cy s.cz s.vx s.vy s.vz
              have hLz := vkab_grad_local_dot px py pz s.cx s.cy s.cz s.wx s.wy s.wz
              have hscEq : BitVec.ofNat 64 s.frameScale =
                  BitVec.ofInt 64 (s.frameScale : Int) := rfl
              let lx : Int := (px.toInt - s.cx) * s.ux + (py.toInt - s.cy) * s.uy +
                (pz.toInt - s.cz) * s.uz
              let ly : Int := (px.toInt - s.cx) * s.vx + (py.toInt - s.cy) * s.vy +
                (pz.toInt - s.cz) * s.vz
              let lz : Int := (px.toInt - s.cx) * s.wx + (py.toInt - s.cy) * s.wy +
                (pz.toInt - s.cz) * s.wz
              let sc : Int := (s.frameScale : Int)
              let d2 := lx * lx + ly * ly + lz * lz
              let qxy := d2 - (sc * s.r1) * (sc * s.r1) - (sc * s.r2) * (sc * s.r2)
              let qz := d2 + (sc * s.r1) * (sc * s.r1) - (sc * s.r2) * (sc * s.r2)
              let glx : Int :=
                if s.kind = vkabSurfPlane then 0
                else if s.kind = vkabSurfCylinder then lx
                else if s.kind = vkabSurfCone then s.r2 * s.r2 * lx
                else if s.kind = vkabSurfSphere then lx
                else lx * qxy
              let gly : Int :=
                if s.kind = vkabSurfPlane then 0
                else if s.kind = vkabSurfCylinder then ly
                else if s.kind = vkabSurfCone then s.r2 * s.r2 * ly
                else if s.kind = vkabSurfSphere then ly
                else ly * qxy
              let glz : Int :=
                if s.kind = vkabSurfPlane then 1
                else if s.kind = vkabSurfCylinder then 0
                else if s.kind = vkabSurfCone then -(s.r1 * s.r1 * lz)
                else if s.kind = vkabSurfSphere then lz
                else lz * qz
              have hGlEq : (glx * s.ux + gly * s.vx + glz * s.wx,
                  glx * s.uy + gly * s.vy + glz * s.wy,
                  glx * s.uz + gly * s.vz + glz * s.wz) =
                  vkabSurfGradVec s px.toInt py.toInt pz.toInt := by
                unfold vkabSurfGradVec vkabSurfLocalCoords
                dsimp only [glx, gly, glz, lx, ly, lz, sc, d2, qxy, qz]
                repeat (first | split | rfl)
              clear hOkS hErrS hHold hS0 hOutNe hSNe hk32 hsc64 _lid hkZ hc h0N
              sym =>
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lcx
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lcy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lcz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lux
                fsteps_nogrp; ftactic => apply vkab_wp_load64 luy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 luz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lvx
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lvy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lvz
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lwx
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lwy
                fsteps_nogrp; ftactic => apply vkab_wp_load64 lwz
                fsteps_nogrp; ftactic => apply vkab_wp_load32 lk
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
                    (P := fun (gxLo, gxHi, gyLo, gyHi, gzLo, gzHi, ()) ml =>
                      m = ml ∧
                      gxHi.toInt * (2 ^ 64 : Int) + (gxLo.toNat : Int) = glx ∧
                      gyHi.toInt * (2 ^ 64 : Int) + (gyLo.toNat : Int) = gly ∧
                      gzHi.toInt * (2 ^ 64 : Int) + (gzLo.toNat : Int) = glz)
                  · rintro _Jg ⟨gxLo, gxHi, gyLo, gyHi, gzLo, gzHi, ⟨⟩⟩ _ ⟨rfl, hGxV, hGyV, hGzV⟩
                    exact vkab_grad_emit_world_wp hFma hOk.1 hOk.2.1 hOk.2.2.1 hOk.2.2.2
                      hSgnEq hGlEq hglxB hglyB hglzB hGxV hGyV hGzV hSlot hFin
                  · intro _Jg _hJg
                    clear lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lk hSlot hFin hOk
                      hSgnEq hGlEq hglxB hglyB hglzB
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk0 : s.kind = vkabSurfPlane := (hKindEq 0 (by decide)).mp hc
                          dsimp only [glx, gly, glz]; simp only [hk0, ↓reduceIte]
                          exact ⟨trivial, rfl, rfl, rfl⟩
                      · ftactic =>
                          have hN0 : s.kind ≠ vkabSurfPlane :=
                            fun h => hc ((hKindEq 0 (by decide)).mpr h)
                          apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
                            (P := fun (gxLo, gxHi, gyLo, gyHi, gzLo, gzHi, ()) ml =>
                              m = ml ∧
                              gxHi.toInt * (2 ^ 64 : Int) + (gxLo.toNat : Int) = glx ∧
                              gyHi.toInt * (2 ^ 64 : Int) + (gyLo.toNat : Int) = gly ∧
                              gzHi.toInt * (2 ^ 64 : Int) + (gzLo.toNat : Int) = glz)
                          · rintro _Jg1 ⟨_, _, _, _, _, _, ⟨⟩⟩ _ ⟨rfl, h1, h2, h3⟩
                            sym => fsteps_nogrp; exact ⟨rfl, h1, h2, h3⟩
                          · intro _Jg1 _hJg1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk1 : s.kind = vkabSurfCylinder :=
                                    (hKindEq 1 (by decide)).mp hc
                                  dsimp only
                                  apply vkab_sext_hi_group_wp hLx hlxR; intro hx hxV
                                  apply vkab_sext_hi_group_wp hLy hlyR; intro hy hyV
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                    dsimp only [glx, gly, glz]
                                    simp only [hk1, show vkabSurfCylinder ≠ vkabSurfPlane by decide,
                                      ↓reduceIte]
                                    rw [hLx, hLy]; exact ⟨trivial, hxV, hyV, rfl⟩
                              · ftactic =>
                                  have hN1 : s.kind ≠ vkabSurfCylinder :=
                                    fun h => hc ((hKindEq 1 (by decide)).mpr h)
                                  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
                                    (P := fun (gxLo, gxHi, gyLo, gyHi, gzLo, gzHi, ()) ml =>
                                      m = ml ∧
                                      gxHi.toInt * (2 ^ 64 : Int) + (gxLo.toNat : Int) = glx ∧
                                      gyHi.toInt * (2 ^ 64 : Int) + (gyLo.toNat : Int) = gly ∧
                                      gzHi.toInt * (2 ^ 64 : Int) + (gzLo.toNat : Int) = glz)
                                  · rintro _Jg2 ⟨_, _, _, _, _, _, ⟨⟩⟩ _ ⟨rfl, h1, h2, h3⟩
                                    sym => fsteps_nogrp; exact ⟨rfl, h1, h2, h3⟩
                                  · intro _Jg2 _hJg2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hk2 : s.kind = vkabSurfCone :=
                                            (hKindEq 2 (by decide)).mp hc
                                          sym =>
                                            fsteps_nogrp; ftactic => apply vkab_wp_load64 lr2
                                            fsteps_nogrp; ftactic => apply vkab_wp_load64 lr2
                                            fsteps_nogrp; ftactic => apply vkab_wp_load64 lr1
                                            fsteps_nogrp; ftactic => apply vkab_wp_load64 lr1
                                            fsteps_nogrp
                                            ftactic =>
                                              have hxE : BitVec.ofInt 64 s.r2 *
                                                  BitVec.ofInt 64 s.r2 *
                                                  ((px - BitVec.ofInt 64 s.cx) *
                                                    BitVec.ofInt 64 s.ux +
                                                   (py - BitVec.ofInt 64 s.cy) *
                                                    BitVec.ofInt 64 s.uy +
                                                   (pz - BitVec.ofInt 64 s.cz) *
                                                    BitVec.ofInt 64 s.uz) =
                                                  BitVec.ofInt 64 (s.r2 * s.r2 * lx) := by
                                                dsimp only [lx]; rw [hLx]
                                                simp only [vkab_bv64_ofInt_mul]
                                              have hyE : BitVec.ofInt 64 s.r2 *
                                                  BitVec.ofInt 64 s.r2 *
                                                  ((px - BitVec.ofInt 64 s.cx) *
                                                    BitVec.ofInt 64 s.vx +
                                                   (py - BitVec.ofInt 64 s.cy) *
                                                    BitVec.ofInt 64 s.vy +
                                                   (pz - BitVec.ofInt 64 s.cz) *
                                                    BitVec.ofInt 64 s.vz) =
                                                  BitVec.ofInt 64 (s.r2 * s.r2 * ly) := by
                                                dsimp only [ly]; rw [hLy]
                                                simp only [vkab_bv64_ofInt_mul]
                                              have hzE : (0 : BitVec 64) -
                                                  BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 s.r1 *
                                                  ((px - BitVec.ofInt 64 s.cx) *
                                                    BitVec.ofInt 64 s.wx +
                                                   (py - BitVec.ofInt 64 s.cy) *
                                                    BitVec.ofInt 64 s.wy +
                                                   (pz - BitVec.ofInt 64 s.cz) *
                                                    BitVec.ofInt 64 s.wz) =
                                                  BitVec.ofInt 64 (-(s.r1 * s.r1 * lz)) := by
                                                dsimp only [lz]; rw [hLz]
                                                simp only [vkab_bv64_ofInt_mul, vkab_grad_neg_ofInt]
                                              dsimp only
                                              apply vkab_sext_hi_group_wp hxE hcxR; intro hx hxV
                                              apply vkab_sext_hi_group_wp hyE hcyR; intro hy hyV
                                              apply vkab_sext_hi_group_wp hzE hczR; intro hz hzV
                                              sym =>
                                                fsteps_nogrp; ftactic =>
                                                dsimp only [glx, gly, glz]
                                                simp only [hk2,
                                                  show vkabSurfCone ≠ vkabSurfPlane by decide,
                                                  show vkabSurfCone ≠ vkabSurfCylinder by decide,
                                                  ↓reduceIte]
                                                rw [hxE, hyE, hzE]; exact ⟨trivial, hxV, hyV, hzV⟩
                                      · ftactic =>
                                          have hN2 : s.kind ≠ vkabSurfCone :=
                                            fun h => hc ((hKindEq 2 (by decide)).mpr h)
                                          apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
                                            (P := fun (gxLo, gxHi, gyLo, gyHi, gzLo, gzHi, ()) ml =>
                                              m = ml ∧
                                              gxHi.toInt * (2 ^ 64 : Int) + (gxLo.toNat : Int) =
                                                glx ∧
                                              gyHi.toInt * (2 ^ 64 : Int) + (gyLo.toNat : Int) =
                                                gly ∧
                                              gzHi.toInt * (2 ^ 64 : Int) + (gzLo.toNat : Int) =
                                                glz)
                                          · rintro _Jg3 ⟨_, _, _, _, _, _, ⟨⟩⟩ _ ⟨rfl, h1, h2, h3⟩
                                            sym => fsteps_nogrp; exact ⟨rfl, h1, h2, h3⟩
                                          · intro _Jg3 _hJg3
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hk3 : s.kind = vkabSurfSphere :=
                                                    (hKindEq 3 (by decide)).mp hc
                                                  dsimp only
                                                  apply vkab_sext_hi_group_wp hLx hlxR; intro hx hxV
                                                  apply vkab_sext_hi_group_wp hLy hlyR; intro hy hyV
                                                  apply vkab_sext_hi_group_wp hLz hlzR; intro hz hzV
                                                  sym =>
                                                    fsteps_nogrp; ftactic =>
                                                    dsimp only [glx, gly, glz]
                                                    simp only [hk3,
                                                      show vkabSurfSphere ≠ vkabSurfPlane by decide,
                                                      show vkabSurfSphere ≠ vkabSurfCylinder by
                                                        decide,
                                                      show vkabSurfSphere ≠ vkabSurfCone by decide,
                                                      ↓reduceIte]
                                                    rw [hLx, hLy, hLz]
                                                    exact ⟨trivial, hxV, hyV, hzV⟩
                                              · ftactic =>
                                                  have hN3 : s.kind ≠ vkabSurfSphere :=
                                                    fun h => hc ((hKindEq 3 (by decide)).mpr h)
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => apply vkab_wp_load64 lsc
                                                    fsteps_nogrp
                                                    ftactic => apply vkab_wp_load64 lr1
                                                    fsteps_nogrp
                                                    ftactic => apply vkab_wp_load64 lr2
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hMulHi
                                                      dsimp only [vals, Arg.val, vkabMul128HiSpec]
                                                      sym =>
                                                        fsteps_nogrp; ftactic =>
                                                        apply wp_call_of_spec; apply hMulHi
                                                        dsimp only [vals, Arg.val, vkabMul128HiSpec]
                                                        sym =>
                                                          fsteps_nogrp; ftactic =>
                                                          apply wp_call_of_spec; apply hMulHi
                                                          dsimp only [vals, Arg.val,
                                                            vkabMul128HiSpec]
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              have h1 := vkab_mul128_pair_val
                                                                (BitVec.ofInt 64 lx)
                                                                (BitVec.ofInt 64 qxy)
                                                              have h2 := vkab_mul128_pair_val
                                                                (BitVec.ofInt 64 ly)
                                                                (BitVec.ofInt 64 qxy)
                                                              have h3 := vkab_mul128_pair_val
                                                                (BitVec.ofInt 64 lz)
                                                                (BitVec.ofInt 64 qz)
                                                              rw [vkab_bv64_ofInt_toInt hlxR,
                                                                vkab_bv64_ofInt_toInt hqxyR] at h1
                                                              rw [vkab_bv64_ofInt_toInt hlyR,
                                                                vkab_bv64_ofInt_toInt hqxyR] at h2
                                                              rw [vkab_bv64_ofInt_toInt hlzR,
                                                                vkab_bv64_ofInt_toInt hqzR] at h3
                                                              dsimp only [glx, gly, glz]
                                                              simp only [hN0, hN1, hN2, hN3,
                                                                ↓reduceIte]
                                                              rw [hLx, hLy, hLz, hscEq]
                                                              simp only [vkab_bv64_ofInt_mul,
                                                                vkab_bv64_ofInt_add,
                                                                vkab_bv64_ofInt_sub]
                                                              rw [vkab_bv64_ofInt_toInt hlxR,
                                                                vkab_bv64_ofInt_toInt hlyR,
                                                                vkab_bv64_ofInt_toInt hlzR,
                                                                vkab_bv64_ofInt_toInt hqxyR,
                                                                vkab_bv64_ofInt_toInt hqzR]
                                                              rw [vkab_bv64_ofInt_mul] at h1 h2 h3
                                                              exact ⟨trivial, h1, h2, h3⟩

#assert_std3 vkab_fma1_wp
#assert_std3 vkab_eval_surf_grad_wp

end LeanQbe.T.Examples.BRep.Proofs
