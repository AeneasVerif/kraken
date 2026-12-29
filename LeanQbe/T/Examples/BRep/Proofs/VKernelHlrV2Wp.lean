/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Math
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Curved Analytic HLR v2 WP Proofs (`BRep/Proofs/VKernelHlrV2Wp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proofs for all `6`
new Stage V5b / Track D curved analytic HLR functions (`18`–`23`):
18. `brep_vkhlr_mul_i64_u64_hi_wp`
19. `brep_vkhlr_sign_quad_rat_wp`
20. `brep_vkhlr_quad_root_count_wp`
21. `brep_vkhlr_check_surf_v2_wp`
22. `brep_vkhlr_curved_silhouette_wp`
23. `brep_vkhlr_ray_quadric_occlude_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Shared V2 Load/Store & 128-Bit Helpers -/

public theorem vkHlr_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkHlr_surfRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {s : VkHlrSurfModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrSurfRoAt p s mR) :
    VkHlrSurfRoAt p s m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨hI, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
    l16⟩
  exact ⟨hI, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15,
    loadVal_frame hEq l16⟩

public theorem vkHlr_rayOccInRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {r : VkHlrRayOccInModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkHlrRayOccInRoAt p r mR) :
    VkHlrRayOccInRoAt p r m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11⟩

private theorem vkHlr_umul64_hi_spec (x y : BitVec 64) :
    let a0 := x &&& 0xFFFFFFFF#64; let a1 := x >>> 32#64
    let b0 := y &&& 0xFFFFFFFF#64; let b1 := y >>> 32#64
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := (p00 >>> 32#64) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
    let hi := p11 + (p01 >>> 32#64) + (p10 >>> 32#64) + (mid >>> 32#64)
    hi.toNat * 2 ^ 64 + (x * y).toNat = x.toNat * y.toNat := by
  intro a0 a1 b0 b1 p00 p01 p10 p11 mid hi
  let lo := (p00 &&& 0xFFFFFFFF#64) ||| (mid <<< 32#64)
  have h : hi.toNat * 2 ^ 64 + lo.toNat = x.toNat * y.toNat := vkHlr_mul128_split x y
  have hloLt : lo.toNat < 2 ^ 64 := BitVec.isLt lo
  have hloEq : lo.toNat = (x * y).toNat := by
    rw [BitVec.toNat_mul, ← h, Nat.mul_comm hi.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt hloLt]
  rw [← hloEq]; exact h

private theorem vkHlr_umul64_hi_spec_int (x y : BitVec 64) :
    let a0 := x &&& 0xFFFFFFFF#64; let a1 := x >>> 32#64
    let b0 := y &&& 0xFFFFFFFF#64; let b1 := y >>> 32#64
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := (p00 >>> 32#64) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
    let hi := p11 + (p01 >>> 32#64) + (p10 >>> 32#64) + (mid >>> 32#64)
    (hi.toNat : Int) * (2 ^ 64 : Int) +
      ((x * y).toNat : Int) = (x.toNat : Int) * (y.toNat : Int) := by
  intro a0 a1 b0 b1 p00 p01 p10 p11 mid hi
  have hN : hi.toNat * 2 ^ 64 + (x * y).toNat = x.toNat * y.toNat := vkHlr_umul64_hi_spec x y
  have hI : ((hi.toNat * 2 ^ 64 + (x * y).toNat : Nat) : Int) = ((x.toNat * y.toNat : Nat) : Int) :=
    congrArg Int.ofNat hN
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hI
  exact hI

private theorem vkHlr_mul_i64_u64_exact (x y : BitVec 64) :
    let prod : Int := x.toInt * (y.toNat : Int)
    let lo : Int := (((x * y).toNat : Nat) : Int)
    let hi : Int := (prod - lo) / (2 ^ 64 : Int)
    vkHlrInI64 hi ∧ hi * (2 ^ 64 : Int) + lo = prod := by
  intro prod lo hi
  have hU : (x.toNat : Int) * (y.toNat : Int) =
      (((x.toNat * y.toNat / 2 ^ 64 : Nat) : Int) * (2 ^ 64 : Int)) + lo := by
    have hdm := (Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 64)).symm
    have hmul : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ 64 := BitVec.toNat_mul x y
    have hI : ((x.toNat * y.toNat : Nat) : Int) =
        (((x.toNat * y.toNat / 2 ^ 64 : Nat) : Int) * (2 ^ 64 : Int)) +
          (((x * y).toNat : Nat) : Int) := by
      rw [hmul]; conv => lhs; rw [hdm]
      rw [Int.natCast_add, Int.natCast_mul]
      have h264 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
      rw [h264, Int.mul_comm (2 ^ 64 : Int)]
    rw [Int.natCast_mul] at hI; exact hI
  have hxRel : x.toInt = (x.toNat : Int) - if x.toInt < 0 then (2 ^ 64 : Int) else 0 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hDiv : prod - lo =
      (((x.toNat * y.toNat / 2 ^ 64 : Nat) : Int) - if x.toInt < 0 then (y.toNat : Int) else 0) *
      (2 ^ 64 : Int) := by
    dsimp only [prod]
    rw [hxRel, Int.sub_mul, hU]
    split <;> grind
  have hHiEq : hi = ((x.toNat * y.toNat / 2 ^ 64 : Nat) : Int) -
      if x.toInt < 0 then (y.toNat : Int) else 0 := by
    dsimp only [hi]; rw [hDiv, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
  have hLoB : 0 ≤ lo ∧
    lo < (2 ^ 64 : Int) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (BitVec.isLt _)⟩
  have hHiB : vkHlrInI64 hi := by
    unfold vkHlrInI64
    have hxB := x.le_toInt; have hxU := x.toInt_lt; have hyU := y.isLt
    have hProdLo : -(2 ^ 63 : Int) * (2 ^ 64 : Int) ≤ prod := by
      have : -(2 ^ 63 : Int) * (y.toNat : Int) ≤ x.toInt * (y.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right hxB (Int.natCast_nonneg _)
      have : -(2 ^ 63 : Int) * (2 ^ 64 : Int) ≤ -(2 ^ 63 : Int) * (y.toNat : Int) := by
        have h1 : (y.toNat : Int) ≤ (2 ^ 64 : Int) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2 ^ 63)
        rw [Int.neg_mul, Int.neg_mul]; omega
      omega
    have hProdHi : prod < (2 ^ 63 : Int) * (2 ^ 64 : Int) := by
      have h1 : x.toInt * (y.toNat : Int) ≤ (2 ^ 63 - 1 : Int) * (y.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      have h2 : (2 ^ 63 - 1 : Int) * (y.toNat : Int) ≤ (2 ^ 63 - 1 : Int) * (2 ^ 64 - 1 : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
      omega
    have hEq : hi * (2 ^ 64 : Int) + lo = prod := by rw [hHiEq]; omega
    omega
  exact ⟨hHiB, by rw [hHiEq]; omega⟩

/-! ## 2. Pure Arithmetic V2 WP Proofs (`18`–`20`) -/

private theorem vkHlr_mul_i64_u64_hi_done (x y hiU : BitVec 64)
    (hHiU : (hiU.toNat : Int) * (2 ^ 64 : Int) + ((x * y).toNat : Int) =
      (x.toNat : Int) * (y.toNat : Int)) :
    (x.slt 0 = true → hiU - y = BitVec.ofInt 64
      ((x.toInt * (y.toNat : Int) - ((x * y).toNat : Int)) / (2 ^ 64 : Int))) ∧
    (x.slt 0 = false → hiU = BitVec.ofInt 64
      ((x.toInt * (y.toNat : Int) - ((x * y).toNat : Int)) / (2 ^ 64 : Int))) := by
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hxLt : x.toNat < 2 ^ 64 := x.isLt
  have h264 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
  have hCast : ∀ z : BitVec 64, BitVec.ofInt 64 (z.toNat : Int) = z := fun z =>
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofInt]
      have h1 : (z.toNat : Int) % ((2 ^ 64 : Nat) : Int) = (z.toNat : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr z.isLt)
      rw [h1]; rfl)
  constructor
  · intro hc
    have hxN : x.toInt < 0 := by
      have := (BitVec.slt_iff_toInt_lt (x := x) (y := 0)).mp hc; omega
    have hxRel : x.toInt = (x.toNat : Int) - (2 ^ 64 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond] at hxN ⊢; split at hxN
      · omega
      rw [ite_eq_right (by assumption), h264]
    have hHiEq : ((hiU.toNat : Int) - (y.toNat : Int)) =
        (x.toInt * (y.toNat : Int) - ((x * y).toNat : Int)) / (2 ^ 64 : Int) := by
      have hmul : ((hiU.toNat : Int) - (y.toNat : Int)) * (2 ^ 64 : Int) =
          x.toInt * (y.toNat : Int) - ((x * y).toNat : Int) := by
        rw [hxRel, Int.sub_mul, Int.sub_mul, ← hHiU]; grind
      rw [← hmul, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
    rw [← hHiEq, ← vkHlr_bv64_ofInt_sub, hCast, hCast]
  intro hc
  have hx0 : 0 ≤ x.toInt := Classical.byContradiction fun h => by
    have ht : x.slt 0 = true := (BitVec.slt_iff_toInt_lt (x := x) (y := 0)).mpr (by omega)
    rw [ht] at hc; exact Bool.noConfusion hc
  have hxRel : x.toInt = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at hx0 ⊢; split at hx0
    · rw [ite_eq_left (by assumption)]
    rw [h264] at hx0; omega
  have hHiEq : (hiU.toNat : Int) =
      (x.toInt * (y.toNat : Int) - ((x * y).toNat : Int)) / (2 ^ 64 : Int) := by
    have hmul : (hiU.toNat : Int) * (2 ^ 64 : Int) =
        x.toInt * (y.toNat : Int) - ((x * y).toNat : Int) := by
      rw [hxRel, ← hHiU]; omega
    rw [← hmul, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]
  rw [← hHiEq, hCast]

/-- 18. WP proof for `brep_vkhlr_mul_i64_u64_hi`. -/
public theorem brep_vkhlr_mul_i64_u64_hi_wp (Γ : Env) :
    ∀ xs m Q X, brepVkHlrMulI64U64HiSpec xs m Q X →
      Func.wp Γ brep_vkhlr_mul_i64_u64_hi.body xs m Q X := by
  dsimp only [brep_vkhlr_mul_i64_u64_hi]
  rintro ⟨x, y, ⟨⟩⟩ m Q X hQ0
  dsimp only [brepVkHlrMulI64U64HiSpec] at hQ0
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hDone := vkHlr_mul_i64_u64_hi_done x y _ (vkHlr_umul64_hi_spec_int x y)
  dsimp only [Func.wp, brep_vkhlr_mul_i64_u64_hi_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (v, ()) m1 => m = m1 ∧ v = BitVec.ofInt 64
          ((x.toInt * (y.toNat : Int) - ((x * y).toNat : Int)) / (2 ^ 64 : Int)))
      · rintro _J ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        exact hQ.val
      intro _J _hJ
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, hDone.1 hc⟩
        ftactic => exact ⟨rfl, hDone.2 hc⟩

/-- 19. WP proof for `brep_vkhlr_sign_quad_rat`. -/
public theorem brep_vkhlr_sign_quad_rat_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vkhlr_mul_i64_u64_hi" brepVkHlrMulI64U64HiSpec) :
    ∀ xs m Q X, brepVkHlrSignQuadRatSpec xs m Q X →
      Func.wp Γ brep_vkhlr_sign_quad_rat.body xs m Q X := by
  dsimp only [brep_vkhlr_sign_quad_rat]
  rintro ⟨a, b, c, p, q, ⟨⟩⟩ m Q X ⟨ha1, ha2, hb1, hb2, hc1, hc2, hpB, hqB, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hp2 : (p * p).toNat = p.toNat * p.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hpB hpB; omega)]
  have hpq : (p * q).toNat = p.toNat * q.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hpB hqB; omega)]
  have hq2 : (q * q).toNat = q.toNat * q.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hqB hqB; omega)]
  dsimp only [Func.wp, brep_vkhlr_sign_quad_rat_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkHlrMulI64U64HiSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkHlrMulI64U64HiSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMulHi
              dsimp only [vals, Arg.val, brepVkHlrMulI64U64HiSpec]
              have he1 := vkHlr_mul_i64_u64_exact a (p * p)
              have he2 := vkHlr_mul_i64_u64_exact b (p * q)
              have he3 := vkHlr_mul_i64_u64_exact c (q * q)
              dsimp only at he1 he2 he3
              let h1I := (a.toInt * ((p * p).toNat : Int) -
                ((a * (p * p)).toNat : Int)) / (2 ^ 64 : Int)
              let h2I := (b.toInt * ((p * q).toNat : Int) -
                ((b * (p * q)).toNat : Int)) / (2 ^ 64 : Int)
              let h3I := (c.toInt * ((q * q).toNat : Int) -
                ((c * (q * q)).toNat : Int)) / (2 ^ 64 : Int)
              let l1 := a * (p * p); let l2 := b * (p * q); let l3 := c * (q * q)
              have hSumExact : ∀ (c12 c123 : Int),
                  c12 = (if (l1 + l2).toNat < l1.toNat then 1 else 0) →
                  c123 = (if (l1 + l2 + l3).toNat < (l1 + l2).toNat then 1 else 0) →
                  let shiI := h1I + h2I + h3I + c12 + c123
                  vkHlrInI64 shiI ∧
                  shiI * (2 ^ 64 : Int) + ((l1 + l2 + l3).toNat : Int) =
                    a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) := by
                intro c12 c123 hc12 hc123 shiI
                have hs12 : ((l1 + l2).toNat : Int) + c12 * (2 ^ 64 : Int) =
                    (l1.toNat : Int) + (l2.toNat : Int) := by
                  rw [hc12, BitVec.toNat_add]
                  have := l1.isLt; have := l2.isLt
                  by_cases hov : l1.toNat + l2.toNat < 2 ^ 64
                  · rw [Nat.mod_eq_of_lt hov, ite_eq_right (by omega)]; omega
                  have hmod : (l1.toNat + l2.toNat) % 2 ^ 64 = l1.toNat + l2.toNat - 2 ^ 64 := by
                    omega
                  rw [hmod, ite_eq_left (by omega)]; omega
                have hs123 : ((l1 + l2 + l3).toNat : Int) + c123 * (2 ^ 64 : Int) =
                    ((l1 + l2).toNat : Int) + (l3.toNat : Int) := by
                  rw [hc123, BitVec.toNat_add]
                  have := (l1 + l2).isLt; have := l3.isLt
                  by_cases hov : (l1 + l2).toNat + l3.toNat < 2 ^ 64
                  · rw [Nat.mod_eq_of_lt hov, ite_eq_right (by omega)]; omega
                  have hmod : ((l1 + l2).toNat + l3.toNat) % 2 ^ 64 =
                      (l1 + l2).toNat + l3.toNat - 2 ^ 64 := by omega
                  rw [hmod, ite_eq_left (by omega)]; omega
                have hTot : shiI * (2 ^ 64 : Int) + ((l1 + l2 + l3).toNat : Int) =
                    a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) := by
                  have h1 : h1I * (2 ^ 64 : Int) + (l1.toNat : Int) =
                      a.toInt * ((p.toNat : Int) * (p.toNat : Int)) := by
                    dsimp only [h1I, l1]; rw [he1.2, hp2, Int.natCast_mul]
                  have h2 : h2I * (2 ^ 64 : Int) + (l2.toNat : Int) =
                      b.toInt * ((p.toNat : Int) * (q.toNat : Int)) := by
                    dsimp only [h2I, l2]; rw [he2.2, hpq, Int.natCast_mul]
                  have h3 : h3I * (2 ^ 64 : Int) + (l3.toNat : Int) =
                      c.toInt * ((q.toNat : Int) * (q.toNat : Int)) := by
                    dsimp only [h3I, l3]; rw [he3.2, hq2, Int.natCast_mul]
                  dsimp only [shiI]
                  have : (h1I + h2I + h3I + c12 + c123) * (2 ^ 64 : Int) =
                      h1I * (2 ^ 64 : Int) + h2I * (2 ^ 64 : Int) + h3I * (2 ^ 64 : Int) +
                      c12 * (2 ^ 64 : Int) + c123 * (2 ^ 64 : Int) := by grind
                  omega
                have hBnd : vkHlrInI64 shiI := by
                  unfold vkHlrInI64
                  have hm1 : -(2 ^ 108 : Int) ≤ a.toInt * ((p.toNat : Int) * (p.toNat : Int)) ∧
                      a.toInt * ((p.toNat : Int) * (p.toNat : Int)) ≤ (2 ^ 108 : Int) := by
                    have hp2I : (0 : Int) ≤ (p.toNat : Int) * (p.toNat : Int) ∧
                        (p.toNat : Int) * (p.toNat : Int) ≤ (2 ^ 48 : Int) := by
                      have := Nat.mul_le_mul hpB hpB
                      exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
                        by rw [← Int.natCast_mul]; omega⟩
                    exact ⟨Int.le_trans (by have := Int.mul_le_mul_of_nonneg_left hp2I.2 (by
                      decide : (0 : Int) ≤ 2 ^ 60); rw [Int.neg_mul]; omega)
                             (Int.mul_le_mul_of_nonneg_right ha1 hp2I.1),
                           Int.le_trans (Int.mul_le_mul_of_nonneg_right ha2 hp2I.1)
                             (by have := Int.mul_le_mul_of_nonneg_left hp2I.2 (by decide : (0 : Int)
                               ≤ 2 ^ 60); omega)⟩
                  have hm2 : -(2 ^ 108 : Int) ≤ b.toInt * ((p.toNat : Int) * (q.toNat : Int)) ∧
                      b.toInt * ((p.toNat : Int) * (q.toNat : Int)) ≤ (2 ^ 108 : Int) := by
                    have hpqI : (0 : Int) ≤ (p.toNat : Int) * (q.toNat : Int) ∧
                        (p.toNat : Int) * (q.toNat : Int) ≤ (2 ^ 48 : Int) := by
                      have := Nat.mul_le_mul hpB hqB
                      exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
                        by rw [← Int.natCast_mul]; omega⟩
                    exact ⟨Int.le_trans (by have := Int.mul_le_mul_of_nonneg_left hpqI.2 (by
                      decide : (0 : Int) ≤ 2 ^ 60); rw [Int.neg_mul]; omega)
                             (Int.mul_le_mul_of_nonneg_right hb1 hpqI.1),
                           Int.le_trans (Int.mul_le_mul_of_nonneg_right hb2 hpqI.1)
                             (by have := Int.mul_le_mul_of_nonneg_left hpqI.2 (by decide : (0 : Int)
                               ≤ 2 ^ 60); omega)⟩
                  have hm3 : -(2 ^ 108 : Int) ≤ c.toInt * ((q.toNat : Int) * (q.toNat : Int)) ∧
                      c.toInt * ((q.toNat : Int) * (q.toNat : Int)) ≤ (2 ^ 108 : Int) := by
                    have hq2I : (0 : Int) ≤ (q.toNat : Int) * (q.toNat : Int) ∧
                        (q.toNat : Int) * (q.toNat : Int) ≤ (2 ^ 48 : Int) := by
                      have := Nat.mul_le_mul hqB hqB
                      exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
                        by rw [← Int.natCast_mul]; omega⟩
                    exact ⟨Int.le_trans (by have := Int.mul_le_mul_of_nonneg_left hq2I.2 (by
                      decide : (0 : Int) ≤ 2 ^ 60); rw [Int.neg_mul]; omega)
                             (Int.mul_le_mul_of_nonneg_right hc1 hq2I.1),
                           Int.le_trans (Int.mul_le_mul_of_nonneg_right hc2 hq2I.1)
                             (by have := Int.mul_le_mul_of_nonneg_left hq2I.2 (by decide : (0 : Int)
                               ≤ 2 ^ 60); omega)⟩
                  have hLoLt := (l1 + l2 + l3).isLt
                  omega
                exact ⟨hBnd, hTot⟩
              let c12I : Int := if (l1 + l2).toNat < l1.toNat then 1 else 0
              let c123I : Int := if (l1 + l2 + l3).toNat < (l1 + l2).toNat then 1 else 0
              have hSE := hSumExact c12I c123I rfl rfl
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (c12Bv, ()) m1 => m = m1 ∧ c12Bv = BitVec.ofInt 64 c12I)
                  · rintro _J1 ⟨c12Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64])
                          (P := fun (c123Bv, ()) m2 => m = m2 ∧ c123Bv = BitVec.ofInt 64 c123I)
                        · rintro _J2 ⟨c123Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                          have hShiBv : BitVec.ofInt 64 h1I + BitVec.ofInt 64 h2I +
                              BitVec.ofInt 64 h3I + BitVec.ofInt 64 c12I + BitVec.ofInt 64 c123I =
                              BitVec.ofInt 64 (h1I + h2I + h3I + c12I + c123I) := by
                            simp only [vkHlr_bv64_ofInt_add]
                          have hLoLt := (l1 + l2 + l3).isLt
                          have h0I : (0 : BitVec 64).toInt = 0 := rfl
                          have hTotSE : (h1I + h2I + h3I + c12I + c123I) * (2 ^ 64 : Int) +
                              ((l1 + l2 + l3).toNat : Int) =
                              a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                              b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                              c.toInt * ((q.toNat : Int) * (q.toNat : Int)) := hSE.2
                          have hLoLtI : (0 : Int) ≤ ((l1 + l2 + l3).toNat : Int) ∧
                              ((l1 + l2 + l3).toNat : Int) < (2 ^ 64 : Int) :=
                            ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hLoLt⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hSlt : h1I + h2I + h3I + c12I + c123I < 0 := by
                                  have h1 := (BitVec.slt_iff_toInt_lt.mp hc)
                                  change (BitVec.ofInt 64 h1I + BitVec.ofInt 64 h2I +
                                    BitVec.ofInt 64 h3I +
                                    BitVec.ofInt 64 c12I +
                                      BitVec.ofInt 64 c123I).toInt < (0 : BitVec 64).toInt at h1
                                  rw [hShiBv, vkHlr_bv64_ofInt_toInt hSE.1, h0I] at h1; exact h1
                                have hMul : (h1I + h2I + h3I + c12I +
                                  c123I) * (2 ^ 64 : Int) ≤ -(2 ^ 64 : Int) := by
                                  have := Int.mul_le_mul_of_nonneg_right (show h1I + h2I + h3I +
                                    c12I + c123I ≤ -1 by omega) (by decide : (0 : Int) ≤ 2 ^ 64)
                                  omega
                                have hvNeg : a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) < 0 := by
                                      rw [← hTotSE]; omega
                                have hv := hQ.val; unfold vkHlrSignQuadRat at hv; simpa [hvNeg]
                                  using hv
                            · ftactic =>
                                rename_i hge
                                have hSgt : 0 < h1I + h2I + h3I + c12I + c123I := by
                                  have h1 := (BitVec.slt_iff_toInt_lt.mp hc)
                                  change (0 : BitVec 64).toInt < (BitVec.ofInt 64 h1I +
                                    BitVec.ofInt 64 h2I +
                                    BitVec.ofInt 64 h3I + BitVec.ofInt 64 c12I +
                                      BitVec.ofInt 64 c123I).toInt at h1
                                  rw [hShiBv, vkHlr_bv64_ofInt_toInt hSE.1, h0I] at h1; exact h1
                                have hMul : (2 ^ 64 : Int) ≤ (h1I + h2I + h3I + c12I +
                                  c123I) * (2 ^ 64 : Int) := by
                                  have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ h1I +
                                    h2I + h3I + c12I +
                                      c123I by omega) (by decide : (0 : Int) ≤ 2 ^ 64)
                                  omega
                                have hvPos : 0 < a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) := by
                                      rw [← hTotSE]; omega
                                have hnl : ¬ (a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) < 0) := by omega
                                have hne : a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) ≠ 0 := by omega
                                have hv := hQ.val; unfold vkHlrSignQuadRat at hv; simpa [hnl,
                                  hne] using hv
                            · ftactic =>
                                rename_i hge _
                                have hSge : 0 ≤ h1I + h2I + h3I + c12I + c123I :=
                                  Classical.byContradiction fun hn => by
                                    have ht : (BitVec.ofInt 64 (h1I + h2I + h3I + c12I +
                                      c123I)).slt 0 = true := BitVec.slt_iff_toInt_lt.mpr (by
                                        rw [vkHlr_bv64_ofInt_toInt hSE.1, h0I]; omega)
                                    rw [← hShiBv] at ht
                                    exact Bool.noConfusion (ht.symm.trans hge)
                                have hMul : 0 ≤ (h1I + h2I + h3I + c12I + c123I) * (2 ^ 64 : Int) :=
                                  Int.mul_nonneg hSge (by decide)
                                have hloP : (0 : Int) < ((l1 + l2 + l3).toNat : Int) :=
                                  Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hc
                                    (BitVec.eq_of_toNat_eq h0))
                                have hvPos : 0 < a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) := by
                                  rw [← hTotSE]; exact Int.add_pos_of_nonneg_of_pos hMul hloP
                                have hnl : ¬ (a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) < 0) := by omega
                                have hne : a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                    b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                    c.toInt * ((q.toNat : Int) * (q.toNat : Int)) ≠ 0 := by omega
                                have hv := hQ.val; unfold vkHlrSignQuadRat at hv; simpa [hnl,
                                  hne] using hv
                            ftactic =>
                              rename_i hge hle
                              have hSge : 0 ≤ h1I + h2I + h3I + c12I + c123I :=
                                Classical.byContradiction fun hn => by
                                  have ht : (BitVec.ofInt 64 (h1I + h2I + h3I + c12I +
                                    c123I)).slt 0 = true := BitVec.slt_iff_toInt_lt.mpr (by
                                      rw [vkHlr_bv64_ofInt_toInt hSE.1, h0I]; omega)
                                  rw [← hShiBv] at ht
                                  exact Bool.noConfusion (ht.symm.trans hge)
                              have hSle : h1I + h2I + h3I + c12I + c123I ≤ 0 :=
                                Classical.byContradiction fun hn => by
                                  have ht : (0 : BitVec 64).slt (BitVec.ofInt 64 (h1I + h2I + h3I +
                                    c12I + c123I)) = true := BitVec.slt_iff_toInt_lt.mpr (by
                                      rw [vkHlr_bv64_ofInt_toInt hSE.1, h0I]; omega)
                                  rw [← hShiBv] at ht
                                  exact Bool.noConfusion (ht.symm.trans hle)
                              have hS0 : h1I + h2I + h3I + c12I + c123I = 0 := by omega
                              have hloN : (l1 + l2 + l3).toNat = 0 := congrArg BitVec.toNat hc
                              have hv0 : a.toInt * ((p.toNat : Int) * (p.toNat : Int)) +
                                  b.toInt * ((p.toNat : Int) * (q.toNat : Int)) +
                                  c.toInt * ((q.toNat : Int) * (q.toNat : Int)) = 0 := by
                                rw [← hTotSE, hS0, hloN]; rfl
                              have hv := hQ.val; unfold vkHlrSignQuadRat at hv; simpa [hv0] using hv
                        intro _J2 _hJ2
                        have hL12 : (l1 + l2).toNat = (a.toNat * (p.toNat * p.toNat % 2 ^ 64) +
                            b.toNat * (p.toNat * q.toNat % 2 ^ 64)) % 2 ^ 64 := by
                          dsimp only [l1, l2]
                          rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
                            BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_add_mod, Nat.add_mod_mod]
                        have hL123 : (l1 + l2 +
                          l3).toNat = (a.toNat * (p.toNat * p.toNat % 2 ^ 64) +
                            b.toNat * (p.toNat * q.toNat % 2 ^ 64) +
                            c.toNat * (q.toNat * q.toNat % 2 ^ 64)) % 2 ^ 64 := by
                          dsimp only [l1, l2, l3]
                          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
                            BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
                            BitVec.toNat_mul]
                          simp only [Nat.mod_add_mod, Nat.add_mod_mod]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hlt : (l1 + l2 + l3).toNat < (l1 + l2).toNat := by
                                rw [hL123, hL12]; exact hc
                              exact ⟨rfl, by dsimp only [c123I]; rw [ite_eq_left hlt]; rfl⟩
                          ftactic =>
                            have hnl : ¬ (l1 + l2 + l3).toNat < (l1 + l2).toNat := by
                              rw [hL123, hL12]; exact hc
                            exact ⟨rfl, by dsimp only [c123I]; rw [ite_eq_right hnl]; rfl⟩
                  intro _J1 _hJ1
                  have hL1 : l1.toNat = a.toNat * (p.toNat * p.toNat % 2 ^ 64) % 2 ^ 64 := by
                    dsimp only [l1]; rw [BitVec.toNat_mul, BitVec.toNat_mul]
                  have hL12 : (l1 + l2).toNat = (a.toNat * (p.toNat * p.toNat % 2 ^ 64) +
                      b.toNat * (p.toNat * q.toNat % 2 ^ 64)) % 2 ^ 64 := by
                    dsimp only [l1, l2]; rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
                      BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_add_mod, Nat.add_mod_mod]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : (l1 + l2).toNat < l1.toNat := by rw [hL12, hL1]; exact hc
                        exact ⟨rfl, by dsimp only [c12I]; rw [ite_eq_left hlt]; rfl⟩
                    ftactic =>
                      have hnl : ¬ (l1 + l2).toNat < l1.toNat := by rw [hL12, hL1]; exact hc
                      exact ⟨rfl, by dsimp only [c12I]; rw [ite_eq_right hnl]; rfl⟩

/-- 20. WP proof for `brep_vkhlr_quad_root_count`. -/
public theorem brep_vkhlr_quad_root_count_wp (Γ : Env) :
    ∀ xs m Q X, brepVkHlrQuadRootCountSpec xs m Q X →
      Func.wp Γ brep_vkhlr_quad_root_count.body xs m Q X := by
  dsimp only [brep_vkhlr_quad_root_count]
  rintro ⟨sa, sb, vaVb, abCl, dz, ⟨⟩⟩ m Q X hQ0
  dsimp only [brepVkHlrQuadRootCountSpec] at hQ0
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hShr1 : ∀ x : BitVec 64, (x >>> 1#64).toNat = x.toNat >>> 1 := fun x => by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]; rfl
  have hNe0 : ∀ x : BitVec 64, (x ≠ 0#64) ↔ x.toNat ≠ 0 := fun x =>
    ⟨fun h h0 => h (BitVec.eq_of_toNat_eq h0), fun h h0 => h (by rw [h0]; rfl)⟩
  have hEqN : ∀ (x : BitVec 64) (n : Nat), n < 2 ^ 64 → (x = BitVec.ofNat 64 n ↔ x.toNat = n)
    := fun x n hn =>
    ⟨fun h => by rw [h, vkHlr_bv64_ofNat_toNat hn],
     fun h => BitVec.eq_of_toNat_eq (by rw [vkHlr_bv64_ofNat_toNat hn]; exact h)⟩
  have h4 : (abCl &&& 4).toNat = abCl.toNat &&& 4 := by rw [BitVec.toNat_and]; rfl
  have h1a : (vaVb &&& 1#64).toNat = vaVb.toNat &&& 1 := by rw [BitVec.toNat_and]; rfl
  have h1b : ((vaVb >>> 1#64) &&& 1#64).toNat = (vaVb.toNat >>> 1) &&& 1 := by
    rw [BitVec.toNat_and, hShr1]; rfl
  have h1c : (abCl &&& 1#64).toNat = abCl.toNat &&& 1 := by rw [BitVec.toNat_and]; rfl
  have h1d : ((abCl >>> 1#64) &&& 1#64).toNat = (abCl.toNat >>> 1) &&& 1 := by
    rw [BitVec.toNat_and, hShr1]; rfl
  have hsa0 : (sa = 0#64) ↔ sa.toNat = 0 := hEqN sa 0 (by decide)
  have hsa1 : (sa = 1#64) ↔ sa.toNat = 1 := hEqN sa 1 (by decide)
  have hsa2 : (sa = 2#64) ↔ sa.toNat = 2 := hEqN sa 2 (by decide)
  have hsb0 : (sb = 0#64) ↔ sb.toNat = 0 := hEqN sb 0 (by decide)
  have hsb1 : (sb = 1#64) ↔ sb.toNat = 1 := hEqN sb 1 (by decide)
  have hsb2 : (sb = 2#64) ↔ sb.toNat = 2 := hEqN sb 2 (by decide)
  let va := vaVb.toNat &&& 1
  let vb := (vaVb.toNat >>> 1) &&& 1
  let acl := abCl.toNat &&& 1
  let bcl := (abCl.toNat >>> 1) &&& 1
  let c0 : Nat :=
    if sa.toNat = 0 ∧ sb.toNat = 2 then 1
    else if sa.toNat = 2 ∧ sb.toNat = 0 then 1
    else if sa.toNat = 1 ∧ sb.toNat = 2 ∧ va ≠ 0 then 1
    else if sa.toNat = 2 ∧ sb.toNat = 1 ∧ vb ≠ 0 then 1
    else if sa.toNat = 2 ∧ sb.toNat = 2 ∧ va ≠ 0 ∧ vb ≠ 0 then (if dz.toNat ≠ 0 then 1 else 2)
    else 0
  let c1 : Nat := if acl ≠ 0 ∧ sa.toNat = 1 then c0 + 1 else c0
  let c2 : Nat := if bcl ≠ 0 ∧ sb.toNat = 1 then c1 + 1 else c1
  let c3 : Nat := if c2 > 2 then 2 else c2
  have hc0Le : c0 ≤ 2 := by
    dsimp only [c0]; split <;> (try omega); split <;> (try omega); split <;> (try omega); split <;>
      (try omega); split <;> (try split) <;> omega
  have hc1Le : c1 ≤ 3 := by dsimp only [c1]; split <;> omega
  have hc2Le : c2 ≤ 4 := by dsimp only [c2]; split <;> omega
  dsimp only [Func.wp, brep_vkhlr_quad_root_count_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hDeg
        have hD : abCl.toNat &&& 4 ≠ 0 := by rw [← h4]; exact (hNe0 _).mp hDeg
        have hs : sa.toNat = 1 := hsa1.mp hc
        have hEq : vkHlrQuadRootCount sa.toNat sb.toNat vaVb.toNat abCl.toNat dz.toNat = 1 := by
          unfold vkHlrQuadRootCount; rw [ite_eq_left hD, ite_eq_left hs]
        have hv := hQ.val; rw [hEq] at hv; exact hv
    · ftactic =>
        rename_i hDeg
        have hD : abCl.toNat &&& 4 ≠ 0 := by rw [← h4]; exact (hNe0 _).mp hDeg
        have hs : sa.toNat ≠ 1 := fun h => hc (hsa1.mpr h)
        have hEq : vkHlrQuadRootCount sa.toNat sb.toNat vaVb.toNat abCl.toNat dz.toNat = 0 := by
          unfold vkHlrQuadRootCount; rw [ite_eq_left hD, ite_eq_right hs]
        have hv := hQ.val; rw [hEq] at hv; exact hv
    ftactic =>
      have hNoDeg : ¬ (abCl.toNat &&& 4 ≠ 0) := fun h =>
        (hNe0 _).mpr (by rw [h4]; exact h) hc
      have hFin : Q (BitVec.ofNat 64 c3, ()) m := by
        have hEq : vkHlrQuadRootCount sa.toNat sb.toNat vaVb.toNat abCl.toNat dz.toNat = c3 := by
          unfold vkHlrQuadRootCount; rw [ite_eq_right hNoDeg]
        have hv := hQ.val; rw [hEq] at hv; exact hv
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (ts := [i64]) (P
            := fun (v0, ()) m1 => m = m1 ∧ v0 = BitVec.ofNat 64 c0)
          · rintro _Jc0 ⟨v0, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            apply wp_join_group (ts := [i64]) (P
              := fun (v1, ()) m2 => m = m2 ∧ v1 = BitVec.ofNat 64 c1)
            · rintro _Jc1 ⟨v1, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              apply wp_join_group (ts := [i64]) (P
                := fun (v2, ()) m3 => m = m3 ∧ v2 = BitVec.ofNat 64 c2)
              · rintro _Jc2 ⟨v2, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                apply wp_join_group (ts := [i64]) (P
                  := fun (v3, ()) m4 => m = m4 ∧ v3 = BitVec.ofNat 64 c3)
                · rintro _Jc3 ⟨v3, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                  exact hFin
                intro _Jc3 _hJc3
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgt : c2 > 2 := by
                        have h2 : (2 : BitVec 64).toNat = 2 := rfl
                        have hm : c2 % 2 ^ 64 = c2 := Nat.mod_eq_of_lt (by omega)
                        omega
                      exact ⟨rfl, by dsimp only [c3]; rw [ite_eq_left hgt]; rfl⟩
                  ftactic =>
                    have hng : ¬ c2 > 2 := by
                      have h2 : (2 : BitVec 64).toNat = 2 := rfl
                      have hm : c2 % 2 ^ 64 = c2 := Nat.mod_eq_of_lt (by omega)
                      omega
                    exact ⟨rfl, by dsimp only [c3]; rw [ite_eq_right hng]⟩
              intro _Jc2 _hJc2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hB
                    have hB' : bcl ≠ 0 := by dsimp only [bcl]; rw [← h1d]; exact (hNe0 _).mp hB
                    have hs : sb.toNat = 1 := hsb1.mp hc
                    have hAdd : BitVec.ofNat 64 c1 + 1 = BitVec.ofNat 64 c2 := by
                      dsimp only [c2]; rw [ite_eq_left ⟨hB', hs⟩]
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, vkHlr_bv64_ofNat_toNat (by omega),
                        vkHlr_bv64_ofNat_toNat (by omega), show (1 : BitVec 64).toNat =
                          1 from rfl]; omega
                    exact ⟨rfl, hAdd⟩
                · ftactic =>
                    have hns : sb.toNat ≠ 1 := fun h => hc (hsb1.mpr h)
                    exact ⟨rfl, by dsimp only [c2]; rw [ite_eq_right (fun ⟨_, h⟩ => hns h)]⟩
                ftactic =>
                  have hnB : bcl = 0 := by
                    dsimp only [bcl]; rw [← h1d]; exact congrArg BitVec.toNat hc
                  exact ⟨rfl, by dsimp only [c2]; rw [ite_eq_right (fun ⟨h, _⟩ => h hnB)]⟩
            intro _Jc1 _hJc1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hA
                  have hA' : acl ≠ 0 := by dsimp only [acl]; rw [← h1c]; exact (hNe0 _).mp hA
                  have hs : sa.toNat = 1 := hsa1.mp hc
                  have hAdd : BitVec.ofNat 64 c0 + 1 = BitVec.ofNat 64 c1 := by
                    dsimp only [c1]; rw [ite_eq_left ⟨hA', hs⟩]
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, vkHlr_bv64_ofNat_toNat (by omega),
                      vkHlr_bv64_ofNat_toNat (by omega), show (1 : BitVec 64).toNat =
                        1 from rfl]; omega
                  exact ⟨rfl, hAdd⟩
              · ftactic =>
                  have hns : sa.toNat ≠ 1 := fun h => hc (hsa1.mpr h)
                  exact ⟨rfl, by dsimp only [c1]; rw [ite_eq_right (fun ⟨_, h⟩ => hns h)]⟩
              ftactic =>
                have hnA : acl = 0 := by
                  dsimp only [acl]; rw [← h1c]; exact congrArg BitVec.toNat hc
                exact ⟨rfl, by dsimp only [c1]; rw [ite_eq_right (fun ⟨h, _⟩ => h hnA)]⟩
          intro _Jc0 _hJc0
          apply wp_join_group (ts := []) (P
            := fun () m1 => m = m1 ∧ ¬ (sa.toNat = 0 ∧ sb.toNat = 2))
          · rintro _J1 ⟨⟩ _ ⟨rfl, hn1⟩
            apply wp_join_group (ts := [i64]) (P
              := fun (v0, ()) m1 => m = m1 ∧ v0 = BitVec.ofNat 64 c0)
            · rintro _ ⟨v0, ⟨⟩⟩ _ h; sym => fsteps_nogrp; ftactic => exact h
            intro _ _
            apply wp_join_group (ts := []) (P
              := fun () m2 => m = m2 ∧ ¬ (sa.toNat = 0 ∧ sb.toNat = 2) ∧ ¬ (sa.toNat = 2 ∧
                sb.toNat = 0))
            · rintro _J2 ⟨⟩ _ ⟨rfl, _, hn2⟩
              apply wp_join_group (ts := [i64]) (P
                := fun (v0, ()) m1 => m = m1 ∧ v0 = BitVec.ofNat 64 c0)
              · rintro _ ⟨v0, ⟨⟩⟩ _ h; sym => fsteps_nogrp; ftactic => exact h
              intro _ _
              apply wp_join_group (ts := []) (P
                := fun () m3 => m = m3 ∧ ¬ (sa.toNat = 0 ∧ sb.toNat = 2) ∧ ¬ (sa.toNat = 2 ∧
                  sb.toNat = 0) ∧ ¬ (sa.toNat = 1 ∧ sb.toNat = 2 ∧ va ≠ 0))
              · rintro _J3 ⟨⟩ _ ⟨rfl, _, _, hn3⟩
                apply wp_join_group (ts := [i64]) (P
                  := fun (v0, ()) m1 => m = m1 ∧ v0 = BitVec.ofNat 64 c0)
                · rintro _ ⟨v0, ⟨⟩⟩ _ h; sym => fsteps_nogrp; ftactic => exact h
                intro _ _
                apply wp_join_group (ts := []) (P
                  := fun () m4 => m = m4 ∧ ¬ (sa.toNat = 0 ∧ sb.toNat = 2) ∧ ¬ (sa.toNat = 2 ∧
                    sb.toNat = 0) ∧ ¬ (sa.toNat = 1 ∧ sb.toNat = 2 ∧ va ≠ 0) ∧ ¬ (sa.toNat = 2 ∧
                      sb.toNat = 1 ∧ vb ≠ 0))
                · rintro _J4 ⟨⟩ _ ⟨rfl, _, _, _, hn4⟩
                  apply wp_join_group (ts := [i64]) (P
                    := fun (v0, ()) m1 => m = m1 ∧ v0 = BitVec.ofNat 64 c0)
                  · rintro _ ⟨v0, ⟨⟩⟩ _ h; sym => fsteps_nogrp; ftactic => exact h
                  intro _ _
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i h1 h2 h3
                        have hs1 : sa.toNat = 2 := hsa2.mp h1
                        have hs2 : sb.toNat = 2 := hsb2.mp h2
                        have hva : va ≠ 0 := by dsimp only [va]; rw [← h1a]; exact (hNe0 _).mp h3
                        have hvb : vb ≠ 0 := by dsimp only [vb]; rw [← h1b]; exact (hNe0 _).mp hc
                        apply wp_join_group (ts := [i64]) (P
                          := fun (v0, ()) m1 => m = m1 ∧ v0 = BitVec.ofNat 64 c0)
                        · rintro _ ⟨v0, ⟨⟩⟩ _ h; sym => fsteps_nogrp; ftactic => exact h
                        intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hdz : dz.toNat ≠ 0 := (hNe0 _).mp hc
                              exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1,
                                ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
                                  ite_eq_left ⟨hs1, hs2, hva, hvb⟩, ite_eq_left hdz]; rfl⟩
                          ftactic =>
                            have hdz : dz.toNat = 0 := congrArg BitVec.toNat hc
                            exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                              ite_eq_right hn3, ite_eq_right hn4, ite_eq_left ⟨hs1, hs2, hva, hvb⟩,
                                ite_eq_right (by omega)]; rfl⟩
                    · ftactic =>
                        have hvb : vb = 0 := by
                          dsimp only [vb]; rw [← h1b]; exact congrArg BitVec.toNat hc
                        exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                          ite_eq_right hn3, ite_eq_right hn4, ite_eq_right (fun ⟨_, _, _,
                            h⟩ => h hvb)]; rfl⟩
                    · ftactic =>
                        have hva : va = 0 := by
                          dsimp only [va]; rw [← h1a]; exact congrArg BitVec.toNat hc
                        exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                          ite_eq_right hn3, ite_eq_right hn4, ite_eq_right (fun ⟨_, _, h,
                            _⟩ => h hva)]; rfl⟩
                    · ftactic =>
                        have hsb : sb.toNat ≠ 2 := fun h => hc (hsb2.mpr h)
                        exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                          ite_eq_right hn3, ite_eq_right hn4, ite_eq_right (fun ⟨_, h, _,
                            _⟩ => hsb h)]; rfl⟩
                    ftactic =>
                      have hsa : sa.toNat ≠ 2 := fun h => hc (hsa2.mpr h)
                      exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                        ite_eq_right hn3, ite_eq_right hn4, ite_eq_right (fun ⟨h, _, _,
                          _⟩ => hsa h)]; rfl⟩
                intro _J4 _hJ4
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i h1 h2
                      have hs1 : sa.toNat = 2 := hsa2.mp h1
                      have hs2 : sb.toNat = 1 := hsb1.mp h2
                      have hvb : vb ≠ 0 := by dsimp only [vb]; rw [← h1b]; exact (hNe0 _).mp hc
                      exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                        ite_eq_right hn3, ite_eq_left ⟨hs1, hs2, hvb⟩]; rfl⟩
                  · ftactic =>
                      have hvb : vb = 0 := by
                        dsimp only [vb]; rw [← h1b]; exact congrArg BitVec.toNat hc
                      exact ⟨rfl, hn1, hn2, hn3, fun ⟨_, _, h⟩ => h hvb⟩
                  · ftactic =>
                      have hsb : sb.toNat ≠ 1 := fun h => hc (hsb1.mpr h)
                      exact ⟨rfl, hn1, hn2, hn3, fun ⟨_, h, _⟩ => hsb h⟩
                  ftactic =>
                    have hsa : sa.toNat ≠ 2 := fun h => hc (hsa2.mpr h)
                    exact ⟨rfl, hn1, hn2, hn3, fun ⟨h, _, _⟩ => hsa h⟩
              intro _J3 _hJ3
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i h1 h2
                    have hs1 : sa.toNat = 1 := hsa1.mp h1
                    have hs2 : sb.toNat = 2 := hsb2.mp h2
                    have hva : va ≠ 0 := by dsimp only [va]; rw [← h1a]; exact (hNe0 _).mp hc
                    exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_right hn2,
                      ite_eq_left ⟨hs1, hs2, hva⟩]; rfl⟩
                · ftactic =>
                    have hva : va = 0 := by
                      dsimp only [va]; rw [← h1a]; exact congrArg BitVec.toNat hc
                    exact ⟨rfl, hn1, hn2, fun ⟨_, _, h⟩ => h hva⟩
                · ftactic =>
                    have hsb : sb.toNat ≠ 2 := fun h => hc (hsb2.mpr h)
                    exact ⟨rfl, hn1, hn2, fun ⟨_, h, _⟩ => hsb h⟩
                ftactic =>
                  have hsa : sa.toNat ≠ 1 := fun h => hc (hsa1.mpr h)
                  exact ⟨rfl, hn1, hn2, fun ⟨h, _, _⟩ => hsa h⟩
            intro _J2 _hJ2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i h1
                  have hs1 : sa.toNat = 2 := hsa2.mp h1
                  have hs2 : sb.toNat = 0 := hsb0.mp hc
                  exact ⟨rfl, by
                    dsimp only [c0]; rw [ite_eq_right hn1, ite_eq_left ⟨hs1, hs2⟩]; rfl⟩
              · ftactic =>
                  have hsb : sb.toNat ≠ 0 := fun h => hc (hsb0.mpr h)
                  exact ⟨rfl, hn1, fun ⟨_, h⟩ => hsb h⟩
              ftactic =>
                have hsa : sa.toNat ≠ 2 := fun h => hc (hsa2.mpr h)
                exact ⟨rfl, hn1, fun ⟨h, _⟩ => hsa h⟩
          intro _J1 _hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i h1
                have hs1 : sa.toNat = 0 := hsa0.mp h1
                have hs2 : sb.toNat = 2 := hsb2.mp hc
                exact ⟨rfl, by dsimp only [c0]; rw [ite_eq_left ⟨hs1, hs2⟩]; rfl⟩
            · ftactic =>
                have hsb : sb.toNat ≠ 2 := fun h => hc (hsb2.mpr h)
                exact ⟨rfl, fun ⟨_, h⟩ => hsb h⟩
            ftactic =>
              have hsa : sa.toNat ≠ 0 := fun h => hc (hsa0.mpr h)
              exact ⟨rfl, fun ⟨h, _⟩ => hsa h⟩

/-! ## 3. Analytic Surface Validator & Curved Silhouette WP Proofs (`21`–`22`) -/

public theorem vkHlr_v2_fail6_iff {P : Prop} (h : ¬ P) :
    ((6#64 : BitVec 64) = 1#64 ↔ P) :=
  ⟨fun hEq => absurd hEq (by decide), fun hp => absurd hp h⟩

public theorem vkHlr_v2_zext32_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  change (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem vkHlr_v2_shift_le_iff {v : Int} {B : Nat} (hv : vkHlrInI64 v) (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  have hB0 : (0 : Int) ≤ (B : Int) := Int.natCast_nonneg B
  have h1 : ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 =
      (BitVec.ofInt 64 (v + (B : Int))).toNat := by
    have hEq : BitVec.ofInt 64 v + BitVec.ofNat 64 B = BitVec.ofInt 64 (v + (B : Int)) := by
      rw [← BitVec.ofInt_natCast (w := 64) B, vkHlr_bv64_ofInt_add]
    have hN := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_add, vkHlr_bv64_ofNat_toNat (Nat.lt_trans hB (by decide))] at hN
    exact hN
  rw [h1]
  by_cases hGe : -(B : Int) ≤ v
  · have hw0 : 0 ≤ v + (B : Int) := by omega
    by_cases hHi : v + (B : Int) < (2 ^ 64 : Int)
    · rw [vkHlr_bv64_ofInt_toNat_of_nonneg hw0 hHi]
      constructor <;> intro h <;> omega
    have hvLt := hv.2; omega
  have hwNeg : v + (B : Int) < 0 := by omega
  have hwR : vkHlrInI64 (v + (B : Int)) :=
    ⟨Int.le_trans hv.1 (by simpa using Int.add_le_add_left hB0 v), Int.lt_trans hwNeg (by decide)⟩
  have hToI : (BitVec.ofInt 64 (v + (B : Int))).toInt < 0 := by
    rw [vkHlr_bv64_ofInt_toInt hwR]; exact hwNeg
  rw [BitVec.toInt_eq_toNat_cond] at hToI
  constructor
  · intro hLe
    have hLt64 : 2 * (BitVec.ofInt 64 (v + (B : Int))).toNat < 2 ^ 64 := by omega
    split at hToI
    · exact absurd (Int.natCast_nonneg _) (Int.not_le_of_gt hToI)
    rename_i hNot; exact absurd hLt64 hNot
  exact fun h => absurd h.1 hGe

public theorem vkHlr_v2_range_ok {v : Int} {B S : Nat} (hv : vkHlrInI64 v)
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  subst hS
  rw [vkHlr_bv64_ofNat_toNat (Nat.lt_trans hB (by decide)),
    vkHlr_bv64_ofNat_toNat (by omega : 2 * B < 2 ^ 64)] at h
  exact (vkHlr_v2_shift_le_iff hv hB).mp (Nat.not_lt.mp h)

public theorem vkHlr_v2_range_fail {v : Int} {B S : Nat} (hv : vkHlrInI64 v)
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  subst hS
  rw [vkHlr_bv64_ofNat_toNat (Nat.lt_trans hB (by decide)),
    vkHlr_bv64_ofNat_toNat (by omega : 2 * B < 2 ^ 64)] at h
  exact fun hb => Nat.not_le_of_gt h ((vkHlr_v2_shift_le_iff hv hB).mpr hb)

public theorem vkHlr_v2_prod2_bnd {a b : Int} (ha : -64 ≤ a ∧ a ≤ 64) (hb : -64 ≤ b ∧ b ≤ 64) :
    -4096 ≤ a * b ∧ a * b ≤ 4096 := by
  by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
  · have := Int.mul_le_mul ha.2 hb.2 hb0 (by decide : (0 : Int) ≤ 64)
    have := Int.mul_nonneg ha0 hb0; omega
  · have hnb : 0 ≤ -b := by omega
    have := Int.mul_le_mul ha.2 (show -b ≤ 64 by omega) hnb (by decide)
    have := Int.mul_nonneg ha0 hnb; rw [Int.mul_neg] at *; omega
  · have hna : 0 ≤ -a := by omega
    have := Int.mul_le_mul (show -a ≤ 64 by omega) hb.2 hb0 (by decide)
    have := Int.mul_nonneg hna hb0; rw [Int.neg_mul] at *; omega
  have hna : 0 ≤ -a := by omega
  have hnb : 0 ≤ -b := by omega
  have := Int.mul_le_mul (show -a ≤ 64 by omega) (show -b ≤ 64 by omega) hnb (by decide)
  have := Int.mul_nonneg hna hnb; rw [Int.neg_mul_neg] at *; omega

private theorem vkHlr_v2_prod3_bnd {a b c : Int} (ha : -64 ≤ a ∧ a ≤ 64)
    (hb : -64 ≤ b ∧ b ≤ 64) (hc : -64 ≤ c ∧ c ≤ 64) :
    -262144 ≤ a * b * c ∧ a * b * c ≤ 262144 := by
  have hab := vkHlr_v2_prod2_bnd ha hb
  by_cases h0 : 0 ≤ a * b <;> by_cases hc0 : 0 ≤ c
  · have := Int.mul_le_mul hab.2 hc.2 hc0 (by decide : (0 : Int) ≤ 4096)
    have := Int.mul_nonneg h0 hc0; omega
  · have hnc : 0 ≤ -c := by omega
    have := Int.mul_le_mul hab.2 (show -c ≤ 64 by omega) hnc (by decide)
    have := Int.mul_nonneg h0 hnc; rw [Int.mul_neg] at *; omega
  · have hn : 0 ≤ -(a * b) := by omega
    have := Int.mul_le_mul (show -(a * b) ≤ 4096 by omega) hc.2 hc0 (by decide)
    have := Int.mul_nonneg hn hc0; rw [Int.neg_mul] at *; omega
  have hn : 0 ≤ -(a * b) := by omega
  have hnc : 0 ≤ -c := by omega
  have := Int.mul_le_mul (show -(a * b) ≤ 4096 by omega) (show -c ≤ 64 by omega) hnc (by decide)
  have := Int.mul_nonneg hn hnc; rw [Int.neg_mul_neg] at *; omega

private theorem vkHlr_v2_build_surf_ortho (s : VkHlrSurfModel)
    (hI : VkHlrSurfInRange s)
    (hKindLe : s.kind ≤ vkHlrSurfTorus) (hSc1 : 1 ≤ s.frameScale) (hSc64 : s.frameScale ≤
      vkHlrV2ScaleMax)
    (hc1 : ¬ BitVec.toNat (2048 : BitVec 64) < ((BitVec.ofInt 64 s.cx).toNat +
      BitVec.toNat (1024 : BitVec 64)) % 2 ^ 64)
    (hc2 : ¬ BitVec.toNat (2048 : BitVec 64) < ((BitVec.ofInt 64 s.cy).toNat +
      BitVec.toNat (1024 : BitVec 64)) % 2 ^ 64)
    (hc3 : ¬ BitVec.toNat (2048 : BitVec 64) < ((BitVec.ofInt 64 s.cz).toNat +
      BitVec.toNat (1024 : BitVec 64)) % 2 ^ 64)
    (hu1 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.ux).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hu2 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.uy).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hu3 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.uz).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hv1 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.vx).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hv2 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.vy).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hv3 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.vz).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hw1 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.wx).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hw2 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.wy).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hw3 : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 s.wz).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64)
    (hr1n : (BitVec.ofInt 64 s.r1).slt 0 = false)
    (hr1u : ¬ BitVec.toNat (256 : BitVec 64) < (BitVec.ofInt 64 s.r1).toNat)
    (hr2n : (BitVec.ofInt 64 s.r2).slt 0 = false)
    (hr2u : ¬ BitVec.toNat (256 : BitVec 64) < (BitVec.ofInt 64 s.r2).toNat)
    (ho1 : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.ux +
      BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.uy +
      BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz = BitVec.ofNat 64 s.frameScale *
        BitVec.ofNat 64 s.frameScale)
    (ho2 : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.vx +
      BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.vy +
      BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz = BitVec.ofNat 64 s.frameScale *
        BitVec.ofNat 64 s.frameScale)
    (ho3 : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.wx +
      BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.wy +
      BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.wz = BitVec.ofNat 64 s.frameScale *
        BitVec.ofNat 64 s.frameScale)
    (ho4 : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vx +
      BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vy +
      BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vz = 0)
    (ho5 : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.wx +
      BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.wy +
      BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.wz = 0)
    (ho6 : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.wx +
      BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.wy +
      BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.wz = 0)
    (ho7 : BitVec.ofInt 64 s.ux * (BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.wz -
      BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.wy) -
      BitVec.ofInt 64 s.uy * (BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.wz -
        BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.wx) +
      BitVec.ofInt 64 s.uz * (BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.wy -
        BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.wx) =
      BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale) :
    ((s.kind = vkHlrSurfCylinder ∨ s.kind = vkHlrSurfSphere) → 1 ≤ s.r1) →
    (s.kind = vkHlrSurfCone → 1 ≤ s.r1 ∧ 1 ≤ s.r2) →
    (s.kind = vkHlrSurfTorus → 1 ≤ s.r2 ∧ s.r2 < s.r1) →
    VkHlrSurfV2Valid s := by
  rcases hI with ⟨hIdLt, _, _, hcxI, hcyI, hczI, huxI, huyI, huzI, hvxI, hvyI, hvzI,
    hwxI, hwyI, hwzI, hr1I, hr2I⟩
  have hScBv : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := by
    rw [BitVec.ofInt_natCast]
  have hcx := vkHlr_v2_range_ok hcxI (B := 1024) (S := 2048) (by decide) rfl hc1
  have hcy := vkHlr_v2_range_ok hcyI (B := 1024) (S := 2048) (by decide) rfl hc2
  have hcz := vkHlr_v2_range_ok hczI (B := 1024) (S := 2048) (by decide) rfl hc3
  have hux := vkHlr_v2_range_ok huxI (B := 64) (S := 128) (by decide) rfl hu1
  have huy := vkHlr_v2_range_ok huyI (B := 64) (S := 128) (by decide) rfl hu2
  have huz := vkHlr_v2_range_ok huzI (B := 64) (S := 128) (by decide) rfl hu3
  have hvx := vkHlr_v2_range_ok hvxI (B := 64) (S := 128) (by decide) rfl hv1
  have hvy := vkHlr_v2_range_ok hvyI (B := 64) (S := 128) (by decide) rfl hv2
  have hvz := vkHlr_v2_range_ok hvzI (B := 64) (S := 128) (by decide) rfl hv3
  have hwx := vkHlr_v2_range_ok hwxI (B := 64) (S := 128) (by decide) rfl hw1
  have hwy := vkHlr_v2_range_ok hwyI (B := 64) (S := 128) (by decide) rfl hw2
  have hwz := vkHlr_v2_range_ok hwzI (B := 64) (S := 128) (by decide) rfl hw3
  have hr1Ge : 0 ≤ s.r1 := (vkHlr_bv64_ofInt_slt_false_iff hr1I ⟨by decide, by decide⟩).mp hr1n
  have hr1Le : s.r1 ≤ vkHlrV2RadMax := by
    have h256 : (256 : BitVec 64).toNat = 256 := rfl
    have htn := vkHlr_bv64_ofInt_toNat_of_nonneg hr1Ge (by have := hr1I.2; omega)
    rw [htn, h256] at hr1u; unfold vkHlrV2RadMax; omega
  have hr2Ge : 0 ≤ s.r2 := (vkHlr_bv64_ofInt_slt_false_iff hr2I ⟨by decide, by decide⟩).mp hr2n
  have hr2Le : s.r2 ≤ vkHlrV2RadMax := by
    have h256 : (256 : BitVec 64).toNat = 256 := rfl
    have htn := vkHlr_bv64_ofInt_toNat_of_nonneg hr2Ge (by have := hr2I.2; omega)
    rw [htn, h256] at hr2u; unfold vkHlrV2RadMax; omega
  have hscB : -64 ≤ (s.frameScale : Int) ∧ (s.frameScale : Int) ≤ 64 := by
    unfold vkHlrV2ScaleMax at hSc64; omega
  have hs2B := vkHlr_v2_prod2_bnd hscB hscB
  have hs3B := vkHlr_v2_prod3_bnd hscB hscB hscB
  have huu : s.ux * s.ux + s.uy * s.uy +
    s.uz * s.uz = (s.frameScale : Int) * (s.frameScale : Int) := by
    rw [hScBv] at ho1; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at ho1
    have a1 := vkHlr_v2_prod2_bnd hux hux; have a2 := vkHlr_v2_prod2_bnd huy huy; have a3 :=
      vkHlr_v2_prod2_bnd huz huz
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp ho1
  have hvv : s.vx * s.vx + s.vy * s.vy +
    s.vz * s.vz = (s.frameScale : Int) * (s.frameScale : Int) := by
    rw [hScBv] at ho2; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at ho2
    have a1 := vkHlr_v2_prod2_bnd hvx hvx; have a2 := vkHlr_v2_prod2_bnd hvy hvy; have a3 :=
      vkHlr_v2_prod2_bnd hvz hvz
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp ho2
  have hww : s.wx * s.wx + s.wy * s.wy +
    s.wz * s.wz = (s.frameScale : Int) * (s.frameScale : Int) := by
    rw [hScBv] at ho3; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at ho3
    have a1 := vkHlr_v2_prod2_bnd hwx hwx; have a2 := vkHlr_v2_prod2_bnd hwy hwy; have a3 :=
      vkHlr_v2_prod2_bnd hwz hwz
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp ho3
  have huv : s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 := by
    simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at ho4
    have a1 := vkHlr_v2_prod2_bnd hux hvx; have a2 := vkHlr_v2_prod2_bnd huy hvy; have a3 :=
      vkHlr_v2_prod2_bnd huz hvz
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp ho4
  have huw : s.ux * s.wx + s.uy * s.wy + s.uz * s.wz = 0 := by
    simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at ho5
    have a1 := vkHlr_v2_prod2_bnd hux hwx; have a2 := vkHlr_v2_prod2_bnd huy hwy; have a3 :=
      vkHlr_v2_prod2_bnd huz hwz
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp ho5
  have hvw : s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 := by
    simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add] at ho6
    have a1 := vkHlr_v2_prod2_bnd hvx hwx; have a2 := vkHlr_v2_prod2_bnd hvy hwy; have a3 :=
      vkHlr_v2_prod2_bnd hvz hwz
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp ho6
  have hdet : s.ux * (s.vy * s.wz - s.vz * s.wy) - s.uy * (s.vx * s.wz - s.vz * s.wx) +
      s.uz * (s.vx * s.wy -
        s.vy * s.wx) = (s.frameScale : Int) * (s.frameScale : Int) * (s.frameScale : Int) := by
    rw [hScBv] at ho7
    simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_add] at ho7
    have d1 := vkHlr_v2_prod3_bnd hux hvy hwz; have d2 := vkHlr_v2_prod3_bnd hux hvz hwy
    have d3 := vkHlr_v2_prod3_bnd huy hvx hwz; have d4 := vkHlr_v2_prod3_bnd huy hvz hwx
    have d5 := vkHlr_v2_prod3_bnd huz hvx hwy; have d6 := vkHlr_v2_prod3_bnd huz hvy hwx
    have hExp : s.ux * (s.vy * s.wz - s.vz * s.wy) - s.uy * (s.vx * s.wz - s.vz * s.wx) +
        s.uz * (s.vx * s.wy - s.vy * s.wx) =
        s.ux * s.vy * s.wz - s.ux * s.vz * s.wy - (s.uy * s.vx * s.wz - s.uy * s.vz * s.wx) +
        (s.uz * s.vx * s.wy - s.uz * s.vy * s.wx) := by grind
    exact (vkHlr_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp ho7
  intro hk1 hk2 hk4
  exact ⟨hIdLt, hKindLe, hSc1, hSc64, hcx.1, hcx.2, hcy.1, hcy.2, hcz.1, hcz.2,
    hux.1, hux.2, huy.1, huy.2, huz.1, huz.2, hvx.1, hvx.2, hvy.1, hvy.2, hvz.1, hvz.2,
    hwx.1, hwx.2, hwy.1, hwy.2, hwz.1, hwz.2, hr1Ge, hr1Le, hr2Ge, hr2Le,
    huu, hvv, hww, huv, huw, hvw, hdet, hk1, hk2, hk4⟩

/-- 21. WP proof for `brep_vkhlr_check_surf_v2`. -/
public theorem brep_vkhlr_check_surf_v2_wp (Γ : Env) :
    ∀ xs m Q X, brepVkHlrCheckSurfV2Spec xs m Q X →
      Func.wp Γ brep_vkhlr_check_surf_v2.body xs m Q X := by
  dsimp only [brep_vkhlr_check_surf_v2]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨s, ⟨hI, _, lKind, lSc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz,
    lwx, lwy, lwz, lr1, lr2⟩, hQ0⟩
  have hQ : VkHlrHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hI with ⟨hIdLt, hKindLt, hScLt, hcxI, hcyI, hczI, huxI, huyI, huzI, hvxI, hvyI, hvzI,
    hwxI, hwyI, hwzI, hr1I, hr2I⟩
  have hKindN : (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind)).toNat = s.kind :=
    vkHlr_v2_zext32_toNat hKindLt
  have hScN : (BitVec.ofNat 64 s.frameScale).toNat = s.frameScale :=
    vkHlr_bv64_ofNat_toNat hScLt
  have hKindMod : s.kind % 2 ^ 32 % 2 ^ 64 = s.kind := by
    rw [Nat.mod_eq_of_lt hKindLt, Nat.mod_eq_of_lt (Nat.lt_trans hKindLt (by decide))]
  have hScMod : s.frameScale % 2 ^ 64 = s.frameScale := Nat.mod_eq_of_lt hScLt
  have h4N : (4 : BitVec 64).toNat = 4 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h64N : (64 : BitVec 64).toNat = 64 := rfl
  dsimp only [Func.wp, brep_vkhlr_check_surf_v2_body]
  sym =>
    fsteps_nogrp; ftactic => apply vkHlr_wp_load32 lKind
    fsteps_nogrp
    · ftactic =>
        have hBad : ¬ VkHlrSurfV2Valid s := fun hOk => by
          have hle := hOk.2.1; unfold vkHlrSurfTorus at hle; omega
        exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff hBad)
    ftactic =>
      have hKindLe : s.kind ≤ vkHlrSurfTorus := by unfold vkHlrSurfTorus; omega
      sym =>
        fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lSc
        fsteps_nogrp
        · ftactic =>
            have hBad : ¬ VkHlrSurfV2Valid s := fun hOk => by have := hOk.2.2.1; omega
            exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ VkHlrSurfV2Valid s := fun hOk => by
              have := hOk.2.2.2.1; unfold vkHlrV2ScaleMax at this; omega
            exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff hBad)
        ftactic =>
          rename_i hsGe
          have hSc1 : 1 ≤ s.frameScale := by omega
          have hSc64 : s.frameScale ≤ vkHlrV2ScaleMax := by unfold vkHlrV2ScaleMax; omega
          have hScBv : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := by
            rw [BitVec.ofInt_natCast]
          sym =>
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcx
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcy
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lcz
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lux
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luy
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 luz
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvx
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvy
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lvz
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lwx
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lwy
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lwz
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lr1
            fsteps_nogrp; ftactic => apply vkHlr_wp_load64 lr2
            fsteps_nogrp
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hcxI (B := 1024) (S := 2048) (by decide) rfl hc ⟨hOk.2.2.2.2.1,
                  hOk.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hcyI (B := 1024) (S := 2048) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hczI (B := 1024) (S := 2048) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail huxI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail huyI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail huzI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hvxI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hvyI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hvzI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hwxI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hwyI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk =>
                vkHlr_v2_range_fail hwzI (B := 64) (S := 128) (by decide) rfl hc
                  ⟨hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                have hlt : s.r1 <
                  0 := (vkHlr_bv64_ofInt_slt_true_iff hr1I ⟨by decide, by decide⟩).mp hc
                have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                have hr1Ge := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hr1Le := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have h256 : (256 : BitVec 64).toNat = 256 := rfl
                have htn := vkHlr_bv64_ofInt_toNat_of_nonneg hr1Ge (by
                  unfold vkHlrV2RadMax at hr1Le; omega)
                rw [htn, h256] at hc; unfold vkHlrV2RadMax at hr1Le; omega)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                have hlt : s.r2 <
                  0 := (vkHlr_bv64_ofInt_slt_true_iff hr2I ⟨by decide, by decide⟩).mp hc
                have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                have hr2Ge := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hr2Le := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have h256 : (256 : BitVec 64).toNat = 256 := rfl
                have htn := vkHlr_bv64_ofInt_toNat_of_nonneg hr2Ge (by
                  unfold vkHlrV2RadMax at hr2Le; omega)
                rw [htn, h256] at hc; unfold vkHlrV2RadMax at hr2Le; omega)
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                rw [hScBv]; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                exact congrArg (BitVec.ofInt 64)
                  hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                rw [hScBv]; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                exact congrArg (BitVec.ofInt 64)
                  hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                rw [hScBv]; simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                exact congrArg (BitVec.ofInt 64)
                  hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                exact congrArg (BitVec.ofInt 64)
                  hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                exact congrArg (BitVec.ofInt 64)
                  hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_add]
                exact congrArg (BitVec.ofInt 64)
                  hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            · ftactic => exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => hc (by
                rw [hScBv]
                simp only [vkHlr_bv64_ofInt_mul, vkHlr_bv64_ofInt_sub, vkHlr_bv64_ofInt_add]
                have hT := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                exact congrArg (BitVec.ofInt 64) hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
            ftactic =>
              rename_i hc1 hc2 hc3 hu1 hu2 hu3 hv1 hv2 hv3 hw1 hw2 hw3 hr1n hr1u hr2n hr2u ho1 ho2
                ho3 ho4 ho5 ho6
              have hMkOk := vkHlr_v2_build_surf_ortho s
                ⟨hIdLt, hKindLt, hScLt, hcxI, hcyI, hczI, huxI, huyI, huzI, hvxI, hvyI, hvzI,
                 hwxI, hwyI, hwzI, hr1I, hr2I⟩
                hKindLe hSc1 hSc64 hc1 hc2 hc3 hu1 hu2 hu3 hv1 hv2 hv3 hw1 hw2 hw3
                hr1n hr1u hr2n hr2u ho1 ho2 ho3 ho4 ho5 ho6 hc
              have hKindEq : ∀ n : Nat, n < 2 ^ 64 →
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 n ↔ s.kind = n)
                    := fun n hn =>
                ⟨fun h => by
                  have := congrArg BitVec.toNat h; rw [hKindN,
                    vkHlr_bv64_ofNat_toNat hn] at this; exact this,
                 fun h => BitVec.eq_of_toNat_eq (by
                   rw [hKindN, vkHlr_bv64_ofNat_toNat hn]; exact h)⟩
              clear hIdLt hKindLt hScLt hcxI hcyI hczI huxI huyI huzI hvxI hvyI hvzI hwxI hwyI hwzI
                hKindN hScN hKindMod hScMod h4N h1N h64N hKindLe hSc1 hSc64 hScBv
                lKind lSc lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz lr1 lr2 hsGe
                hc1 hc2 hc3 hu1 hu2 hu3 hv1 hv2 hv3 hw1 hw2 hw3 hr1n hr1u hr2n hr2u
                ho1 ho2 ho3 ho4 ho5 ho6 hc
              apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ VkHlrSurfV2Valid s)
              · rintro _ ⟨⟩ _ ⟨rfl, hOk⟩
                exact hQ.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩
              intro _ _
              apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ (s.kind = 1 ∨ s.kind = 3))
              · rintro _ ⟨⟩ _ ⟨rfl, hk13⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlt : s.r1 <
                        1 := (vkHlr_bv64_ofInt_slt_true_iff hr1I ⟨by decide, by decide⟩).mp hc
                      exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                        have hT := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                        have := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk13; omega)
                  ftactic =>
                    have hr11 : 1 ≤
                      s.r1 := (vkHlr_bv64_ofInt_slt_false_iff hr1I ⟨by decide, by decide⟩).mp hc
                    exact ⟨rfl, hMkOk (fun _ => hr11)
                      (fun h => by unfold vkHlrSurfCone at h; rcases hk13 with h1 | h3 <;> omega)
                      (fun h => by unfold vkHlrSurfTorus at h; rcases hk13 with h1 | h3 <;> omega)⟩
              intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, Or.inl ((hKindEq 1 (by decide)).mp hc)⟩
                · ftactic => exact ⟨rfl, Or.inr ((hKindEq 3 (by decide)).mp hc)⟩
                ftactic =>
                  rename_i hn1'
                  have hn1 : s.kind ≠ 1 := fun h => hn1' ((hKindEq 1 (by decide)).mpr h)
                  have hn3 : s.kind ≠ 3 := fun h => hc ((hKindEq 3 (by decide)).mpr h)
                  apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ VkHlrSurfV2Valid s)
                  · rintro _ ⟨⟩ _ ⟨rfl, hOk⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, hOk⟩
                  intro _ _
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i hk2
                        have hk : s.kind = 2 := (hKindEq 2 (by decide)).mp hk2
                        have hlt : s.r1 <
                          1 := (vkHlr_bv64_ofInt_slt_true_iff hr1I ⟨by decide, by decide⟩).mp hc
                        exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                          have hT := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                          have := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk; omega)
                    · ftactic =>
                        rename_i hk2 _
                        have hk : s.kind = 2 := (hKindEq 2 (by decide)).mp hk2
                        have hlt : s.r2 <
                          1 := (vkHlr_bv64_ofInt_slt_true_iff hr2I ⟨by decide, by decide⟩).mp hc
                        exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                          have hT := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                          have := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk; omega)
                    · ftactic =>
                        rename_i hk2 hr1Ok
                        have hk : s.kind = 2 := (hKindEq 2 (by decide)).mp hk2
                        have hr11 : 1 ≤
                          s.r1 := (vkHlr_bv64_ofInt_slt_false_iff hr1I ⟨by decide,
                            by decide⟩).mp hr1Ok
                        have hr21 : 1 ≤
                          s.r2 := (vkHlr_bv64_ofInt_slt_false_iff hr2I ⟨by decide, by decide⟩).mp hc
                        exact ⟨rfl, hMkOk (fun h => by
                          unfold vkHlrSurfCylinder vkHlrSurfSphere at h; rcases h with h |
                            h <;> omega)
                          (fun _ => ⟨hr11, hr21⟩) (fun h => by unfold vkHlrSurfTorus at h; omega)⟩
                    ftactic =>
                      have hn2 : s.kind ≠ 2 := fun h => hc ((hKindEq 2 (by decide)).mpr h)
                      apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ VkHlrSurfV2Valid s)
                      · rintro _ ⟨⟩ _ ⟨rfl, hOk⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, hOk⟩
                      intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i hk4
                            have hk : s.kind = 4 := (hKindEq 4 (by decide)).mp hk4
                            have hlt : s.r2 <
                              1 := (vkHlr_bv64_ofInt_slt_true_iff hr2I ⟨by decide, by decide⟩).mp hc
                            exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                              have hT := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                              have := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk; omega)
                        · ftactic =>
                            rename_i hk4 _
                            have hk : s.kind = 4 := (hKindEq 4 (by decide)).mp hk4
                            have hge : s.r1 ≤
                              s.r2 := (vkHlr_bv64_ofInt_sle_true_iff hr1I hr2I).mp hc
                            exact hQ.val 6#64 (Or.inr rfl) (vkHlr_v2_fail6_iff fun hOk => by
                              have hT := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                              have := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk; omega)
                        · ftactic =>
                            rename_i hk4 hr2Ok
                            have hk : s.kind = 4 := (hKindEq 4 (by decide)).mp hk4
                            have hr21 : 1 ≤
                              s.r2 := (vkHlr_bv64_ofInt_slt_false_iff hr2I ⟨by decide,
                                by decide⟩).mp hr2Ok
                            have hr2Lt : s.r2 <
                              s.r1 := (vkHlr_bv64_ofInt_sle_false_iff hr1I hr2I).mp hc
                            exact ⟨rfl, hMkOk (fun h => by
                              unfold vkHlrSurfCylinder vkHlrSurfSphere at h; rcases h with h |
                                h <;> omega)
                              (fun h => by
                                unfold vkHlrSurfCone at h; omega) (fun _ => ⟨hr21, hr2Lt⟩)⟩
                        ftactic =>
                          have hn4 : s.kind ≠ 4 := fun h => hc ((hKindEq 4 (by decide)).mpr h)
                          exact ⟨rfl, hMkOk (fun h => by
                            unfold vkHlrSurfCylinder vkHlrSurfSphere at h; rcases h with h |
                              h <;> omega)
                            (fun h => absurd h hn2) (fun h => absurd h hn4)⟩

public theorem vkHlr_v2_or3_eq_zero_iff {x y z : Int}
    (hx : vkHlrInI64 x) (hy : vkHlrInI64 y) (hz : vkHlrInI64 z) :
    (BitVec.ofInt 64 x ||| BitVec.ofInt 64 y ||| BitVec.ofInt 64 z = 0) ↔
      (x = 0 ∧ y = 0 ∧ z = 0) := by
  have hOr0 : ∀ a b : Nat, a ||| b = 0 → a = 0 ∧ b = 0 := fun a b h =>
    ⟨Nat.eq_of_testBit_eq fun i => by
        have h1 := congrArg (fun n => n.testBit i) h
        rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h1
        rw [Nat.zero_testBit]; exact h1.1,
     Nat.eq_of_testBit_eq fun i => by
        have h1 := congrArg (fun n => n.testBit i) h
        rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h1
        rw [Nat.zero_testBit]; exact h1.2⟩
  constructor
  · intro h
    have hN := congrArg BitVec.toNat h
    rw [BitVec.toNat_or, BitVec.toNat_or] at hN
    change ((BitVec.ofInt 64 x).toNat ||| (BitVec.ofInt 64 y).toNat) ||| (BitVec.ofInt 64 z).toNat =
      0 at hN
    have ⟨hxy, hz0⟩ := hOr0 _ _ hN
    have ⟨hx0, hy0⟩ := hOr0 _ _ hxy
    exact ⟨(vkHlr_bv64_ofInt_eq_iff hx ⟨by decide, by decide⟩).mp (BitVec.eq_of_toNat_eq hx0),
      (vkHlr_bv64_ofInt_eq_iff hy ⟨by decide, by decide⟩).mp (BitVec.eq_of_toNat_eq hy0),
      (vkHlr_bv64_ofInt_eq_iff hz ⟨by decide, by decide⟩).mp (BitVec.eq_of_toNat_eq hz0)⟩
  rintro ⟨rfl, rfl, rfl⟩; rfl

#assert_std3 brep_vkhlr_mul_i64_u64_hi_wp
#assert_std3 brep_vkhlr_sign_quad_rat_wp
#assert_std3 brep_vkhlr_quad_root_count_wp
#assert_std3 brep_vkhlr_check_surf_v2_wp

#assert_std3 vkHlr_wp_load32
#assert_std3 vkHlr_surfRoAt_frame
#assert_std3 vkHlr_rayOccInRoAt_frame
#assert_std3 vkHlr_v2_fail6_iff
#assert_std3 vkHlr_v2_zext32_toNat
#assert_std3 vkHlr_v2_range_ok
#assert_std3 vkHlr_v2_range_fail
#assert_std3 vkHlr_v2_prod2_bnd
#assert_std3 vkHlr_v2_or3_eq_zero_iff

end LeanQbe.T.Examples.BRep.Proofs
