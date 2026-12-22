/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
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
# Layer 3 & Pure Comparator / Union-Find FrameCalc WP Proofs (`VKernelCurvedSsiDecompWp`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`,
`100% #assert_std3`) WP proofs for `6` functions:
- `brep_vkssi_rat_lt_i64_wp` (Tier 1 exact iff!)
- `brep_vkssi_emit_one_arc_wp` (single-branch validate + emit)
- `brep_vkssi_decompose_monotone_arcs_wp` (EXPORT)
- `brep_vkssi_angle_lt_wp` (Tier 1 exact iff, EXPORT!)
- `brep_vkssi_right_angle_lt_wp` (Tier 1 exact iff, EXPORT!)
- `brep_vkssi_uf_find_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Exact Overflow-Free Signed Arithmetic Bridges (`|x| ≤ 2^20`) -/

private theorem vkSsi_bv64_mul_toInt_of_tan {a b : BitVec 64}
    (ha : vkSsiTanOk a.toInt) (hb : vkSsiTanOk b.toInt) :
    (a * b).toInt = a.toInt * b.toInt := by
  have h1 : -1048576 ≤ a.toInt ∧ a.toInt ≤ 1048576 := ha
  have h2 : -1048576 ≤ b.toInt ∧ b.toInt ≤ 1048576 := hb
  have hm := Nat.mul_le_mul (show a.toInt.natAbs ≤ 1048576 by omega)
    (show b.toInt.natAbs ≤ 1048576 by omega)
  have hab : (a.toInt * b.toInt).natAbs = a.toInt.natAbs * b.toInt.natAbs := Int.natAbs_mul ..
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_bv64_cross_toInt_of_tan {ax ay bx by_ : BitVec 64}
    (hax : vkSsiTanOk ax.toInt) (hay : vkSsiTanOk ay.toInt)
    (hbx : vkSsiTanOk bx.toInt) (hby : vkSsiTanOk by_.toInt) :
    (ax * by_ - ay * bx).toInt = ax.toInt * by_.toInt - ay.toInt * bx.toInt := by
  have hm1 := vkSsi_bv64_mul_toInt_of_tan hax hby
  have hm2 := vkSsi_bv64_mul_toInt_of_tan hay hbx
  have hb1 : (ax.toInt * by_.toInt).natAbs ≤ 1048576 * 1048576 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by unfold vkSsiTanOk vkSsiMaxTan at *; omega)
      (by unfold vkSsiTanOk vkSsiMaxTan at *; omega)
  have hb2 : (ay.toInt * bx.toInt).natAbs ≤ 1048576 * 1048576 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by unfold vkSsiTanOk vkSsiMaxTan at *; omega)
      (by unfold vkSsiTanOk vkSsiMaxTan at *; omega)
  rw [BitVec.toInt_sub, hm1, hm2, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_slt_false_le {a b : BitVec 64} (h : a.slt b = false) : b.toInt ≤ a.toInt := by
  have hnt : ¬ a.slt b = true := by rw [h]; decide
  rw [BitVec.slt_iff_toInt_lt] at hnt; omega

/-! ## 2. Tier-1 Pure Comparator WPs (`rat_lt_i64`, `angle_lt`, `right_angle_lt`) -/

/-- 15. [Tier 1] `brep_vkssi_rat_lt_i64` exact rational comparison WP. -/
public theorem brep_vkssi_rat_lt_i64_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiRatLtI64Spec xs m Q X →
      Func.wp Γ brep_vkssi_rat_lt_i64.body xs m Q X := by
  dsimp [brep_vkssi_rat_lt_i64]
  rintro ⟨n1Bv, d1Bv, n2Bv, d2Bv, ⟨⟩⟩ m Q X hQ
  have hBridge : (vkSsiTanOk n1Bv.toInt ∧ d1Bv.toNat ≤ 1048576 ∧
      vkSsiTanOk n2Bv.toInt ∧ d2Bv.toNat ≤ 1048576) →
      ((if (n1Bv * d2Bv).slt (n2Bv * d1Bv) then 1#64 else 0#64) = 1#64 ↔
        vkSsiRatLt n1Bv.toInt d1Bv.toNat n2Bv.toInt d2Bv.toNat) := by
    rintro ⟨hn1, hd1, hn2, hd2⟩
    have hd1I : d1Bv.toInt = (d1Bv.toNat : Int) := by c0_grind
    have hd2I : d2Bv.toInt = (d2Bv.toNat : Int) := by c0_grind
    have hd1T : vkSsiTanOk d1Bv.toInt := by unfold vkSsiTanOk vkSsiMaxTan; omega
    have hd2T : vkSsiTanOk d2Bv.toInt := by unfold vkSsiTanOk vkSsiMaxTan; omega
    have hl := vkSsi_bv64_mul_toInt_of_tan hn1 hd2T
    have hr := vkSsi_bv64_mul_toInt_of_tan hn2 hd1T
    rw [hd2I] at hl; rw [hd1I] at hr
    unfold vkSsiRatLt
    by_cases hlt : (n1Bv * d2Bv).slt (n2Bv * d1Bv)
    · simp only [hlt, ↓reduceIte, true_iff]
      rw [BitVec.slt_iff_toInt_lt, hl, hr] at hlt; exact hlt
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, show (0#64 : BitVec 64) ≠ 1#64 by decide,
        false_iff]
      intro hlt2
      have : (n1Bv * d2Bv).slt (n2Bv * d1Bv) = true := by
        rw [BitVec.slt_iff_toInt_lt, hl, hr]; exact hlt2
      exact hlt this
  have hQ' := hQ hBridge
  unfold Func.wp brep_vkssi_rat_lt_i64_body
  sym =>
    fsteps
    · ftactic =>
      have hlt : (n1Bv * d2Bv).slt (n2Bv * d1Bv) = true := by assumption
      simpa [hlt] using hQ'
    · ftactic =>
      have hge : (n1Bv * d2Bv).slt (n2Bv * d1Bv) = false := by assumption
      simpa [hge] using hQ'

/-- 17. [Tier 1, EXPORT] `brep_vkssi_angle_lt` exact CCW cyclic angle + curvature comparator WP. -/
public theorem brep_vkssi_angle_lt_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiAngleLtSpec xs m Q X →
      Func.wp Γ brep_vkssi_angle_lt.body xs m Q X := by
  dsimp [brep_vkssi_angle_lt]
  rintro ⟨tx1, ty1, k1, tx2, ty2, k2, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkssi_angle_lt_body
  apply wp_join_group (ts := [i64]) (P := fun (h1Bv, ()) ml =>
    ml = m ∧ h1Bv = BitVec.ofNat 64 (vkSsiHalfPlane tx1.toInt ty1.toInt))
  · rintro _J1 ⟨h1Bv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
    apply wp_join_group (ts := [i64]) (P := fun (h2Bv, ()) ml2 =>
      ml2 = ml ∧ h2Bv = BitVec.ofNat 64 (vkSsiHalfPlane tx2.toInt ty2.toInt))
    · rintro _J2 ⟨h2Bv, ⟨⟩⟩ ml2 ⟨rfl, rfl⟩
      have hh1Le : vkSsiHalfPlane tx1.toInt ty1.toInt ≤ 1 := by
        unfold vkSsiHalfPlane; split <;> omega
      have hh2Le : vkSsiHalfPlane tx2.toInt ty2.toInt ≤ 1 := by
        unfold vkSsiHalfPlane; split <;> omega
      sym =>
        fsteps
        · ftactic => exact Or.inr rfl
        · ftactic => intro _; exact Or.inl ⟨rfl, Or.inl (by c0_grind)⟩
        · ftactic => exact Or.inl rfl
        · ftactic =>
          intro _
          have hgt : vkSsiHalfPlane tx2.toInt ty2.toInt < vkSsiHalfPlane tx1.toInt ty1.toInt := by
            c0_grind
          exact Or.inr ⟨rfl, fun h => by unfold vkSsiAngleLt at h; omega⟩
        · ftactic => exact Or.inr rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiHalfPlane tx1.toInt ty1.toInt = vkSsiHalfPlane tx2.toInt ty2.toInt := by
            c0_grind
          have hPos : 0 < tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt := by
            have hc : (0 : BitVec 64).slt (tx1 * ty2 - ty1 * tx2) = true := by assumption
            rw [BitVec.slt_iff_toInt_lt, hCr] at hc; exact hc
          exact Or.inl ⟨rfl, Or.inr ⟨heq, Or.inl hPos⟩⟩
        · ftactic => exact Or.inl rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiHalfPlane tx1.toInt ty1.toInt = vkSsiHalfPlane tx2.toInt ty2.toInt := by
            c0_grind
          have hNeg : tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt < 0 := by
            have hc : (tx1 * ty2 - ty1 * tx2).slt (0 : BitVec 64) = true := by assumption
            rw [BitVec.slt_iff_toInt_lt, hCr] at hc; exact hc
          exact Or.inr ⟨rfl, fun h => by unfold vkSsiAngleLt at h; omega⟩
        · ftactic => exact Or.inr rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiHalfPlane tx1.toInt ty1.toInt = vkSsiHalfPlane tx2.toInt ty2.toInt := by
            c0_grind
          have h1 := vkSsi_slt_false_le
            (a := (0 : BitVec 64)) (b := tx1 * ty2 - ty1 * tx2) (by assumption)
          have h2 := vkSsi_slt_false_le
            (a := tx1 * ty2 - ty1 * tx2) (b := (0 : BitVec 64)) (by assumption)
          rw [hCr, show (0 : BitVec 64).toInt = 0 by decide] at h1 h2
          have hCr0 : tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt = 0 := by omega
          have hkLt : k1.toInt < k2.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
          exact Or.inl ⟨rfl, Or.inr ⟨heq, Or.inr ⟨hCr0, hkLt⟩⟩⟩
        · ftactic => exact Or.inl rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiHalfPlane tx1.toInt ty1.toInt = vkSsiHalfPlane tx2.toInt ty2.toInt := by
            c0_grind
          have h1 := vkSsi_slt_false_le
            (a := (0 : BitVec 64)) (b := tx1 * ty2 - ty1 * tx2) (by assumption)
          have h2 := vkSsi_slt_false_le
            (a := tx1 * ty2 - ty1 * tx2) (b := (0 : BitVec 64)) (by assumption)
          rw [hCr, show (0 : BitVec 64).toInt = 0 by decide] at h1 h2
          have hCr0 : tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt = 0 := by omega
          have hkGe := vkSsi_slt_false_le (a := k1) (b := k2) (by assumption)
          exact Or.inr ⟨rfl, fun h => by unfold vkSsiAngleLt at h; omega⟩
    · intro J2 hJ2
      sym =>
        fsteps
        all_goals (ftactic =>
          refine ⟨rfl, ?_⟩; unfold vkSsiHalfPlane
          split <;> first | rfl | (exfalso; c0_grind))
  · intro J1 hJ1
    sym =>
      fsteps
      all_goals (ftactic =>
        refine ⟨rfl, ?_⟩; unfold vkSsiHalfPlane
        split <;> first | rfl | (exfalso; c0_grind))

/-- 18. [Tier 1, EXPORT] `brep_vkssi_right_angle_lt` exact `[-π/2, +π/2]` extreme-vertex
comparator WP (zero floating-point shoelace!). -/
public theorem brep_vkssi_right_angle_lt_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiRightAngleLtSpec xs m Q X →
      Func.wp Γ brep_vkssi_right_angle_lt.body xs m Q X := by
  dsimp [brep_vkssi_right_angle_lt]
  rintro ⟨tx1, ty1, k1, tx2, ty2, k2, ⟨⟩⟩ m Q X hQ
  unfold Func.wp brep_vkssi_right_angle_lt_body
  apply wp_join_group (ts := [i64]) (P := fun (r1Bv, ()) ml =>
    ml = m ∧ r1Bv = BitVec.ofNat 64 (vkSsiRightRank tx1.toInt ty1.toInt))
  · rintro _J1 ⟨r1Bv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
    apply wp_join_group (ts := [i64]) (P := fun (r2Bv, ()) ml2 =>
      ml2 = ml ∧ r2Bv = BitVec.ofNat 64 (vkSsiRightRank tx2.toInt ty2.toInt))
    · rintro _J2 ⟨r2Bv, ⟨⟩⟩ ml2 ⟨rfl, rfl⟩
      have hr1Le : vkSsiRightRank tx1.toInt ty1.toInt ≤ 2 := by
        unfold vkSsiRightRank; split
        · omega
        · split <;> omega
      have hr2Le : vkSsiRightRank tx2.toInt ty2.toInt ≤ 2 := by
        unfold vkSsiRightRank; split
        · omega
        · split <;> omega
      sym =>
        fsteps
        · ftactic => exact Or.inr rfl
        · ftactic => intro _; exact Or.inl ⟨rfl, Or.inl (by c0_grind)⟩
        · ftactic => exact Or.inl rfl
        · ftactic =>
          intro _
          have hgt : vkSsiRightRank tx2.toInt ty2.toInt < vkSsiRightRank tx1.toInt ty1.toInt := by
            c0_grind
          exact Or.inr ⟨rfl, fun h => by unfold vkSsiRightAngleLt at h; omega⟩
        · ftactic => exact Or.inr rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiRightRank tx1.toInt ty1.toInt = vkSsiRightRank tx2.toInt ty2.toInt := by
            c0_grind
          have hPos : 0 < tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt := by
            have hc : (0 : BitVec 64).slt (tx1 * ty2 - ty1 * tx2) = true := by assumption
            rw [BitVec.slt_iff_toInt_lt, hCr] at hc; exact hc
          exact Or.inl ⟨rfl, Or.inr ⟨heq, Or.inl hPos⟩⟩
        · ftactic => exact Or.inl rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiRightRank tx1.toInt ty1.toInt = vkSsiRightRank tx2.toInt ty2.toInt := by
            c0_grind
          have hNeg : tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt < 0 := by
            have hc : (tx1 * ty2 - ty1 * tx2).slt (0 : BitVec 64) = true := by assumption
            rw [BitVec.slt_iff_toInt_lt, hCr] at hc; exact hc
          exact Or.inr ⟨rfl, fun h => by unfold vkSsiRightAngleLt at h; omega⟩
        · ftactic => exact Or.inr rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiRightRank tx1.toInt ty1.toInt = vkSsiRightRank tx2.toInt ty2.toInt := by
            c0_grind
          have h1 := vkSsi_slt_false_le
            (a := (0 : BitVec 64)) (b := tx1 * ty2 - ty1 * tx2) (by assumption)
          have h2 := vkSsi_slt_false_le
            (a := tx1 * ty2 - ty1 * tx2) (b := (0 : BitVec 64)) (by assumption)
          rw [hCr, show (0 : BitVec 64).toInt = 0 by decide] at h1 h2
          have hCr0 : tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt = 0 := by omega
          have hkLt : k1.toInt < k2.toInt := BitVec.slt_iff_toInt_lt.mp (by assumption)
          exact Or.inl ⟨rfl, Or.inr ⟨heq, Or.inr ⟨hCr0, hkLt⟩⟩⟩
        · ftactic => exact Or.inl rfl
        · ftactic =>
          rintro ⟨htx1, hty1, _, htx2, hty2, _⟩
          have hCr := vkSsi_bv64_cross_toInt_of_tan htx1 hty1 htx2 hty2
          have heq : vkSsiRightRank tx1.toInt ty1.toInt = vkSsiRightRank tx2.toInt ty2.toInt := by
            c0_grind
          have h1 := vkSsi_slt_false_le
            (a := (0 : BitVec 64)) (b := tx1 * ty2 - ty1 * tx2) (by assumption)
          have h2 := vkSsi_slt_false_le
            (a := tx1 * ty2 - ty1 * tx2) (b := (0 : BitVec 64)) (by assumption)
          rw [hCr, show (0 : BitVec 64).toInt = 0 by decide] at h1 h2
          have hCr0 : tx1.toInt * ty2.toInt - ty1.toInt * tx2.toInt = 0 := by omega
          have hkGe := vkSsi_slt_false_le (a := k1) (b := k2) (by assumption)
          exact Or.inr ⟨rfl, fun h => by unfold vkSsiRightAngleLt at h; omega⟩
    · intro J2 hJ2
      sym =>
        fsteps
        all_goals (ftactic =>
          refine ⟨rfl, ?_⟩; unfold vkSsiRightRank
          split
          · first | rfl | (exfalso; c0_grind)
          · split <;> first | rfl | (exfalso; c0_grind))
  · intro J1 hJ1
    sym =>
      fsteps
      all_goals (ftactic =>
        refine ⟨rfl, ?_⟩; unfold vkSsiRightRank
        split
        · first | rfl | (exfalso; c0_grind)
        · split <;> first | rfl | (exfalso; c0_grind))

/-! ## 3. Union-Find & Critical-Slab Monotone Arc Decomposition WPs -/

/-- 19. [Tier 2] `brep_vkssi_uf_find` iterative bounded union-find root lookup WP. -/
public theorem brep_vkssi_uf_find_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiUfFindSpec xs m Q X →
      Func.wp Γ brep_vkssi_uf_find.body xs m Q X := by
  dsimp [brep_vkssi_uf_find]
  rintro ⟨parPtr, xBv, nvBv, ⟨⟩⟩ m Q X ⟨R, hnvPos, hnvLe, hm, hQ⟩
  unfold Func.wp brep_vkssi_uf_find_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hnvPos
    · ftactic =>
      have hxLt : xBv.toNat < nvBv.toNat := by c0_grind
      floop_inv
        (inv := fun (curBv, stepBv, ()) ml =>
          ml = m ∧ curBv.toNat < nvBv.toNat ∧ stepBv.toNat ≤ nvBv.toNat)
        (μ := fun (_, stepBv, ()) => nvBv.toNat - stepBv.toNat)
      · fjump; exact ⟨rfl, hxLt, Nat.zero_le _⟩
      · rename_i ih hcurLt hstepLe
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hstLt : stepBv.toNat < nvBv.toNat := by c0_grind
            obtain ⟨pv, hLd⟩ := vkSsiWordSlots_load hcurLt hm
            have hAddr : parPtr + curBv * (8 : BitVec 64) =
                parPtr + BitVec.ofNat 64 (8 * curBv.toNat) := by
              congr 1; apply BitVec.eq_of_toNat_eq; unfold vkSsiMaxVerts at *; c0_grind
            dsimp only; rw [hAddr]; apply vkSsi_wp_load64 hLd
            sym =>
              fsteps_nogrp
              · ftactic =>
                dsimp only; rw [hAddr]; apply vkSsi_wp_load64 hLd
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hcurLt
                  · ftactic =>
                    have hst1 : (stepBv + (1 : BitVec 64)).toNat = stepBv.toNat + 1 := by
                      unfold vkSsiMaxVerts at *; c0_grind
                    omega
                  · ftactic =>
                    have hst1 : (stepBv + (1 : BitVec 64)).toNat = stepBv.toNat + 1 := by
                      unfold vkSsiMaxVerts at *; c0_grind
                    exact ⟨rfl, by c0_grind, by omega⟩
              · ftactic => exact hcurLt
          · ftactic => exact hcurLt

public theorem vkSsiRoWordsAt_load {base : BitVec 64} {n i : Nat} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hm : (P ⋆ Eq mR) m) (hRo : VkSsiRoWordsAt base n mR) (hi : i < n) :
    ∃ v : BitVec 64, loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some v := by
  obtain ⟨v, hv⟩ := hRo.2 i hi
  exact ⟨v, loadVal_frame (fperm% hm : (Eq mR ⋆ P) m) hv⟩

public theorem vkSsiRoWordsAt_slice {base : BitVec 64} {n off k : Nat} {m : Mem 64}
    (h : off + k ≤ n) (hRo : VkSsiRoWordsAt base n m) :
    VkSsiRoWordsAt (base + BitVec.ofNat 64 (8 * off)) k m := by
  refine ⟨by have := hRo.1; omega, fun i hi => ?_⟩
  obtain ⟨v, hv⟩ := hRo.2 (off + i) (by omega)
  refine ⟨v, ?_⟩
  rw [vkSsi_bv64_add_ofNat, show 8 * off + 8 * i = 8 * (off + i) by omega]
  exact hv

public theorem vkSsiRoWordsAt_load_off {base off : BitVec 64} {n i : Nat} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hm : (P ⋆ Eq mR) m) (hRo : VkSsiRoWordsAt base n mR) (hi : i < n)
    (hoff : off = BitVec.ofNat 64 (8 * i) := by decide) :
    ∃ v : BitVec 64, loadVal m i64 (base + off) = some v := by
  rw [hoff]; exact vkSsiRoWordsAt_load hm hRo hi

public theorem vkSsi_wp_store_slot64 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base off v : BitVec 64} {n i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hi : i < n) (hoff : off = BitVec.ofNat 64 (8 * i) := by decide)
    (hm : (VkSsiWordSlots base n ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base n ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (base + off)) k) m := by
  rw [hoff]
  obtain ⟨hok, hm'⟩ := vkSsiWordSlots_store v hi hm
  exact ⟨hok, hk _ hm'⟩

public theorem vkSsi_wp_store_slot64_0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base v : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hi : 0 < n) (hm : (VkSsiWordSlots base n ⋆ F) m)
    (hk : ∀ m', (VkSsiWordSlots base n ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var base) k) m := by
  obtain ⟨hok, hm'⟩ := vkSsiWordSlots_store v hi hm
  simp only [Nat.mul_zero, BitVec.add_zero] at hok hm'
  exact ⟨hok, hk _ hm'⟩

public theorem vkSsi_wp_store_u32 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base off : BitVec 64} {v : BitVec 32} {n i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hi : i < n) (hoff : off = BitVec.ofNat 64 (4 * i) := by decide)
    (hm : (VkSsiU32Slots base n ⋆ F) m)
    (hk : ∀ m', (VkSsiU32Slots base n ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var (base + off)) k) m := by
  rw [hoff]
  obtain ⟨hok, hm'⟩ := vkSsiU32Slots_store v hi hm
  exact ⟨hok, hk _ hm'⟩

/-- 16a. [Tier 2] `brep_vkssi_emit_one_arc` single-branch validation & arc emission WP. -/
public theorem brep_vkssi_emit_one_arc_wp (Γ : Env)
    (hRatLt : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) :
    ∀ xs m Q X, brepVkSsiEmitOneArcSpec xs m Q X →
      Func.wp Γ brep_vkssi_emit_one_arc.body xs m Q X := by
  dsimp [brep_vkssi_emit_one_arc]
  rintro ⟨curPtr, prevPtr, sBv, bBv, nvBv, outPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiWordSlots outPtr 16 ⋆ Eq mR) m := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩
  obtain ⟨hRoCur, hRoPrev⟩ := hRoR mR hRm
  obtain ⟨c0, hc0⟩ := vkSsiRoWordsAt_load hmEq hRoCur (i := 0) (by decide)
  obtain ⟨c1, hc1⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 1) (off := 8#64) (by decide)
  obtain ⟨c2, hc2⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 2) (off := 16#64) (by decide)
  obtain ⟨c3, hc3⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 3) (off := 24#64) (by decide)
  obtain ⟨c4, hc4⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 4) (off := 32#64) (by decide)
  obtain ⟨c5, hc5⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 5) (off := 40#64) (by decide)
  obtain ⟨c6, hc6⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 6) (off := 48#64) (by decide)
  obtain ⟨c7, hc7⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 7) (off := 56#64) (by decide)
  obtain ⟨c8, hc8⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 8) (off := 64#64) (by decide)
  obtain ⟨c9, hc9⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 9) (off := 72#64) (by decide)
  obtain ⟨c10, hc10⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 10) (off := 80#64) (by decide)
  obtain ⟨c11, hc11⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 11) (off := 88#64) (by decide)
  obtain ⟨c12, hc12⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 12) (off := 96#64) (by decide)
  obtain ⟨c13, hc13⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 13) (off := 104#64) (by decide)
  obtain ⟨c14, hc14⟩ := vkSsiRoWordsAt_load_off hmEq hRoCur (i := 14) (off := 112#64) (by decide)
  obtain ⟨p5, hp5⟩ := vkSsiRoWordsAt_load_off hmEq hRoPrev (i := 5) (off := 40#64) (by decide)
  obtain ⟨p6, hp6⟩ := vkSsiRoWordsAt_load_off hmEq hRoPrev (i := 6) (off := 48#64) (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at hc0
  have hFail : Q (3#64, ()) m := hQ 3#64 m (Or.inr rfl) hm0
  unfold Func.wp brep_vkssi_emit_one_arc_body
  sym => fsteps_nogrp; ftactic =>
  dsimp only; apply vkSsi_wp_load64 hc3; sym => fsteps_nogrp; ftactic =>
  dsimp only; apply vkSsi_wp_load64 hc4; sym => fsteps_nogrp; ftactic =>
  dsimp only; apply vkSsi_wp_load64 hc1; sym =>
    fsteps_nogrp
    · ftactic => exact hFail
    · ftactic =>
      dsimp only; apply vkSsi_wp_load64 hc2; sym =>
        fsteps_nogrp
        all_goals try (ftactic => exact hFail)
        ftactic =>
          dsimp only; apply vkSsi_wp_load64 hc5; sym => fsteps_nogrp; ftactic =>
          dsimp only; apply vkSsi_wp_load64 hc6; sym =>
            fsteps_nogrp
            all_goals try (ftactic => exact hFail)
            ftactic =>
              apply wp_join_group (ts := []) (P := fun () ml => ml = m)
              · rintro _J ⟨⟩ ml rfl
                sym => fsteps_nogrp; ftactic =>
                apply vkSsi_wp_load64 hc7; sym => fsteps_nogrp; ftactic =>
                apply vkSsi_wp_load64 hc8; sym =>
                  fsteps_nogrp
                  all_goals try (ftactic => exact hFail)
                  ftactic =>
                    apply vkSsi_wp_load64 hc9; sym => fsteps_nogrp; ftactic =>
                    apply vkSsi_wp_load64 hc10; sym => fsteps_nogrp; ftactic =>
                    apply vkSsi_wp_load64 hc11; sym => fsteps_nogrp; ftactic =>
                    apply vkSsi_wp_load64 hc12; sym => fsteps_nogrp; ftactic =>
                    apply vkSsi_wp_load64 hc13; sym => fsteps_nogrp; ftactic =>
                    apply vkSsi_wp_load64 hc14; sym =>
                      fsteps_nogrp
                      all_goals try (ftactic => exact hFail)
                      ftactic =>
                        apply wp_join_group (ts := [i64]) (P := fun _ ml1 => ml1 = ml)
                        · rintro _Jsu ⟨suBv, ⟨⟩⟩ ml1 rfl
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [i64]) (P := fun _ ml2 => ml2 = ml1)
                          · rintro _Jsv ⟨svBv, ⟨⟩⟩ ml2 rfl
                            sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_load64 hc0; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64_0 (by decide) hmEq; intro m1 hm1
                            sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 1) (off := 8#64)
                              (by decide) (by decide) hm1
                            intro m2 hm2; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 2) (off := 16#64)
                              (by decide) (by decide) hm2
                            intro m3 hm3; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 3) (off := 24#64)
                              (by decide) (by decide) hm3
                            intro m4 hm4; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 4) (off := 32#64)
                              (by decide) (by decide) hm4
                            intro m5 hm5; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 5) (off := 40#64)
                              (by decide) (by decide) hm5
                            intro m6 hm6; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 6) (off := 48#64)
                              (by decide) (by decide) hm6
                            intro m7 hm7; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 7) (off := 56#64)
                              (by decide) (by decide) hm7
                            intro m8 hm8; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 8) (off := 64#64)
                              (by decide) (by decide) hm8
                            intro m9 hm9; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 9) (off := 72#64)
                              (by decide) (by decide) hm9
                            intro m10 hm10; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 10) (off := 80#64)
                              (by decide) (by decide) hm10
                            intro m11 hm11; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 11) (off := 88#64)
                              (by decide) (by decide) hm11
                            intro m12 hm12; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 12) (off := 96#64)
                              (by decide) (by decide) hm12
                            intro m13 hm13; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 13) (off := 104#64)
                              (by decide) (by decide) hm13
                            intro m14 hm14; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 14) (off := 112#64)
                              (by decide) (by decide) hm14
                            intro m15 hm15; sym => fsteps_nogrp; ftactic =>
                            obtain ⟨v15, hv15⟩ := vkSsiRoWordsAt_load_off hm15 hRoCur
                              (i := 15) (off := 120#64) (by decide)
                            apply vkSsi_wp_load64 hv15; sym => fsteps_nogrp; ftactic =>
                            apply vkSsi_wp_store_slot64 (i := 15) (off := 120#64)
                              (by decide) (by decide) hm15
                            intro m16 hm16
                            exact hQ 1#64 m16 (Or.inl rfl) (vkSsi_sep_eq_to_pred hRm hm16)
                          · intro Jsv hJsv
                            sym => fsteps; all_goals (ftactic => rfl)
                        · intro Jsu hJsu
                          sym => fsteps; all_goals (ftactic => rfl)
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    apply vkSsi_wp_load64 hp5; sym => fsteps_nogrp; ftactic =>
                    apply vkSsi_wp_load64 hp6; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hRatLt
                    dsimp only [vals, Arg.val, brepVkSsiRatLtI64Spec]; intro _
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hFail
                      · ftactic => rfl
                  · ftactic => rfl

public theorem vkSsi_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem vkSsi_addr_stride (base idx : BitVec 64) (words : Nat) :
    base + idx * BitVec.ofNat 64 (8 * words) =
      base + BitVec.ofNat 64 (8 * (words * idx.toNat)) := by
  rw [vkSsi_bv64_mul_const, Nat.mul_assoc]

public theorem vkSsi_addr_stride_off (base idx : BitVec 64) (words k : Nat) :
    base + idx * BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (words * idx.toNat + k)) := by
  rw [vkSsi_bv64_mul_const, vkSsi_bv64_add_ofNat, Nat.mul_assoc, ← Nat.mul_add]

public theorem vkSsi_addr_stride32 (base idx : BitVec 64) (u32s : Nat) :
    base + idx * BitVec.ofNat 64 (4 * u32s) =
      base + BitVec.ofNat 64 (4 * (u32s * idx.toNat)) := by
  rw [vkSsi_bv64_mul_const, Nat.mul_assoc]

public theorem vkSsi_addr_stride32_off (base idx : BitVec 64) (u32s k : Nat) :
    base + idx * BitVec.ofNat 64 (4 * u32s) + BitVec.ofNat 64 (4 * k) =
      base + BitVec.ofNat 64 (4 * (u32s * idx.toNat + k)) := by
  rw [vkSsi_bv64_mul_const, vkSsi_bv64_add_ofNat, Nat.mul_assoc, ← Nat.mul_add]

public theorem vkSsi_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

public theorem vkSsi_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp [BitVec.ult] at h; omega

public theorem vkSsi_ugt_false {a b : BitVec 64} (h : b.ult a = false) : a.toNat ≤ b.toNat :=
  vkSsi_ult_false h

public theorem vkSsi_eq_false {a b : BitVec 64} (h : decide (a = b) = false) : a ≠ b :=
  of_decide_eq_false h

public theorem vkSsi_ne_false {a b : BitVec 64} (h : decide (a ≠ b) = false) : a = b :=
  Classical.byContradiction (of_decide_eq_false h)

private theorem vkSsi_ne_zero_of_ult_true {a b : BitVec 64}
    (h : (if a.ult b = true then (1 : BitVec 1) else 0) ≠ 0) : a.toNat < b.toNat := by
  by_cases hlt : a.ult b = true
  · exact vkSsi_ult_true hlt
  · simp [hlt] at h

/-- 16b. [Tier 2, EXPORT] `brep_vkssi_decompose_monotone_arcs` fail-closed memory-safety WP. -/
public theorem brep_vkssi_decompose_monotone_arcs_wp (Γ : Env)
    (hRatLt : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hEmit : Γ.Has "brep_vkssi_emit_one_arc" brepVkSsiEmitOneArcSpec) :
    ∀ xs m Q X, brepVkSsiDecomposeMonotoneArcsSpec xs m Q X →
      Func.wp Γ brep_vkssi_decompose_monotone_arcs.body xs m Q X := by
  dsimp only [brep_vkssi_decompose_monotone_arcs]
  rintro ⟨inpPtr, arcsPtr, arcsCapBv, outNPtr, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, brep_vkssi_decompose_monotone_arcs_body]
  rcases hSpec with ⟨hNull, hQ⟩ | ⟨hInNe, hArNe, hOnNe, R, hCapLe, hm0, hRoR, hQ⟩
  · rcases hNull with rfl | rfl | rfl
    · dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
      constructor
      · intro _; exact hQ
      · intro hc; simp at hc
    · dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
      constructor
      · intro _; exact hQ
      · intro _; constructor
        · intro _; exact hQ
        · intro hc; simp at hc
    · dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
      constructor
      · intro _; exact hQ
      · intro _; constructor
        · intro _; exact hQ
        · intro _; constructor
          · intro _; exact hQ
          · intro hc; simp at hc
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : ((VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆
        VkSsiWordSlots outNPtr 1) ⋆ Eq mR) m := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩
    have hRo0 := hRoR mR hRm
    rcases hRo0 with ⟨evsPtr, slsPtr, smpPtr, nev, nsl, nsa, nv, fl,
      hnev64, hnsl64, hnsa64, hnv64, hfl64,
      l0, l1, l2, l3, l4, l5, l6, l7, hEvsRo, hSlsRo, hSmpRo⟩
    have hEqL : (Eq mR ⋆ (VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆
        VkSsiWordSlots outNPtr 1)) m := fperm% hmEq
    have hl0 := loadVal_frame hEqL l0; have hl1 := loadVal_frame hEqL l1
    have hl2 := loadVal_frame hEqL l2; have hl3 := loadVal_frame hEqL l3
    have hl4 := loadVal_frame hEqL l4; have hl5 := loadVal_frame hEqL l5
    have hl6 := loadVal_frame hEqL l6
    have hFail3 : ∀ ml, ((VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆
        VkSsiWordSlots outNPtr 1) ⋆ Eq mR) ml → Q (3#64, ()) ml :=
      fun ml hml => hQ 3#64 ml (Or.inr (Or.inl rfl)) (vkSsi_sep_eq_to_pred hRm hml)
    have hFail5 : Q (5#64, ()) m := hQ 5#64 m (Or.inr (Or.inr (Or.inl rfl))) hm0
    have hnev64_eq := vkSsi_bv64_ofNat_toNat hnev64
    have hnsl64_eq := vkSsi_bv64_ofNat_toNat hnsl64
    have hnsa64_eq := vkSsi_bv64_ofNat_toNat hnsa64
    dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
      Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
    refine ⟨fun _ => hFail3 m hmEq, fun _ =>
      ⟨fun _ => hFail3 m hmEq, fun _ =>
        ⟨fun _ => hFail3 m hmEq, fun _ =>
          ⟨_, hl0, fun _ => hFail3 m hmEq, fun hEv =>
            ⟨_, hl2, fun _ => hFail3 m hmEq, fun hSl =>
              ⟨_, hl4, fun _ => hFail3 m hmEq, fun hSm =>
                ⟨_, hl1, _, hl3, _, hl5, _, hl6,
                  fun _ => hFail3 m hmEq, fun hNevLo =>
                  ⟨fun _ => hFail3 m hmEq, fun hNevHi =>
                    ⟨fun _ => hFail3 m hmEq, fun hNsl =>
                      ⟨fun _ => hFail3 m hmEq, fun _ =>
                        ⟨fun _ => hFail3 m hmEq, fun _ =>
                          ⟨fun _ => hFail3 m hmEq, fun hNsaHi =>
                            ⟨fun _ => hFail5, fun hNsaCap =>
                              ⟨_, hl0, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hEvNe : evsPtr ≠ 0#64 := vkSsi_eq_false hEv
    have hSlNe : slsPtr ≠ 0#64 := vkSsi_eq_false hSl
    have hSmNe : smpPtr ≠ 0#64 := vkSsi_eq_false hSm
    have hnevLo : 2 ≤ nev := by simpa [hnev64_eq] using vkSsi_ult_false hNevLo
    have hnevHi : nev ≤ vkSsiMaxEvents := by
      have h := vkSsi_ugt_false hNevHi; rw [hnev64_eq] at h; exact h
    have hnslEq : nsl = nev - 1 := by
      have heq := vkSsi_ne_false hNsl
      have htn := congrArg BitVec.toNat heq
      rw [hnsl64_eq,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnev64_eq]; change 1 ≤ nev; omega),
        hnev64_eq] at htn
      exact htn
    have hnsaHi : nsa ≤ vkSsiMaxArcs := by
      have h := vkSsi_ugt_false hNsaHi; rw [hnsa64_eq] at h; exact h
    have hnsaCap : nsa ≤ arcsCapBv.toNat := by
      have h := vkSsi_ugt_false hNsaCap; rw [hnsa64_eq] at h; exact h
    have hRoEv := hEvsRo hEvNe hnevHi
    have hRoSl := hSlsRo hSlNe (by omega)
    have hRoSm := hSmpRo hSmNe hnsaHi
    clear l0 l1 l2 l3 l4 l5 l6 l7 hEvsRo hSlsRo hSmpRo hEqL
    clear hEv hSl hSm hNevLo hNevHi hNsl hNsaHi hNsaCap
    -- Loop 1: validate sorted events[0..nev-1]
    floop_inv
      (inv := fun (eBv, ()) ml => ml = m ∧ eBv.toNat ≤ nev)
      (μ := fun (eBv, ()) => nev - eBv.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _⟩
    rename_i ihE heLe
    constructor
    · intro hELt
      have heLt : eBv.toNat < nev := by simpa [hnev64_eq] using vkSsi_ult_true hELt
      obtain ⟨ev0, hld0⟩ := vkSsiRoWordsAt_load hmEq hRoEv (i := 4 * eBv.toNat) (by omega)
      obtain ⟨ev1, hld1⟩ := vkSsiRoWordsAt_load hmEq hRoEv (i := 4 * eBv.toNat + 1) (by omega)
      obtain ⟨ev2, hld2⟩ := vkSsiRoWordsAt_load hmEq hRoEv (i := 4 * eBv.toNat + 2) (by omega)
      have hA0 := vkSsi_addr_stride evsPtr eBv 4
      have hA1 := vkSsi_addr_stride_off evsPtr eBv 4 1
      have hA2 := vkSsi_addr_stride_off evsPtr eBv 4 2
      rw [← hA0] at hld0; rw [← hA1] at hld1; rw [← hA2] at hld2
      dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
        Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
      refine ⟨_, hld0, fun _ => hFail3 m hmEq, fun _ =>
        ⟨_, hld2, fun _ => hFail3 m hmEq, fun _ =>
          ⟨_, hld2, fun _ => hFail3 m hmEq, fun _ =>
            ⟨_, hld1, fun _ => hFail3 m hmEq, fun _ => ?_⟩⟩⟩⟩
      apply wp_join_group (ts := []) (P := fun () ml => ml = m)
      · rintro _Je ⟨⟩ ml rfl
        have he1 := vkSsi_bv64_add1_toNat (x := eBv) (by unfold vkSsiMaxEvents at *; omega)
        simp only [Blocks.get]
        dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
        exact ihE (eBv + 1#64, ()) ml (by dsimp only; omega) ⟨rfl, by dsimp only; omega⟩
      · intro Je hJe
        dsimp only [wp_let, wp_jnz, wp_jump, wp_load,
          Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
        constructor
        · intro hEPos
          have hePos : 0 < eBv.toNat := vkSsi_ult_true hEPos
          have heSub := vkSsi_bv64_sub1_toNat hePos
          obtain ⟨ep1, hlp1⟩ := vkSsiRoWordsAt_load hmEq hRoEv
            (i := 4 * (eBv.toNat - 1) + 1) (by omega)
          obtain ⟨ep2, hlp2⟩ := vkSsiRoWordsAt_load hmEq hRoEv
            (i := 4 * (eBv.toNat - 1) + 2) (by omega)
          have hP1 := vkSsi_addr_stride_off evsPtr (eBv - 1#64) 4 1
          have hP2 := vkSsi_addr_stride_off evsPtr (eBv - 1#64) 4 2
          rw [heSub] at hP1 hP2; rw [← hP1] at hlp1; rw [← hP2] at hlp2
          refine ⟨_, hlp1, _, hlp2, _, hld1, _, hld2, ?_⟩
          apply wp_call_of_spec; apply hRatLt
          dsimp only [vals, Arg.val, brepVkSsiRatLtI64Spec]; intro _
          dsimp only [wp_let, wp_jnz, wp_jump, wp_ret,
            Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
          exact ⟨fun _ => hFail3 m hmEq, fun _ => hJe () m rfl⟩
        · intro _; exact hJe () m rfl
    · intro _
      dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
      refine ⟨_, hl2, _, hl4, ?_⟩
      clear hl0 hl1 hl2 hl3 hl4 hl5 hl6 hRoEv
      -- Loop 2: iterate critical-free slabs s = 0 .. nsl - 1
      floop_inv
        (inv := fun (posBv, sBv, ()) ml =>
          posBv.toNat ≤ nsa ∧ sBv.toNat ≤ nsl ∧
          ((VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆
            VkSsiWordSlots outNPtr 1) ⋆ Eq mR) ml)
        (μ := fun (_, sBv, ()) => nsl - sBv.toNat)
      · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, hmEq⟩
      rename_i mlS ihS hposLe hsLe hmS
      constructor
      · intro hSLt
        have hsLt : sBv.toNat < nsl := by simpa [hnsl64_eq] using vkSsi_ult_true hSLt
        have hSA0 := vkSsi_addr_stride slsPtr sBv 8
        have hSA1 := vkSsi_addr_stride_off slsPtr sBv 8 1
        have hSA2 := vkSsi_addr_stride_off slsPtr sBv 8 2
        have hSA3 := vkSsi_addr_stride_off slsPtr sBv 8 3
        have hSA4 := vkSsi_addr_stride_off slsPtr sBv 8 4
        have hSA5 := vkSsi_addr_stride_off slsPtr sBv 8 5
        have hSA6 := vkSsi_addr_stride_off slsPtr sBv 8 6
        obtain ⟨sl0, hsl0⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat) (by omega)
        obtain ⟨sl1, hsl1⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat + 1) (by omega)
        obtain ⟨sl2, hsl2⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat + 2) (by omega)
        obtain ⟨sl3, hsl3⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat + 3) (by omega)
        obtain ⟨sl4, hsl4⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat + 4) (by omega)
        obtain ⟨sl5, hsl5⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat + 5) (by omega)
        obtain ⟨sl6, hsl6⟩ := vkSsiRoWordsAt_load hmS hRoSl (i := 8 * sBv.toNat + 6) (by omega)
        rw [← hSA0] at hsl0; rw [← hSA1] at hsl1; rw [← hSA2] at hsl2; rw [← hSA3] at hsl3
        rw [← hSA4] at hsl4; rw [← hSA5] at hsl5; rw [← hSA6] at hsl6
        dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
          Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
        refine ⟨_, hsl0, fun _ => hFail3 mlS hmS, fun _ =>
          ⟨_, hsl1, fun _ => hFail3 mlS hmS, fun _ =>
            ⟨_, hsl2, fun _ => hFail3 mlS hmS, fun _ =>
              ⟨_, hsl5, _, hsl6, ?_⟩⟩⟩⟩
        apply wp_join_group (ts := []) (P := fun () mlJ => mlJ = mlS)
        · rintro _Jsgn ⟨⟩ mlJ rfl
          apply wp_join_group (ts := []) (P := fun () mlJ2 => mlJ2 = mlJ)
          · rintro _Jsgn2 ⟨⟩ mlJ2 rfl
            simp only [Blocks.get]
            dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
              Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
            refine ⟨_, hsl4, _, hsl3, fun _ => hFail3 mlJ2 hmS, fun _ =>
              ⟨fun _ => hFail3 mlJ2 hmS, fun hCntOk => ?_⟩⟩
            have hCntLe : posBv.toNat + sl4.toNat ≤ nsa := by
              have hng := vkSsi_ugt_false hCntOk
              have hsub : (BitVec.ofNat 64 nsa - posBv).toNat = nsa - posBv.toNat := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnsa64_eq]; exact hposLe),
                  hnsa64_eq]
              omega
            floop_inv
              (inv := fun (bBv, ()) mlB =>
                bBv.toNat ≤ sl4.toNat ∧
                ((VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆
                  VkSsiWordSlots outNPtr 1) ⋆ Eq mR) mlB)
              (μ := fun (bBv, ()) => sl4.toNat - bBv.toNat)
            · fjump; exact ⟨Nat.zero_le _, hmS⟩
            rename_i mlB ihB hbLe hmB
            constructor
            · intro hBLt
              have hbLt : bBv.toNat < sl4.toNat := vkSsi_ult_true hBLt
              let idx := posBv.toNat + bBv.toNat
              have hIdxLt : idx < nsa := by omega
              have hIdxCap : idx < arcsCapBv.toNat := by omega
              have hIdxBv : (posBv + bBv).toNat = idx :=
                vkSsi_bv64_add_toNat (by unfold vkSsiMaxArcs at *; omega)
              dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
              apply wp_join_group (ts := [i64]) (P := fun (prevP, ()) mlP =>
                mlP = mlB ∧
                ∃ pIdx, pIdx < nsa ∧
                  prevP = smpPtr + BitVec.ofNat 64 (8 * (16 * pIdx)))
              · rintro _Jp ⟨prevP, ⟨⟩⟩ mlP ⟨rfl, pIdx, hpIdx, rfl⟩
                have hCarve := vkSsiWordSlots_carve (off := 16 * idx) (k := 16)
                  (by omega)
                  (fperm% hmB : (VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆ _) mlP)
                have hOutAddr := vkSsi_addr_stride arcsPtr (posBv + bBv) 16
                have hCurAddr := vkSsi_addr_stride smpPtr (posBv + bBv) 16
                rw [hIdxBv] at hOutAddr hCurAddr
                simp only [Blocks.get]
                dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
                apply wp_call_of_spec; apply hEmit
                dsimp only [vals, Arg.val, brepVkSsiEmitOneArcSpec]
                rw [show (128 : BitVec 64) = BitVec.ofNat 64 (8 * 16) from rfl,
                  hOutAddr, hCurAddr]
                refine ⟨_, hCarve, fun mR' hmR' => ?_, fun rc m' hrc hm' => ?_⟩
                · have hEqR : (Eq mR ⋆ _) mR' := fperm% hmR'
                  have hCurRo := vkSsiRoWordsAt_slice (off := 16 * idx) (k := 16) (by omega) hRoSm
                  have hPrevRo := vkSsiRoWordsAt_slice (off := 16 * pIdx) (k := 16) (by omega) hRoSm
                  exact ⟨⟨hCurRo.1, fun i hi => by
                        obtain ⟨v, hv⟩ := hCurRo.2 i hi
                        exact ⟨v, loadVal_frame hEqR hv⟩⟩,
                    ⟨hPrevRo.1, fun i hi => by
                        obtain ⟨v, hv⟩ := hPrevRo.2 i hi
                        exact ⟨v, loadVal_frame hEqR hv⟩⟩⟩
                · have hmBack := vkSsiWordSlots_uncarve (off := 16 * idx) (k := 16) (by omega) hm'
                  dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
                  constructor
                  · intro hrcNe
                    rcases hrc with rfl | rfl
                    · simp at hrcNe
                    · exact hFail3 m' (fperm% hmBack)
                  · intro _
                    have hb1 := vkSsi_bv64_add1_toNat (x := bBv)
                      (by unfold vkSsiMaxArcs at *; omega)
                    exact ihB (bBv + 1#64, ()) m'
                      (by dsimp only; omega) ⟨by dsimp only; omega, fperm% hmBack⟩
              · intro Jp hJp
                dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
                constructor
                · intro hBPos
                  have hbPos : 0 < bBv.toNat := vkSsi_ult_true hBPos
                  have hSub := vkSsi_bv64_sub1_toNat (x := posBv + bBv) (by omega)
                  have hA := vkSsi_addr_stride smpPtr (posBv + bBv - 1#64) 16
                  rw [hSub, hIdxBv] at hA
                  exact hJp _ mlB ⟨rfl, idx - 1, by omega, hA⟩
                · intro _
                  have hA := vkSsi_addr_stride smpPtr (posBv + bBv) 16
                  rw [hIdxBv] at hA
                  exact hJp _ mlB ⟨rfl, idx, hIdxLt, hA⟩
            · intro _
              have hs1 := vkSsi_bv64_add1_toNat (x := sBv) (by unfold vkSsiMaxEvents at *; omega)
              have hp1 := vkSsi_bv64_add_toNat (a := posBv) (b := sl4)
                (by unfold vkSsiMaxArcs at *; omega)
              dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
              exact ihS (posBv + sl4, sBv + 1#64, ()) mlB
                (by dsimp only; omega) ⟨by dsimp only; omega, by dsimp only; omega, hmB⟩
          · intro Jsgn2 hJsgn2
            dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
            exact ⟨fun _ => ⟨fun _ => hFail3 mlJ hmS, fun _ => hJsgn2 () mlJ rfl⟩,
              fun _ => hJsgn2 () mlJ rfl⟩
        · intro Jsgn hJsgn
          dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
          exact ⟨fun _ => ⟨fun _ => hFail3 mlS hmS, fun _ => hJsgn () mlS rfl⟩,
            fun _ => hJsgn () mlS rfl⟩
      · intro _
        dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
        constructor
        · intro _; exact hFail3 mlS hmS
        · intro _
          obtain ⟨okN, hmN⟩ := vkSsiWordSlots_store posBv (i := 0) (by decide)
            (fperm% hmS : (VkSsiWordSlots outNPtr 1 ⋆ _) mlS)
          simp only [Nat.mul_zero, BitVec.add_zero] at okN hmN
          exact ⟨okN, hQ 1#64 _ (Or.inl rfl) (vkSsi_sep_eq_to_pred hRm (fperm% hmN))⟩

#assert_std3 brep_vkssi_rat_lt_i64_wp
#assert_std3 brep_vkssi_angle_lt_wp
#assert_std3 brep_vkssi_right_angle_lt_wp
#assert_std3 brep_vkssi_uf_find_wp
#assert_std3 vkSsiRoWordsAt_load
#assert_std3 vkSsiRoWordsAt_load_off
#assert_std3 vkSsiRoWordsAt_slice
#assert_std3 vkSsi_wp_store_slot64
#assert_std3 vkSsi_wp_store_slot64_0
#assert_std3 vkSsi_wp_store_u32
#assert_std3 vkSsi_bv64_add_toNat
#assert_std3 vkSsi_addr_stride
#assert_std3 vkSsi_addr_stride_off
#assert_std3 vkSsi_addr_stride32
#assert_std3 vkSsi_addr_stride32_off
#assert_std3 vkSsi_ult_true
#assert_std3 vkSsi_ult_false
#assert_std3 vkSsi_ugt_false
#assert_std3 vkSsi_eq_false
#assert_std3 vkSsi_ne_false
#assert_std3 brep_vkssi_emit_one_arc_wp
#assert_std3 brep_vkssi_decompose_monotone_arcs_wp

end LeanQbe.T.Examples.BRep.Proofs
