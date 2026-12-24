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

private theorem vkSsi_decomp_ofInt_toInt {z : Int} (h : vkSsiInI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold vkSsiInI64 at h
  rw [BitVec.toInt_ofInt]
  have h1 : (2 ^ (64 - 1) : Int) = 2 ^ 63 := by decide
  have h2 : (2 ^ 64 : Int) = 2 * 2 ^ 63 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_decomp_coord_ugt_iff {z : Int} (hz : vkSsiInI64 z) :
    ((131072 : BitVec 64).ult (BitVec.ofInt 64 z + (65536 : BitVec 64)) = false) ↔
      vkSsiCoordOk z := by
  unfold vkSsiCoordOk vkSsiMaxCoord vkSsiInI64 at *
  have hmod : (BitVec.ofInt 64 z + (65536 : BitVec 64)).toNat =
      ((z + 65536) % (18446744073709551616 : Int)).toNat := by
    have h1 : BitVec.ofInt 64 z + (65536 : BitVec 64) = BitVec.ofInt 64 (z + 65536) := by
      rw [show (65536 : BitVec 64) = BitVec.ofInt 64 65536 by decide, ← BitVec.ofInt_add]
    rw [h1, BitVec.toNat_ofInt]; rfl
  rw [BitVec.ult, decide_eq_false_iff_not,
    show (131072 : BitVec 64).toNat = 131072 from rfl, hmod]
  omega

private theorem vkSsi_decomp_tan_ugt_iff {z : Int} (hz : vkSsiInI64 z) :
    ((2097152 : BitVec 64).ult (BitVec.ofInt 64 z + (1048576 : BitVec 64)) = false) ↔
      vkSsiTanOk z := by
  unfold vkSsiTanOk vkSsiMaxTan vkSsiInI64 at *
  have hmod : (BitVec.ofInt 64 z + (1048576 : BitVec 64)).toNat =
      ((z + 1048576) % (18446744073709551616 : Int)).toNat := by
    have h1 : BitVec.ofInt 64 z + (1048576 : BitVec 64) = BitVec.ofInt 64 (z + 1048576) := by
      rw [show (1048576 : BitVec 64) = BitVec.ofInt 64 1048576 by decide, ← BitVec.ofInt_add]
    rw [h1, BitVec.toNat_ofInt]; rfl
  rw [BitVec.ult, decide_eq_false_iff_not,
    show (2097152 : BitVec 64).toNat = 2097152 from rfl, hmod]
  omega

public theorem vkSsi_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem vkSsi_addr_stride (base idx : BitVec 64) (words : Nat) :
    base + idx * BitVec.ofNat 64 (8 * words) =
      base + BitVec.ofNat 64 (8 * (words * idx.toNat)) := by
  rw [vkSsi_bv64_mul_const, Nat.mul_assoc]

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

private theorem vkSsi_decomp_or_zero_iff {a b : Int} (ha : vkSsiInI64 a) (hb : vkSsiInI64 b) :
    (BitVec.ofInt 64 a ||| BitVec.ofInt 64 b = 0#64) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha0 : BitVec.ofInt 64 a = 0#64 := by c0_grind
    have hb0 : BitVec.ofInt 64 b = 0#64 := by c0_grind
    have haI := congrArg BitVec.toInt ha0; rw [vkSsi_decomp_ofInt_toInt ha] at haI
    have hbI := congrArg BitVec.toInt hb0; rw [vkSsi_decomp_ofInt_toInt hb] at hbI
    exact ⟨haI, hbI⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- 19. [Tier 1] `brep_vkssi_uf_find` exact iterative bounded union-find root lookup WP. -/
public theorem brep_vkssi_uf_find_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiUfFindSpec xs m Q X →
      Func.wp Γ brep_vkssi_uf_find.body xs m Q X := by
  dsimp [brep_vkssi_uf_find]
  rintro ⟨parPtr, xBv, nvBv, ⟨⟩⟩ m Q X ⟨parent, R, hnvPos, hnvLe, hparLen, hm, hQ⟩
  have hQFin : ∀ r, r = vkSsiUfRoot parent nvBv.toNat xBv.toNat → Q (BitVec.ofNat 64 r, ()) m := by
    intro r hr; subst hr
    exact hQ ⟨vkSsiUfRoot_lt hnvPos, fun hf hx =>
      let h := vkSsiUfRoot_fix_of_forest hf hx; ⟨h.2.1, h.2.2⟩⟩
  unfold Func.wp brep_vkssi_uf_find_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hge : nvBv.toNat ≤ xBv.toNat := by c0_grind
      have h0 : vkSsiUfRoot parent nvBv.toNat xBv.toNat = 0 := by
        unfold vkSsiUfRoot; simp [hge]
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact hQFin 0 h0.symm
    · ftactic =>
      have hxLt : xBv.toNat < nvBv.toNat := by c0_grind
      have hRootInit : vkSsiUfFindAux parent nvBv.toNat nvBv.toNat xBv.toNat =
          vkSsiUfRoot parent nvBv.toNat xBv.toNat := by
        unfold vkSsiUfRoot; simp [Nat.not_le.mpr hxLt]
      floop_inv
        (inv := fun (curBv, stepBv, ()) ml =>
          ml = m ∧ curBv.toNat < nvBv.toNat ∧ stepBv.toNat ≤ nvBv.toNat ∧
          vkSsiUfFindAux parent nvBv.toNat (nvBv.toNat - stepBv.toNat) curBv.toNat =
            vkSsiUfRoot parent nvBv.toNat xBv.toNat)
        (μ := fun (_, stepBv, ()) => nvBv.toNat - stepBv.toNat)
      · fjump; exact ⟨rfl, hxLt, Nat.zero_le _, by simpa using hRootInit⟩
      · rename_i ih hcurLt hstepLe hRootEq
        have hcurEq : curBv = BitVec.ofNat 64 curBv.toNat := by simp
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hstLt : stepBv.toNat < nvBv.toNat := by c0_grind
            have hcurP : curBv.toNat < parent.length := by omega
            have hLd := vkSsiU64ArrayAt_load hcurP hm
            have hpLt64 : parent[curBv.toNat]'hcurP < 2 ^ 64 := by
              obtain ⟨_, _, _, _, ⟨hb, _⟩, _⟩ := sep_iff.mp hm
              exact hb _ (List.getElem_mem hcurP)
            have hpToNat : (BitVec.ofNat 64 (parent[curBv.toNat]'hcurP)).toNat =
                parent[curBv.toNat]'hcurP := vkSsi_bv64_ofNat_toNat hpLt64
            have hpGetD : parent.getD curBv.toNat nvBv.toNat = parent[curBv.toNat]'hcurP := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcurP, Option.getD_some]
            have hAddr : parPtr + curBv * (8 : BitVec 64) =
                parPtr + BitVec.ofNat 64 (8 * curBv.toNat) := by
              congr 1; apply BitVec.eq_of_toNat_eq; unfold vkSsiMaxVerts at *; c0_grind
            have hFuel : nvBv.toNat - stepBv.toNat = (nvBv.toNat - (stepBv.toNat + 1)) + 1 := by
              omega
            rw [hFuel, vkSsiUfFindAux] at hRootEq
            dsimp only at hRootEq
            rw [hpGetD] at hRootEq
            dsimp only; rw [hAddr]; apply vkSsi_wp_load64 hLd
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hpNe : parent[curBv.toNat]'hcurP ≠ curBv.toNat := by
                  have hneBv : BitVec.ofNat 64 (parent[curBv.toNat]'hcurP) ≠ curBv := by assumption
                  intro heq; exact hneBv (BitVec.eq_of_toNat_eq (by rw [hpToNat, heq]))
                dsimp only; rw [hAddr]; apply vkSsi_wp_load64 hLd
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hpGe : nvBv.toNat ≤ parent[curBv.toNat]'hcurP := by c0_grind
                    have hcond : parent[curBv.toNat]'hcurP = curBv.toNat ∨
                        nvBv.toNat ≤ parent[curBv.toNat]'hcurP := Or.inr hpGe
                    simp only [hcond, ↓reduceIte] at hRootEq
                    rw [hcurEq]; exact hQFin curBv.toNat hRootEq
                  · ftactic =>
                    have hst1 : (stepBv + (1 : BitVec 64)).toNat = stepBv.toNat + 1 := by
                      unfold vkSsiMaxVerts at *; c0_grind
                    omega
                  · ftactic =>
                    have hpLt : parent[curBv.toNat]'hcurP < nvBv.toNat := by c0_grind
                    have hst1 : (stepBv + (1 : BitVec 64)).toNat = stepBv.toNat + 1 := by
                      unfold vkSsiMaxVerts at *; c0_grind
                    have hnot : ¬ (parent[curBv.toNat]'hcurP = curBv.toNat ∨
                        nvBv.toNat ≤ parent[curBv.toNat]'hcurP) := by omega
                    simp only [hnot, ↓reduceIte] at hRootEq
                    exact ⟨rfl, by rw [hpToNat]; exact hpLt, by omega, by
                      rw [hst1, hpToNat]; exact hRootEq⟩
              · ftactic =>
                have hpEq : parent[curBv.toNat]'hcurP = curBv.toNat := by
                  have heqBv : BitVec.ofNat 64 (parent[curBv.toNat]'hcurP) = curBv := by assumption
                  have := congrArg BitVec.toNat heqBv; rwa [hpToNat] at this
                have hcond : parent[curBv.toNat]'hcurP = curBv.toNat ∨
                    nvBv.toNat ≤ parent[curBv.toNat]'hcurP := Or.inl hpEq
                simp only [hcond, ↓reduceIte] at hRootEq
                rw [hcurEq]; exact hQFin curBv.toNat hRootEq
          · ftactic =>
            have hstEq : stepBv.toNat = nvBv.toNat := by c0_grind
            rw [hstEq, Nat.sub_self, vkSsiUfFindAux] at hRootEq
            rw [hcurEq]; exact hQFin curBv.toNat hRootEq

private theorem vkSsi_wp_store_arr64_i {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base off v : BitVec 64} {ws : List (BitVec 64)} {i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i) := by decide)
    (hm : (array64 base ws ⋆ F) m)
    (hk : ∀ m', (array64 base (ws.set i v) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (base + off)) k) m := by
  rw [hoff]
  obtain ⟨hok, hm'⟩ := store_array64 v hi hm
  exact ⟨hok, hk _ hm'⟩

private theorem vkSsi_wp_store_arr64_0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base v : BitVec 64} {ws : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (h0 : 0 < ws.length) (hm : (array64 base ws ⋆ F) m)
    (hk : ∀ m', (array64 base (ws.set 0 v) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var base) k) m := by
  obtain ⟨hok, hm'⟩ := store_array64 v h0 hm
  simp only [Nat.mul_zero, BitVec.add_zero] at hok hm'
  exact ⟨hok, hk _ hm'⟩

private theorem vkSsi_set16_eq (ws : List (BitVec 64)) (hlen : ws.length = 16)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) :
    ((((((((((((((((ws.set 0 w0).set 1 w1).set 2 w2).set 3 w3).set 4 w4).set 5 w5).set 6 w6).set 7
      w7).set 8 w8).set 9 w9).set 10 w10).set 11 w11).set 12 w12).set 13 w13).set 14 w14).set 15
      w15) = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] := by
  match ws, hlen with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem vkSsi_bv64_or1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n ||| (1 : BitVec 64) = BitVec.ofNat 64 (n ||| vkSsiArcActiveFlag) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, vkSsi_bv64_ofNat_toNat hn, show (1 : BitVec 64).toNat = 1 from rfl]
  have hlt : n ||| 1 < 2 ^ 64 := by
    have h1 : 1 < 2 ^ 64 := by decide
    exact Nat.or_lt_two_pow hn h1
  unfold vkSsiArcActiveFlag
  rw [vkSsi_bv64_ofNat_toNat hlt]

private theorem vkSsi_ofInt_eq_zero_iff {z : Int} (hz : vkSsiInI64 z) :
    BitVec.ofInt 64 z = 0#64 ↔ z = 0 := by
  constructor
  · intro h; have h1 := congrArg BitVec.toInt h
    rwa [vkSsi_decomp_ofInt_toInt hz] at h1
  · intro h; subst h; decide

private theorem vkSsi_emit_store_arc16 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {curPtr outPtr sBv bBv : BitVec 64} {cur : VkSsiBranchSampleModel}
    {wsOut : List (BitVec 64)} {m mR : Mem 64}
    (hwsLen : wsOut.length = 16) (hs1Lt : sBv.toNat + 1 < 2 ^ 64)
    (hBrEq : cur.branchRank = bBv.toNat) (hc15_64 : cur.flags < 2 ^ 64)
    (hlc0 : loadVal mR i64 curPtr = some (BitVec.ofNat 64 cur.curveId))
    (hlc15 : loadVal mR i64 (curPtr + (120 : BitVec 64)) = some (BitVec.ofNat 64 cur.flags))
    (hmArr : (array64 outPtr wsOut ⋆ Eq mR) m)
    (hDone : ∀ m', (VkSsiArcAt outPtr (vkSsiSampleToArc cur sBv.toNat (sBv.toNat + 1)) ⋆
      Eq mR) m' → Q (1#64, ()) m') :
    let suBv := BitVec.ofInt 64 (vkAlgIntSign cur.dfDu)
    let svBv := BitVec.ofInt 64 (vkAlgIntSign cur.dfDv)
    wp Γ Q X
      (Expr.load i64 (Arg.var curPtr) fun c0 =>
        Expr.store (t := i64) (Arg.var c0) (Arg.var outPtr)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var outPtr, Arg.imm 8, ()) } fun p1 =>
            Expr.store (t := i64) (Arg.var sBv) (Arg.var p1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var sBv, Arg.imm 1, ()) } fun s1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outPtr, Arg.imm 16, ()) } fun p2 =>
                  Expr.store (t := i64) (Arg.var s1.fst) (Arg.var p2.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var outPtr, Arg.imm 24, ()) } fun p3 =>
                      Expr.store (t := i64) (Arg.var bBv) (Arg.var p3.fst)
                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var outPtr, Arg.imm 32, ()) } fun p4 =>
                         Expr.store (t := i64)
                           (Arg.var (BitVec.ofNat 64 cur.vLoId)) (Arg.var p4.fst)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var outPtr, Arg.imm 40, ()) } fun p5 =>
                           Expr.store (t := i64)
                             (Arg.var (BitVec.ofNat 64 cur.vHiId)) (Arg.var p5.fst)
                            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var suBv, Arg.var svBv, ()) } fun pr =>
                             Expr.let_ { sig := [i64], code := OpCode.neg i64,
                                         args := (Arg.var pr.fst, ()) } fun neg =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var outPtr, Arg.imm 48, ()) } fun p6 =>
                             Expr.store (t := i64) (Arg.var neg.fst) (Arg.var p6.fst)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var outPtr, Arg.imm 56, ()) } fun p7 =>
                               Expr.store (t := i64)
                                 (Arg.var (BitVec.ofInt 64 cur.tanLoX)) (Arg.var p7.fst)
                                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var outPtr, Arg.imm 64, ()) } fun p8 =>
                                 Expr.store (t := i64)
                                   (Arg.var (BitVec.ofInt 64 cur.tanLoY)) (Arg.var p8.fst)
                                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var outPtr, Arg.imm 72, ()) } fun p9 =>
                                   Expr.store (t := i64)
                                     (Arg.var (BitVec.ofInt 64 cur.curvLo)) (Arg.var p9.fst)
                                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var outPtr, Arg.imm 80, ()) }
                                       fun p10 =>
                                     Expr.store (t := i64)
                                       (Arg.var (BitVec.ofInt 64 cur.tanHiX)) (Arg.var p10.fst)
                                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                   args := (Arg.var outPtr, Arg.imm 88, ()) }
                                         fun p11 =>
                                       Expr.store (t := i64)
                                         (Arg.var (BitVec.ofInt 64 cur.tanHiY)) (Arg.var p11.fst)
                                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                     args := (Arg.var outPtr, Arg.imm 96, ()) }
                                           fun p12 =>
                                         Expr.store (t := i64)
                                           (Arg.var (BitVec.ofInt 64 cur.curvHi)) (Arg.var p12.fst)
                                          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                       args := (Arg.var outPtr, Arg.imm 104, ()) }
                                             fun p13 =>
                                           Expr.store (t := i64)
                                             (Arg.var (BitVec.ofInt 64 cur.vMidNum))
                                             (Arg.var p13.fst)
                                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                         args := (Arg.var outPtr, Arg.imm 112, ()) }
                                               fun p14 =>
                                             Expr.store (t := i64)
                                               (Arg.var (BitVec.ofNat 64 cur.vMidDen))
                                               (Arg.var p14.fst)
                                              (Expr.let_ {
                                                 sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var curPtr, Arg.imm 120, ()) }
                                                 fun c15p =>
                                               Expr.load i64 (Arg.var c15p.fst) fun c15 =>
                                               Expr.let_ {
                                                 sig := [i64, i64], code := OpCode.or i64,
                                                 args := (Arg.var c15, Arg.imm 1, ()) }
                                                 fun fl =>
                                               Expr.let_ {
                                                 sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var outPtr, Arg.imm 120, ()) }
                                                 fun p15 =>
                                               Expr.store (t := i64)
                                                 (Arg.var fl.fst) (Arg.var p15.fst)
                                                 (Expr.ret (Arg.imm 1, ())))))))))))))))))) m := by
  dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨_, loadVal_frame (fperm% hmArr) hlc0, ?_⟩
  apply vkSsi_wp_store_arr64_0 (by omega) hmArr; intro m1 hm1
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 1) (off := 8#64) (by simp [hwsLen]) (by decide) hm1
  intro m2 hm2; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 2) (off := 16#64) (by simp [hwsLen]) (by decide) hm2
  intro m3 hm3; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 3) (off := 24#64) (by simp [hwsLen]) (by decide) hm3
  intro m4 hm4; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 4) (off := 32#64) (by simp [hwsLen]) (by decide) hm4
  intro m5 hm5; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 5) (off := 40#64) (by simp [hwsLen]) (by decide) hm5
  intro m6 hm6; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 6) (off := 48#64) (by simp [hwsLen]) (by decide) hm6
  intro m7 hm7; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 7) (off := 56#64) (by simp [hwsLen]) (by decide) hm7
  intro m8 hm8; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 8) (off := 64#64) (by simp [hwsLen]) (by decide) hm8
  intro m9 hm9; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 9) (off := 72#64) (by simp [hwsLen]) (by decide) hm9
  intro m10 hm10; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 10) (off := 80#64) (by simp [hwsLen]) (by decide) hm10
  intro m11 hm11; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 11) (off := 88#64) (by simp [hwsLen]) (by decide) hm11
  intro m12 hm12; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 12) (off := 96#64) (by simp [hwsLen]) (by decide) hm12
  intro m13 hm13; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 13) (off := 104#64) (by simp [hwsLen]) (by decide) hm13
  intro m14 hm14; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_arr64_i (i := 14) (off := 112#64) (by simp [hwsLen]) (by decide) hm14
  intro m15 hm15; dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  refine ⟨_, loadVal_frame (fperm% hm15) hlc15, ?_⟩
  apply vkSsi_wp_store_arr64_i (i := 15) (off := 120#64) (by simp [hwsLen]) (by decide) hm15
  intro m16 hm16; simp only [wp_ret, vals, Arg.val]
  rw [vkSsi_set16_eq wsOut hwsLen] at hm16
  have hS1Bv : sBv + (1 : BitVec 64) = BitVec.ofNat 64 (sBv.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (sBv + (1 : BitVec 64)).toNat = sBv.toNat + 1 from vkSsi_bv64_add1_toNat hs1Lt,
      vkSsi_bv64_ofNat_toNat hs1Lt]
  have hSBv : sBv = BitVec.ofNat 64 sBv.toNat := by simp
  have hBBv : bBv = BitVec.ofNat 64 cur.branchRank := by rw [hBrEq]; simp
  have hOriBv : -(BitVec.ofInt 64 (vkAlgIntSign cur.dfDu) *
      BitVec.ofInt 64 (vkAlgIntSign cur.dfDv)) =
      BitVec.ofInt 64 (vkSsiMonoSign cur.dfDu cur.dfDv) := by
    unfold vkSsiMonoSign; rw [← BitVec.ofInt_mul, ← BitVec.ofInt_neg]
  have hFlBv := vkSsi_bv64_or1_ofNat hc15_64
  rw [hS1Bv, hBBv, hOriBv, hFlBv] at hm16
  rw [hSBv] at hm16
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sBv.isLt] at hm16
  exact hDone m16 hm16

/-- 16a. [Tier 1] `brep_vkssi_emit_one_arc` exact branch validation & `vkSsiSampleToArc` WP. -/
public theorem brep_vkssi_emit_one_arc_wp (Γ : Env)
    (hRatLt : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) :
    ∀ xs m Q X, brepVkSsiEmitOneArcSpec xs m Q X →
      Func.wp Γ brep_vkssi_emit_one_arc.body xs m Q X := by
  dsimp [brep_vkssi_emit_one_arc]
  rintro ⟨curPtr, prevPtr, sBv, bBv, nvBv, outPtr, ⟨⟩⟩ m Q X
    ⟨cur, prev, R, hs1Lt, hPrevOk, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, ⟨wsOut, hwsLen, hArrOut⟩, hRm⟩ := sep_iff.mp hm0
  have hmArr : (array64 outPtr wsOut ⋆ Eq mR) m := sep_iff.mpr ⟨mA, mR, hu, hdj, hArrOut, rfl⟩
  have hEqM : (Eq mR ⋆ array64 outPtr wsOut) m := fperm% hmArr
  obtain ⟨hRoCur, hRoPrev⟩ := hRoR mR hRm
  obtain ⟨hc0_64, hc1_64, hc2_64, hc3_64, hc4_64, hc5_I, hc6_64, hc7_I, hc8_I,
    hc9_I, hc10_I, hc11_I, hc12_I, hc13_I, hc14_I, hc15_64,
    hlc0, hlc1, hlc2, hlc3, hlc4, hlc5, hlc6, hlc7, hlc8,
    hlc9, hlc10, hlc11, hlc12, hlc13, hlc14, hlc15⟩ := hRoCur
  obtain ⟨_, _, _, _, _, hp5_I, hp6_64, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hlp5, hlp6, _, _, _, _, _, _, _, _, _⟩ := hRoPrev
  have hc1 := loadVal_frame hEqM hlc1; have hc2 := loadVal_frame hEqM hlc2
  have hc3 := loadVal_frame hEqM hlc3; have hc4 := loadVal_frame hEqM hlc4
  have hc5 := loadVal_frame hEqM hlc5; have hc6 := loadVal_frame hEqM hlc6
  have hc7 := loadVal_frame hEqM hlc7; have hc8 := loadVal_frame hEqM hlc8
  have hc9 := loadVal_frame hEqM hlc9; have hc10 := loadVal_frame hEqM hlc10
  have hc11 := loadVal_frame hEqM hlc11; have hc12 := loadVal_frame hEqM hlc12
  have hc13 := loadVal_frame hEqM hlc13; have hc14 := loadVal_frame hEqM hlc14
  have hp5 := loadVal_frame hEqM hlp5; have hp6 := loadVal_frame hEqM hlp6
  have hFail : ∀ hNot : ¬ VkSsiSampleValid cur prev sBv.toNat bBv.toNat nvBv.toNat,
      Q (3#64, ()) m := fun hNot =>
    hQ 3#64 m (Or.inr rfl) (fun hc => by cases hc) (fun _ => ⟨hNot, rfl⟩)
  have hNatEq : ∀ (n : Nat) (hn : n < 2 ^ 64) (v : BitVec 64),
      BitVec.ofNat 64 n = v ↔ n = v.toNat := by
    intro n hn v; constructor
    · intro h; have := congrArg BitVec.toNat h; rwa [vkSsi_bv64_ofNat_toNat hn] at this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [vkSsi_bv64_ofNat_toNat hn, h]
  have hUgeToLe : ∀ (a b : BitVec 64), b.ule a = true → b.toNat ≤ a.toNat := by
    intro a b h; simpa [BitVec.ule] using h
  have hUgeFalse : ∀ (a b : BitVec 64), b.ule a = false → a.toNat < b.toNat := by
    intro a b h; simp only [BitVec.ule, decide_eq_false_iff_not] at h; omega
  unfold Func.wp brep_vkssi_emit_one_arc_body
  dsimp only [wp_let, wp_jnz, wp_ret, wp_load, Op.wp, OpCode.wp, lift2, lift1, liftCmp,
    CmpOp.evalBits, vals, Arg.val]
  refine ⟨_, hc3, _, hc4, _, hc1,
    fun hNeS => hFail (fun hv => of_decide_eq_true hNeS ((hNatEq cur.slabId hc1_64 sBv).mpr hv.1)),
    fun hEqS => ⟨_, hc2,
      fun hNeB => hFail (fun hv => of_decide_eq_true hNeB
        ((hNatEq cur.branchRank hc2_64 bBv).mpr hv.2.1)),
      fun hEqB =>
        ⟨fun hLoGe => hFail (fun hv => by
            have := hUgeToLe _ _ hLoGe; rw [vkSsi_bv64_ofNat_toNat hc3_64] at this
            have := hv.2.2.1; omega),
         fun hLoLt =>
          ⟨fun hHiGe => hFail (fun hv => by
              have := hUgeToLe _ _ hHiGe; rw [vkSsi_bv64_ofNat_toNat hc4_64] at this
              have := hv.2.2.2.1; omega),
           fun hHiLt =>
            ⟨fun hEqV => hFail (fun hv => by
                have h1 := congrArg BitVec.toNat (of_decide_eq_true hEqV)
                rw [vkSsi_bv64_ofNat_toNat hc3_64, vkSsi_bv64_ofNat_toNat hc4_64] at h1
                exact hv.2.2.2.2.1 h1),
             fun hNeV => ⟨_, hc5, _, hc6,
              fun hD0 => hFail (fun hv => by
                have h1 := congrArg BitVec.toNat (of_decide_eq_true hD0)
                rw [vkSsi_bv64_ofNat_toNat hc6_64,
                  show (0 : BitVec 64).toNat = 0 from rfl] at h1
                have := hv.2.2.2.2.2.1; omega),
              fun hDNe0 =>
                ⟨fun hDHi => hFail (fun hv => by
                    have h1 := vkSsi_ult_true hDHi
                    rw [vkSsi_bv64_ofNat_toNat hc6_64,
                      show (65536 : BitVec 64).toNat = 65536 from rfl] at h1
                    have := hv.2.2.2.2.2.2.1; unfold vkSsiMaxCoordNat at this; omega),
                 fun hDLe =>
                  ⟨fun hNBad => hFail (fun hv => by
                      have hok := (vkSsi_decomp_coord_ugt_iff hc5_I).mpr hv.2.2.2.2.2.2.2.1
                      rw [hok] at hNBad; cases hNBad),
                   fun hNOk => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hSlEq : cur.slabId = sBv.toNat :=
    (hNatEq cur.slabId hc1_64 sBv).mp (Classical.byContradiction (of_decide_eq_false hEqS))
  have hBrEq : cur.branchRank = bBv.toNat :=
    (hNatEq cur.branchRank hc2_64 bBv).mp (Classical.byContradiction (of_decide_eq_false hEqB))
  have hVloLt : cur.vLoId < nvBv.toNat := by
    have := hUgeFalse _ _ hLoLt; rwa [vkSsi_bv64_ofNat_toNat hc3_64] at this
  have hVhiLt : cur.vHiId < nvBv.toNat := by
    have := hUgeFalse _ _ hHiLt; rwa [vkSsi_bv64_ofNat_toNat hc4_64] at this
  have hVNe : cur.vLoId ≠ cur.vHiId := fun heq => of_decide_eq_false hNeV (by rw [heq])
  have hVmdPos : 1 ≤ cur.vMidDen := by
    have hne := of_decide_eq_false hDNe0
    cases h : cur.vMidDen with
    | zero => rw [h] at hne; exact absurd rfl hne
    | succ _ => omega
  have hVmdLe : cur.vMidDen ≤ vkSsiMaxCoordNat := by
    have := vkSsi_ugt_false hDLe; rwa [vkSsi_bv64_ofNat_toNat hc6_64] at this
  have hVmnOk : vkSsiCoordOk cur.vMidNum := (vkSsi_decomp_coord_ugt_iff hc5_I).mp hNOk
  apply wp_join_group (ts := []) (P := fun () ml =>
    ml = m ∧ (0 < bBv.toNat → vkSsiRatLt prev.vMidNum prev.vMidDen cur.vMidNum cur.vMidDen))
  · rintro _J ⟨⟩ ml ⟨rfl, hRatOk⟩
    simp only [Blocks.get]
    dsimp only [wp_let, wp_jnz, wp_ret, wp_load, Op.wp, OpCode.wp, lift2, lift1, liftCmp,
      CmpOp.evalBits, vals, Arg.val]
    refine ⟨_, hc7, _, hc8,
      fun hDv0 => hFail (fun hv => hv.2.2.2.2.2.2.2.2.2.1
        ((vkSsi_ofInt_eq_zero_iff hc8_I).mp (of_decide_eq_true hDv0))),
      fun hDvNe =>
        ⟨fun hDuBad => hFail (fun hv => by
            have hok := (vkSsi_decomp_tan_ugt_iff hc7_I).mpr hv.2.2.2.2.2.2.2.2.2.2.1
            rw [hok] at hDuBad; cases hDuBad),
         fun hDuOk =>
          ⟨fun hDvBad => hFail (fun hv => by
              have hok := (vkSsi_decomp_tan_ugt_iff hc8_I).mpr hv.2.2.2.2.2.2.2.2.2.2.2.1
              rw [hok] at hDvBad; cases hDvBad),
           fun hDvOk => ⟨_, hc9, _, hc10, _, hc11, _, hc12, _, hc13, _, hc14,
            fun hB1 => hFail (fun hv => by
              have hok := (vkSsi_decomp_tan_ugt_iff hc9_I).mpr
                ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.1.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
              rw [hok] at hB1; cases hB1),
            fun hOk1 =>
              ⟨fun hB2 => hFail (fun hv => by
                  have hok := (vkSsi_decomp_tan_ugt_iff hc10_I).mpr
                    ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩
                  rw [hok] at hB2; cases hB2),
               fun hOk2 =>
                ⟨fun hB3 => hFail (fun hv => by
                    have hok := (vkSsi_decomp_tan_ugt_iff hc11_I).mpr
                      ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1,
                       hv.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2⟩
                    rw [hok] at hB3; cases hB3),
                 fun hOk3 =>
                  ⟨fun hZ1 => hFail (fun hv => by
                      have h0 := (vkSsi_decomp_or_zero_iff hc9_I hc10_I).mp (of_decide_eq_true hZ1)
                      exact hv.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1.elim
                        (fun h => h h0.1) (fun h => h h0.2)),
                   fun hNz1 =>
                    ⟨fun hB4 => hFail (fun hv => by
                        have hok := (vkSsi_decomp_tan_ugt_iff hc12_I).mpr
                          ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                        rw [hok] at hB4; cases hB4),
                     fun hOk4 =>
                      ⟨fun hB5 => hFail (fun hv => by
                          have hok := (vkSsi_decomp_tan_ugt_iff hc13_I).mpr
                            ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                             hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                          rw [hok] at hB5; cases hB5),
                       fun hOk5 =>
                        ⟨fun hB6 => hFail (fun hv => by
                            have hok := (vkSsi_decomp_tan_ugt_iff hc14_I).mpr
                              ⟨hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                               hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
                            rw [hok] at hB6; cases hB6),
                         fun hOk6 =>
                          ⟨fun hZ2 => hFail (fun hv => by
                              have h0 := (vkSsi_decomp_or_zero_iff hc12_I hc13_I).mp
                                (of_decide_eq_true hZ2)
                              exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.elim
                                (fun h => h h0.1) (fun h => h h0.2)),
                           fun hNz2 => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hDfvNe : cur.dfDv ≠ 0 := fun h0 =>
      of_decide_eq_false hDvNe ((vkSsi_ofInt_eq_zero_iff hc8_I).mpr h0)
    have hTlxOk := (vkSsi_decomp_tan_ugt_iff hc9_I).mp hOk1
    have hTlyOk := (vkSsi_decomp_tan_ugt_iff hc10_I).mp hOk2
    have hCloOk := (vkSsi_decomp_tan_ugt_iff hc11_I).mp hOk3
    have hLoNz : cur.tanLoX ≠ 0 ∨ cur.tanLoY ≠ 0 := by
      by_cases hx0 : cur.tanLoX = 0
      · right; intro hy0
        exact of_decide_eq_false hNz1 ((vkSsi_decomp_or_zero_iff hc9_I hc10_I).mpr ⟨hx0, hy0⟩)
      · exact Or.inl hx0
    have hThxOk := (vkSsi_decomp_tan_ugt_iff hc12_I).mp hOk4
    have hThyOk := (vkSsi_decomp_tan_ugt_iff hc13_I).mp hOk5
    have hChiOk := (vkSsi_decomp_tan_ugt_iff hc14_I).mp hOk6
    have hHiNz : cur.tanHiX ≠ 0 ∨ cur.tanHiY ≠ 0 := by
      by_cases hx0 : cur.tanHiX = 0
      · right; intro hy0
        exact of_decide_eq_false hNz2 ((vkSsi_decomp_or_zero_iff hc12_I hc13_I).mpr ⟨hx0, hy0⟩)
      · exact Or.inl hx0
    have hValid : VkSsiSampleValid cur prev sBv.toNat bBv.toNat nvBv.toNat :=
      ⟨hSlEq, hBrEq, hVloLt, hVhiLt, hVNe, hVmdPos, hVmdLe, hVmnOk, hRatOk,
       hDfvNe, (vkSsi_decomp_tan_ugt_iff hc7_I).mp hDuOk, (vkSsi_decomp_tan_ugt_iff hc8_I).mp hDvOk,
       ⟨hTlxOk.1, hTlxOk.2, hTlyOk.1, hTlyOk.2, hLoNz, hCloOk.1, hCloOk.2⟩,
       ⟨hThxOk.1, hThxOk.2, hThyOk.1, hThyOk.2, hHiNz, hChiOk.1, hChiOk.2⟩⟩
    apply wp_join_group (ts := [i64]) (P := fun (suBv, ()) ml1 =>
      ml1 = ml ∧ suBv = BitVec.ofInt 64 (vkAlgIntSign cur.dfDu))
    · rintro _Jsu ⟨suBv, ⟨⟩⟩ ml1 ⟨rfl, rfl⟩
      simp only [Blocks.get]
      apply wp_join_group (ts := [i64]) (P := fun (svBv, ()) ml2 =>
        ml2 = ml1 ∧ svBv = BitVec.ofInt 64 (vkAlgIntSign cur.dfDv))
      · rintro _Jsv ⟨svBv, ⟨⟩⟩ ml2 ⟨rfl, rfl⟩
        simp only [Blocks.get]
        exact vkSsi_emit_store_arc16 hwsLen hs1Lt hBrEq hc15_64 hlc0 hlc15 hmArr
          (fun m' hm' => hQ 1#64 m' (Or.inl rfl)
            (fun _ => ⟨hValid, vkSsi_sep_eq_to_pred hRm hm'⟩) (fun hc => by cases hc))
      · intro Jsv hJsv
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
        refine ⟨fun hlt => hJsv _ ml1 ⟨rfl, ?_⟩, fun hge => hJsv _ ml1 ⟨rfl, ?_⟩⟩
        · rw [BitVec.slt_iff_toInt_lt, vkSsi_decomp_ofInt_toInt hc8_I,
            show (0 : BitVec 64).toInt = 0 by decide] at hlt
          unfold vkAlgIntSign; simp only [hlt, ↓reduceIte]; decide
        · have hge' := vkSsi_slt_false_le hge
          rw [vkSsi_decomp_ofInt_toInt hc8_I, show (0 : BitVec 64).toInt = 0 by decide] at hge'
          have hpos : 0 < cur.dfDv := by omega
          unfold vkAlgIntSign
          simp only [show ¬ cur.dfDv < 0 by omega, hpos, ↓reduceIte]; decide
    · intro Jsu hJsu
      dsimp only [wp_let, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, lift1, liftCmp,
        CmpOp.evalBits, vals, Arg.val]
      constructor
      · intro hlt
        rw [BitVec.slt_iff_toInt_lt, vkSsi_decomp_ofInt_toInt hc7_I,
          show (0 : BitVec 64).toInt = 0 by decide] at hlt
        exact hJsu _ ml ⟨rfl, by unfold vkAlgIntSign; simp only [hlt, ↓reduceIte]; decide⟩
      · intro hge
        have hge1 := vkSsi_slt_false_le hge
        rw [vkSsi_decomp_ofInt_toInt hc7_I, show (0 : BitVec 64).toInt = 0 by decide] at hge1
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' =>
          ml' = ml ∧ v = BitVec.ofInt 64 (vkAlgIntSign cur.dfDu))
        · rintro _ ⟨v, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
          simp only [Blocks.get, wp_jump, vals, Arg.val]; exact hJsu _ ml' ⟨rfl, rfl⟩
        · intro J2 hJ2
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
          refine ⟨fun hgt => hJ2 _ ml ⟨rfl, ?_⟩, fun hle => hJ2 _ ml ⟨rfl, ?_⟩⟩
          · rw [BitVec.slt_iff_toInt_lt, vkSsi_decomp_ofInt_toInt hc7_I,
              show (0 : BitVec 64).toInt = 0 by decide] at hgt
            unfold vkAlgIntSign
            simp only [show ¬ cur.dfDu < 0 by omega, hgt, ↓reduceIte]; decide
          · have hge2 := vkSsi_slt_false_le hle
            rw [vkSsi_decomp_ofInt_toInt hc7_I, show (0 : BitVec 64).toInt = 0 by decide] at hge2
            have h0 : cur.dfDu = 0 := by omega
            unfold vkAlgIntSign; simp [h0]
  · intro J hJ
    dsimp only [wp_let, wp_jnz, wp_jump, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
      CmpOp.evalBits, vals, Arg.val]
    constructor
    · intro hBPos
      have hbPos : 0 < bBv.toNat := vkSsi_ult_true hBPos
      obtain ⟨hpNok, hpDle⟩ := hPrevOk hbPos
      refine ⟨_, hp5, _, hp6, ?_⟩
      apply wp_call_of_spec; apply hRatLt
      dsimp only [vals, Arg.val, brepVkSsiRatLtI64Spec]; intro hBridge
      have hIff := hBridge
        ⟨(by unfold vkSsiTanOk vkSsiMaxTan; unfold vkSsiCoordOk vkSsiMaxCoord at hpNok
             rw [vkSsi_decomp_ofInt_toInt hp5_I]; omega),
         (by rw [vkSsi_bv64_ofNat_toNat hp6_64]; unfold vkSsiMaxCoordNat at hpDle; omega),
         (by unfold vkSsiTanOk vkSsiMaxTan; unfold vkSsiCoordOk vkSsiMaxCoord at hVmnOk
             rw [vkSsi_decomp_ofInt_toInt hc5_I]; omega),
         (by rw [vkSsi_bv64_ofNat_toNat hc6_64]; unfold vkSsiMaxCoordNat at hVmdLe; omega)⟩
      rw [vkSsi_decomp_ofInt_toInt hp5_I, vkSsi_bv64_ofNat_toNat hp6_64,
        vkSsi_decomp_ofInt_toInt hc5_I, vkSsi_bv64_ofNat_toNat hc6_64] at hIff
      dsimp only [wp_let, wp_jnz, wp_jump, wp_ret, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits,
        vals, Arg.val]
      exact ⟨fun hNe => hFail (fun hv => of_decide_eq_true hNe
          (hIff.mpr (hv.2.2.2.2.2.2.2.2.1 hbPos))),
        fun hEq => hJ () m ⟨rfl, fun _ => hIff.mp (vkSsi_ne_false hEq)⟩⟩
    · intro hB0
      have hb0 : bBv.toNat = 0 := by have := vkSsi_ult_false hB0; simp at this; exact this
      exact hJ () m ⟨rfl, fun h => by omega⟩

private theorem vkSsi_flatMap_arcWords_length (xs : List VkSsiArcModel) :
    (xs.flatMap vkSsiArcWords).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, vkSsiArcWords, ih]; omega

private theorem vkSsi_arcs_join_slots {arcsPtr : BitVec 64} {arcs : List VkSsiArcModel}
    {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64} (hle : arcs.length ≤ cap)
    (hm : (array64 arcsPtr (arcs.flatMap vkSsiArcWords) ⋆
      VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * arcs.length))
        (16 * (cap - arcs.length)) ⋆ F) m) :
    (VkSsiWordSlots arcsPtr (16 * cap) ⋆ F) m := by
  have h1 : (VkSsiWordSlots arcsPtr (16 * arcs.length) ⋆
      VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (8 * (16 * arcs.length)))
        (16 * (cap - arcs.length)) ⋆ F) m := by
    have hm' : (array64 arcsPtr (arcs.flatMap vkSsiArcWords) ⋆
        (VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (8 * (16 * arcs.length)))
          (16 * (cap - arcs.length)) ⋆ F)) m := by
      rw [show 8 * (16 * arcs.length) = 128 * arcs.length by omega]; exact fperm% hm
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp hm'
    exact fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, vkSsi_flatMap_arcWords_length arcs, hA⟩, hB⟩ :
      (VkSsiWordSlots arcsPtr (16 * arcs.length) ⋆ _) m)
  have h2 := vkSsiWordSlots_join_sep h1
  rwa [show 16 * arcs.length + 16 * (cap - arcs.length) = 16 * cap by omega] at h2

private theorem vkSsi_arcs_append_one {arcsPtr : BitVec 64} {arcs : List VkSsiArcModel}
    {a : VkSsiArcModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArcAt (arcsPtr + BitVec.ofNat 64 (128 * arcs.length)) a ⋆
      array64 arcsPtr (arcs.flatMap vkSsiArcWords) ⋆ F) m) :
    (array64 arcsPtr ((arcs ++ [a]).flatMap vkSsiArcWords) ⋆ F) m := by
  rw [List.flatMap_append, List.flatMap_singleton, array64_append,
    vkSsi_flatMap_arcWords_length, show 8 * (16 * arcs.length) = 128 * arcs.length by omega]
  exact fperm% [VkSsiArcAt] hm

private theorem vkSsi_critEventRo_lift {p : BitVec 64} {e : VkSsiCritEventModel}
    {mR m : Mem 64} {F : Mem 64 → Prop} (hm : (Eq mR ⋆ F) m) (h : VkSsiCritEventRoAt p e mR) :
    VkSsiCritEventRoAt p e m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, loadVal_frame hm h.2.2.2.2.1,
   loadVal_frame hm h.2.2.2.2.2.1, loadVal_frame hm h.2.2.2.2.2.2.1,
   loadVal_frame hm h.2.2.2.2.2.2.2⟩

private theorem vkSsi_branchSampleRo_lift {p : BitVec 64} {b : VkSsiBranchSampleModel}
    {mR m : Mem 64} {F : Mem 64 → Prop} (hm : (Eq mR ⋆ F) m)
    (h : VkSsiBranchSampleRoAt p b mR) : VkSsiBranchSampleRoAt p b m := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := h
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    loadVal_frame hm l0, loadVal_frame hm l1, loadVal_frame hm l2, loadVal_frame hm l3,
    loadVal_frame hm l4, loadVal_frame hm l5, loadVal_frame hm l6, loadVal_frame hm l7,
    loadVal_frame hm l8, loadVal_frame hm l9, loadVal_frame hm l10, loadVal_frame hm l11,
    loadVal_frame hm l12, loadVal_frame hm l13, loadVal_frame hm l14, loadVal_frame hm l15⟩

private theorem vkSsi_slab_cnt_take_succ (sls : List VkSsiCritSlabModel) (s : Nat)
    (hs : s < sls.length) :
    (sls.take (s + 1)).foldl (fun acc x => acc + x.branchCnt) 0 =
      (sls.take s).foldl (fun acc x => acc + x.branchCnt) 0 + (sls[s]'hs).branchCnt := by
  rw [List.take_succ_eq_append_getElem hs, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkSsi_decomp_arcs_take_succ (smps : List VkSsiBranchSampleModel) (idx : Nat)
    (hidx : idx < smps.length) :
    vkSsiDecomposeMonotoneArcs (smps.take (idx + 1)) =
      vkSsiDecomposeMonotoneArcs (smps.take idx) ++
        [vkSsiSampleToArc (smps[idx]'hidx)
          (smps[idx]'hidx).slabId ((smps[idx]'hidx).slabId + 1)] := by
  unfold vkSsiDecomposeMonotoneArcs
  rw [List.take_succ_eq_append_getElem hidx, List.map_append, List.map_singleton]

private theorem vkSsi_decomp_rat_lt_bridge {n1 n2 : Int} {d1 d2 : Nat}
    (hn1I : vkSsiInI64 n1) (hd1_64 : d1 < 2 ^ 64) (hn2I : vkSsiInI64 n2) (hd2_64 : d2 < 2 ^ 64)
    (hn1C : vkSsiCoordOk n1) (hd1L : d1 ≤ vkSsiMaxCoordNat)
    (hn2C : vkSsiCoordOk n2) (hd2L : d2 ≤ vkSsiMaxCoordNat)
    (hBridge : (vkSsiTanOk (BitVec.ofInt 64 n1).toInt ∧ (BitVec.ofNat 64 d1).toNat ≤ 1048576 ∧
        vkSsiTanOk (BitVec.ofInt 64 n2).toInt ∧ (BitVec.ofNat 64 d2).toNat ≤ 1048576) →
      ((if (BitVec.ofInt 64 n1 * BitVec.ofNat 64 d2).slt
          (BitVec.ofInt 64 n2 * BitVec.ofNat 64 d1) then 1#64 else 0#64) = 1#64 ↔
        vkSsiRatLt (BitVec.ofInt 64 n1).toInt (BitVec.ofNat 64 d1).toNat
          (BitVec.ofInt 64 n2).toInt (BitVec.ofNat 64 d2).toNat)) :
    (if (BitVec.ofInt 64 n1 * BitVec.ofNat 64 d2).slt
        (BitVec.ofInt 64 n2 * BitVec.ofNat 64 d1) then 1#64 else 0#64) = 1#64 ↔
      vkSsiRatLt n1 d1 n2 d2 := by
  have h1 := hBridge
    ⟨(by unfold vkSsiTanOk vkSsiMaxTan; unfold vkSsiCoordOk vkSsiMaxCoord at hn1C
         rw [vkSsi_decomp_ofInt_toInt hn1I]; omega),
     (by rw [vkSsi_bv64_ofNat_toNat hd1_64]; unfold vkSsiMaxCoordNat at hd1L; omega),
     (by unfold vkSsiTanOk vkSsiMaxTan; unfold vkSsiCoordOk vkSsiMaxCoord at hn2C
         rw [vkSsi_decomp_ofInt_toInt hn2I]; omega),
     (by rw [vkSsi_bv64_ofNat_toNat hd2_64]; unfold vkSsiMaxCoordNat at hd2L; omega)⟩
  rwa [vkSsi_decomp_ofInt_toInt hn1I, vkSsi_bv64_ofNat_toNat hd1_64,
    vkSsi_decomp_ofInt_toInt hn2I, vkSsi_bv64_ofNat_toNat hd2_64] at h1

private theorem vkSsi_decomp_failS {arcsPtr outNPtr : BitVec 64}
    {smps : List VkSsiBranchSampleModel}
    {cap : Nat} {mR : Mem 64} {Q : Post [i64]}
    (hFail3 : ∀ ml, ((VkSsiWordSlots arcsPtr (16 * cap) ⋆ VkSsiWordSlots outNPtr 1) ⋆ Eq mR) ml →
      Q (3#64, ()) ml)
    (hCap : smps.length ≤ cap) (posX : Nat) (mlX : Mem 64) (hpx : posX ≤ smps.length)
    (hmX : (array64 arcsPtr
      ((vkSsiDecomposeMonotoneArcs (smps.take posX)).flatMap vkSsiArcWords) ⋆
      VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * posX)) (16 * (cap - posX)) ⋆
      VkSsiWordSlots outNPtr 1 ⋆ Eq mR) mlX) : Q (3#64, ()) mlX := by
  have hlenX : (vkSsiDecomposeMonotoneArcs (smps.take posX)).length = posX := by
    unfold vkSsiDecomposeMonotoneArcs; rw [List.length_map, List.length_take]
    exact Nat.min_eq_left hpx
  have hmX' : (array64 arcsPtr
      ((vkSsiDecomposeMonotoneArcs (smps.take posX)).flatMap vkSsiArcWords) ⋆
    VkSsiWordSlots (arcsPtr + BitVec.ofNat 64
      (128 * (vkSsiDecomposeMonotoneArcs (smps.take posX)).length))
      (16 * (cap - (vkSsiDecomposeMonotoneArcs (smps.take posX)).length)) ⋆
    (VkSsiWordSlots outNPtr 1 ⋆ Eq mR)) mlX := by rw [hlenX]; exact fperm% hmX
  exact hFail3 mlX (fperm% (vkSsi_arcs_join_slots (by omega) hmX'))

private theorem vkSsi_decomp_pm1_check {z : Int} (hz : vkSsiInI64 z) {Pfail Pok : Prop}
    (hFail : Pfail) (hOk : (z = 1 ∨ z = -1) → Pok) :
    (decide (BitVec.ofInt 64 z ≠ (1 : BitVec 64)) = true →
      (decide (BitVec.ofInt 64 z ≠ -(1 : BitVec 64)) = true → Pfail) ∧
      (decide (BitVec.ofInt 64 z ≠ -(1 : BitVec 64)) = false → Pok)) ∧
    (decide (BitVec.ofInt 64 z ≠ (1 : BitVec 64)) = false → Pok) := by
  refine ⟨fun _ => ⟨fun _ => hFail, fun hEqM1 => hOk (Or.inr ?_)⟩, fun hEq1 => hOk (Or.inl ?_)⟩
  · have hI := congrArg BitVec.toInt (vkSsi_ne_false hEqM1)
    rwa [vkSsi_decomp_ofInt_toInt hz, show (-(1 : BitVec 64)).toInt = -1 by decide] at hI
  · have hI := congrArg BitVec.toInt (vkSsi_ne_false hEq1)
    rwa [vkSsi_decomp_ofInt_toInt hz] at hI

private theorem vkSsi_decomp_addr_ev (evsPtr eBv : BitVec 64) :
    evsPtr + eBv * (32 : BitVec 64) = evsPtr + BitVec.ofNat 64 (32 * eBv.toNat) := by
  have := vkSsi_addr_stride evsPtr eBv 4
  simpa [show 8 * 4 = 32 by decide, show 8 * (4 * eBv.toNat) = 32 * eBv.toNat by omega] using this

private theorem vkSsi_decomp_addr_arc (base idxBv : BitVec 64) (idx : Nat) (h : idxBv.toNat = idx) :
    base + idxBv * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * idx) := by
  have h1 := vkSsi_addr_stride base idxBv 16
  rw [h] at h1
  simpa [show 8 * 16 = 128 by decide, show 8 * (16 * idx) = 128 * idx by omega] using h1

/-- 16b. [Tier 1, EXPORT] `brep_vkssi_decompose_monotone_arcs` validation & arc emission WP. -/
public theorem brep_vkssi_decompose_monotone_arcs_wp (Γ : Env)
    (hRatLt : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hEmit : Γ.Has "brep_vkssi_emit_one_arc" brepVkSsiEmitOneArcSpec) :
    ∀ xs m Q X, brepVkSsiDecomposeMonotoneArcsSpec xs m Q X →
      Func.wp Γ brep_vkssi_decompose_monotone_arcs.body xs m Q X := by
  dsimp only [brep_vkssi_decompose_monotone_arcs]
  rintro ⟨inpPtr, arcsPtr, arcsCapBv, outNPtr, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, brep_vkssi_decompose_monotone_arcs_body]
  rcases hSpec with ⟨hNull, hQ⟩ |
    ⟨hInNe, hArNe, hOnNe, evs, sls, smps, nv, fl, R, hCapLe, hm0, hRoR, hQ⟩
  · rcases hNull with rfl | rfl | rfl <;>
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
    · exact ⟨fun _ => hQ, fun hc => by simp at hc⟩
    · exact ⟨fun _ => hQ, fun _ => ⟨fun _ => hQ, fun hc => by simp at hc⟩⟩
    · exact ⟨fun _ => hQ, fun _ => ⟨fun _ => hQ, fun _ => ⟨fun _ => hQ, fun hc => by simp at hc⟩⟩⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : ((VkSsiWordSlots arcsPtr (16 * arcsCapBv.toNat) ⋆
        VkSsiWordSlots outNPtr 1) ⋆ Eq mR) m := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩
    rcases hRoR mR hRm with ⟨evsPtr, slsPtr, smpPtr,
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
      fun ml hml => hQ 3#64 ml (Or.inr (Or.inl rfl)) (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm hml)
    have hFail5 : Q (5#64, ()) m :=
      hQ 5#64 m (Or.inr (Or.inr (Or.inl rfl))) (fun hc => by cases hc) (fun _ => hm0)
    have hnev64_eq := vkSsi_bv64_ofNat_toNat hnev64; have hnsl64_eq := vkSsi_bv64_ofNat_toNat hnsl64
    have hnsa64_eq := vkSsi_bv64_ofNat_toNat hnsa64; have hnv64_eq := vkSsi_bv64_ofNat_toNat hnv64
    dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
      Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
    refine ⟨fun _ => hFail3 m hmEq, fun _ => ⟨fun _ => hFail3 m hmEq, fun _ =>
      ⟨fun _ => hFail3 m hmEq, fun _ => ⟨_, hl0, fun _ => hFail3 m hmEq, fun hEv =>
        ⟨_, hl2, fun _ => hFail3 m hmEq, fun hSl => ⟨_, hl4, fun _ => hFail3 m hmEq, fun hSm =>
          ⟨_, hl1, _, hl3, _, hl5, _, hl6, fun _ => hFail3 m hmEq, fun hNevLo =>
            ⟨fun _ => hFail3 m hmEq, fun hNevHi => ⟨fun _ => hFail3 m hmEq, fun hNsl =>
              ⟨fun _ => hFail3 m hmEq, fun hNvLo => ⟨fun _ => hFail3 m hmEq, fun hNvHi =>
                ⟨fun _ => hFail3 m hmEq, fun hNsaHi => ⟨fun _ => hFail5, fun hNsaCap =>
                  ⟨_, hl0, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hEvNe : evsPtr ≠ 0#64 := vkSsi_eq_false hEv
    have hSlNe : slsPtr ≠ 0#64 := vkSsi_eq_false hSl
    have hSmNe : smpPtr ≠ 0#64 := vkSsi_eq_false hSm
    have hnevLo : 2 ≤ evs.length := by simpa [hnev64_eq] using vkSsi_ult_false hNevLo
    have hnevHi : evs.length ≤ vkSsiMaxEvents := by
      have h := vkSsi_ugt_false hNevHi; rw [hnev64_eq] at h; exact h
    have hnslEq : sls.length = evs.length - 1 := by
      have htn := congrArg BitVec.toNat (vkSsi_ne_false hNsl)
      rw [hnsl64_eq,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnev64_eq]; change 1 ≤ evs.length; omega),
        hnev64_eq] at htn; exact htn
    have hnvLo : 2 ≤ nv := by simpa [hnv64_eq] using vkSsi_ult_false hNvLo
    have hnvHi : nv ≤ vkSsiMaxVerts := by
      have h := vkSsi_ugt_false hNvHi; rw [hnv64_eq] at h; exact h
    have hnsaHi : smps.length ≤ vkSsiMaxArcs := by
      have h := vkSsi_ugt_false hNsaHi; rw [hnsa64_eq] at h; exact h
    have hnsaCap : smps.length ≤ arcsCapBv.toNat := by
      have h := vkSsi_ugt_false hNsaCap; rw [hnsa64_eq] at h; exact h
    have hRoEv := hEvsRo hEvNe hnevHi; have hRoSl := hSlsRo hSlNe (by omega)
    have hRoSm := hSmpRo hSmNe hnsaHi
    clear l0 l1 l2 l3 l4 l5 l6 l7 hEvsRo hSlsRo hSmpRo hEqL
      hEv hSl hSm hNevLo hNevHi hNsl hNvLo hNvHi hNsaHi hNsaCap
    -- Loop 1: validate strictly increasing events[0..evs.length-1]
    floop_inv
      (inv := fun (eBv, ()) ml =>
        ml = m ∧ eBv.toNat ≤ evs.length ∧
        ∀ (k : Nat) (hk : k < eBv.toNat) (hkl : k < evs.length),
          let ev := evs[k]'hkl
          ev.eventIdx = k ∧ 1 ≤ ev.uDen ∧ ev.uDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk ev.uNum ∧
          (0 < k → let ep := evs.getD (k - 1) default; vkSsiRatLt ep.uNum ep.uDen ev.uNum ev.uDen))
      (μ := fun (eBv, ()) => evs.length - eBv.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => by simp at hk⟩
    rename_i ihE heLe hEvsInv
    constructor
    · intro hELt
      have heLt : eBv.toNat < evs.length := by simpa [hnev64_eq] using vkSsi_ult_true hELt
      have hEvRo := vkSsi_critEventRo_lift (fperm% hmEq) (hRoEv eBv.toNat heLt)
      obtain ⟨he0_64, he1_I, he2_64, _, hld0, hld1, hld2, _⟩ := hEvRo
      have hA0 := vkSsi_decomp_addr_ev evsPtr eBv
      rw [← hA0] at hld0 hld1 hld2
      dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
        Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
      refine ⟨_, hld0, fun _ => hFail3 m hmEq, fun hIdxOk =>
        ⟨_, hld2, fun _ => hFail3 m hmEq, fun hDen0 =>
          ⟨_, hld2, fun _ => hFail3 m hmEq, fun hDenHi =>
            ⟨_, hld1, fun _ => hFail3 m hmEq, fun hNumOk => ?_⟩⟩⟩⟩
      have hIdxEq : (evs[eBv.toNat]'heLt).eventIdx = eBv.toNat := by
        have h := congrArg BitVec.toNat (vkSsi_ne_false hIdxOk)
        rwa [vkSsi_bv64_ofNat_toNat he0_64] at h
      have hDenPos : 1 ≤ (evs[eBv.toNat]'heLt).uDen := by
        have hne := vkSsi_eq_false hDen0
        cases h : (evs[eBv.toNat]'heLt).uDen with
        | zero => rw [h] at hne; exact absurd rfl hne
        | succ _ => omega
      have hDenLe : (evs[eBv.toNat]'heLt).uDen ≤ vkSsiMaxCoordNat := by
        have h := vkSsi_ugt_false hDenHi; rwa [vkSsi_bv64_ofNat_toNat he2_64] at h
      have hNumC : vkSsiCoordOk (evs[eBv.toNat]'heLt).uNum :=
        (vkSsi_decomp_coord_ugt_iff he1_I).mp hNumOk
      apply wp_join_group (ts := []) (P := fun () ml =>
        ml = m ∧ (0 < eBv.toNat → let ep := evs.getD (eBv.toNat - 1) default;
          vkSsiRatLt ep.uNum ep.uDen (evs[eBv.toNat]'heLt).uNum (evs[eBv.toNat]'heLt).uDen))
      · rintro _Je ⟨⟩ ml ⟨rfl, hRatE⟩
        have he1 := vkSsi_bv64_add1_toNat (x := eBv) (by unfold vkSsiMaxEvents at *; omega)
        simp only [Blocks.get]; dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
        refine ihE (eBv + 1#64, ()) ml (by dsimp only; omega) ⟨rfl, by dsimp only; omega, ?_⟩
        intro k hk hkl; dsimp only at hk
        by_cases hke : k = eBv.toNat
        · subst hke; exact ⟨hIdxEq, hDenPos, hDenLe, hNumC, hRatE⟩
        · exact hEvsInv k (by omega) hkl
      · intro Je hJe
        dsimp only [wp_let, wp_jnz, wp_jump, wp_load,
          Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
        constructor
        · intro hEPos
          have hePos : 0 < eBv.toNat := vkSsi_ult_true hEPos
          have heSub := vkSsi_bv64_sub1_toNat hePos
          have hEpPrev := hEvsInv (eBv.toNat - 1) (by omega) (by omega)
          obtain ⟨_, hep1_I, hep2_64, _, _, hlp1, hlp2, _⟩ :=
            vkSsi_critEventRo_lift (fperm% hmEq) (hRoEv (eBv.toNat - 1) (by omega))
          have hPA0 := vkSsi_decomp_addr_ev evsPtr (eBv - 1#64); rw [heSub] at hPA0
          rw [← hPA0] at hlp1 hlp2
          refine ⟨_, hlp1, _, hlp2, _, hld1, _, hld2, ?_⟩
          apply wp_call_of_spec; apply hRatLt
          dsimp only [vals, Arg.val, brepVkSsiRatLtI64Spec]; intro hBridge
          have hIff := vkSsi_decomp_rat_lt_bridge hep1_I hep2_64 he1_I he2_64
            hEpPrev.2.2.2.1 hEpPrev.2.2.1 hNumC hDenLe hBridge
          dsimp only [wp_let, wp_jnz, wp_jump, wp_ret,
            Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
          refine ⟨fun _ => hFail3 m hmEq, fun hOk => hJe () m ⟨rfl, fun _ => ?_⟩⟩
          have hRat := hIff.mp (vkSsi_ne_false hOk)
          have hGetD : evs.getD (eBv.toNat - 1) default = evs[eBv.toNat - 1]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rwa [hGetD]
        · intro hE0
          have he0 : eBv.toNat = 0 := by have := vkSsi_ult_false hE0; simp at this; exact this
          exact hJe () m ⟨rfl, fun h => by omega⟩
    · intro hEGe
      have heEq : eBv.toNat = evs.length := by
        have h := vkSsi_ult_false hEGe; dsimp only [Arg.val] at h; rw [hnev64_eq] at h; omega
      have hEvsValid : ∀ (e : Nat) (he : e < evs.length),
          let ev := evs[e]'he
          ev.eventIdx = e ∧ 1 ≤ ev.uDen ∧ ev.uDen ≤ vkSsiMaxCoordNat ∧ vkSsiCoordOk ev.uNum ∧
          (0 < e → let evPrev := evs.getD (e - 1) default;
            vkSsiRatLt evPrev.uNum evPrev.uDen ev.uNum ev.uDen) :=
        fun e he => hEvsInv e (by omega) he
      dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
      refine ⟨_, hl2, _, hl4, ?_⟩
      clear hl0 hl1 hl2 hl3 hl4 hl5 hl6 hRoEv hEvsInv
      -- Loop 2: iterate critical-free slabs s = 0 .. sls.length - 1
      floop_inv
        (inv := fun (posBv, sBv, ()) ml =>
          posBv.toNat ≤ smps.length ∧ sBv.toNat ≤ sls.length ∧
          posBv.toNat = (sls.take sBv.toNat).foldl (fun acc x => acc + x.branchCnt) 0 ∧
          (∀ (k : Nat) (hk : k < sBv.toNat) (hkl : k < sls.length),
            let sl := sls[k]'hkl
            sl.slabId = k ∧ sl.uLoIdx = k ∧ sl.uHiIdx = k + 1 ∧
            (sl.lcVSgn = 1 ∨ sl.lcVSgn = -1) ∧ (sl.discVSgn = 1 ∨ sl.discVSgn = -1) ∧
            sl.branchFirst = (sls.take k).foldl (fun acc x => acc + x.branchCnt) 0 ∧
            sl.branchFirst + sl.branchCnt ≤ smps.length ∧
            ∀ b, b < sl.branchCnt →
              let idx := sl.branchFirst + b
              let cur := smps.getD idx default
              let prev := if 0 < b then smps.getD (idx - 1) default else cur
              VkSsiSampleValid cur prev k b nv) ∧
          (array64 arcsPtr
            ((vkSsiDecomposeMonotoneArcs (smps.take posBv.toNat)).flatMap vkSsiArcWords) ⋆
           VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * posBv.toNat))
             (16 * (arcsCapBv.toNat - posBv.toNat)) ⋆
           VkSsiWordSlots outNPtr 1 ⋆ Eq mR) ml)
        (μ := fun (_, sBv, ()) => sls.length - sBv.toNat)
      · fjump
        refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ hk _ => by simp at hk, ?_⟩
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
          vkSsiDecomposeMonotoneArcs, List.map_nil, List.flatMap_nil, array64_nil,
          Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        exact fperm% hmEq
      rename_i mlS ihS hposLe hsLe hposEq hSlsInv hmS
      let hFailS := vkSsi_decomp_failS hFail3 hnsaCap
      constructor
      · intro hSLt
        have hsLt : sBv.toNat < sls.length := by simpa [hnsl64_eq] using vkSsi_ult_true hSLt
        have hSlRo := hRoSl sBv.toNat hsLt
        obtain ⟨hsl0_64, hsl1_64, hsl2_64, hsl3_64, hsl4_64, hsl5_I, hsl6_I, _,
          hsl0', hsl1', hsl2', hsl3', hsl4', hsl5', hsl6', _⟩ := hSlRo
        have hEqS : (Eq mR ⋆ _) mlS := fperm% hmS
        have hsl0 := loadVal_frame hEqS hsl0'; have hsl1 := loadVal_frame hEqS hsl1'
        have hsl2 := loadVal_frame hEqS hsl2'; have hsl3 := loadVal_frame hEqS hsl3'
        have hsl4 := loadVal_frame hEqS hsl4'; have hsl5 := loadVal_frame hEqS hsl5'
        have hsl6 := loadVal_frame hEqS hsl6'
        have hSA0 : slsPtr + sBv * (64 : BitVec 64) =
            slsPtr + BitVec.ofNat 64 (64 * sBv.toNat) := by
          have := vkSsi_addr_stride slsPtr sBv 8
          simpa [show 8 * 8 = 64 by decide, show 8 * (8 * sBv.toNat) = 64 * sBv.toNat by omega]
            using this
        rw [show slsPtr + BitVec.ofNat 64 (64 * sBv.toNat) =
            slsPtr + sBv * (64 : BitVec 64) by rw [hSA0]] at hsl0 hsl1 hsl2 hsl3 hsl4 hsl5 hsl6
        dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
          Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
        refine ⟨_, hsl0, fun _ => hFailS _ mlS hposLe hmS, fun hSlIdOk =>
          ⟨_, hsl1, fun _ => hFailS _ mlS hposLe hmS, fun hSlLoOk =>
            ⟨_, hsl2, fun _ => hFailS _ mlS hposLe hmS, fun hSlHiOk =>
              ⟨_, hsl5, _, hsl6, ?_⟩⟩⟩⟩
        have hs1 := vkSsi_bv64_add1_toNat (x := sBv) (by unfold vkSsiMaxEvents at *; omega)
        have hSlIdEq : (sls[sBv.toNat]'hsLt).slabId = sBv.toNat := by
          have h := congrArg BitVec.toNat (vkSsi_ne_false hSlIdOk)
          rwa [vkSsi_bv64_ofNat_toNat hsl0_64] at h
        have hSlLoEq : (sls[sBv.toNat]'hsLt).uLoIdx = sBv.toNat := by
          have h := congrArg BitVec.toNat (vkSsi_ne_false hSlLoOk)
          rwa [vkSsi_bv64_ofNat_toNat hsl1_64] at h
        have hSlHiEq : (sls[sBv.toNat]'hsLt).uHiIdx = sBv.toNat + 1 := by
          have h := congrArg BitVec.toNat (vkSsi_ne_false hSlHiOk)
          rwa [vkSsi_bv64_ofNat_toNat hsl2_64, show (sBv + (1 : BitVec 64)).toNat = sBv.toNat + 1
            from hs1] at h
        apply wp_join_group (ts := []) (P := fun () mlJ =>
          mlJ = mlS ∧ ((sls[sBv.toNat]'hsLt).lcVSgn = 1 ∨ (sls[sBv.toNat]'hsLt).lcVSgn = -1))
        · rintro _Jsgn ⟨⟩ mlJ ⟨rfl, hLcsOk⟩
          apply wp_join_group (ts := []) (P := fun () mlJ2 =>
            mlJ2 = mlJ ∧ ((sls[sBv.toNat]'hsLt).discVSgn = 1 ∨ (sls[sBv.toNat]'hsLt).discVSgn = -1))
          · rintro _Jsgn2 ⟨⟩ mlJ2 ⟨rfl, hDcsOk⟩
            simp only [Blocks.get]
            dsimp only [wp_let, wp_jnz, wp_ret, wp_load,
              Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
            refine ⟨_, hsl4, _, hsl3, fun _ => hFailS _ mlJ2 hposLe hmS, fun hBfOk =>
              ⟨fun _ => hFailS _ mlJ2 hposLe hmS, fun hCntOk => ?_⟩⟩
            have hBfEq : (sls[sBv.toNat]'hsLt).branchFirst = posBv.toNat := by
              have h := congrArg BitVec.toNat (vkSsi_ne_false hBfOk)
              rwa [vkSsi_bv64_ofNat_toNat hsl3_64] at h
            have hCntLe : posBv.toNat + (sls[sBv.toNat]'hsLt).branchCnt ≤ smps.length := by
              have hng := vkSsi_ugt_false hCntOk
              have hsub : (BitVec.ofNat 64 smps.length - posBv).toNat =
                  smps.length - posBv.toNat := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnsa64_eq]; exact hposLe),
                  hnsa64_eq]
              rw [vkSsi_bv64_ofNat_toNat hsl4_64] at hng; omega
            let slCnt := (sls[sBv.toNat]'hsLt).branchCnt
            floop_inv
              (inv := fun (bBv, ()) mlB =>
                bBv.toNat ≤ slCnt ∧
                (∀ k, k < bBv.toNat →
                  let idx := posBv.toNat + k
                  let cur := smps.getD idx default
                  let prev := if 0 < k then smps.getD (idx - 1) default else cur
                  VkSsiSampleValid cur prev sBv.toNat k nv) ∧
                (array64 arcsPtr
                  ((vkSsiDecomposeMonotoneArcs (smps.take (posBv.toNat + bBv.toNat))).flatMap
                    vkSsiArcWords) ⋆
                 VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * (posBv.toNat + bBv.toNat)))
                   (16 * (arcsCapBv.toNat - (posBv.toNat + bBv.toNat))) ⋆
                 VkSsiWordSlots outNPtr 1 ⋆ Eq mR) mlB)
              (μ := fun (bBv, ()) => slCnt - bBv.toNat)
            · fjump
              refine ⟨Nat.zero_le _, fun _ hk => by simp at hk, ?_⟩
              simpa [show (0 : BitVec 64).toNat = 0 from rfl] using hmS
            rename_i mlB ihB hbLe hBInv hmB
            constructor
            · intro hBLt
              have hbLt : bBv.toNat < slCnt := by
                have h := vkSsi_ult_true hBLt; dsimp only [Arg.val] at h
                rwa [vkSsi_bv64_ofNat_toNat hsl4_64] at h
              let idx := posBv.toNat + bBv.toNat
              have hIdxLt : idx < smps.length := by omega
              have hIdxCap : idx < arcsCapBv.toNat := by omega
              have hIdxBv : (posBv + bBv).toNat = idx :=
                vkSsi_bv64_add_toNat (by unfold vkSsiMaxArcs at *; omega)
              dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
              apply wp_join_group (ts := [i64]) (P := fun (prevP, ()) mlP =>
                mlP = mlB ∧ prevP = smpPtr +
                  BitVec.ofNat 64 (128 * if 0 < bBv.toNat then idx - 1 else idx))
              · rintro _Jp ⟨prevP, ⟨⟩⟩ mlP ⟨rfl, rfl⟩
                let pIdx := if 0 < bBv.toNat then idx - 1 else idx
                have hpIdxLt : pIdx < smps.length := by dsimp [pIdx]; split <;> omega
                have hSp : (VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * idx))
                    (16 + 16 * (arcsCapBv.toNat - (idx + 1))) ⋆
                    (array64 arcsPtr
                      ((vkSsiDecomposeMonotoneArcs (smps.take idx)).flatMap vkSsiArcWords) ⋆
                     VkSsiWordSlots outNPtr 1 ⋆ Eq mR)) mlP := by
                  rw [show 16 + 16 * (arcsCapBv.toNat - (idx + 1)) =
                    16 * (arcsCapBv.toNat - idx) by omega]; exact fperm% hmB
                have hSp2 := vkSsiWordSlots_split_sep hSp
                rw [vkSsi_bv64_add_ofNat,
                  show 128 * idx + 8 * 16 = 128 * (idx + 1) by omega] at hSp2
                have hOutAddr := vkSsi_decomp_addr_arc arcsPtr (posBv + bBv) idx hIdxBv
                have hCurAddr := vkSsi_decomp_addr_arc smpPtr (posBv + bBv) idx hIdxBv
                simp only [Blocks.get]; dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
                apply wp_call_of_spec; apply hEmit
                dsimp only [vals, Arg.val, brepVkSsiEmitOneArcSpec]; rw [hOutAddr, hCurAddr]
                refine ⟨smps[idx]'hIdxLt, smps[pIdx]'hpIdxLt,
                  VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * (idx + 1)))
                    (16 * (arcsCapBv.toNat - (idx + 1))) ⋆
                    (array64 arcsPtr
                      ((vkSsiDecomposeMonotoneArcs (smps.take idx)).flatMap vkSsiArcWords) ⋆
                     VkSsiWordSlots outNPtr 1 ⋆ Eq mR),
                  by unfold vkSsiMaxEvents at *; omega, fun hbPos => ?_, fperm% hSp2,
                  fun mR' hmR' =>
                    have hEqR : (Eq mR ⋆
                        (VkSsiWordSlots (arcsPtr + BitVec.ofNat 64 (128 * (idx + 1)))
                          (16 * (arcsCapBv.toNat - (idx + 1))) ⋆
                         array64 arcsPtr
                           ((vkSsiDecomposeMonotoneArcs (smps.take idx)).flatMap vkSsiArcWords) ⋆
                         VkSsiWordSlots outNPtr 1)) mR' := fperm% hmR'
                    ⟨vkSsi_branchSampleRo_lift hEqR (hRoSm idx hIdxLt),
                     vkSsi_branchSampleRo_lift hEqR (hRoSm pIdx hpIdxLt)⟩,
                  fun rc m' hrc hOk hFailE => ?_⟩
                · have hpV := hBInv (bBv.toNat - 1) (by omega)
                  have hPeq : smps.getD (posBv.toNat + (bBv.toNat - 1)) default =
                      smps[pIdx]'hpIdxLt := by
                    dsimp [pIdx]; simp only [hbPos, ↓reduceIte]
                    rw [show posBv.toNat + (bBv.toNat - 1) = idx - 1 by omega,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some]
                  rw [hPeq] at hpV; exact ⟨hpV.2.2.2.2.2.2.2.1, hpV.2.2.2.2.2.2.1⟩
                · dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
                  constructor
                  · intro hrcNe
                    rcases hrc with rfl | rfl
                    · simp at hrcNe
                    · obtain ⟨_, rfl⟩ := hFailE rfl; exact hFailS idx m' (by omega) hmB
                  · intro hrcEq
                    obtain ⟨hSampV, hmArc⟩ := hOk (vkSsi_ne_false hrcEq)
                    have hSlCur : (smps[idx]'hIdxLt).slabId = sBv.toNat := hSampV.1
                    have hLenTake : (vkSsiDecomposeMonotoneArcs (smps.take idx)).length = idx := by
                      unfold vkSsiDecomposeMonotoneArcs
                      rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]
                    have hApp := vkSsi_arcs_append_one
                      (a := vkSsiSampleToArc (smps[idx]'hIdxLt) sBv.toNat (sBv.toNat + 1))
                      (by rw [hLenTake]; exact fperm% hmArc)
                    rw [← hSlCur, ← vkSsi_decomp_arcs_take_succ smps idx hIdxLt] at hApp
                    have hb1 := vkSsi_bv64_add1_toNat (x := bBv)
                      (by unfold vkSsiMaxArcs at *; omega)
                    refine ihB (bBv + 1#64, ()) m' (by dsimp only; omega)
                      ⟨by dsimp only; omega, fun k hk => ?_, by
                        dsimp only; rw [hb1, show posBv.toNat + (bBv.toNat + 1) = idx + 1 by omega]
                        exact fperm% hApp⟩
                    dsimp only at hk
                    by_cases hkb : k = bBv.toNat
                    · subst hkb
                      have hCurD : smps.getD idx default = smps[idx]'hIdxLt := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt,
                          Option.getD_some]
                      have hPrevD : (if 0 < bBv.toNat then smps.getD (idx - 1) default
                          else smps.getD idx default) = smps[pIdx]'hpIdxLt := by
                        dsimp [pIdx]; by_cases hbp : 0 < bBv.toNat
                        · simp only [hbp, ↓reduceIte]
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            Option.getD_some]
                        · simp only [hbp, ↓reduceIte]; exact hCurD
                      rw [hnv64_eq] at hSampV; rw [hPrevD, hCurD]; exact hSampV
                    · exact hBInv k (by omega)
              · intro Jp hJp
                dsimp only [wp, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals, Arg.val]
                constructor
                · intro hBPos
                  have hbPos : 0 < bBv.toNat := vkSsi_ult_true hBPos
                  have hSub := vkSsi_bv64_sub1_toNat (x := posBv + bBv) (by omega)
                  have hA := vkSsi_decomp_addr_arc smpPtr (posBv + bBv - 1#64) (idx - 1)
                    (by rw [hSub, hIdxBv])
                  exact hJp _ mlB ⟨rfl, by simp only [hbPos, ↓reduceIte]; exact hA⟩
                · intro hB0
                  have hb0 : bBv.toNat = 0 := by
                    have := vkSsi_ult_false hB0; simp at this; exact this
                  have hA := vkSsi_decomp_addr_arc smpPtr (posBv + bBv) idx hIdxBv
                  exact hJp _ mlB ⟨rfl, by simp only [hb0, Nat.lt_irrefl, ↓reduceIte]; exact hA⟩
            · intro hBGe
              have hbEq : bBv.toNat = slCnt := by
                have h := vkSsi_ult_false hBGe; dsimp only [Arg.val] at h
                rw [vkSsi_bv64_ofNat_toNat hsl4_64] at h; omega
              have hp1 : (posBv + BitVec.ofNat 64 slCnt).toNat = posBv.toNat + slCnt := by
                rw [vkSsi_bv64_add_toNat
                    (by rw [vkSsi_bv64_ofNat_toNat hsl4_64]; unfold vkSsiMaxArcs at *; omega),
                  vkSsi_bv64_ofNat_toNat hsl4_64]
              dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
              refine ihS (posBv + BitVec.ofNat 64 slCnt, sBv + 1#64, ()) mlB
                (by dsimp only; omega)
                ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, by
                  dsimp only; rw [hp1, ← hbEq]; exact hmB⟩
              · dsimp only
                rw [hp1, hs1, vkSsi_slab_cnt_take_succ sls sBv.toNat hsLt, ← hposEq]
              · intro k hk hkl
                dsimp only at hk
                by_cases hks : k = sBv.toNat
                · subst hks
                  refine ⟨hSlIdEq, hSlLoEq, hSlHiEq, hLcsOk, hDcsOk,
                    hBfEq.trans hposEq, by omega, fun b hb => ?_⟩
                  rw [hBfEq]; exact hBInv b (by omega)
                · exact hSlsInv k (by omega) hkl
          · intro Jsgn2 hJsgn2
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
            exact vkSsi_decomp_pm1_check hsl6_I (hFailS _ mlJ hposLe hmS)
              (fun h => hJsgn2 () mlJ ⟨rfl, h⟩)
        · intro Jsgn hJsgn
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
          exact vkSsi_decomp_pm1_check hsl5_I (hFailS _ mlS hposLe hmS)
            (fun h => hJsgn () mlS ⟨rfl, h⟩)
      · intro hSGe
        have hsEq : sBv.toNat = sls.length := by
          have h := vkSsi_ult_false hSGe; dsimp only [Arg.val] at h; rw [hnsl64_eq] at h; omega
        dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
        constructor
        · intro _; exact hFailS _ mlS hposLe hmS
        · intro hPosEqNsa
          have hPosNsa : posBv.toNat = smps.length := by
            have h := congrArg BitVec.toNat (vkSsi_ne_false hPosEqNsa)
            rwa [hnsa64_eq] at h
          obtain ⟨mN, mRest, huN, hdjN, ⟨wsN, hwsN, hArrN⟩, hRest⟩ :=
            sep_iff.mp (fperm% hmS : (VkSsiWordSlots outNPtr 1 ⋆ _) mlS)
          match wsN, hwsN, hArrN with
          | [w0], _, hArrN =>
            rw [array64_cons, array64_nil, sep_emp] at hArrN
            obtain ⟨okN, hmN⟩ := store_cell64 posBv
              (sep_iff.mpr ⟨mN, mRest, huN, hdjN, hArrN, hRest⟩)
            have hPosBvEq : posBv = BitVec.ofNat 64 smps.length := by
              rw [← hPosNsa]; simp
            rw [hPosNsa, List.take_length] at hmN
            rw [hPosBvEq] at hmN ⊢
            have hTotSum : sls.foldl (fun acc x => acc + x.branchCnt) 0 = smps.length := by
              rw [← hPosNsa, hposEq, hsEq, List.take_length]
            have hValid : VkSsiDecompInValid evs sls smps nv :=
              ⟨hnevLo, hnevHi, hnslEq, hnvLo, hnvHi, hnsaHi, hEvsValid,
               fun s hs => hSlsInv s (by omega) hs, hTotSum⟩
            exact ⟨okN, hQ 1#64 _ (Or.inl rfl)
              (fun _ => ⟨hValid, hnsaCap, vkSsi_sep_eq_to_pred hRm (fperm% hmN)⟩)
              (fun hc => absurd rfl hc)⟩

#assert_std3 brep_vkssi_rat_lt_i64_wp
#assert_std3 brep_vkssi_angle_lt_wp
#assert_std3 brep_vkssi_right_angle_lt_wp
#assert_std3 brep_vkssi_uf_find_wp
#assert_std3 vkSsi_bv64_add_toNat
#assert_std3 vkSsi_addr_stride
#assert_std3 vkSsi_ult_true
#assert_std3 vkSsi_ult_false
#assert_std3 vkSsi_ugt_false
#assert_std3 vkSsi_eq_false
#assert_std3 vkSsi_ne_false
#assert_std3 brep_vkssi_emit_one_arc_wp
#assert_std3 brep_vkssi_decompose_monotone_arcs_wp

end LeanQbe.T.Examples.BRep.Proofs
