/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSsiWp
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
# FrameCalc V2.10 Layer 2 SSI Monotone Chain & Bezier AABB Helper WP Proofs (100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalSsiChainHelpersWp.lean`)

Frame, BitVec, AABB-update, endpoint-incidence, and cubic Bezier control-polygon WP helper proofs
backing `vkce_certify_ssi_monotone_chain_wp` (`VKernelCurvedEvalSsiChainWp.lean`).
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Arithmetic, Framing, & AABB Induction Helpers -/

public structure VkceSsiHold (P : Prop) : Prop where
  val : P

public theorem vkce_ssi_frame_surf {P : Mem 64 → Prop} {m mR : Mem 64} {p : BitVec 64}
    {s : VkabSurfModel} (hSep : (P ⋆ Eq mR) m) (hS : VkceSurfRoAt p s mR) :
    VkceSurfRoAt p s m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hSep
  rcases hS with ⟨hR, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  exact ⟨hR,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7, loadVal_frame hEq l8,
    loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15, loadVal_frame hEq l16⟩

public theorem vkce_ssi_frame_cfg {P : Mem 64 → Prop} {m mR : Mem 64} {p ep bz : BitVec 64}
    {c : VkceSsiCertCfgModel} (hSep : (P ⋆ Eq mR) m) (hC : VkceSsiCertCfgRoAt p c ep bz mR) :
    VkceSsiCertCfgRoAt p c ep bz m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hSep
  rcases hC with ⟨r0, r1, r2, r3, r4, r5, r6, r7, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7, loadVal_frame hEq l8,
    loadVal_frame hEq l9⟩

public theorem vkce_ssi_frame_arr {P : Mem 64 → Prop} {m mR : Mem 64} {p : BitVec 64}
    {pts : List VkceSsiSampleModel} (hSep : (P ⋆ Eq mR) m)
    (hA : VkceSsiSampleRoArrayAt p pts mR) : VkceSsiSampleRoArrayAt p pts m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hSep
  intro k hk
  rcases hA k hk with ⟨r0, r1, r2, r3, r4, r5, r6, r7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem vkce_ssi_int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

private theorem vkce_ssi_mul_bound {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (A - a) * (B - b) + (A + a) * (B + b) = 2 * (A * B + a * b) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]; omega
  have e2 : (A - a) * (B + b) + (A + a) * (B - b) = 2 * (A * B - a * b) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]; omega
  omega

public theorem vkce_ssi_floor_bound {x : Int} {q : Nat}
    (hq1 : 1 ≤ q) (_hqM : q ≤ 256) (hx : vkceInScaledQ q x) :
    -(16385 : Int) ≤ vkceFloorDiv x q ∧ vkceFloorDiv x q ≤ 16385 := by
  unfold vkceInScaledQ vkceCoordBound at hx
  unfold vkceFloorDiv
  by_cases h0 : 0 ≤ x
  · simp only [h0, ↓reduceIte]
    have hNat : x.toNat ≤ 16384 * q := by omega
    have hDiv : x.toNat / q ≤ 16384 := by
      have := Nat.div_le_div_right (c := q) hNat
      rwa [Nat.mul_div_cancel _ (by omega : 0 < q)] at this
    have hCast : Int.ofNat (x.toNat / q) ≤ Int.ofNat 16384 := Int.ofNat_le.mpr hDiv
    have hZ : Int.ofNat 0 ≤ Int.ofNat (x.toNat / q) := Int.ofNat_le.mpr (Nat.zero_le _)
    exact ⟨Int.le_trans (by decide) hZ, Int.le_trans hCast (by decide)⟩
  · simp only [h0, ↓reduceIte]
    have hNat : (-x).toNat ≤ 16384 * q := by omega
    have hSum : (-x).toNat + q - 1 ≤ 16385 * q := by omega
    have hDiv : ((-x).toNat + q - 1) / q ≤ 16385 := by
      have := Nat.div_le_div_right (c := q) hSum
      rwa [Nat.mul_div_cancel _ (by omega : 0 < q)] at this
    have hCast : Int.ofNat (((-x).toNat + q - 1) / q) ≤ Int.ofNat 16385 := Int.ofNat_le.mpr hDiv
    have hZ : Int.ofNat 0 ≤ Int.ofNat (((-x).toNat + q - 1) / q) := Int.ofNat_le.mpr (Nat.zero_le _)
    exact ⟨Int.neg_le_neg hCast, Int.le_trans (Int.neg_nonpos_of_nonneg hZ) (by decide)⟩

public theorem vkce_ssi_ceil_bound {x : Int} {q : Nat}
    (hq1 : 1 ≤ q) (hqM : q ≤ 256) (hx : vkceInScaledQ q x) :
    -(16385 : Int) ≤ vkceCeilDiv x q ∧ vkceCeilDiv x q ≤ 16385 := by
  unfold vkceCeilDiv
  have hneg : vkceInScaledQ q (-x) := by unfold vkceInScaledQ at hx ⊢; omega
  have hb := vkce_ssi_floor_bound hq1 hqM hneg
  omega

public theorem vkce_ssi_in_i64_of_16385 {v : Int}
    (h : -(16385 : Int) ≤ v ∧ v ≤ 16385) : vkceInI64 v := by
  constructor <;> omega

private theorem vkce_ssi_scaled_b_bv {q : Nat} (hqM : q ≤ 256) :
    (16384 : BitVec 64) * BitVec.ofNat 64 q = BitVec.ofNat 64 (16384 * q) ∧
    ((16384 : BitVec 64) * BitVec.ofNat 64 q) * (2 : BitVec 64) =
      BitVec.ofNat 64 (2 * (16384 * q)) := by
  have h1 : (16384 : BitVec 64) * BitVec.ofNat 64 q = BitVec.ofNat 64 (16384 * q) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, vkce_bv64_ofNat_toNat (by omega), vkce_bv64_ofNat_toNat (by omega)]
    change (16384 * q) % 2 ^ 64 = 16384 * q; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h1, ?_⟩
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, vkce_bv64_ofNat_toNat (by omega), vkce_bv64_ofNat_toNat (by omega)]
  change (16384 * q * 2) % 2 ^ 64 = 2 * (16384 * q)
  rw [Nat.mul_comm (16384 * q) 2]; exact Nat.mod_eq_of_lt (by omega)

private theorem vkce_ssi_scaled_shift_ok {x : Int} {q : Nat}
    (hxR : vkceInI64 x) (hqM : q ≤ 256)
    (hF : ¬ ((16384 : BitVec 64).toNat * (q % 2 ^ 64) % 2 ^ 64 * (2 : BitVec 64).toNat % 2 ^ 64 <
      ((BitVec.ofInt 64 x).toNat + (16384 : BitVec 64).toNat * (q % 2 ^ 64)) % 2 ^ 64)) :
    vkceInScaledQ q x := by
  have h16 : (16384 : BitVec 64).toNat = 16384 := rfl
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  rw [h16, h2, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * q * 2 < 2 ^ 64)] at hF
  have hLe : ((BitVec.ofInt 64 x).toNat + 16384 * q) % 2 ^ 64 ≤ 16384 * q * 2 := by omega
  rcases hxR with ⟨hlo, hhi⟩
  have hqI : (q : Int) ≤ 256 := by omega
  have hq16 : (16384 : Int) * (q : Int) ≤ 16384 * 256 :=
    Int.mul_le_mul_of_nonneg_left hqI (by decide)
  by_cases hNeg : x < 0
  · have hMod : x % (2 ^ 64 : Int) = x + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right x (2 ^ 64 : Int)]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hxNat : (BitVec.ofInt 64 x).toNat = (x + (2 ^ 64 : Int)).toNat := by
      rw [BitVec.toNat_ofInt]; exact congrArg Int.toNat hMod
    rw [hxNat] at hLe
    by_cases hWrap : (x + (2 ^ 64 : Int)).toNat + 16384 * q < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hWrap] at hLe; omega
    · have hGe : 2 ^ 64 ≤ (x + (2 ^ 64 : Int)).toNat + 16384 * q := by omega
      have hSub : ((x + (2 ^ 64 : Int)).toNat + 16384 * q) % 2 ^ 64 =
          (x + (2 ^ 64 : Int)).toNat + 16384 * q - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)]
      rw [hSub] at hLe; unfold vkceInScaledQ vkceCoordBound; omega
  · have hMod : x % (2 ^ 64 : Int) = x := Int.emod_eq_of_lt (by omega) (by omega)
    have hxNat : (BitVec.ofInt 64 x).toNat = x.toNat := by
      rw [BitVec.toNat_ofInt]; exact congrArg Int.toNat hMod
    rw [hxNat, Nat.mod_eq_of_lt (by omega)] at hLe
    unfold vkceInScaledQ vkceCoordBound; omega

private theorem vkce_ssi_scaled_shift_fail {x : Int} {q : Nat}
    (_hxR : vkceInI64 x) (hqM : q ≤ 256)
    (hT : (16384 : BitVec 64).toNat * (q % 2 ^ 64) % 2 ^ 64 * (2 : BitVec 64).toNat % 2 ^ 64 <
      ((BitVec.ofInt 64 x).toNat + (16384 : BitVec 64).toNat * (q % 2 ^ 64)) % 2 ^ 64) :
    ¬ vkceInScaledQ q x := by
  intro hIn; unfold vkceInScaledQ vkceCoordBound at hIn
  have hq16 : (16384 : Int) * (q : Int) ≤ 16384 * 256 :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
  have h16 : (16384 : BitVec 64).toNat = 16384 := rfl
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  rw [h16, h2, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * q * 2 < 2 ^ 64)] at hT
  by_cases hNeg : x < 0
  · have hMod : x % (2 ^ 64 : Int) = x + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right x (2 ^ 64 : Int)]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hxNat : (BitVec.ofInt 64 x).toNat = (x + (2 ^ 64 : Int)).toNat := by
      rw [BitVec.toNat_ofInt]; exact congrArg Int.toNat hMod
    rw [hxNat] at hT
    have hGe : 2 ^ 64 ≤ (x + (2 ^ 64 : Int)).toNat + 16384 * q := by omega
    have hSub : ((x + (2 ^ 64 : Int)).toNat + 16384 * q) % 2 ^ 64 =
        (x + (2 ^ 64 : Int)).toNat + 16384 * q - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)]
    rw [hSub] at hT; omega
  · have hMod : x % (2 ^ 64 : Int) = x := Int.emod_eq_of_lt (by omega) (by omega)
    have hxNat : (BitVec.ofInt 64 x).toNat = x.toNat := by
      rw [BitVec.toNat_ofInt]; exact congrArg Int.toNat hMod
    rw [hxNat, Nat.mod_eq_of_lt (by omega)] at hT; omega

private theorem vkce_ssi_rat_eq_bv_iff {x0 x1 : Int} {q0 q1 : Nat}
    (hq0 : q0 ≤ 256) (hq1 : q1 ≤ 256)
    (hx0 : vkceInScaledQ q0 x0) (hx1 : vkceInScaledQ q1 x1) :
    BitVec.ofInt 64 x0 * BitVec.ofNat 64 q1 = BitVec.ofInt 64 x1 * BitVec.ofNat 64 q0 ↔
    x0 * (q1 : Int) = x1 * (q0 : Int) := by
  unfold vkceInScaledQ vkceCoordBound at hx0 hx1
  have hq0I : (q0 : Int) ≤ 256 := by omega
  have hq1I : (q1 : Int) ≤ 256 := by omega
  have hq016 : (16384 : Int) * (q0 : Int) ≤ 16384 * 256 :=
    Int.mul_le_mul_of_nonneg_left hq0I (by decide)
  have hq116 : (16384 : Int) * (q1 : Int) ≤ 16384 * 256 :=
    Int.mul_le_mul_of_nonneg_left hq1I (by decide)
  have hp0 := vkce_ssi_mul_bound (a := x0) (b := (q1 : Int)) (A := 16384 * 256) (B :=
    256) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hp1 := vkce_ssi_mul_bound (a := x1) (b := (q0 : Int)) (A := 16384 * 256) (B :=
    256) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have e0 : BitVec.ofInt 64 x0 * BitVec.ofNat 64 q1 = BitVec.ofInt 64 (x0 * (q1 : Int)) := by
    change BitVec.ofInt 64 x0 * BitVec.ofInt 64 (q1 : Int) = _; rw [vkce_bv64_ofInt_mul]
  have e1 : BitVec.ofInt 64 x1 * BitVec.ofNat 64 q0 = BitVec.ofInt 64 (x1 * (q0 : Int)) := by
    change BitVec.ofInt 64 x1 * BitVec.ofInt 64 (q0 : Int) = _; rw [vkce_bv64_ofInt_mul]
  rw [e0, e1]
  exact vkce_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

public theorem vkce_ssi_step_chord_bv {p0 p1 : VkceSsiSampleModel} {maxStepSq : Nat}
    (hq0 : 1 ≤ p0.q ∧ p0.q ≤ 256) (hq1 : 1 ≤ p1.q ∧ p1.q ≤ 256)
    (hx0 : vkceInScaledQ p0.q p0.xQ) (hy0 : vkceInScaledQ p0.q p0.yQ)
    (hz0 : vkceInScaledQ p0.q p0.zQ)
    (hx1 : vkceInScaledQ p1.q p1.xQ) (hy1 : vkceInScaledQ p1.q p1.yQ)
    (hz1 : vkceInScaledQ p1.q p1.zQ)
    (hMs : maxStepSq ≤ vkceMaxStepSq) :
    let dx := p1.xQ * (p0.q : Int) - p0.xQ * (p1.q : Int)
    let dy := p1.yQ * (p0.q : Int) - p0.yQ * (p1.q : Int)
    let dz := p1.zQ * (p0.q : Int) - p0.zQ * (p1.q : Int)
    let d2 := (dx * dx + dy * dy + dz * dz).toNat
    let qq := p1.q * p0.q
    let lim := maxStepSq * (qq * qq)
    let dxBv := BitVec.ofInt 64 p1.xQ * BitVec.ofNat 64 p0.q -
      BitVec.ofInt 64 p0.xQ * BitVec.ofNat 64 p1.q
    let dyBv := BitVec.ofInt 64 p1.yQ * BitVec.ofNat 64 p0.q -
      BitVec.ofInt 64 p0.yQ * BitVec.ofNat 64 p1.q
    let dzBv := BitVec.ofInt 64 p1.zQ * BitVec.ofNat 64 p0.q -
      BitVec.ofInt 64 p0.zQ * BitVec.ofNat 64 p1.q
    let d2Bv := dxBv * dxBv + dyBv * dyBv + dzBv * dzBv
    let qqBv := BitVec.ofNat 64 p1.q * BitVec.ofNat 64 p0.q
    let limBv := BitVec.ofNat 64 maxStepSq * (qqBv * qqBv)
    d2Bv = BitVec.ofNat 64 d2 ∧ d2 < 2 ^ 64 ∧
    limBv = BitVec.ofNat 64 lim ∧ lim < 2 ^ 64 := by
  unfold vkceInScaledQ vkceCoordBound at hx0 hy0 hz0 hx1 hy1 hz1
  unfold vkceMaxStepSq at hMs
  have hDiff : ∀ a b : Int,
      -(16384 * (p1.q : Int)) ≤ a ∧ a ≤ 16384 * (p1.q : Int) →
      -(16384 * (p0.q : Int)) ≤ b ∧ b ≤ 16384 * (p0.q : Int) →
      -(2 ^ 31 : Int) ≤ a * (p0.q : Int) - b * (p1.q : Int) ∧
      a * (p0.q : Int) - b * (p1.q : Int) ≤ 2 ^ 31 ∧
      BitVec.ofInt 64 a * BitVec.ofNat 64 p0.q - BitVec.ofInt 64 b * BitVec.ofNat 64 p1.q =
        BitVec.ofInt 64 (a * (p0.q : Int) - b * (p1.q : Int)) := by
    intro a b ha hb
    have hq0I : (p0.q : Int) ≤ 256 := by omega
    have hq1I : (p1.q : Int) ≤ 256 := by omega
    have hq016 : (16384 : Int) * (p0.q : Int) ≤ 16384 * 256 :=
      Int.mul_le_mul_of_nonneg_left hq0I (by decide)
    have hq116 : (16384 : Int) * (p1.q : Int) ≤ 16384 * 256 :=
      Int.mul_le_mul_of_nonneg_left hq1I (by decide)
    have hp1 := vkce_ssi_mul_bound (a := a) (b := (p0.q : Int)) (A := 16384 * 256) (B :=
      256) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hp0 := vkce_ssi_mul_bound (a := b) (b := (p1.q : Int)) (A := 16384 * 256) (B :=
      256) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    refine ⟨by omega, by omega, ?_⟩
    change BitVec.ofInt 64 a * BitVec.ofInt 64 (p0.q : Int) -
      BitVec.ofInt 64 b * BitVec.ofInt 64 (p1.q : Int) = _
    rw [vkce_bv64_ofInt_mul, vkce_bv64_ofInt_mul, vkce_bv64_ofInt_sub]
  have hdx := hDiff p1.xQ p0.xQ hx1 hx0
  have hdy := hDiff p1.yQ p0.yQ hy1 hy0
  have hdz := hDiff p1.zQ p0.zQ hz1 hz0
  have hsqx := vkce_ssi_mul_bound ⟨hdx.1, hdx.2.1⟩ ⟨hdx.1, hdx.2.1⟩
  have hsqy := vkce_ssi_mul_bound ⟨hdy.1, hdy.2.1⟩ ⟨hdy.1, hdy.2.1⟩
  have hsqz := vkce_ssi_mul_bound ⟨hdz.1, hdz.2.1⟩ ⟨hdz.1, hdz.2.1⟩
  have hnnx := vkce_ssi_int_sq_nonneg (p1.xQ * (p0.q : Int) - p0.xQ * (p1.q : Int))
  have hnny := vkce_ssi_int_sq_nonneg (p1.yQ * (p0.q : Int) - p0.yQ * (p1.q : Int))
  have hnnz := vkce_ssi_int_sq_nonneg (p1.zQ * (p0.q : Int) - p0.zQ * (p1.q : Int))
  have hqqLe : p1.q * p0.q ≤ 256 * 256 := Nat.mul_le_mul hq1.2 hq0.2
  have hqq2Le : (p1.q * p0.q) * (p1.q * p0.q) ≤ (256 * 256) * (256 * 256) :=
    Nat.mul_le_mul hqqLe hqqLe
  have hLimLt : maxStepSq * ((p1.q * p0.q) * (p1.q * p0.q)) < 2 ^ 64 := by
    have := Nat.mul_le_mul hMs hqq2Le; omega
  have hqqBv : BitVec.ofNat 64 p1.q * BitVec.ofNat 64 p0.q = BitVec.ofNat 64 (p1.q * p0.q) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, vkce_bv64_ofNat_toNat (by omega), vkce_bv64_ofNat_toNat (by omega),
      vkce_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega, ?_, hLimLt⟩
  · rw [hdx.2.2, hdy.2.2, hdz.2.2, vkce_bv64_ofInt_mul, vkce_bv64_ofInt_mul,
      vkce_bv64_ofInt_mul, vkce_bv64_ofInt_add, vkce_bv64_ofInt_add]
    have hEq : ∀ z : Int, 0 ≤ z → BitVec.ofInt 64 z = BitVec.ofNat 64 z.toNat := fun z hz => by
      have : z = (z.toNat : Int) := by omega
      rw [this]; rfl
    exact hEq _ (by omega)
  · rw [hqqBv]
    apply BitVec.eq_of_toNat_eq
    have hq2Lt : p1.q * p0.q * (p1.q * p0.q) < 2 ^ 64 := by omega
    rw [BitVec.toNat_mul, BitVec.toNat_mul,
      vkce_bv64_ofNat_toNat (by omega : maxStepSq < 2 ^ 64),
      vkce_bv64_ofNat_toNat (by omega : p1.q * p0.q < 2 ^ 64),
      vkce_bv64_ofNat_toNat hLimLt,
      Nat.mod_eq_of_lt hq2Lt, Nat.mod_eq_of_lt hLimLt]

public theorem vkce_ssi_aabb_take_succ (pts : List VkceSsiSampleModel) {k : Nat}
    (hk : k < pts.length) :
    let p := pts[k]'hk
    let fx := vkceFloorDiv p.xQ p.q; let fy := vkceFloorDiv p.yQ p.q
    let fz := vkceFloorDiv p.zQ p.q
    let cx := vkceCeilDiv p.xQ p.q; let cy := vkceCeilDiv p.yQ p.q
    let cz := vkceCeilDiv p.zQ p.q
    let (mnX, mnY, mnZ, mxX, mxY, mxZ) := vkceSamplesAabb (pts.take k)
    vkceSamplesAabb (pts.take (k + 1)) =
      if k = 0 then (fx, fy, fz, cx, cy, cz)
      else (if fx < mnX then fx else mnX, if fy < mnY then fy else mnY,
            if fz < mnZ then fz else mnZ, if mxX < cx then cx else mxX,
            if mxY < cy then cy else mxY, if mxZ < cz then cz else mxZ) := by
  have hTake : pts.take (k + 1) = pts.take k ++ [pts[k]'hk] := List.take_succ_eq_append_getElem hk
  rw [hTake]
  cases k with
  | zero => simp [vkceSamplesAabb]
  | succ k' =>
    have hNe : pts.take (k' + 1) ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this; omega
    obtain ⟨p0, rest, hEq⟩ := List.exists_cons_of_ne_nil hNe
    rw [hEq, List.cons_append]
    simp only [vkceSamplesAabb, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.succ_ne_zero, ↓reduceIte]
    rfl

/-! ## 2. Modular FrameCalc Helpers (15a: AABB update, 15b: Output stores) -/

/-- Helper 15a: 6-variable AABB update `if (idx == 0) ... else min/max 6x`. -/
public theorem vkce_ssi_aabb_update_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {idxBv : BitVec 64} {mnX mnY mnZ mxX mxY mxZ fx fy fz cx cy cz : Int}
    {k : Tup Val [i64, i64, i64, i64, i64, i64] → Expr Val Cont [i64]}
    (hMnX : vkceInI64 mnX) (hMnY : vkceInI64 mnY) (hMnZ : vkceInI64 mnZ)
    (hMxX : vkceInI64 mxX) (hMxY : vkceInI64 mxY) (hMxZ : vkceInI64 mxZ)
    (hFx : vkceInI64 fx) (hFy : vkceInI64 fy) (hFz : vkceInI64 fz)
    (hCx : vkceInI64 cx) (hCy : vkceInI64 cy) (hCz : vkceInI64 cz)
    (hk :
      let mnX' := if idxBv.toNat = 0 then fx else if fx < mnX then fx else mnX
      let mnY' := if idxBv.toNat = 0 then fy else if fy < mnY then fy else mnY
      let mnZ' := if idxBv.toNat = 0 then fz else if fz < mnZ then fz else mnZ
      let mxX' := if idxBv.toNat = 0 then cx else if mxX < cx then cx else mxX
      let mxY' := if idxBv.toNat = 0 then cy else if mxY < cy then cy else mxY
      let mxZ' := if idxBv.toNat = 0 then cz else if mxZ < cz then cz else mxZ
      wp Γ Q X (k (BitVec.ofInt 64 mnX', BitVec.ofInt 64 mnY', BitVec.ofInt 64 mnZ',
        BitVec.ofInt 64 mxX', BitVec.ofInt 64 mxY', BitVec.ofInt 64 mxZ', ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
        (fun _ => Blocks.cons k Blocks.nil)
        (fun Jo =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                      args := (Arg.var idxBv, Arg.imm 0, ()) } fun c0 =>
          Expr.jnz (Arg.var c0.1)
            (Expr.jump Jo.1 (Arg.var (BitVec.ofInt 64 fx), Arg.var (BitVec.ofInt 64 fy),
              Arg.var (BitVec.ofInt 64 fz), Arg.var (BitVec.ofInt 64 cx),
              Arg.var (BitVec.ofInt 64 cy), Arg.var (BitVec.ofInt 64 cz), ()))
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun bx0 =>
                Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun by0 =>
                    Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons (fun bz0 =>
                        Expr.group (sig := [[i64]])
                          (fun _ => Blocks.cons (fun bx1 =>
                            Expr.group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun by1 =>
                                Expr.group (sig := [[i64]])
                                  (fun _ => Blocks.cons (fun bz1 =>
                                    Expr.jump Jo.1 (Arg.var bx0.1, Arg.var by0.1, Arg.var bz0.1,
                                      Arg.var bx1.1, Arg.var by1.1, Arg.var bz1.1, ())) Blocks.nil)
                                  (fun J => Expr.let_
                                    { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                      args := (Arg.var (BitVec.ofInt 64 cz),
                                        Arg.var (BitVec.ofInt 64 mxZ), ()) } fun c =>
                                    Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64
                                      cz), ()))
                                      (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxZ),
                                        ())))) Blocks.nil)
                              (fun J => Expr.let_
                                { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                  args := (Arg.var (BitVec.ofInt 64 cy),
                                    Arg.var (BitVec.ofInt 64 mxY), ()) } fun c =>
                                Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 cy),
                                  ()))
                                  (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxY), ())))) Blocks.nil)
                          (fun J => Expr.let_
                            { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                              args := (Arg.var (BitVec.ofInt 64 cx), Arg.var (BitVec.ofInt 64 mxX),
                                ()) } fun c =>
                            Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 cx),
                              ()))
                              (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxX), ())))) Blocks.nil)
                      (fun J => Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 fz), Arg.var (BitVec.ofInt 64 mnZ),
                            ()) } fun c =>
                        Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 fz), ()))
                          (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnZ), ())))) Blocks.nil)
                  (fun J => Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 fy), Arg.var (BitVec.ofInt 64 mnY),
                        ()) } fun c =>
                    Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 fy), ()))
                      (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnY), ())))) Blocks.nil)
              (fun J => Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                  args := (Arg.var (BitVec.ofInt 64 fx), Arg.var (BitVec.ofInt 64 mnX),
                    ()) } fun c =>
                Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 fx), ()))
                  (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnX), ())))))) m := by
  let mnX' := if idxBv.toNat = 0 then fx else if fx < mnX then fx else mnX
  let mnY' := if idxBv.toNat = 0 then fy else if fy < mnY then fy else mnY
  let mnZ' := if idxBv.toNat = 0 then fz else if fz < mnZ then fz else mnZ
  let mxX' := if idxBv.toNat = 0 then cx else if mxX < cx then cx else mxX
  let mxY' := if idxBv.toNat = 0 then cy else if mxY < cy then cy else mxY
  let mxZ' := if idxBv.toNat = 0 then cz else if mxZ < cz then cz else mxZ
  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
    (P := fun (a0, a1, a2, a3, a4, a5, ()) ml => m = ml ∧
      a0 = BitVec.ofInt 64 mnX' ∧ a1 = BitVec.ofInt 64 mnY' ∧ a2 = BitVec.ofInt 64 mnZ' ∧
      a3 = BitVec.ofInt 64 mxX' ∧ a4 = BitVec.ofInt 64 mxY' ∧ a5 = BitVec.ofInt 64 mxZ')
  · rintro _ ⟨_, _, _, _, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact hk
  · intro _Jo _hJo
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h0 : idxBv.toNat = 0 := by
            have := congrArg BitVec.toNat hc; exact this
          exact ⟨rfl, by simp [mnX', h0], by simp [mnY', h0], by simp [mnZ', h0],
            by simp [mxX', h0], by simp [mxY', h0], by simp [mxZ', h0]⟩
      · ftactic =>
          have hNe : idxBv.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
          have hMin : ∀ (a b : Int) (ha : vkceInI64 a) (hb : vkceInI64 b)
              (kf : Tup Val [i64] → Expr Val Cont [i64]),
              wp Γ Q X (kf (BitVec.ofInt 64 (if a < b then a else b), ())) m →
              wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons kf Blocks.nil)
                (fun J => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b),
                      ()) } fun c =>
                  Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 a), ()))
                    (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 b), ())))) m := by
            intro a b ha hb kf hkf
            apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧
              r = BitVec.ofInt 64 (if a < b then a else b))
            · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hkf
            · intro _ _; sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, by rw [ite_eq_left ((vkce_bv64_slt_iff ha hb).mp hc)]⟩
                · ftactic =>
                    have hGe : ¬ a < b := fun h => by
                      rw [(vkce_bv64_slt_iff ha hb).mpr h] at hc; cases hc
                    exact ⟨rfl, by rw [ite_eq_right hGe]⟩
          have hMax : ∀ (a b : Int) (ha : vkceInI64 a) (hb : vkceInI64 b)
              (kf : Tup Val [i64] → Expr Val Cont [i64]),
              wp Γ Q X (kf (BitVec.ofInt 64 (if b < a then a else b), ())) m →
              wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons kf Blocks.nil)
                (fun J => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b),
                      ()) } fun c =>
                  Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 a), ()))
                    (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 b), ())))) m := by
            intro a b ha hb kf hkf
            apply wp_join_group (ts := [i64]) (P := fun (r, ()) ml => m = ml ∧
              r = BitVec.ofInt 64 (if b < a then a else b))
            · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hkf
            · intro _ _; sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, by rw [ite_eq_left ((vkce_bv64_slt_iff hb ha).mp hc)]⟩
                · ftactic =>
                    have hLe : ¬ b < a := fun h => by
                      rw [(vkce_bv64_slt_iff hb ha).mpr h] at hc; cases hc
                    exact ⟨rfl, by rw [ite_eq_right hLe]⟩
          apply hMin fx mnX hFx hMnX; apply hMin fy mnY hFy hMnY; apply hMin fz mnZ hFz hMnZ
          apply hMax cx mxX hCx hMxX; apply hMax cy mxY hCy hMxY; apply hMax cz mxZ hCz hMxZ
          sym =>
            fsteps_nogrp; ftactic =>
              exact ⟨rfl, by simp [mnX', hNe], by simp [mnY', hNe], by simp [mnZ', hNe],
                by simp [mxX', hNe], by simp [mxY', hNe], by simp [mxZ', hNe]⟩

/-- Helper 15b: Store all 8 fields of `BrepVkceSsiCertOut` and return `BREP_OK`. -/
private theorem vkce_ssi_write_out_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR : Mem 64} {pOut : BitVec 64} {mnX mnY mnZ mxX mxY mxZ : Int} {nPts bezEnc : Nat}
    (hMnX : vkceInI64 mnX) (hMnY : vkceInI64 mnY) (hMnZ : vkceInI64 mnZ)
    (hMxX : vkceInI64 mxX) (hMxY : vkceInI64 mxY) (hMxZ : vkceInI64 mxZ)
    (hNP : nPts < 2 ^ 64) (hBE : bezEnc < 2 ^ 64)
    (hSlots : (VkceWord64Slots pOut 8 ⋆ Eq mR) m)
    (hPost : ∀ m', (VkceSsiCertOutAt pOut
      ⟨mnX, mnY, mnZ, mxX, mxY, mxZ, nPts, bezEnc⟩ ⋆ Eq mR) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnX)) (Arg.var pOut) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 8,
         ()) } fun p1 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnY)) (Arg.var p1.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 16,
         ()) } fun p2 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnZ)) (Arg.var p2.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 24,
         ()) } fun p3 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxX)) (Arg.var p3.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 32,
         ()) } fun p4 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxY)) (Arg.var p4.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 40,
         ()) } fun p5 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxZ)) (Arg.var p5.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 48,
         ()) } fun p6 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nPts)) (Arg.var p6.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 56,
         ()) } fun p7 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 bezEnc)) (Arg.var p7.1) <|
       Expr.ret (Arg.imm 1, ())) m := by
  have hUnpSlot : ∀ {q : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {mx : Mem 64},
      (VkceWord64Slots q (n + 1) ⋆ P) mx →
      ∃ w, (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n ⋆ P) mx := by
    intro q n P mx hq
    obtain ⟨ma, mb, hua, hdja, hS, hP⟩ := sep_iff.mp hq
    obtain ⟨m1, m2, hu1, hdj1, ⟨w, hw⟩, hRest⟩ := sep_iff.mp hS
    have h0 : ((cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) ⋆ P) mx :=
      sep_iff.mpr ⟨ma, mb, hua, hdja, sep_iff.mpr ⟨m1, m2, hu1, hdj1, hw, hRest⟩, hP⟩
    exact ⟨w, by fperm h0⟩
  have hAddC : ∀ (a b : BitVec 64), pOut + a + b = pOut + (a + b) := fun a b => BitVec.add_assoc ..
  obtain ⟨w0, h0⟩ := hUnpSlot hSlots
  obtain ⟨w1, h1⟩ := hUnpSlot (fperm% h0 : (VkceWord64Slots (pOut + 8#64) 7 ⋆ _) m)
  rw [hAddC] at h1
  obtain ⟨w2, h2⟩ := hUnpSlot (fperm% h1 : (VkceWord64Slots (pOut + 16#64) 6 ⋆ _) m)
  rw [hAddC] at h2
  obtain ⟨w3, h3⟩ := hUnpSlot (fperm% h2 : (VkceWord64Slots (pOut + 24#64) 5 ⋆ _) m)
  rw [hAddC] at h3
  obtain ⟨w4, h4⟩ := hUnpSlot (fperm% h3 : (VkceWord64Slots (pOut + 32#64) 4 ⋆ _) m)
  rw [hAddC] at h4
  obtain ⟨w5, h5⟩ := hUnpSlot (fperm% h4 : (VkceWord64Slots (pOut + 40#64) 3 ⋆ _) m)
  rw [hAddC] at h5
  obtain ⟨w6, h6⟩ := hUnpSlot (fperm% h5 : (VkceWord64Slots (pOut + 48#64) 2 ⋆ _) m)
  rw [hAddC] at h6
  obtain ⟨w7, h7⟩ := hUnpSlot (fperm% h6 : (VkceWord64Slots (pOut + 56#64) 1 ⋆ _) m)
  have hA : (cell64 pOut w0 ⋆ cell64 (pOut + 8#64) w1 ⋆ cell64 (pOut + 16#64) w2 ⋆
      cell64 (pOut + 24#64) w3 ⋆ cell64 (pOut + 32#64) w4 ⋆ cell64 (pOut + 40#64) w5 ⋆
      cell64 (pOut + 48#64) w6 ⋆ cell64 (pOut + 56#64) w7 ⋆ Eq mR) m := by
    have hEmp : ∀ {P : Mem 64 → Prop} {mx : Mem 64},
        (VkceWord64Slots (pOut + 56#64 + 8#64) 0 ⋆ P) mx → P mx := by
      intro P mx h; unfold VkceWord64Slots at h; fperm h
    exact hEmp (fperm% h7)
  obtain ⟨o0, s0⟩ := store_cell64 (BitVec.ofInt 64 mnX) (fperm% hA : (cell64 pOut _ ⋆ _) m)
  obtain ⟨o1, s1⟩ := store_cell64 (BitVec.ofInt 64 mnY) (fperm% s0 : (cell64 (pOut + 8#64) _ ⋆ _) _)
  obtain ⟨o2, s2⟩ := store_cell64 (BitVec.ofInt 64 mnZ) (fperm% s1 : (cell64 (pOut + 16#64) _ ⋆
    _) _)
  obtain ⟨o3, s3⟩ := store_cell64 (BitVec.ofInt 64 mxX) (fperm% s2 : (cell64 (pOut + 24#64) _ ⋆
    _) _)
  obtain ⟨o4, s4⟩ := store_cell64 (BitVec.ofInt 64 mxY) (fperm% s3 : (cell64 (pOut + 32#64) _ ⋆
    _) _)
  obtain ⟨o5, s5⟩ := store_cell64 (BitVec.ofInt 64 mxZ) (fperm% s4 : (cell64 (pOut + 40#64) _ ⋆
    _) _)
  obtain ⟨o6, s6⟩ := store_cell64 (BitVec.ofNat 64 nPts) (fperm% s5 : (cell64 (pOut + 48#64) _ ⋆
    _) _)
  obtain ⟨o7, s7⟩ := store_cell64 (BitVec.ofNat 64 bezEnc) (fperm% s6 : (cell64 (pOut + 56#64) _ ⋆
    _) _)
  have hAll := (fperm% s7 : ((cell64 pOut (BitVec.ofInt 64 mnX) ⋆
    cell64 (pOut + 8#64) (BitVec.ofInt 64 mnY) ⋆ cell64 (pOut + 16#64) (BitVec.ofInt 64 mnZ) ⋆
    cell64 (pOut + 24#64) (BitVec.ofInt 64 mxX) ⋆ cell64 (pOut + 32#64) (BitVec.ofInt 64 mxY) ⋆
    cell64 (pOut + 40#64) (BitVec.ofInt 64 mxZ) ⋆ cell64 (pOut + 48#64) (BitVec.ofNat 64 nPts) ⋆
    cell64 (pOut + 56#64) (BitVec.ofNat 64 bezEnc)) ⋆ Eq mR) _)
  obtain ⟨ma, mb, hu, hdj, hS, hR⟩ := sep_iff.mp hAll
  have hFin : (VkceSsiCertOutAt pOut ⟨mnX, mnY, mnZ, mxX, mxY, mxZ, nPts, bezEnc⟩ ⋆ Eq mR)
      (ma.union mb) :=
    sep_iff.mpr ⟨ma, mb, rfl, hdj, ⟨hMnX, hMnY, hMnZ, hMxX, hMxY, hMxZ, hNP, hBE, hS⟩, hR⟩
  rw [hu] at hFin
  have hQ8 : Q (1#64, ()) _ := hPost _ hFin
  clear hSlots h0 h1 h2 h3 h4 h5 h6 h7 hA s0 s1 s2 s3 s4 s5 s6 s7 hAll hS hR hFin hPost
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o0
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o1
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o2
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o3
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o4
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o5
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o6
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o7
    fsteps_nogrp

/-! ## 3. Helper 15c: Endpoints Check & Helper 15d: Bezier Loop + Output -/

/-- Helper 15c0: Single pre-loaded endpoint rational equality check `pA[idxA].off * qB !=
pB[idxB].off * pA[idxA].q`. -/
private theorem vkce_ssi_ep_one_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pA pB idxA idxB : BitVec 64} {off : Nat} {xA xB : Int} {qA qB : Nat}
    {cont : Expr Val Cont [i64]}
    (hqA : qA ≤ 256) (hqB : qB ≤ 256)
    (hxA : vkceInScaledQ qA xA) (hxB : vkceInScaledQ qB xB)
    (lxA : loadVal m i64 (if off = 0 then pA + idxA * 64#64 else pA + idxA * 64#64 +
      BitVec.ofNat 64 off) = some (BitVec.ofInt 64 xA))
    (lxB : loadVal m i64 (if off = 0 then pB + idxB * 64#64 else pB + idxB * 64#64 +
      BitVec.ofNat 64 off) = some (BitVec.ofInt 64 xB))
    (lqA : loadVal m i64 (pA + idxA * 64#64 + 24#64) = some (BitVec.ofNat 64 qA))
    (hFail : xA * (qB : Int) ≠ xB * (qA : Int) → Q (6#64, ()) m)
    (hCont : xA * (qB : Int) = xB * (qA : Int) → wp Γ Q X cont m) :
    let loadCoord (base idx : BitVec 64) (k : BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var idx, Arg.imm 64,
        ()) } fun o =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var base, Arg.var o.1,
        ()) } fun p =>
      if off = 0 then Expr.load i64 (Arg.var p.1) k
      else Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1,
        Arg.imm (BitVec.ofNat 64 off), ()) } fun po =>
           Expr.load i64 (Arg.var po.1) k
    wp Γ Q X
      (loadCoord pA idxA fun vxA =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var vxA,
         Arg.var (BitVec.ofNat 64 qB), ()) } fun lhs =>
       loadCoord pB idxB fun vxB =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var idxA, Arg.imm 64,
         ()) } fun od =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pA, Arg.var od.1,
         ()) } fun pd =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pd.1, Arg.imm 24,
         ()) } fun pdq =>
       Expr.load i64 (Arg.var pdq.1) fun vqA =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var vxB, Arg.var vqA,
         ()) } fun rhs =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args := (Arg.var lhs.1,
         Arg.var rhs.1, ()) } fun e =>
       Expr.jnz (Arg.var e.1) (Expr.ret (Arg.imm 6, ())) cont) m := by
  have hFailH : VkceSsiHold _ := ⟨hFail⟩
  have hContH : VkceSsiHold _ := ⟨hCont⟩
  clear hFail hCont
  have hIff := vkce_ssi_rat_eq_bv_iff hqA hqB hxA hxB
  dsimp only
  by_cases h0 : off = 0
  · simp only [h0, ↓reduceIte] at lxA lxB ⊢
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxA
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxB
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lqA
      fsteps_nogrp
      · ftactic => exact hFailH.val fun h => hc (hIff.mpr h)
      · ftactic => exact hContH.val (hIff.mp hc)
  · simp only [h0, ↓reduceIte] at lxA lxB ⊢
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxA
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxB
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lqA
      fsteps_nogrp
      · ftactic => exact hFailH.val fun h => hc (hIff.mpr h)
      · ftactic => exact hContH.val (hIff.mp hc)

/-- Helper 15c: `if (cfg->has_endpoints == 1ULL) { ... }` incidence check
(continuation-parameterized). -/
@[expose] public def vkceSsiEndpointsExpr
    (pPts pCfg : BitVec 64) (nPts : Nat) (cont : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  (Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
    (fun Je =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pCfg, Arg.imm 48,
        ()) } fun peh =>
      Expr.load i64 (Arg.var peh.1) fun hep =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args := (Arg.var hep,
        Arg.imm 1, ()) } fun ce1 =>
      Expr.jnz (Arg.var ce1.1)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pCfg,
          Arg.imm 64, ()) } fun pep =>
         Expr.load i64 (Arg.var pep.1) fun ep =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
           ()) } fun oe0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
           Arg.var oe0.1, ()) } fun pe0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pe0.1,
           Arg.imm 24, ()) } fun pq0 =>
         Expr.load i64 (Arg.var pq0.1) fun q0e =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 64,
           ()) } fun oe1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
           Arg.var oe1.1, ()) } fun pe1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pe1.1,
           Arg.imm 24, ()) } fun pq1 =>
         Expr.load i64 (Arg.var pq1.1) fun q1e =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
           (Arg.var q0e, Arg.imm 0, ()) } fun q0z =>
         Expr.jnz (Arg.var q0z.1) (Expr.ret (Arg.imm 6, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
           (Arg.var q0e, Arg.imm 256, ()) } fun q0h =>
          Expr.jnz (Arg.var q0h.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
            (Arg.var q1e, Arg.imm 0, ()) } fun q1z =>
           Expr.jnz (Arg.var q1z.1) (Expr.ret (Arg.imm 6, ()))
           (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
             (Arg.var q1e, Arg.imm 256, ()) } fun q1h =>
            Expr.jnz (Arg.var q1h.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 16384,
              Arg.var q0e, ()) } fun b0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 16384,
               Arg.var q1e, ()) } fun b1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
               Arg.imm 64, ()) } fun oa0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
               Arg.var oa0.1, ()) } fun pa0 =>
             Expr.load i64 (Arg.var pa0.1) fun e0x =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var e0x,
               Arg.var b0.1, ()) } fun s0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var b0.1,
               Arg.imm 2, ()) } fun t0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
               (Arg.var s0.1, Arg.var t0.1, ()) } fun f0 =>
             Expr.jnz (Arg.var f0.1) (Expr.ret (Arg.imm 6, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
               Arg.imm 64, ()) } fun oa1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                Arg.var oa1.1, ()) } fun pa1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pa1.1,
                Arg.imm 8, ()) } fun pa18 =>
              Expr.load i64 (Arg.var pa18.1) fun e0y =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var e0y,
                Arg.var b0.1, ()) } fun s1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var b0.1,
                Arg.imm 2, ()) } fun t1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                (Arg.var s1.1, Arg.var t1.1, ()) } fun f1 =>
              Expr.jnz (Arg.var f1.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                Arg.imm 64, ()) } fun oa2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                 Arg.var oa2.1, ()) } fun pa2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pa2.1,
                 Arg.imm 16, ()) } fun pa216 =>
               Expr.load i64 (Arg.var pa216.1) fun e0z =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var e0z,
                 Arg.var b0.1, ()) } fun s2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var b0.1,
                 Arg.imm 2, ()) } fun t2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                 (Arg.var s2.1, Arg.var t2.1, ()) } fun f2 =>
               Expr.jnz (Arg.var f2.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1,
                 Arg.imm 64, ()) } fun oa3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                  Arg.var oa3.1, ()) } fun pa3 =>
                Expr.load i64 (Arg.var pa3.1) fun e1x =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var e1x,
                  Arg.var b1.1, ()) } fun s3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var b1.1,
                  Arg.imm 2, ()) } fun t3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                  (Arg.var s3.1, Arg.var t3.1, ()) } fun f3 =>
                Expr.jnz (Arg.var f3.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1,
                  Arg.imm 64, ()) } fun oa4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                   Arg.var oa4.1, ()) } fun pa4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pa4.1,
                   Arg.imm 8, ()) } fun pa48 =>
                 Expr.load i64 (Arg.var pa48.1) fun e1y =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var e1y,
                   Arg.var b1.1, ()) } fun s4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var b1.1,
                   Arg.imm 2, ()) } fun t4 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                   (Arg.var s4.1, Arg.var t4.1, ()) } fun f4 =>
                 Expr.jnz (Arg.var f4.1) (Expr.ret (Arg.imm 6, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1,
                   Arg.imm 64, ()) } fun oa5 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                    Arg.var oa5.1, ()) } fun pa5 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pa5.1,
                    Arg.imm 16, ()) } fun pa516 =>
                  Expr.load i64 (Arg.var pa516.1) fun e1z =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var e1z,
                    Arg.var b1.1, ()) } fun s5 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var b1.1,
                    Arg.imm 2, ()) } fun t5 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                    (Arg.var s5.1, Arg.var t5.1, ()) } fun f5 =>
                  Expr.jnz (Arg.var f5.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                    (Arg.var (BitVec.ofNat 64 nPts), Arg.imm 1, ()) } fun last =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                     Arg.imm 64, ()) } fun o0a =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                     Arg.var o0a.1, ()) } fun p0a =>
                   Expr.load i64 (Arg.var p0a.1) fun px0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var px0,
                     Arg.var q0e, ()) } fun lhs0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                     Arg.imm 64, ()) } fun o0c =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                     Arg.var o0c.1, ()) } fun e0c =>
                   Expr.load i64 (Arg.var e0c.1) fun ex0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                     Arg.imm 64, ()) } fun o0d =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                     Arg.var o0d.1, ()) } fun p0d =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                     (Arg.var p0d.1, Arg.imm 24, ()) } fun p0q =>
                   Expr.load i64 (Arg.var p0q.1) fun qpt0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ex0,
                     Arg.var qpt0, ()) } fun rhs0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                     (Arg.var lhs0.1, Arg.var rhs0.1, ()) } fun eq0 =>
                   Expr.jnz (Arg.var eq0.1) (Expr.ret (Arg.imm 6, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                     Arg.imm 64, ()) } fun o1a =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                      (Arg.var pPts, Arg.var o1a.1, ()) } fun p1a =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                      (Arg.var p1a.1, Arg.imm 8, ()) } fun p1a8 =>
                    Expr.load i64 (Arg.var p1a8.1) fun py0 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var py0,
                      Arg.var q0e, ()) } fun lhs1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                      Arg.imm 64, ()) } fun o1c =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                      Arg.var o1c.1, ()) } fun e1c =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                      (Arg.var e1c.1, Arg.imm 8, ()) } fun e1c8 =>
                    Expr.load i64 (Arg.var e1c8.1) fun ey0 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                      Arg.imm 64, ()) } fun o1d =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                      (Arg.var pPts, Arg.var o1d.1, ()) } fun p1d =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                      (Arg.var p1d.1, Arg.imm 24, ()) } fun p1q =>
                    Expr.load i64 (Arg.var p1q.1) fun qpt0b =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ey0,
                      Arg.var qpt0b, ()) } fun rhs1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                      (Arg.var lhs1.1, Arg.var rhs1.1, ()) } fun eq1 =>
                    Expr.jnz (Arg.var eq1.1) (Expr.ret (Arg.imm 6, ()))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                      Arg.imm 64, ()) } fun o2a =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                       (Arg.var pPts, Arg.var o2a.1, ()) } fun p2a =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                       (Arg.var p2a.1, Arg.imm 16, ()) } fun p2a16 =>
                     Expr.load i64 (Arg.var p2a16.1) fun pz0 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                       (Arg.var pz0, Arg.var q0e, ()) } fun lhs2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                       Arg.imm 64, ()) } fun o2c =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep,
                       Arg.var o2c.1, ()) } fun e2c =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                       (Arg.var e2c.1, Arg.imm 16, ()) } fun e2c16 =>
                     Expr.load i64 (Arg.var e2c16.1) fun ez0 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                       Arg.imm 64, ()) } fun o2d =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                       (Arg.var pPts, Arg.var o2d.1, ()) } fun p2d =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                       (Arg.var p2d.1, Arg.imm 24, ()) } fun p2q =>
                     Expr.load i64 (Arg.var p2q.1) fun qpt0c =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                       (Arg.var ez0, Arg.var qpt0c, ()) } fun rhs2 =>
                     Expr.let_ { sig := [i64, i64],
                                 code := OpCode.cmp .ne i64 .bool rfl,
                                 args := (Arg.var lhs2.1, Arg.var rhs2.1, ()) } fun eq2 =>
                     Expr.jnz (Arg.var eq2.1) (Expr.ret (Arg.imm 6, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                       (Arg.var last.1, Arg.imm 64, ()) } fun o3a =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var pPts, Arg.var o3a.1, ()) } fun p3a =>
                      Expr.load i64 (Arg.var p3a.1) fun pxl =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var pxl, Arg.var q1e, ()) } fun lhs3 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1,
                        Arg.imm 64, ()) } fun o3c =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var ep, Arg.var o3c.1, ()) } fun e3c =>
                      Expr.load i64 (Arg.var e3c.1) fun ex1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var last.1, Arg.imm 64, ()) } fun o3d =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var pPts, Arg.var o3d.1, ()) } fun p3d =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var p3d.1, Arg.imm 24, ()) } fun p3q =>
                      Expr.load i64 (Arg.var p3q.1) fun qptl =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var ex1, Arg.var qptl, ()) } fun rhs3 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                                  args := (Arg.var lhs3.1, Arg.var rhs3.1, ()) } fun eq3 =>
                      Expr.jnz (Arg.var eq3.1) (Expr.ret (Arg.imm 6, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                        (Arg.var last.1, Arg.imm 64, ()) } fun o4a =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var pPts, Arg.var o4a.1, ()) } fun p4a =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var p4a.1, Arg.imm 8, ()) } fun p4a8 =>
                       Expr.load i64 (Arg.var p4a8.1) fun pyl =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                         (Arg.var pyl, Arg.var q1e, ()) } fun lhs4 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                         (Arg.imm 1, Arg.imm 64, ()) } fun o4c =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var ep, Arg.var o4c.1, ()) } fun e4c =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var e4c.1, Arg.imm 8, ()) } fun e4c8 =>
                       Expr.load i64 (Arg.var e4c8.1) fun ey1 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                         (Arg.var last.1, Arg.imm 64, ()) } fun o4d =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var pPts, Arg.var o4d.1, ()) } fun p4d =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var p4d.1, Arg.imm 24, ()) } fun p4q =>
                       Expr.load i64 (Arg.var p4q.1) fun qptlb =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                         (Arg.var ey1, Arg.var qptlb, ()) } fun rhs4 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                                   args := (Arg.var lhs4.1, Arg.var rhs4.1, ()) } fun eq4 =>
                       Expr.jnz (Arg.var eq4.1) (Expr.ret (Arg.imm 6, ()))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                         (Arg.var last.1, Arg.imm 64, ()) } fun o5a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pPts, Arg.var o5a.1, ()) } fun p5a =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var p5a.1, Arg.imm 16, ()) } fun p5a16 =>
                        Expr.load i64 (Arg.var p5a16.1) fun pzl =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var pzl, Arg.var q1e, ()) } fun lhs5 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.imm 1, Arg.imm 64, ()) } fun o5c =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var ep, Arg.var o5c.1, ()) } fun e5c =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var e5c.1, Arg.imm 16, ()) } fun e5c16 =>
                        Expr.load i64 (Arg.var e5c16.1) fun ez1 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var last.1, Arg.imm 64, ()) } fun o5d =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var pPts, Arg.var o5d.1, ()) } fun p5d =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                          (Arg.var p5d.1, Arg.imm 24, ()) } fun p5q =>
                        Expr.load i64 (Arg.var p5q.1) fun qptlc =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var ez1, Arg.var qptlc, ()) } fun rhs5 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                                    args := (Arg.var lhs5.1, Arg.var rhs5.1, ()) } fun eq5 =>
                        Expr.jnz (Arg.var eq5.1) (Expr.ret (Arg.imm 6,
                          ())) (Expr.jump Je.1 ())))))))))))))))))
        (Expr.jump Je.1 ())))

public theorem vkce_ssi_endpoints_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {pPts pCfg epPtr bzPtr : BitVec 64}
    {pts eps : List VkceSsiSampleModel} {cfg : VkceSsiCertCfgModel}
    {cont : Expr Val Cont [i64]}
    (hLen : pts.length = cfg.nPts)
    (hNP2 : 2 ≤ cfg.nPts) (hNPM : cfg.nPts ≤ 4096)
    (hCfgM : VkceSsiCertCfgRoAt pCfg cfg epPtr bzPtr m)
    (hPtsM : VkceSsiSampleRoArrayAt pPts pts m)
    (hEpsM : cfg.hasEndpoints = 1 → 2 ≤ eps.length ∧ VkceSsiSampleRoArrayAt epPtr eps m)
    (hPt0Ok : 1 ≤ pts[0]!.q ∧ pts[0]!.q ≤ 256 ∧
      vkceInScaledQ pts[0]!.q pts[0]!.xQ ∧ vkceInScaledQ pts[0]!.q pts[0]!.yQ ∧
      vkceInScaledQ pts[0]!.q pts[0]!.zQ)
    (hPtLastOk : 1 ≤ pts[pts.length - 1]!.q ∧ pts[pts.length - 1]!.q ≤ 256 ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.xQ ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.yQ ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.zQ)
    (hFail : ¬ (cfg.hasEndpoints = 1 →
      2 ≤ eps.length ∧
      1 ≤ eps[0]!.q ∧ eps[0]!.q ≤ vkceCurveMaxQ ∧
      1 ≤ eps[1]!.q ∧ eps[1]!.q ≤ vkceCurveMaxQ ∧
      vkceInScaledQ eps[0]!.q eps[0]!.xQ ∧ vkceInScaledQ eps[0]!.q eps[0]!.yQ ∧
      vkceInScaledQ eps[0]!.q eps[0]!.zQ ∧
      vkceInScaledQ eps[1]!.q eps[1]!.xQ ∧ vkceInScaledQ eps[1]!.q eps[1]!.yQ ∧
      vkceInScaledQ eps[1]!.q eps[1]!.zQ ∧
      VkceRatPtEq pts[0]! eps[0]! ∧ VkceRatPtEq pts[pts.length - 1]! eps[1]!) → Q (6#64, ()) m)
    (hCont : (cfg.hasEndpoints = 1 →
      2 ≤ eps.length ∧
      1 ≤ eps[0]!.q ∧ eps[0]!.q ≤ vkceCurveMaxQ ∧
      1 ≤ eps[1]!.q ∧ eps[1]!.q ≤ vkceCurveMaxQ ∧
      vkceInScaledQ eps[0]!.q eps[0]!.xQ ∧ vkceInScaledQ eps[0]!.q eps[0]!.yQ ∧
      vkceInScaledQ eps[0]!.q eps[0]!.zQ ∧
      vkceInScaledQ eps[1]!.q eps[1]!.xQ ∧ vkceInScaledQ eps[1]!.q eps[1]!.yQ ∧
      vkceInScaledQ eps[1]!.q eps[1]!.zQ ∧
      VkceRatPtEq pts[0]! eps[0]! ∧ VkceRatPtEq pts[pts.length - 1]! eps[1]!) →
      wp Γ Q X cont m) :
    wp Γ Q X
      (vkceSsiEndpointsExpr pPts pCfg cfg.nPts cont) m := by
  unfold vkceSsiEndpointsExpr
  have hFailH : VkceSsiHold _ := ⟨hFail⟩
  have hContH : VkceSsiHold _ := ⟨hCont⟩
  clear hFail hCont
  rcases hCfgM with ⟨_, _, _, _, _, _, hHasEp64, _, _, _, _, _, _, _, lHasEp, _, lEpPtr, _⟩
  have hPt0At := hPtsM 0 (by omega)
  have hPt0Z : pPts + BitVec.ofNat 64 (64 * 0) = pPts := by simp
  rw [hPt0Z] at hPt0At
  have hPt0Bang : pts[0]! = pts[0]'(by omega) := by simp [show 0 < pts.length by omega]
  have hLastIdx : cfg.nPts - 1 < pts.length := by omega
  have hPtLAt := hPtsM (cfg.nPts - 1) hLastIdx
  have hLastBv : BitVec.ofNat 64 cfg.nPts - 1#64 = BitVec.ofNat 64 (cfg.nPts - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, vkce_bv64_ofNat_toNat (by omega : cfg.nPts < 2 ^ 64),
      vkce_bv64_ofNat_toNat (by omega : cfg.nPts - 1 < 2 ^ 64),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hLastOff : pPts + (BitVec.ofNat 64 cfg.nPts - 1#64) * 64#64 =
      pPts + BitVec.ofNat 64 (64 * (cfg.nPts - 1)) := by
    rw [hLastBv, vkce_bv64_mul_off pPts (BitVec.ofNat 64 (cfg.nPts - 1)) 64,
      vkce_bv64_ofNat_toNat (by omega)]
  rw [← hLastOff] at hPtLAt
  have hPtLBang : pts[pts.length - 1]! = pts[cfg.nPts - 1]'hLastIdx := by
    rw [hLen]; simp [show cfg.nPts - 1 < pts.length by omega]
  rw [hPt0Bang] at hPt0Ok; rw [hPtLBang] at hPtLastOk
  let EpProp : Prop := cfg.hasEndpoints = 1 →
    2 ≤ eps.length ∧
    1 ≤ eps[0]!.q ∧ eps[0]!.q ≤ vkceCurveMaxQ ∧
    1 ≤ eps[1]!.q ∧ eps[1]!.q ≤ vkceCurveMaxQ ∧
    vkceInScaledQ eps[0]!.q eps[0]!.xQ ∧ vkceInScaledQ eps[0]!.q eps[0]!.yQ ∧
    vkceInScaledQ eps[0]!.q eps[0]!.zQ ∧
    vkceInScaledQ eps[1]!.q eps[1]!.xQ ∧ vkceInScaledQ eps[1]!.q eps[1]!.yQ ∧
    vkceInScaledQ eps[1]!.q eps[1]!.zQ ∧
    VkceRatPtEq pts[0]! eps[0]! ∧ VkceRatPtEq pts[pts.length - 1]! eps[1]!
  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ EpProp)
  · rintro _ ⟨⟩ _ ⟨rfl, hEpOk⟩; exact hContH.val hEpOk
  · intro _Je _hJe
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lHasEp
      fsteps_nogrp
      · ftactic =>
          have hEp1 : cfg.hasEndpoints = 1 := by
            have := congrArg BitVec.toNat hc; rw [vkce_bv64_ofNat_toNat hHasEp64] at this;
              exact this
          obtain ⟨hEpLen, hEpArr⟩ := hEpsM hEp1
          have hEp0At := hEpArr 0 (by omega); have hEp1At := hEpArr 1 (by omega)
          have hEp0Z : epPtr + BitVec.ofNat 64 (64 * 0) = epPtr + 0#64 := rfl
          have hEp1Z : epPtr + BitVec.ofNat 64 (64 * 1) = epPtr + 64#64 := rfl
          rw [hEp0Z] at hEp0At; rw [hEp1Z] at hEp1At
          have hPt0Z2 : pPts + 0#64 = pPts := BitVec.add_zero pPts
          rw [← hPt0Z2] at hPt0At
          have hEp0Bang : eps[0]! = eps[0]'(by omega) := by simp [show 0 < eps.length by omega]
          have hEp1Bang : eps[1]! = eps[1]'(by omega) := by simp [show 1 < eps.length by omega]
          rcases hEp0At with ⟨he0xR, he0yR, he0zR, hq064, _, _, _, _, le0x, le0y, le0z, le0q, _, _,
            _, _⟩
          rcases hEp1At with ⟨he1xR, he1yR, he1zR, hq164, _, _, _, _, le1x, le1y, le1z, le1q, _, _,
            _, _⟩
          rcases hPt0At with ⟨_, _, _, _, _, _, _, _, lp0x, lp0y, lp0z, lp0q, _, _, _, _⟩
          rcases hPtLAt with ⟨_, _, _, _, _, _, _, _, lplx, lply, lplz, lplq, _, _, _, _⟩
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lEpPtr
            fsteps_nogrp; ftactic => apply vkce_wp_load64 le0q
            fsteps_nogrp; ftactic => apply vkce_wp_load64 le1q
            fsteps_nogrp
            · ftactic =>
                have h0 : (eps[0]'(by omega)).q = 0 := by
                  have := congrArg BitVec.toNat hc; rwa [vkce_bv64_ofNat_toNat hq064] at this
                exact hFailH.val fun h => by
                  have := (h hEp1).2.1; rw [hEp0Bang] at this; omega
            · ftactic =>
                rw [Nat.mod_eq_of_lt hq064, show (256 : BitVec 64).toNat = 256 from rfl] at hc
                exact hFailH.val fun h => by
                  have := (h hEp1).2.2.1; rw [hEp0Bang] at this; omega
            · ftactic =>
                have h0 : (eps[1]'(by omega)).q = 0 := by
                  have := congrArg BitVec.toNat hc
                  rwa [vkce_bv64_ofNat_toNat hq164] at this
                exact hFailH.val fun h => by
                  have := (h hEp1).2.2.2.1; rw [hEp1Bang] at this; omega
            · ftactic =>
                rw [Nat.mod_eq_of_lt hq164, show (256 : BitVec 64).toNat = 256 from rfl] at hc
                exact hFailH.val fun h => by
                  have := (h hEp1).2.2.2.2.1; rw [hEp1Bang] at this; omega
            · ftactic =>
                rename_i hq0Ne hq0LeB hq1Ne
                have hq0_1 : 1 ≤ (eps[0]'(by omega)).q := by
                  by_cases h0 : (eps[0]'(by omega)).q = 0
                  · exfalso; exact hq0Ne (by rw [h0]; rfl)
                  · omega
                have hq0_M : (eps[0]'(by omega)).q ≤ 256 := by rw [Nat.mod_eq_of_lt hq064,
                  show (256 : BitVec 64).toNat = 256 from rfl] at hq0LeB; omega
                have hq1_1 : 1 ≤ (eps[1]'(by omega)).q := by
                  by_cases h0 : (eps[1]'(by omega)).q = 0
                  · exfalso; exact hq1Ne (by rw [h0]; rfl)
                  · omega
                have hq1_M : (eps[1]'(by omega)).q ≤ 256 := by rw [Nat.mod_eq_of_lt hq164,
                  show (256 : BitVec 64).toNat = 256 from rfl] at hc; omega
                clear hPtsM hEpsM hEpArr hPt0Z hPt0Z2 hLastBv hLastOff hEp0Z hEp1Z
                sym =>
                  fsteps_nogrp; ftactic => apply vkce_wp_load64 le0x
                  fsteps_nogrp
                  · ftactic =>
                      exact hFailH.val fun h => by
                        have := (h hEp1).2.2.2.2.2.1; rw [hEp0Bang] at this
                        exact vkce_ssi_scaled_shift_fail he0xR hq0_M hc this
                  · ftactic => have he0xIn : VkceSsiHold _ :=
                      ⟨vkce_ssi_scaled_shift_ok he0xR hq0_M hc⟩
                    fsteps_nogrp; ftactic => apply vkce_wp_load64 le0y
                    fsteps_nogrp
                    · ftactic =>
                        exact hFailH.val fun h => by
                          have := (h hEp1).2.2.2.2.2.2.1; rw [hEp0Bang] at this
                          exact vkce_ssi_scaled_shift_fail he0yR hq0_M hc this
                    · ftactic => have he0yIn : VkceSsiHold _ :=
                        ⟨vkce_ssi_scaled_shift_ok he0yR hq0_M hc⟩
                      fsteps_nogrp; ftactic => apply vkce_wp_load64 le0z
                      fsteps_nogrp
                      · ftactic =>
                          exact hFailH.val fun h => by
                            have := (h hEp1).2.2.2.2.2.2.2.1; rw [hEp0Bang] at this
                            exact vkce_ssi_scaled_shift_fail he0zR hq0_M hc this
                      · ftactic => have he0zIn : VkceSsiHold _ :=
                          ⟨vkce_ssi_scaled_shift_ok he0zR hq0_M hc⟩
                        fsteps_nogrp; ftactic => apply vkce_wp_load64 le1x
                        fsteps_nogrp
                        · ftactic =>
                            exact hFailH.val fun h => by
                              have := (h hEp1).2.2.2.2.2.2.2.2.1; rw [hEp1Bang] at this
                              exact vkce_ssi_scaled_shift_fail he1xR hq1_M hc this
                        · ftactic => have he1xIn : VkceSsiHold _ :=
                            ⟨vkce_ssi_scaled_shift_ok he1xR hq1_M hc⟩
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 le1y
                          fsteps_nogrp
                          · ftactic =>
                              exact hFailH.val fun h => by
                                have := (h hEp1).2.2.2.2.2.2.2.2.2.1; rw [hEp1Bang] at this
                                exact vkce_ssi_scaled_shift_fail he1yR hq1_M hc this
                          · ftactic => have he1yIn : VkceSsiHold _ :=
                              ⟨vkce_ssi_scaled_shift_ok he1yR hq1_M hc⟩
                            fsteps_nogrp; ftactic => apply vkce_wp_load64 le1z
                            fsteps_nogrp
                            · ftactic =>
                                exact hFailH.val fun h => by
                                  have := (h hEp1).2.2.2.2.2.2.2.2.2.2.1; rw [hEp1Bang] at this
                                  exact vkce_ssi_scaled_shift_fail he1zR hq1_M hc this
                            · ftactic =>
                                have he1zIn : VkceSsiHold _ :=
                                  ⟨vkce_ssi_scaled_shift_ok he1zR hq1_M hc⟩
                                have h0mul : pPts + 0#64 * 64#64 = pPts + 0#64 := by simp
                                have he0mul : epPtr + 0#64 * 64#64 = epPtr + 0#64 := by simp
                                have he1mul : epPtr + 1#64 * 64#64 = epPtr + 64#64 := by simp
                                rw [← h0mul] at lp0x lp0y lp0z lp0q
                                rw [← he0mul] at le0x le0y le0z
                                rw [← he1mul] at le1x le1y le1z
                              fsteps_nogrp; ftactic =>
                                apply vkce_ssi_ep_one_check_wp (off := 0)
                                  hPt0Ok.2.1 hq0_M hPt0Ok.2.2.1 he0xIn.val lp0x le0x lp0q
                                  (fun hNe => hFailH.val fun h => by
                                    have hE := (h hEp1).2.2.2.2.2.2.2.2.2.2.2.1.1
                                    rw [hPt0Bang, hEp0Bang] at hE; exact hNe hE)
                                intro hE0x
                                apply vkce_ssi_ep_one_check_wp (off := 8)
                                  hPt0Ok.2.1 hq0_M hPt0Ok.2.2.2.1 he0yIn.val lp0y le0y lp0q
                                  (fun hNe => hFailH.val fun h => by
                                    have hE := (h hEp1).2.2.2.2.2.2.2.2.2.2.2.1.2.1
                                    rw [hPt0Bang, hEp0Bang] at hE; exact hNe hE)
                                intro hE0y
                                apply vkce_ssi_ep_one_check_wp (off := 16)
                                  hPt0Ok.2.1 hq0_M hPt0Ok.2.2.2.2 he0zIn.val lp0z le0z lp0q
                                  (fun hNe => hFailH.val fun h => by
                                    have hE := (h hEp1).2.2.2.2.2.2.2.2.2.2.2.1.2.2
                                    rw [hPt0Bang, hEp0Bang] at hE; exact hNe hE)
                                intro hE0z
                                apply vkce_ssi_ep_one_check_wp (off := 0)
                                  hPtLastOk.2.1 hq1_M hPtLastOk.2.2.1 he1xIn.val lplx le1x lplq
                                  (fun hNe => hFailH.val fun h => by
                                    have hE := (h hEp1).2.2.2.2.2.2.2.2.2.2.2.2.1
                                    rw [hPtLBang, hEp1Bang] at hE; exact hNe hE)
                                intro hE1x
                                apply vkce_ssi_ep_one_check_wp (off := 8)
                                  hPtLastOk.2.1 hq1_M hPtLastOk.2.2.2.1 he1yIn.val lply le1y lplq
                                  (fun hNe => hFailH.val fun h => by
                                    have hE := (h hEp1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    rw [hPtLBang, hEp1Bang] at hE; exact hNe hE)
                                intro hE1y
                                apply vkce_ssi_ep_one_check_wp (off := 16)
                                  hPtLastOk.2.1 hq1_M hPtLastOk.2.2.2.2 he1zIn.val lplz le1z lplq
                                  (fun hNe => hFailH.val fun h => by
                                    have hE := (h hEp1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                    rw [hPtLBang, hEp1Bang] at hE; exact hNe hE)
                                intro hE1z
                                sym =>
                                  fsteps_nogrp; ftactic =>
                                    refine ⟨rfl, fun _ => ?_⟩
                                    rw [hEp0Bang, hEp1Bang, hPt0Bang, hPtLBang]
                                    exact ⟨hEpLen, hq0_1, hq0_M, hq1_1, hq1_M,
                                      he0xIn.val, he0yIn.val, he0zIn.val, he1xIn.val, he1yIn.val,
                                        he1zIn.val,
                                      ⟨hE0x, hE0y, hE0z⟩, ⟨hE1x, hE1y, hE1z⟩⟩
      · ftactic =>
          have hEpNe1 : cfg.hasEndpoints ≠ 1 := fun h1 => hc (by rw [h1]; rfl)
          exact ⟨rfl, fun h1 => absurd h1 hEpNe1⟩

/-- Helper 15d0a: Single rational coordinate equality check `pA[i].off * pB[j].q != pB[j].off *
pA[i].q`. -/
private theorem vkce_ssi_rat_eq_one_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pA pB idxA idxB : BitVec 64} {off : Nat} {xA xB : Int} {qA qB : Nat}
    {cont : Expr Val Cont [i64]}
    (hqA : qA ≤ 256) (hqB : qB ≤ 256)
    (hxA : vkceInScaledQ qA xA) (hxB : vkceInScaledQ qB xB)
    (lxA : loadVal m i64 (if off = 0 then pA + idxA * 64#64 else pA + idxA * 64#64 +
      BitVec.ofNat 64 off) = some (BitVec.ofInt 64 xA))
    (lqB : loadVal m i64 (pB + idxB * 64#64 + 24#64) = some (BitVec.ofNat 64 qB))
    (lxB : loadVal m i64 (if off = 0 then pB + idxB * 64#64 else pB + idxB * 64#64 +
      BitVec.ofNat 64 off) = some (BitVec.ofInt 64 xB))
    (lqA : loadVal m i64 (pA + idxA * 64#64 + 24#64) = some (BitVec.ofNat 64 qA))
    (hFail : xA * (qB : Int) ≠ xB * (qA : Int) → Q (6#64, ()) m)
    (hCont : xA * (qB : Int) = xB * (qA : Int) → wp Γ Q X cont m) :
    let loadCoord (base idx : BitVec 64) (k : BitVec 64 →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var idx, Arg.imm 64,
        ()) } fun o =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var base, Arg.var o.1,
        ()) } fun p =>
      if off = 0 then Expr.load i64 (Arg.var p.1) k
      else Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.1,
        Arg.imm (BitVec.ofNat 64 off), ()) } fun po =>
           Expr.load i64 (Arg.var po.1) k
    wp Γ Q X
      (loadCoord pA idxA fun vxA =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var idxB, Arg.imm 64,
         ()) } fun ob =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pB, Arg.var ob.1,
         ()) } fun pb =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pb.1, Arg.imm 24,
         ()) } fun pbq =>
       Expr.load i64 (Arg.var pbq.1) fun vqB =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var vxA, Arg.var vqB,
         ()) } fun lhs =>
       loadCoord pB idxB fun vxB =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var idxA, Arg.imm 64,
         ()) } fun od =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pA, Arg.var od.1,
         ()) } fun pd =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pd.1, Arg.imm 24,
         ()) } fun pdq =>
       Expr.load i64 (Arg.var pdq.1) fun vqA =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var vxB, Arg.var vqA,
         ()) } fun rhs =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args := (Arg.var lhs.1,
         Arg.var rhs.1, ()) } fun e =>
       Expr.jnz (Arg.var e.1) (Expr.ret (Arg.imm 6, ())) cont) m := by
  have hFailH : VkceSsiHold _ := ⟨hFail⟩
  have hContH : VkceSsiHold _ := ⟨hCont⟩
  clear hFail hCont
  have hIff := vkce_ssi_rat_eq_bv_iff hqA hqB hxA hxB
  dsimp only
  by_cases h0 : off = 0
  · simp only [h0, ↓reduceIte] at lxA lxB ⊢
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxA
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lqB
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxB
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lqA
      fsteps_nogrp
      · ftactic => exact hFailH.val fun h => hc (hIff.mpr h)
      · ftactic => exact hContH.val (hIff.mp hc)
  · simp only [h0, ↓reduceIte] at lxA lxB ⊢
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxA
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lqB
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lxB
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lqA
      fsteps_nogrp
      · ftactic => exact hFailH.val fun h => hc (hIff.mpr h)
      · ftactic => exact hContH.val (hIff.mp hc)

/-- Helper 15d0: Post-loop Bezier endpoint rational equality + 6-bound AABB containment checks. -/
private theorem vkce_ssi_bezier_post_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {pPts bzPtr : BitVec 64}
    {pts bz : List VkceSsiSampleModel} {nPts : Nat}
    {mnX mnY mnZ mxX mxY mxZ bmX bmY bmZ bxX bxY bxZ : Int}
    {Jb : Cont [i64, i64, i64, i64, i64, i64, i64]}
    (hLen : pts.length = nPts) (hNP2 : 2 ≤ nPts) (hNPM : nPts ≤ 4096) (hBzLen : 4 ≤ bz.length)
    (hPtsM : VkceSsiSampleRoArrayAt pPts pts m) (hBzM : VkceSsiSampleRoArrayAt bzPtr bz m)
    (hPt0Ok : 1 ≤ (pts[0]'(by omega)).q ∧ (pts[0]'(by omega)).q ≤ 256 ∧
      vkceInScaledQ (pts[0]'(by omega)).q (pts[0]'(by omega)).xQ ∧
      vkceInScaledQ (pts[0]'(by omega)).q (pts[0]'(by omega)).yQ ∧
      vkceInScaledQ (pts[0]'(by omega)).q (pts[0]'(by omega)).zQ)
    (hPtLastOk : 1 ≤ (pts[nPts - 1]'(by omega)).q ∧ (pts[nPts - 1]'(by omega)).q ≤ 256 ∧
      vkceInScaledQ (pts[nPts - 1]'(by omega)).q (pts[nPts - 1]'(by omega)).xQ ∧
      vkceInScaledQ (pts[nPts - 1]'(by omega)).q (pts[nPts - 1]'(by omega)).yQ ∧
      vkceInScaledQ (pts[nPts - 1]'(by omega)).q (pts[nPts - 1]'(by omega)).zQ)
    (hBz0Ok : 1 ≤ (bz[0]'(by omega)).q ∧ (bz[0]'(by omega)).q ≤ 256 ∧
      vkceInScaledQ (bz[0]'(by omega)).q (bz[0]'(by omega)).xQ ∧
      vkceInScaledQ (bz[0]'(by omega)).q (bz[0]'(by omega)).yQ ∧
      vkceInScaledQ (bz[0]'(by omega)).q (bz[0]'(by omega)).zQ)
    (hBz3Ok : 1 ≤ (bz[3]'(by omega)).q ∧ (bz[3]'(by omega)).q ≤ 256 ∧
      vkceInScaledQ (bz[3]'(by omega)).q (bz[3]'(by omega)).xQ ∧
      vkceInScaledQ (bz[3]'(by omega)).q (bz[3]'(by omega)).yQ ∧
      vkceInScaledQ (bz[3]'(by omega)).q (bz[3]'(by omega)).zQ)
    (hMnXR : vkceInI64 mnX) (hMnYR : vkceInI64 mnY) (hMnZR : vkceInI64 mnZ)
    (hMxXR : vkceInI64 mxX) (hMxYR : vkceInI64 mxY) (hMxZR : vkceInI64 mxZ)
    (hBmXR : vkceInI64 bmX) (hBmYR : vkceInI64 bmY) (hBmZR : vkceInI64 bmZ)
    (hBxXR : vkceInI64 bxX) (hBxYR : vkceInI64 bxY) (hBxZR : vkceInI64 bxZ)
    (hFail : ¬ (VkceRatPtEq (pts[0]'(by omega)) (bz[0]'(by omega)) ∧
      VkceRatPtEq (pts[nPts - 1]'(by omega)) (bz[3]'(by omega)) ∧
      bmX ≤ mnX ∧ mxX ≤ bxX ∧ bmY ≤ mnY ∧ mxY ≤ bxY ∧ bmZ ≤ mnZ ∧ mxZ ≤ bxZ) → Q (6#64, ()) m)
    (hOk : (VkceRatPtEq (pts[0]'(by omega)) (bz[0]'(by omega)) ∧
      VkceRatPtEq (pts[nPts - 1]'(by omega)) (bz[3]'(by omega)) ∧
      bmX ≤ mnX ∧ mxX ≤ bxX ∧ bmY ≤ mnY ∧ mxY ≤ bxY ∧ bmZ ≤ mnZ ∧ mxZ ≤ bxZ) →
      Jb (BitVec.ofInt 64 bmX, BitVec.ofInt 64 bmY, BitVec.ofInt 64 bmZ,
          BitVec.ofInt 64 bxX, BitVec.ofInt 64 bxY, BitVec.ofInt 64 bxZ, 1#64, ()) m) :
    let nPtsB := BitVec.ofNat 64 nPts
    let mnXB := BitVec.ofInt 64 mnX; let mnYB := BitVec.ofInt 64 mnY;
      let mnZB := BitVec.ofInt 64 mnZ
    let mxXB := BitVec.ofInt 64 mxX; let mxYB := BitVec.ofInt 64 mxY;
      let mxZB := BitVec.ofInt 64 mxZ
    let bmnX := BitVec.ofInt 64 bmX; let bmnY := BitVec.ofInt 64 bmY;
      let bmnZ := BitVec.ofInt 64 bmZ
    let bmxX := BitVec.ofInt 64 bxX; let bmxY := BitVec.ofInt 64 bxY;
      let bmxZ := BitVec.ofInt 64 bxZ
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var nPtsB, Arg.imm 1,
        ()) } fun last =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
         ()) } fun o0a =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o0a.1,
         ()) } fun p0a =>
       Expr.load i64 (Arg.var p0a.1) fun px0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
         ()) } fun o0b =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr, Arg.var o0b.1,
         ()) } fun b0b =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b0b.1, Arg.imm 24,
         ()) } fun b0q =>
       Expr.load i64 (Arg.var b0q.1) fun qbz0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var px0, Arg.var qbz0,
         ()) } fun lhs0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
         ()) } fun o0c =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr, Arg.var o0c.1,
         ()) } fun b0c =>
       Expr.load i64 (Arg.var b0c.1) fun bx0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
         ()) } fun o0d =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o0d.1,
         ()) } fun p0d =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p0d.1, Arg.imm 24,
         ()) } fun p0q =>
       Expr.load i64 (Arg.var p0q.1) fun qpt0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bx0, Arg.var qpt0,
         ()) } fun rhs0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args := (Arg.var lhs0.1,
         Arg.var rhs0.1, ()) } fun e0 =>
       Expr.jnz (Arg.var e0.1) (Expr.ret (Arg.imm 6, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
         ()) } fun o1a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o1a.1,
          ()) } fun p1a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p1a.1, Arg.imm 8,
          ()) } fun p1a8 =>
        Expr.load i64 (Arg.var p1a8.1) fun py0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
          ()) } fun o1b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
          Arg.var o1b.1, ()) } fun b1b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b1b.1, Arg.imm 24,
          ()) } fun b1q =>
        Expr.load i64 (Arg.var b1q.1) fun qbz0b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var py0, Arg.var qbz0b,
          ()) } fun lhs1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
          ()) } fun o1c =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
          Arg.var o1c.1, ()) } fun b1c =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b1c.1, Arg.imm 8,
          ()) } fun b1c8 =>
        Expr.load i64 (Arg.var b1c8.1) fun by0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
          ()) } fun o1d =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o1d.1,
          ()) } fun p1d =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p1d.1, Arg.imm 24,
          ()) } fun p1q =>
        Expr.load i64 (Arg.var p1q.1) fun qpt0b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var by0, Arg.var qpt0b,
          ()) } fun rhs1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
          (Arg.var lhs1.1, Arg.var rhs1.1, ()) } fun e1 =>
        Expr.jnz (Arg.var e1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
          ()) } fun o2a =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
           Arg.var o2a.1, ()) } fun p2a =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p2a.1, Arg.imm 16,
           ()) } fun p2a16 =>
         Expr.load i64 (Arg.var p2a16.1) fun pz0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
           ()) } fun o2b =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
           Arg.var o2b.1, ()) } fun b2b =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b2b.1, Arg.imm 24,
           ()) } fun b2q =>
         Expr.load i64 (Arg.var b2q.1) fun qbz0c =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pz0, Arg.var qbz0c,
           ()) } fun lhs2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
           ()) } fun o2c =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
           Arg.var o2c.1, ()) } fun b2c =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b2c.1, Arg.imm 16,
           ()) } fun b2c16 =>
         Expr.load i64 (Arg.var b2c16.1) fun bz0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 64,
           ()) } fun o2d =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
           Arg.var o2d.1, ()) } fun p2d =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p2d.1, Arg.imm 24,
           ()) } fun p2q =>
         Expr.load i64 (Arg.var p2q.1) fun qpt0c =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bz0, Arg.var qpt0c,
           ()) } fun rhs2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
           (Arg.var lhs2.1, Arg.var rhs2.1, ()) } fun e2 =>
         Expr.jnz (Arg.var e2.1) (Expr.ret (Arg.imm 6, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
           Arg.imm 64, ()) } fun o3a =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
            Arg.var o3a.1, ()) } fun p3a =>
          Expr.load i64 (Arg.var p3a.1) fun pxl =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 64,
            ()) } fun o3b =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
            Arg.var o3b.1, ()) } fun b3b =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b3b.1, Arg.imm 24,
            ()) } fun b3q =>
          Expr.load i64 (Arg.var b3q.1) fun qbz3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pxl, Arg.var qbz3,
            ()) } fun lhs3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 64,
            ()) } fun o3c =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
            Arg.var o3c.1, ()) } fun b3c =>
          Expr.load i64 (Arg.var b3c.1) fun bx3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
            Arg.imm 64, ()) } fun o3d =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
            Arg.var o3d.1, ()) } fun p3d =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p3d.1, Arg.imm 24,
            ()) } fun p3q =>
          Expr.load i64 (Arg.var p3q.1) fun qptl =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bx3, Arg.var qptl,
            ()) } fun rhs3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
            (Arg.var lhs3.1, Arg.var rhs3.1, ()) } fun e3 =>
          Expr.jnz (Arg.var e3.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
            Arg.imm 64, ()) } fun o4a =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
             Arg.var o4a.1, ()) } fun p4a =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p4a.1, Arg.imm 8,
             ()) } fun p4a8 =>
           Expr.load i64 (Arg.var p4a8.1) fun pyl =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 64,
             ()) } fun o4b =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
             Arg.var o4b.1, ()) } fun b4b =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b4b.1,
             Arg.imm 24, ()) } fun b4q =>
           Expr.load i64 (Arg.var b4q.1) fun qbz3b =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pyl,
             Arg.var qbz3b, ()) } fun lhs4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 64,
             ()) } fun o4c =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
             Arg.var o4c.1, ()) } fun b4c =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b4c.1, Arg.imm 8,
             ()) } fun b4c8 =>
           Expr.load i64 (Arg.var b4c8.1) fun by3 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
             Arg.imm 64, ()) } fun o4d =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
             Arg.var o4d.1, ()) } fun p4d =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p4d.1,
             Arg.imm 24, ()) } fun p4q =>
           Expr.load i64 (Arg.var p4q.1) fun qptlb =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var by3,
             Arg.var qptlb, ()) } fun rhs4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
             (Arg.var lhs4.1, Arg.var rhs4.1, ()) } fun e4 =>
           Expr.jnz (Arg.var e4.1) (Expr.ret (Arg.imm 6, ()))
           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
             Arg.imm 64, ()) } fun o5a =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
              Arg.var o5a.1, ()) } fun p5a =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p5a.1,
              Arg.imm 16, ()) } fun p5a16 =>
            Expr.load i64 (Arg.var p5a16.1) fun pzl =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 64,
              ()) } fun o5b =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
              Arg.var o5b.1, ()) } fun b5b =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b5b.1,
              Arg.imm 24, ()) } fun b5q =>
            Expr.load i64 (Arg.var b5q.1) fun qbz3c =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pzl,
              Arg.var qbz3c, ()) } fun lhs5 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 64,
              ()) } fun o5c =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzPtr,
              Arg.var o5c.1, ()) } fun b5c =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b5c.1,
              Arg.imm 16, ()) } fun b5c16 =>
            Expr.load i64 (Arg.var b5c16.1) fun bz3 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
              Arg.imm 64, ()) } fun o5d =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
              Arg.var o5d.1, ()) } fun p5d =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p5d.1,
              Arg.imm 24, ()) } fun p5q =>
            Expr.load i64 (Arg.var p5q.1) fun qptlc =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bz3,
              Arg.var qptlc, ()) } fun rhs5 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
              (Arg.var lhs5.1, Arg.var rhs5.1, ()) } fun e5 =>
            Expr.jnz (Arg.var e5.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
              (Arg.var mnXB, Arg.var bmnX, ()) } fun a0 =>
             Expr.jnz (Arg.var a0.1) (Expr.ret (Arg.imm 6, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
               (Arg.var mxXB, Arg.var bmxX, ()) } fun a1 =>
              Expr.jnz (Arg.var a1.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                (Arg.var mnYB, Arg.var bmnY, ()) } fun a2 =>
               Expr.jnz (Arg.var a2.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
                 (Arg.var mxYB, Arg.var bmxY, ()) } fun a3 =>
                Expr.jnz (Arg.var a3.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                  (Arg.var mnZB, Arg.var bmnZ, ()) } fun a4 =>
                 Expr.jnz (Arg.var a4.1) (Expr.ret (Arg.imm 6, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
                   (Arg.var mxZB, Arg.var bmxZ, ()) } fun a5 =>
                  Expr.jnz (Arg.var a5.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.jump Jb (Arg.var bmnX, Arg.var bmnY, Arg.var bmnZ, Arg.var bmxX,
                    Arg.var bmxY, Arg.var bmxZ, Arg.imm 1, ())))))))))))))) m := by
  have hFailH : VkceSsiHold _ := ⟨hFail⟩
  have hOkH : VkceSsiHold _ := ⟨hOk⟩
  clear hFail hOk
  have hPt0At := hPtsM 0 (by omega)
  have hPtLAt := hPtsM (nPts - 1) (by omega)
  have hBz0At := hBzM 0 (by omega); have hBz3At := hBzM 3 (by omega)
  have hLastBv : BitVec.ofNat 64 nPts - 1#64 = BitVec.ofNat 64 (nPts - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, vkce_bv64_ofNat_toNat (by omega : nPts < 2 ^ 64),
      vkce_bv64_ofNat_toNat (by omega : nPts - 1 < 2 ^ 64),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hLastOff : pPts + (BitVec.ofNat 64 nPts - 1#64) * 64#64 = pPts +
    BitVec.ofNat 64 (64 * (nPts - 1)) := by
    rw [hLastBv, vkce_bv64_mul_off pPts (BitVec.ofNat 64 (nPts - 1)) 64,
      vkce_bv64_ofNat_toNat (by omega)]
  have hPt0Z : pPts + BitVec.ofNat 64 (64 * 0) = pPts + 0#64 := rfl
  have hBz0Z : bzPtr + BitVec.ofNat 64 (64 * 0) = bzPtr + 0#64 := rfl
  have hBz3Z : bzPtr + BitVec.ofNat 64 (64 * 3) = bzPtr + 192#64 := rfl
  rw [hPt0Z] at hPt0At; rw [← hLastOff] at hPtLAt; rw [hBz0Z] at hBz0At; rw [hBz3Z] at hBz3At
  rcases hPt0At with ⟨_, _, _, _, _, _, _, _, lp0x, lp0y, lp0z, lp0q, _, _, _, _⟩
  rcases hPtLAt with ⟨_, _, _, _, _, _, _, _, lplx, lply, lplz, lplq, _, _, _, _⟩
  rcases hBz0At with ⟨_, _, _, _, _, _, _, _, lb0x, lb0y, lb0z, lb0q, _, _, _, _⟩
  rcases hBz3At with ⟨_, _, _, _, _, _, _, _, lb3x, lb3y, lb3z, lb3q, _, _, _, _⟩
  have hz0 : (0#64 : BitVec 64) * 64#64 = 0#64 := rfl
  have hz3 : (3#64 : BitVec 64) * 64#64 = 192#64 := rfl
  rw [← hz0] at lp0x lp0y lp0z lp0q lb0x lb0y lb0z lb0q
  rw [← hz3] at lb3x lb3y lb3z lb3q
  dsimp only
  sym =>
    fsteps_nogrp; ftactic =>
      apply vkce_ssi_rat_eq_one_wp (off := 0) (idxA := 0#64) (idxB :=
        0#64) hPt0Ok.2.1 hBz0Ok.2.1 hPt0Ok.2.2.1 hBz0Ok.2.2.1
        lp0x lb0q lb0x lp0q (fun h => hFailH.val fun f => h f.1.1); intro hE0x
      apply vkce_ssi_rat_eq_one_wp (off := 8) (idxA := 0#64) (idxB :=
        0#64) hPt0Ok.2.1 hBz0Ok.2.1 hPt0Ok.2.2.2.1 hBz0Ok.2.2.2.1
        lp0y lb0q lb0y lp0q (fun h => hFailH.val fun f => h f.1.2.1); intro hE0y
      apply vkce_ssi_rat_eq_one_wp (off := 16) (idxA := 0#64) (idxB :=
        0#64) hPt0Ok.2.1 hBz0Ok.2.1 hPt0Ok.2.2.2.2 hBz0Ok.2.2.2.2
        lp0z lb0q lb0z lp0q (fun h => hFailH.val fun f => h f.1.2.2); intro hE0z
      apply vkce_ssi_rat_eq_one_wp (off := 0) (idxA := BitVec.ofNat 64 nPts - 1#64) (idxB :=
        3#64) hPtLastOk.2.1 hBz3Ok.2.1 hPtLastOk.2.2.1 hBz3Ok.2.2.1
        lplx lb3q lb3x lplq (fun h => hFailH.val fun f => h f.2.1.1); intro hE3x
      apply vkce_ssi_rat_eq_one_wp (off := 8) (idxA := BitVec.ofNat 64 nPts - 1#64) (idxB :=
        3#64) hPtLastOk.2.1 hBz3Ok.2.1 hPtLastOk.2.2.2.1 hBz3Ok.2.2.2.1
        lply lb3q lb3y lplq (fun h => hFailH.val fun f => h f.2.1.2.1); intro hE3y
      apply vkce_ssi_rat_eq_one_wp (off := 16) (idxA := BitVec.ofNat 64 nPts - 1#64) (idxB :=
        3#64) hPtLastOk.2.1 hBz3Ok.2.1 hPtLastOk.2.2.2.2 hBz3Ok.2.2.2.2
        lplz lb3q lb3z lplq (fun h => hFailH.val fun f => h f.2.1.2.2); intro hE3z
      clear hPtsM hBzM lp0x lp0y lp0z lp0q lplx lply lplz lplq lb0x lb0y lb0z lb0q lb3x lb3y lb3z
        lb3q
      sym =>
        fsteps_nogrp
        · ftactic =>
            have := (vkce_bv64_slt_iff hMnXR hBmXR).mp hc
            exact hFailH.val fun h => by omega
        · ftactic =>
            have := (vkce_bv64_slt_iff hBxXR hMxXR).mp hc
            exact hFailH.val fun h => by omega
        · ftactic =>
            have := (vkce_bv64_slt_iff hMnYR hBmYR).mp hc
            exact hFailH.val fun h => by omega
        · ftactic =>
            have := (vkce_bv64_slt_iff hBxYR hMxYR).mp hc
            exact hFailH.val fun h => by omega
        · ftactic =>
            have := (vkce_bv64_slt_iff hMnZR hBmZR).mp hc
            exact hFailH.val fun h => by omega
        · ftactic =>
            have := (vkce_bv64_slt_iff hBxZR hMxZR).mp hc
            exact hFailH.val fun h => by omega
        · ftactic =>
            rename_i c0 c1 c2 c3 c4
            have hLe : ∀ {a b : Int}, vkceInI64 a → vkceInI64 b →
                (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false → b ≤ a := by
              intro a b ha hb hf
              by_cases h : a < b
              · rw [(vkce_bv64_slt_iff ha hb).mpr h] at hf; cases hf
              · omega
            exact hOkH.val ⟨⟨hE0x, hE0y, hE0z⟩, ⟨hE3x, hE3y, hE3z⟩,
              hLe hMnXR hBmXR c0, hLe hBxXR hMxXR c1,
              hLe hMnYR hBmYR c2, hLe hBxYR hMxYR c3,
              hLe hMnZR hBmZR c4, hLe hBxZR hMxZR hc⟩

/-- Extracted C0 AST for `vkce_ssi_bezier_wp` (`has_bezier == 1` + 8-word output write). -/
@[expose] public def vkceSsiBezierExpr
    (pPts pCfg pOut nPtsB mnXB mnYB mnZB mxXB mxYB mxZB : BitVec 64) :
    Expr Val Cont [i64] :=
  (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]])
    (fun _ => Blocks.cons (fun (ox0, oy0, oz0, ox1, oy1, oz1, be, ()) =>
      Expr.store (t := i64) (Arg.var ox0) (Arg.var pOut) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 8,
        ()) } fun p1 =>
      Expr.store (t := i64) (Arg.var oy0) (Arg.var p1.1) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 16,
        ()) } fun p2 =>
      Expr.store (t := i64) (Arg.var oz0) (Arg.var p2.1) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 24,
        ()) } fun p3 =>
      Expr.store (t := i64) (Arg.var ox1) (Arg.var p3.1) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 32,
        ()) } fun p4 =>
      Expr.store (t := i64) (Arg.var oy1) (Arg.var p4.1) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 40,
        ()) } fun p5 =>
      Expr.store (t := i64) (Arg.var oz1) (Arg.var p5.1) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 48,
        ()) } fun p6 =>
      Expr.store (t := i64) (Arg.var nPtsB) (Arg.var p6.1) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 56,
        ()) } fun p7 =>
      Expr.store (t := i64) (Arg.var be) (Arg.var p7.1) <|
      Expr.ret (Arg.imm 1, ())) Blocks.nil)
    (fun Jb =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pCfg, Arg.imm 56,
        ()) } fun pbh =>
      Expr.load i64 (Arg.var pbh.1) fun hbz =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args := (Arg.var hbz,
        Arg.imm 1, ()) } fun cb1 =>
      Expr.jnz (Arg.var cb1.1)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pCfg, Arg.imm 72,
          ()) } fun pbz =>
         Expr.load i64 (Arg.var pbz.1) fun bzP =>
         Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64]])
           (fun Jw => Blocks.cons (fun (bmnX, bmnY, bmnZ, bmxX, bmxY, bmxZ, j, ()) =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
               (Arg.var j, Arg.imm 4, ()) } fun cj =>
             Expr.jnz (Arg.var cj.1)
               (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                 Arg.imm 64, ()) } fun oj0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                  Arg.var oj0.1, ()) } fun pj0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pj0.1,
                  Arg.imm 24, ()) } fun pqj =>
                Expr.load i64 (Arg.var pqj.1) fun qb =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                  (Arg.var qb, Arg.imm 0, ()) } fun qz =>
                Expr.jnz (Arg.var qz.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                  (Arg.var qb, Arg.imm 256, ()) } fun qhi =>
                 Expr.jnz (Arg.var qhi.1) (Expr.ret (Arg.imm 6, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 16384,
                   Arg.var qb, ()) } fun bb =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                    Arg.imm 64, ()) } fun ox =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                    Arg.var ox.1, ()) } fun px =>
                  Expr.load i64 (Arg.var px.1) fun bx =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bx,
                    Arg.var bb.1, ()) } fun bxs =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bb.1,
                    Arg.imm 2, ()) } fun bb2a =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                    (Arg.var bxs.1, Arg.var bb2a.1, ()) } fun bxb =>
                  Expr.jnz (Arg.var bxb.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                    Arg.imm 64, ()) } fun oy =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                     Arg.var oy.1, ()) } fun py =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var py.1,
                     Arg.imm 8, ()) } fun py8 =>
                   Expr.load i64 (Arg.var py8.1) fun by_ =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var by_,
                     Arg.var bb.1, ()) } fun bys =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bb.1,
                     Arg.imm 2, ()) } fun bb2b =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                     (Arg.var bys.1, Arg.var bb2b.1, ()) } fun byb =>
                   Expr.jnz (Arg.var byb.1) (Expr.ret (Arg.imm 6, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                     Arg.imm 64, ()) } fun oz =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                      Arg.var oz.1, ()) } fun pz =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pz.1,
                      Arg.imm 16, ()) } fun pz16 =>
                    Expr.load i64 (Arg.var pz16.1) fun bz_ =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bz_,
                      Arg.var bb.1, ()) } fun bzs =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bb.1,
                      Arg.imm 2, ()) } fun bb2c =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                      (Arg.var bzs.1, Arg.var bb2c.1, ()) } fun bzb =>
                    Expr.jnz (Arg.var bzb.1) (Expr.ret (Arg.imm 6, ()))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                      Arg.imm 64, ()) } fun ofx =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var ofx.1, ()) } fun pfx =>
                     Expr.load i64 (Arg.var pfx.1) fun vx1 =>
                     Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var vx1,
                       Arg.var qb, ()) fun fx =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                       Arg.imm 64, ()) } fun ofy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var ofy.1, ()) } fun pfy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pfy.1,
                       Arg.imm 8, ()) } fun pfy8 =>
                     Expr.load i64 (Arg.var pfy8.1) fun vy1 =>
                     Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var vy1,
                       Arg.var qb, ()) fun fy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                       Arg.imm 64, ()) } fun ofz =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var ofz.1, ()) } fun pfz =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pfz.1,
                       Arg.imm 16, ()) } fun pfz16 =>
                     Expr.load i64 (Arg.var pfz16.1) fun vz1 =>
                     Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var vz1,
                       Arg.var qb, ()) fun fz =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                       Arg.imm 64, ()) } fun ocx =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var ocx.1, ()) } fun pcx =>
                     Expr.load i64 (Arg.var pcx.1) fun vx2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                       Arg.var vx2, ()) } fun nvx =>
                     Expr.call (as := [i64, i64]) (bs :=
                       [i64]) "brep_vkce_floor_div" (Arg.var nvx.1, Arg.var qb, ()) fun ncx =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                       Arg.var ncx.1, ()) } fun cx =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                       Arg.imm 64, ()) } fun ocy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var ocy.1, ()) } fun pcy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pcy.1,
                       Arg.imm 8, ()) } fun pcy8 =>
                     Expr.load i64 (Arg.var pcy8.1) fun vy2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                       Arg.var vy2, ()) } fun nvy =>
                     Expr.call (as := [i64, i64]) (bs :=
                       [i64]) "brep_vkce_floor_div" (Arg.var nvy.1, Arg.var qb, ()) fun ncy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                       Arg.var ncy.1, ()) } fun cy =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var j,
                       Arg.imm 64, ()) } fun ocz =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var ocz.1, ()) } fun pcz =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pcz.1,
                       Arg.imm 16, ()) } fun pcz16 =>
                     Expr.load i64 (Arg.var pcz16.1) fun vz2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                       Arg.var vz2, ()) } fun nvz =>
                     Expr.call (as := [i64, i64]) (bs :=
                       [i64]) "brep_vkce_floor_div" (Arg.var nvz.1, Arg.var qb, ()) fun ncz =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0,
                       Arg.var ncz.1, ()) } fun cz =>
                     Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
                       (fun _ => Blocks.cons (fun (a0, a1, a2, a3, a4, a5, ()) =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var j,
                           Arg.imm 1, ()) } fun j1 =>
                         Expr.jump Jw.1 (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.var a4,
                           Arg.var a5, Arg.var j1.1, ())) Blocks.nil)
                       (fun Ja =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp .eq i64 .bool rfl,
                                     args := (Arg.var j, Arg.imm 0, ()) } fun cj0 =>
                         Expr.jnz (Arg.var cj0.1)
                           (Expr.jump Ja.1 (Arg.var fx.1, Arg.var fy.1, Arg.var fz.1, Arg.var cx.1,
                             Arg.var cy.1, Arg.var cz.1, ()))
                           (Expr.group (sig := [[i64]])
                             (fun _ => Blocks.cons (fun bx0 =>
                               Expr.group (sig := [[i64]])
                                 (fun _ => Blocks.cons (fun by0 =>
                                   Expr.group (sig := [[i64]])
                                     (fun _ => Blocks.cons (fun bz0 =>
                                       Expr.group (sig := [[i64]])
                                         (fun _ => Blocks.cons (fun bx1 =>
                                           Expr.group (sig := [[i64]])
                                             (fun _ => Blocks.cons (fun by1 =>
                                               Expr.group (sig := [[i64]])
                                                 (fun _ => Blocks.cons (fun bz1 =>
                                                   Expr.jump Ja.1 (Arg.var bx0.1, Arg.var by0.1,
                                                     Arg.var bz0.1, Arg.var bx1.1, Arg.var by1.1,
                                                       Arg.var bz1.1, ())) Blocks.nil)
                                                 (fun J => Expr.let_ (Op.mk
                                    (OpCode.cmp .sgt i64 .bool rfl)
                                    (Arg.var cz.1, Arg.var bmxZ, ())) fun c =>
                                                   Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var
                                                     cz.1, ())) (Expr.jump J.1 (Arg.var bmxZ,
                                                       ())))) Blocks.nil)
                                             (fun J => Expr.let_ (Op.mk
                                    (OpCode.cmp .sgt i64 .bool rfl)
                                    (Arg.var cy.1, Arg.var bmxY, ())) fun c =>
                                               Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var cy.1,
                                                 ())) (Expr.jump J.1 (Arg.var bmxY,
                                                   ())))) Blocks.nil)
                                         (fun J => Expr.let_ (Op.mk
                                    (OpCode.cmp .sgt i64 .bool rfl)
                                    (Arg.var cx.1, Arg.var bmxX, ())) fun c =>
                                           Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var cx.1,
                                             ())) (Expr.jump J.1 (Arg.var bmxX, ())))) Blocks.nil)
                                     (fun J => Expr.let_ (Op.mk
                                    (OpCode.cmp .slt i64 .bool rfl)
                                    (Arg.var fz.1, Arg.var bmnZ, ())) fun c =>
                                       Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var fz.1,
                                         ())) (Expr.jump J.1 (Arg.var bmnZ, ())))) Blocks.nil)
                                 (fun J => Expr.let_ (Op.mk
                                   (OpCode.cmp .slt i64 .bool rfl)
                                   (Arg.var fy.1, Arg.var bmnY, ())) fun c =>
                                   Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var fy.1,
                                     ())) (Expr.jump J.1 (Arg.var bmnY, ())))) Blocks.nil)
                             (fun J => Expr.let_ (Op.mk
                               (OpCode.cmp .slt i64 .bool rfl)
                               (Arg.var fx.1, Arg.var bmnX, ())) fun c =>
                               Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var fx.1,
                                 ())) (Expr.jump J.1 (Arg.var bmnX, ())))))))))))
               (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var nPtsB,
                 Arg.imm 1, ()) } fun last =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                  Arg.imm 64, ()) } fun o0a =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var o0a.1, ()) } fun p0a =>
                Expr.load i64 (Arg.var p0a.1) fun px0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                  Arg.imm 64, ()) } fun o0b =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                  Arg.var o0b.1, ()) } fun b0b =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b0b.1,
                  Arg.imm 24, ()) } fun b0q =>
                Expr.load i64 (Arg.var b0q.1) fun qbz0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var px0,
                  Arg.var qbz0, ()) } fun lhs0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                  Arg.imm 64, ()) } fun o0c =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                  Arg.var o0c.1, ()) } fun b0c =>
                Expr.load i64 (Arg.var b0c.1) fun bx0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                  Arg.imm 64, ()) } fun o0d =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var o0d.1, ()) } fun p0d =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p0d.1,
                  Arg.imm 24, ()) } fun p0q =>
                Expr.load i64 (Arg.var p0q.1) fun qpt0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bx0,
                  Arg.var qpt0, ()) } fun rhs0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                  (Arg.var lhs0.1, Arg.var rhs0.1, ()) } fun e0 =>
                Expr.jnz (Arg.var e0.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                  Arg.imm 64, ()) } fun o1a =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                   Arg.var o1a.1, ()) } fun p1a =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p1a.1,
                   Arg.imm 8, ()) } fun p1a8 =>
                 Expr.load i64 (Arg.var p1a8.1) fun py0 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                   Arg.imm 64, ()) } fun o1b =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                   Arg.var o1b.1, ()) } fun b1b =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b1b.1,
                   Arg.imm 24, ()) } fun b1q =>
                 Expr.load i64 (Arg.var b1q.1) fun qbz0b =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var py0,
                   Arg.var qbz0b, ()) } fun lhs1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                   Arg.imm 64, ()) } fun o1c =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                   Arg.var o1c.1, ()) } fun b1c =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b1c.1,
                   Arg.imm 8, ()) } fun b1c8 =>
                 Expr.load i64 (Arg.var b1c8.1) fun by0 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                   Arg.imm 64, ()) } fun o1d =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                   Arg.var o1d.1, ()) } fun p1d =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p1d.1,
                   Arg.imm 24, ()) } fun p1q =>
                 Expr.load i64 (Arg.var p1q.1) fun qpt0b =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var by0,
                   Arg.var qpt0b, ()) } fun rhs1 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                   (Arg.var lhs1.1, Arg.var rhs1.1, ()) } fun e1 =>
                 Expr.jnz (Arg.var e1.1) (Expr.ret (Arg.imm 6, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                   Arg.imm 64, ()) } fun o2a =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                    Arg.var o2a.1, ()) } fun p2a =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p2a.1,
                    Arg.imm 16, ()) } fun p2a16 =>
                  Expr.load i64 (Arg.var p2a16.1) fun pz0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                    Arg.imm 64, ()) } fun o2b =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                    Arg.var o2b.1, ()) } fun b2b =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b2b.1,
                    Arg.imm 24, ()) } fun b2q =>
                  Expr.load i64 (Arg.var b2q.1) fun qbz0c =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pz0,
                    Arg.var qbz0c, ()) } fun lhs2 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                    Arg.imm 64, ()) } fun o2c =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                    Arg.var o2c.1, ()) } fun b2c =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b2c.1,
                    Arg.imm 16, ()) } fun b2c16 =>
                  Expr.load i64 (Arg.var b2c16.1) fun bz0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0,
                    Arg.imm 64, ()) } fun o2d =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                    Arg.var o2d.1, ()) } fun p2d =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p2d.1,
                    Arg.imm 24, ()) } fun p2q =>
                  Expr.load i64 (Arg.var p2q.1) fun qpt0c =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bz0,
                    Arg.var qpt0c, ()) } fun rhs2 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                    (Arg.var lhs2.1, Arg.var rhs2.1, ()) } fun e2 =>
                  Expr.jnz (Arg.var e2.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
                    Arg.imm 64, ()) } fun o3a =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                     Arg.var o3a.1, ()) } fun p3a =>
                   Expr.load i64 (Arg.var p3a.1) fun pxl =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3,
                     Arg.imm 64, ()) } fun o3b =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                     Arg.var o3b.1, ()) } fun b3b =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b3b.1,
                     Arg.imm 24, ()) } fun b3q =>
                   Expr.load i64 (Arg.var b3q.1) fun qbz3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pxl,
                     Arg.var qbz3, ()) } fun lhs3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3,
                     Arg.imm 64, ()) } fun o3c =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                     Arg.var o3c.1, ()) } fun b3c =>
                   Expr.load i64 (Arg.var b3c.1) fun bx3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
                     Arg.imm 64, ()) } fun o3d =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                     Arg.var o3d.1, ()) } fun p3d =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p3d.1,
                     Arg.imm 24, ()) } fun p3q =>
                   Expr.load i64 (Arg.var p3q.1) fun qptl =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bx3,
                     Arg.var qptl, ()) } fun rhs3 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                     (Arg.var lhs3.1, Arg.var rhs3.1, ()) } fun e3 =>
                   Expr.jnz (Arg.var e3.1) (Expr.ret (Arg.imm 6, ()))
                   (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
                     Arg.imm 64, ()) } fun o4a =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                      Arg.var o4a.1, ()) } fun p4a =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p4a.1,
                      Arg.imm 8, ()) } fun p4a8 =>
                    Expr.load i64 (Arg.var p4a8.1) fun pyl =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3,
                      Arg.imm 64, ()) } fun o4b =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                      Arg.var o4b.1, ()) } fun b4b =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b4b.1,
                      Arg.imm 24, ()) } fun b4q =>
                    Expr.load i64 (Arg.var b4q.1) fun qbz3b =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pyl,
                      Arg.var qbz3b, ()) } fun lhs4 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3,
                      Arg.imm 64, ()) } fun o4c =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                      Arg.var o4c.1, ()) } fun b4c =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b4c.1,
                      Arg.imm 8, ()) } fun b4c8 =>
                    Expr.load i64 (Arg.var b4c8.1) fun by3 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
                      Arg.imm 64, ()) } fun o4d =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                      Arg.var o4d.1, ()) } fun p4d =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p4d.1,
                      Arg.imm 24, ()) } fun p4q =>
                    Expr.load i64 (Arg.var p4q.1) fun qptlb =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var by3,
                      Arg.var qptlb, ()) } fun rhs4 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                      (Arg.var lhs4.1, Arg.var rhs4.1, ()) } fun e4 =>
                    Expr.jnz (Arg.var e4.1) (Expr.ret (Arg.imm 6, ()))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
                      Arg.imm 64, ()) } fun o5a =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                       Arg.var o5a.1, ()) } fun p5a =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p5a.1,
                       Arg.imm 16, ()) } fun p5a16 =>
                     Expr.load i64 (Arg.var p5a16.1) fun pzl =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3,
                       Arg.imm 64, ()) } fun o5b =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var o5b.1, ()) } fun b5b =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b5b.1,
                       Arg.imm 24, ()) } fun b5q =>
                     Expr.load i64 (Arg.var b5q.1) fun qbz3c =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pzl,
                       Arg.var qbz3c, ()) } fun lhs5 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3,
                       Arg.imm 64, ()) } fun o5c =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bzP,
                       Arg.var o5c.1, ()) } fun b5c =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b5c.1,
                       Arg.imm 16, ()) } fun b5c16 =>
                     Expr.load i64 (Arg.var b5c16.1) fun bz3 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var last.1,
                       Arg.imm 64, ()) } fun o5d =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                       Arg.var o5d.1, ()) } fun p5d =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p5d.1,
                       Arg.imm 24, ()) } fun p5q =>
                     Expr.load i64 (Arg.var p5q.1) fun qptlc =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var bz3,
                       Arg.var qptlc, ()) } fun rhs5 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl, args :=
                       (Arg.var lhs5.1, Arg.var rhs5.1, ()) } fun e5 =>
                     Expr.jnz (Arg.var e5.1) (Expr.ret (Arg.imm 6, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                       (Arg.var mnXB, Arg.var bmnX, ()) } fun a0 =>
                      Expr.jnz (Arg.var a0.1) (Expr.ret (Arg.imm 6, ()))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
                        (Arg.var mxXB, Arg.var bmxX, ()) } fun a1 =>
                       Expr.jnz (Arg.var a1.1) (Expr.ret (Arg.imm 6, ()))
                       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                    args := (Arg.var mnYB, Arg.var bmnY, ()) } fun a2 =>
                        Expr.jnz (Arg.var a2.1) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                     args := (Arg.var mxYB, Arg.var bmxY, ()) } fun a3 =>
                         Expr.jnz (Arg.var a3.1) (Expr.ret (Arg.imm 6, ()))
                         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                      args := (Arg.var mnZB, Arg.var bmnZ, ()) } fun a4 =>
                          Expr.jnz (Arg.var a4.1) (Expr.ret (Arg.imm 6, ()))
                          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                       args := (Arg.var mxZB, Arg.var bmxZ, ()) } fun a5 =>
                           Expr.jnz (Arg.var a5.1) (Expr.ret (Arg.imm 6, ()))
                           (Expr.jump Jb.1 (Arg.var bmnX, Arg.var bmnY, Arg.var bmnZ, Arg.var bmxX,
                             Arg.var bmxY, Arg.var bmxZ, Arg.imm 1, ()))))))))))))))) Blocks.nil)
           (fun Jw => Expr.jump Jw.1 (Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0,
             Arg.imm 0, Arg.imm 0, ())))
        (Expr.jump Jb.1 (Arg.var mnXB, Arg.var mnYB, Arg.var mnZB, Arg.var mxXB, Arg.var mxYB,
          Arg.var mxZB, Arg.imm 0, ()))))

public theorem vkce_ssi_bezier_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m mR : Mem 64} {pPts pCfg pOut epPtr bzPtr : BitVec 64}
    {pts bz : List VkceSsiSampleModel} {cfg : VkceSsiCertCfgModel}
    {mnX mnY mnZ mxX mxY mxZ : Int}
    (hFloor : Γ.Has "brep_vkce_floor_div" vkceFloorDivSpec)
    (hLen : pts.length = cfg.nPts)
    (hNP2 : 2 ≤ cfg.nPts) (hNPM : cfg.nPts ≤ 4096)
    (hHasBzLe : cfg.hasBezier ≤ 1)
    (hCfgM : VkceSsiCertCfgRoAt pCfg cfg epPtr bzPtr m)
    (hPtsM : VkceSsiSampleRoArrayAt pPts pts m)
    (hBzM : cfg.hasBezier = 1 → 4 ≤ bz.length ∧ VkceSsiSampleRoArrayAt bzPtr bz m)
    (hPt0Ok : 1 ≤ pts[0]!.q ∧ pts[0]!.q ≤ 256 ∧
      vkceInScaledQ pts[0]!.q pts[0]!.xQ ∧ vkceInScaledQ pts[0]!.q pts[0]!.yQ ∧
      vkceInScaledQ pts[0]!.q pts[0]!.zQ)
    (hPtLastOk : 1 ≤ pts[pts.length - 1]!.q ∧ pts[pts.length - 1]!.q ≤ 256 ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.xQ ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.yQ ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.zQ)
    (hAabbEq : vkceSamplesAabb pts = (mnX, mnY, mnZ, mxX, mxY, mxZ))
    (hAabbB : -(16385 : Int) ≤ mnX ∧ mnX ≤ 16385 ∧ -(16385 : Int) ≤ mnY ∧ mnY ≤ 16385 ∧
      -(16385 : Int) ≤ mnZ ∧ mnZ ≤ 16385 ∧ -(16385 : Int) ≤ mxX ∧ mxX ≤ 16385 ∧
      -(16385 : Int) ≤ mxY ∧ mxY ≤ 16385 ∧ -(16385 : Int) ≤ mxZ ∧ mxZ ≤ 16385)
    (hSlots : (VkceWord64Slots pOut 8 ⋆ Eq mR) m)
    (hFail : ¬ (cfg.hasBezier = 1 →
      4 ≤ bz.length ∧
      (∀ j < 4, let c := bz.getD j default
        1 ≤ c.q ∧ c.q ≤ vkceCurveMaxQ ∧
        vkceInScaledQ c.q c.xQ ∧ vkceInScaledQ c.q c.yQ ∧ vkceInScaledQ c.q c.zQ) ∧
      VkceRatPtEq pts[0]! bz[0]! ∧ VkceRatPtEq pts[pts.length - 1]! bz[3]! ∧
      let (bMnX, bMnY, bMnZ, bMxX, bMxY, bMxZ) := vkceSamplesAabb (bz.take 4)
      bMnX ≤ mnX ∧ mxX ≤ bMxX ∧ bMnY ≤ mnY ∧ mxY ≤ bMxY ∧ bMnZ ≤ mnZ ∧ mxZ ≤ bMxZ) →
      Q (6#64, ()) m)
    (hOk : (cfg.hasBezier = 1 →
      4 ≤ bz.length ∧
      (∀ j < 4, let c := bz.getD j default
        1 ≤ c.q ∧ c.q ≤ vkceCurveMaxQ ∧
        vkceInScaledQ c.q c.xQ ∧ vkceInScaledQ c.q c.yQ ∧ vkceInScaledQ c.q c.zQ) ∧
      VkceRatPtEq pts[0]! bz[0]! ∧ VkceRatPtEq pts[pts.length - 1]! bz[3]! ∧
      let (bMnX, bMnY, bMnZ, bMxX, bMxY, bMxZ) := vkceSamplesAabb (bz.take 4)
      bMnX ≤ mnX ∧ mxX ≤ bMxX ∧ bMnY ≤ mnY ∧ mxY ≤ bMxY ∧ bMnZ ≤ mnZ ∧ mxZ ≤ bMxZ) →
      ∀ m', (VkceSsiCertOutAt pOut (vkceSsiChainCertOut pts cfg bz) ⋆ Eq mR) m' →
        Q (1#64, ()) m') :
    let nPtsB := BitVec.ofNat 64 cfg.nPts
    let mnXB := BitVec.ofInt 64 mnX; let mnYB := BitVec.ofInt 64 mnY;
      let mnZB := BitVec.ofInt 64 mnZ
    let mxXB := BitVec.ofInt 64 mxX; let mxYB := BitVec.ofInt 64 mxY;
      let mxZB := BitVec.ofInt 64 mxZ
    wp Γ Q X
      (vkceSsiBezierExpr pPts pCfg pOut nPtsB mnXB mnYB mnZB mxXB mxYB mxZB) m := by
  unfold vkceSsiBezierExpr
  have hFailH : VkceSsiHold _ := ⟨hFail⟩
  have hOkH : VkceSsiHold _ := ⟨hOk⟩
  have hSlotsH : VkceSsiHold _ := ⟨hSlots⟩
  clear hFail hOk hSlots
  rcases hCfgM with ⟨_, _, _, _, _, _, _, hHasBz64, _, _, _, _, _, _, _, lHasBz, _, lBzPtr⟩
  have hPt0At := hPtsM 0 (by omega)
  have hPt0Z : pPts + BitVec.ofNat 64 (64 * 0) = pPts := by simp
  rw [hPt0Z] at hPt0At
  have hPt0Bang : pts[0]! = pts[0]'(by omega) := by simp [show 0 < pts.length by omega]
  have hLastIdx : cfg.nPts - 1 < pts.length := by omega
  have hPtLAt := hPtsM (cfg.nPts - 1) hLastIdx
  have hLastBv : BitVec.ofNat 64 cfg.nPts - 1#64 = BitVec.ofNat 64 (cfg.nPts - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, vkce_bv64_ofNat_toNat (by omega : cfg.nPts < 2 ^ 64),
      vkce_bv64_ofNat_toNat (by omega : cfg.nPts - 1 < 2 ^ 64),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hLastOff : pPts + (BitVec.ofNat 64 cfg.nPts - 1#64) * 64#64 =
      pPts + BitVec.ofNat 64 (64 * (cfg.nPts - 1)) := by
    rw [hLastBv, vkce_bv64_mul_off pPts (BitVec.ofNat 64 (cfg.nPts - 1)) 64,
      vkce_bv64_ofNat_toNat (by omega)]
  rw [← hLastOff] at hPtLAt
  have hPtLBang : pts[pts.length - 1]! = pts[cfg.nPts - 1]'hLastIdx := by
    rw [hLen]; simp [show cfg.nPts - 1 < pts.length by omega]
  rw [hPt0Bang] at hPt0Ok; rw [hPtLBang] at hPtLastOk
  let BzProp : Prop := cfg.hasBezier = 1 →
    4 ≤ bz.length ∧
    (∀ j < 4, let c := bz.getD j default
      1 ≤ c.q ∧ c.q ≤ vkceCurveMaxQ ∧
      vkceInScaledQ c.q c.xQ ∧ vkceInScaledQ c.q c.yQ ∧ vkceInScaledQ c.q c.zQ) ∧
    VkceRatPtEq pts[0]! bz[0]! ∧ VkceRatPtEq pts[pts.length - 1]! bz[3]! ∧
    let (bMnX, bMnY, bMnZ, bMxX, bMxY, bMxZ) := vkceSamplesAabb (bz.take 4)
    bMnX ≤ mnX ∧ mxX ≤ bMxX ∧ bMnY ≤ mnY ∧ mxY ≤ bMxY ∧ bMnZ ≤ mnZ ∧ mxZ ≤ bMxZ
  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64])
    (P := fun (ox0, oy0, oz0, ox1, oy1, oz1, be, ()) ml =>
      m = ml ∧ BzProp ∧
      let o := vkceSsiChainCertOut pts cfg bz
      ox0 = BitVec.ofInt 64 o.minX ∧ oy0 = BitVec.ofInt 64 o.minY ∧
      oz0 = BitVec.ofInt 64 o.minZ ∧ ox1 = BitVec.ofInt 64 o.maxX ∧
      oy1 = BitVec.ofInt 64 o.maxY ∧ oz1 = BitVec.ofInt 64 o.maxZ ∧
      be = BitVec.ofNat 64 o.bezEnclosed ∧
      vkceInI64 o.minX ∧ vkceInI64 o.minY ∧ vkceInI64 o.minZ ∧
      vkceInI64 o.maxX ∧ vkceInI64 o.maxY ∧ vkceInI64 o.maxZ)
  · rintro _ ⟨_, _, _, _, _, _, _, ⟨⟩⟩ _
      ⟨rfl, hBzOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r0, r1, r2, r3, r4, r5⟩
    have hRes := hOkH.val hBzOk
    have hChEq : (vkceSsiChainCertOut pts cfg bz).nChecked = cfg.nPts := by
      unfold vkceSsiChainCertOut; simp [hLen]
    have hBeEq : (vkceSsiChainCertOut pts cfg bz).bezEnclosed < 2 ^ 64 := by
      unfold vkceSsiChainCertOut; omega
    dsimp only; rw [← hChEq]
    exact vkce_ssi_write_out_wp r0 r1 r2 r3 r4 r5 (by omega) hBeEq hSlotsH.val
      (by simpa [vkceSsiChainCertOut, hLen] using hRes)
  · intro _Jb _hJb
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lHasBz
      fsteps_nogrp
      · ftactic =>
          have hBz1 : cfg.hasBezier = 1 := by
            have := congrArg BitVec.toNat hc; rwa [vkce_bv64_ofNat_toNat hHasBz64] at this
          obtain ⟨hBzLen, hBzArr⟩ := hBzM hBz1
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lBzPtr
            fsteps_nogrp; ftactic =>
              apply vkce_wp_while_nat (ts := [i64, i64, i64, i64, i64, i64, i64])
                (I := fun (b0, b1, b2, b3, b4, b5, jB, ()) ml =>
                  m = ml ∧ jB.toNat ≤ 4 ∧
                  (∀ idx < jB.toNat, let c := bz.getD idx default
                    1 ≤ c.q ∧ c.q ≤ vkceCurveMaxQ ∧
                    vkceInScaledQ c.q c.xQ ∧ vkceInScaledQ c.q c.yQ ∧ vkceInScaledQ c.q c.zQ) ∧
                  ∃ bmX bmY bmZ bxX bxY bxZ,
                    vkceSamplesAabb (bz.take jB.toNat) = (bmX, bmY, bmZ, bxX, bxY, bxZ) ∧
                    b0 = BitVec.ofInt 64 bmX ∧ b1 = BitVec.ofInt 64 bmY ∧
                    b2 = BitVec.ofInt 64 bmZ ∧ b3 = BitVec.ofInt 64 bxX ∧
                    b4 = BitVec.ofInt 64 bxY ∧ b5 = BitVec.ofInt 64 bxZ ∧
                    -(16385 : Int) ≤ bmX ∧ bmX ≤ 16385 ∧ -(16385 : Int) ≤ bmY ∧ bmY ≤ 16385 ∧
                    -(16385 : Int) ≤ bmZ ∧ bmZ ≤ 16385 ∧ -(16385 : Int) ≤ bxX ∧ bxX ≤ 16385 ∧
                    -(16385 : Int) ≤ bxY ∧ bxY ≤ 16385 ∧ -(16385 : Int) ≤ bxZ ∧ bxZ ≤ 16385)
                (V := fun (_, _, _, _, _, _, jB, ()) _ => 4 - jB.toNat)
              · refine ⟨rfl, by simp [Arg.val], fun _ h => by simp [Arg.val] at h,
                  0, 0, 0, 0, 0, 0, by simp [Arg.val, vkceSamplesAabb],
                  by simp [Arg.val], by simp [Arg.val], by simp [Arg.val], by simp [Arg.val],
                  by simp [Arg.val], by simp [Arg.val],
                  by omega, by omega, by omega, by omega, by omega, by omega,
                  by omega, by omega, by omega, by omega, by omega, by omega⟩
              · rintro _Jw ⟨b0, b1, b2, b3, b4, b5, jB, ⟨⟩⟩ _
                  ⟨rfl, hjLe, hPrevBz, bmX, bmY, bmZ, bxX, bxY, bxZ, hBk, hB0, hB1, hB2, hB3, hB4,
                    hB5,
                   hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hR10, hR11⟩ ihB
                subst hB0 hB1 hB2 hB3 hB4 hB5
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjLt : jB.toNat < 4 := by
                        rw [show (4 : BitVec 64).toNat = 4 from rfl] at hc; exact hc
                      have hjLtBz : jB.toNat < bz.length := by omega
                      have hBj := hBzArr jB.toNat hjLtBz
                      rw [← vkce_bv64_mul_off bzPtr jB 64] at hBj
                      rcases hBj with ⟨hxR, hyR, hzR, hq64, _, _, _, _, lx, ly, lz, lq, _, _, _, _⟩
                      have hGetD : bz.getD jB.toNat default = bz[jB.toNat]'hjLtBz := by
                        simp [List.getD_eq_getElem?_getD, hjLtBz]
                      sym =>
                        fsteps_nogrp; ftactic => apply vkce_wp_load64 lq
                        fsteps_nogrp
                        · ftactic =>
                            have h0 : (bz[jB.toNat]'hjLtBz).q = 0 := by
                              have := congrArg BitVec.toNat hc
                              rwa [vkce_bv64_ofNat_toNat hq64] at this
                            exact hFailH.val fun h => by
                              have := (h hBz1).2.1 jB.toNat hjLt; rw [hGetD] at this; omega
                        · ftactic =>
                            rw [Nat.mod_eq_of_lt hq64,
                              show (256 : BitVec 64).toNat = 256 from rfl] at hc
                            exact hFailH.val fun h => by
                              have := (h hBz1).2.1 jB.toNat hjLt;
                              rw [hGetD] at this; omega
                        · ftactic =>
                            rename_i hqNe0B
                            have hq1 : 1 ≤ (bz[jB.toNat]'hjLtBz).q := by
                              by_cases h0 : (bz[jB.toNat]'hjLtBz).q = 0
                              · exfalso; exact hqNe0B (by rw [h0]; rfl)
                              · omega
                            have hqM : (bz[jB.toNat]'hjLtBz).q ≤ 256 := by
                              rw [Nat.mod_eq_of_lt hq64,
                                show (256 : BitVec 64).toNat = 256 from rfl] at hc; omega
                            sym =>
                              fsteps_nogrp; ftactic => apply vkce_wp_load64 lx
                              fsteps_nogrp
                              · ftactic =>
                                  exact hFailH.val fun h => by
                                    have := (h hBz1).2.1 jB.toNat hjLt; rw [hGetD] at this
                                    exact vkce_ssi_scaled_shift_fail hxR hqM hc this.2.2.1
                              · ftactic => have hxInH : VkceSsiHold _ :=
                                  ⟨vkce_ssi_scaled_shift_ok hxR hqM hc⟩
                                fsteps_nogrp; ftactic => apply vkce_wp_load64 ly
                                fsteps_nogrp
                                · ftactic =>
                                    exact hFailH.val fun h => by
                                      have := (h hBz1).2.1 jB.toNat hjLt; rw [hGetD] at this
                                      exact vkce_ssi_scaled_shift_fail hyR hqM hc this.2.2.2.1
                                · ftactic => have hyInH : VkceSsiHold _ :=
                                    ⟨vkce_ssi_scaled_shift_ok hyR hqM hc⟩
                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lz
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hFailH.val fun h => by
                                        have := (h hBz1).2.1 jB.toNat hjLt; rw [hGetD] at this
                                        exact vkce_ssi_scaled_shift_fail hzR hqM hc this.2.2.2.2
                                  · ftactic =>
                                      have hzInH : VkceSsiHold _ :=
                                        ⟨vkce_ssi_scaled_shift_ok hzR hqM hc⟩
                                      have hq16 : (16384 : Int) * ((bz[jB.toNat]'hjLtBz).q : Int) ≤
                                        16384 * 256 :=
                                          Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
                                      have hxI60 : VkceSsiHold (-(2 ^ 60 : Int) ≤
                                        (bz[jB.toNat]'hjLtBz).xQ ∧
                                          (bz[jB.toNat]'hjLtBz).xQ ≤ 2 ^ 60) := ⟨by
                                            have h := hxInH.val
                                            unfold vkceInScaledQ vkceCoordBound at h; omega⟩
                                      have hyI60 : VkceSsiHold (-(2 ^ 60 : Int) ≤
                                        (bz[jB.toNat]'hjLtBz).yQ ∧
                                          (bz[jB.toNat]'hjLtBz).yQ ≤ 2 ^ 60) := ⟨by
                                            have h := hyInH.val
                                            unfold vkceInScaledQ vkceCoordBound at h; omega⟩
                                      have hzI60 : VkceSsiHold (-(2 ^ 60 : Int) ≤
                                        (bz[jB.toNat]'hjLtBz).zQ ∧
                                          (bz[jB.toNat]'hjLtBz).zQ ≤ 2 ^ 60) := ⟨by
                                            have h := hzInH.val
                                            unfold vkceInScaledQ vkceCoordBound at h; omega⟩
                                      have hNegBv : ∀ v : Int,
                                        (0 : BitVec 64) - BitVec.ofInt 64 v =
                                          BitVec.ofInt 64 (-v) := fun v => by
                                        change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = _
                                        rw [vkce_bv64_ofInt_sub, Int.zero_sub]
                                      have hFxB : VkceSsiHold _ :=
                                        ⟨vkce_ssi_floor_bound hq1 hqM hxInH.val⟩
                                      have hFyB : VkceSsiHold _ :=
                                        ⟨vkce_ssi_floor_bound hq1 hqM hyInH.val⟩
                                      have hFzB : VkceSsiHold _ :=
                                        ⟨vkce_ssi_floor_bound hq1 hqM hzInH.val⟩
                                      have hCxB : VkceSsiHold _ :=
                                        ⟨vkce_ssi_ceil_bound hq1 hqM hxInH.val⟩
                                      have hCyB : VkceSsiHold _ :=
                                        ⟨vkce_ssi_ceil_bound hq1 hqM hyInH.val⟩
                                      have hCzB : VkceSsiHold _ :=
                                        ⟨vkce_ssi_ceil_bound hq1 hqM hzInH.val⟩
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lx
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hFloor
                                      dsimp only [vals, Arg.val, vkceFloorDivSpec]
                                      rw [vkce_bv64_ofNat_toNat hq64, vkce_bv64_ofInt_toInt hxR]
                                      refine ⟨hq1, hqM, hxI60.val.1, hxI60.val.2, ?_⟩
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 ly
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hFloor
                                      dsimp only [vals, Arg.val, vkceFloorDivSpec]
                                      rw [vkce_bv64_ofNat_toNat hq64, vkce_bv64_ofInt_toInt hyR]
                                      refine ⟨hq1, hqM, hyI60.val.1, hyI60.val.2, ?_⟩
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lz
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hFloor
                                      dsimp only [vals, Arg.val, vkceFloorDivSpec]
                                      rw [vkce_bv64_ofNat_toNat hq64, vkce_bv64_ofInt_toInt hzR]
                                      refine ⟨hq1, hqM, hzI60.val.1, hzI60.val.2, ?_⟩
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lx
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hFloor
                                      dsimp only [vals, Arg.val, vkceFloorDivSpec]
                                      rw [hNegBv, vkce_bv64_ofNat_toNat hq64,
                                        vkce_bv64_ofInt_toInt ⟨by have := hxI60.val; omega,
                                          by have := hxI60.val; omega⟩]
                                      refine ⟨hq1, hqM, by have := hxI60.val; omega,
                                        by have := hxI60.val; omega, ?_⟩
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 ly
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hFloor
                                      dsimp only [vals, Arg.val, vkceFloorDivSpec]
                                      rw [hNegBv, vkce_bv64_ofNat_toNat hq64,
                                        vkce_bv64_ofInt_toInt ⟨by have := hyI60.val; omega,
                                          by have := hyI60.val; omega⟩]
                                      refine ⟨hq1, hqM, by have := hyI60.val; omega,
                                        by have := hyI60.val; omega, ?_⟩
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lz
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hFloor
                                      dsimp only [vals, Arg.val, vkceFloorDivSpec]
                                      rw [hNegBv, vkce_bv64_ofNat_toNat hq64,
                                        vkce_bv64_ofInt_toInt ⟨by have := hzI60.val; omega,
                                          by have := hzI60.val; omega⟩]
                                      refine ⟨hq1, hqM, by have := hzI60.val; omega,
                                        by have := hzI60.val; omega, ?_⟩
                                    fsteps_nogrp; ftactic =>
                                      rw [hNegBv, hNegBv, hNegBv]
                                      have hStep := vkce_ssi_aabb_take_succ bz hjLtBz
                                      rw [hBk] at hStep
                                      apply vkce_ssi_aabb_update_wp
                                        (vkce_ssi_in_i64_of_16385 ⟨hR0,
                                          hR1⟩) (vkce_ssi_in_i64_of_16385 ⟨hR2, hR3⟩)
                                        (vkce_ssi_in_i64_of_16385 ⟨hR4,
                                          hR5⟩) (vkce_ssi_in_i64_of_16385 ⟨hR6, hR7⟩)
                                        (vkce_ssi_in_i64_of_16385 ⟨hR8,
                                          hR9⟩) (vkce_ssi_in_i64_of_16385 ⟨hR10, hR11⟩)
                                        (vkce_ssi_in_i64_of_16385 hFxB.val)
                                          (vkce_ssi_in_i64_of_16385 hFyB.val)
                                        (vkce_ssi_in_i64_of_16385 hFzB.val)
                                          (vkce_ssi_in_i64_of_16385 hCxB.val)
                                        (vkce_ssi_in_i64_of_16385 hCyB.val)
                                          (vkce_ssi_in_i64_of_16385 hCzB.val)
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          have hj1 : (jB + (1 : BitVec 64)).toNat = jB.toNat + 1 :=
                                            vkce_bv64_add1_toNat (x := jB) (by omega)
                                          apply ihB
                                          simp only [vals, Arg.val, lift2]
                                          refine ⟨⟨trivial, by rw [hj1]; omega, ?_, _, _, _, _, _,
                                            _, ?_,
                                            rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, by rw [hj1]; omega⟩
                                          · intro idx hidx; rw [hj1] at hidx
                                            by_cases heq : idx = jB.toNat
                                            · subst heq; rw [hGetD];
                                                exact ⟨hq1, hqM, hxInH.val, hyInH.val, hzInH.val⟩
                                            · exact hPrevBz idx (by omega)
                                          · rw [hj1, hStep]
                                            by_cases h0 : jB.toNat = 0
                                            · simp only [h0, ↓reduceIte]
                                            · simp only [h0, ↓reduceIte]
                                          · have hfb := hFxB.val; have hfyb := hFyB.val;
                                              have hfzb := hFzB.val
                                            have hcb := hCxB.val; have hcyb := hCyB.val;
                                              have hczb := hCzB.val
                                            unfold vkceCeilDiv at hcb hcyb hczb ⊢
                                            by_cases h0 : jB.toNat = 0
                                            · simp only [h0,
                                                ↓reduceIte] at hfb hfyb hfzb hcb hcyb hczb ⊢
                                              exact ⟨by omega, by omega, by omega, by omega,
                                                by omega, by omega, by omega, by omega, by omega,
                                                  by omega, by omega, by omega⟩
                                            · simp only [h0, ↓reduceIte]
                                              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                                                ?_⟩ <;> (split <;> omega)
                  · ftactic =>
                      have hjEq : jB.toNat = 4 := by
                        rw [show (4 : BitVec 64).toNat = 4 from rfl] at hc; omega
                      rw [hjEq] at hBk hPrevBz
                      have hBz0Bang : bz[0]! = bz[0]'(by omega) := by
                        simp [show 0 < bz.length by omega]
                      have hBz3Bang : bz[3]! = bz[3]'(by omega) := by
                        simp [show 3 < bz.length by omega]
                      have hBz0Ok := hPrevBz 0 (by omega); have hBz3Ok := hPrevBz 3 (by omega)
                      simp only [List.getD_eq_getElem?_getD, show 0 < bz.length by omega,
                        show 3 < bz.length by omega, getElem?_pos,
                          Option.getD_some] at hBz0Ok hBz3Ok
                      have hMnXR := vkce_ssi_in_i64_of_16385 ⟨hAabbB.1, hAabbB.2.1⟩
                      have hMnYR := vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.1, hAabbB.2.2.2.1⟩
                      have hMnZR := vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.1, hAabbB.2.2.2.2.2.1⟩
                      have hMxXR := vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.2.2.1,
                        hAabbB.2.2.2.2.2.2.2.1⟩
                      have hMxYR := vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.2.2.2.2.1,
                        hAabbB.2.2.2.2.2.2.2.2.2.1⟩
                      have hMxZR := vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.2.2.2.2.2.2.1,
                        hAabbB.2.2.2.2.2.2.2.2.2.2.2⟩
                      have hBmXR := vkce_ssi_in_i64_of_16385 ⟨hR0, hR1⟩
                      have hBmYR := vkce_ssi_in_i64_of_16385 ⟨hR2, hR3⟩
                      have hBmZR := vkce_ssi_in_i64_of_16385 ⟨hR4, hR5⟩
                      have hBxXR := vkce_ssi_in_i64_of_16385 ⟨hR6, hR7⟩
                      have hBxYR := vkce_ssi_in_i64_of_16385 ⟨hR8, hR9⟩
                      have hBxZR := vkce_ssi_in_i64_of_16385 ⟨hR10, hR11⟩
                      dsimp only
                      exact vkce_ssi_bezier_post_wp hLen hNP2 hNPM hBzLen hPtsM hBzArr
                        hPt0Ok hPtLastOk hBz0Ok hBz3Ok
                        hMnXR hMnYR hMnZR hMxXR hMxYR hMxZR hBmXR hBmYR hBmZR hBxXR hBxYR hBxZR
                        (fun hBad => hFailH.val fun h => by
                          have h1 := h hBz1
                          rw [hPt0Bang, hPtLBang, hBz0Bang, hBz3Bang, hBk] at h1
                          exact hBad ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩)
                        (fun hGood => _hJb _ m (by
                          have hBProp : BzProp := fun _ =>
                            ⟨hBzLen, hPrevBz,
                             by rw [hPt0Bang, hBz0Bang]; exact hGood.1,
                             by rw [hPtLBang, hBz3Bang]; exact hGood.2.1,
                             by rw [hBk]; exact hGood.2.2⟩
                          refine ⟨rfl, hBProp, ?_⟩
                          unfold vkceSsiChainCertOut; simp only [hBz1, ↓reduceIte, hBk]
                          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                            hBmXR, hBmYR, hBmZR, hBxXR, hBxYR, hBxZR⟩))
      · ftactic =>
          have hBzNe1 : cfg.hasBezier ≠ 1 := fun h1 => hc (by rw [h1]; rfl)
          refine ⟨rfl, fun h1 => absurd h1 hBzNe1, ?_⟩
          unfold vkceSsiChainCertOut; simp only [hBzNe1, ↓reduceIte, hAabbEq]
          have hBz0 : cfg.hasBezier = 0 := by omega
          rw [hBz0]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl,
            vkce_ssi_in_i64_of_16385 ⟨hAabbB.1, hAabbB.2.1⟩, vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.1,
              hAabbB.2.2.2.1⟩,
            vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.1, hAabbB.2.2.2.2.2.1⟩,
            vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.2.2.1, hAabbB.2.2.2.2.2.2.2.1⟩,
            vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.2.2.2.2.1, hAabbB.2.2.2.2.2.2.2.2.2.1⟩,
            vkce_ssi_in_i64_of_16385 ⟨hAabbB.2.2.2.2.2.2.2.2.2.2.1, hAabbB.2.2.2.2.2.2.2.2.2.2.2⟩⟩


#assert_std3 vkce_ssi_frame_surf
#assert_std3 vkce_ssi_frame_cfg
#assert_std3 vkce_ssi_frame_arr
#assert_std3 vkce_ssi_floor_bound
#assert_std3 vkce_ssi_ceil_bound
#assert_std3 vkce_ssi_in_i64_of_16385
#assert_std3 vkce_ssi_step_chord_bv
#assert_std3 vkce_ssi_aabb_take_succ
#assert_std3 vkce_ssi_aabb_update_wp
#assert_std3 vkce_ssi_endpoints_wp
#assert_std3 vkce_ssi_bezier_wp

end LeanQbe.T.Examples.BRep.Proofs
