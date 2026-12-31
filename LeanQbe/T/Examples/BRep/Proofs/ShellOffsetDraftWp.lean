/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMath
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetSurfCsgWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Face Drafting WP Proofs (`17`–`19`) for `NativeBRepShellOffset`
  (`BRep/Proofs/ShellOffsetDraftWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines):
17. `shoff_draft_plane_frame_wp`
18. `shoff_draft_plane_face_wp` (**[EXPORT 5]**)
19. `shoff_draft_cyl_to_cone_wp` (**[EXPORT 6]**)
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
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Frame & Slot Helpers for Exports 5 & 6 -/

private theorem shoff_draftSpec_frame {P R : Mem 64 → Prop} {p : BitVec 64}
    {dr : ShoffDraftSpecModel} {m : Mem 64} (hm : (P ⋆ R) m)
    (hRo : ∀ mR, R mR → ShoffDraftSpecRoAt p dr mR) : ShoffDraftSpecRoAt p dr m := by
  obtain ⟨m1, m2, hu, hdj, hP, hR2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hRo m2 hR2 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    l1, l2, l3, l4, l5, l6, l7, l8, l9⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9⟩

private theorem shoff_word64Slots_9_eq (p : BitVec 64) :
    ShoffWord64Slots p 9 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 48#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 56#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 64#64) w m)) := by
  simp only [ShoffWord64Slots, BitVec.add_assoc]
  have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  have h32 : (8#64 : BitVec 64) + 24#64 = 32#64 := rfl
  have h40 : (8#64 : BitVec 64) + 32#64 = 40#64 := rfl
  have h48 : (8#64 : BitVec 64) + 40#64 = 48#64 := rfl
  have h56 : (8#64 : BitVec 64) + 48#64 = 56#64 := rfl
  have h64 : (8#64 : BitVec 64) + 56#64 = 64#64 := rfl
  simp only [h16, h24, h32, h40, h48, h56, h64]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem shoff_word64Slots_6_eq (p : BitVec 64) :
    ShoffWord64Slots p 6 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m)) := by
  simp only [ShoffWord64Slots, BitVec.add_assoc]
  have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  have h32 : (8#64 : BitVec 64) + 24#64 = 32#64 := rfl
  have h40 : (8#64 : BitVec 64) + 32#64 = 40#64 := rfl
  simp only [h16, h24, h32, h40]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem shoff_sdiv_mul_in64 {v : Int} {d : Nat} (hv : -(2 ^ 62 : Int) ≤ v ∧ v ≤ 2 ^ 62) :
    vkabInI64 (shoffSDivPos v d * (d : Int)) := by
  have hAbs : (shoffSDivPos v d * (d : Int)).natAbs ≤ v.natAbs := by
    unfold shoffSDivPos; rw [Int.natAbs_mul, Int.natAbs_natCast]
    split
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.div_mul_le_self _ _
    · rw [Int.natAbs_natCast]; exact Nat.div_mul_le_self _ _
  unfold vkabInI64; omega

private theorem shoff_gcd_pos_of_left {a b : Nat} (ha : 0 < a) : 0 < Nat.gcd a b :=
  Nat.gcd_pos_of_pos_left b ha

private theorem shoff_natAbs_sq (x : Int) : (x.natAbs : Int) * (x.natAbs : Int) = x * x := by
  grind

private theorem shoff_bv64_sub_shift_eq (a b : Int) (B : Nat) :
    (2 ^ 64 - (BitVec.ofInt 64 b).toNat + (BitVec.ofInt 64 a).toNat + B) % 2 ^ 64 =
      ((BitVec.ofInt 64 (a - b)).toNat + B) % 2 ^ 64 := by
  rw [← shoff_bv64_ofInt_sub, BitVec.toNat_sub, Nat.mod_add_mod]

/-! ## 2. Helper 17 WP Proof: `brep_shoff_draft_plane_frame` -/

/-- 17. `brep_shoff_draft_plane_frame`: exact reduced drafted plane frame builder WP proof. -/
public theorem shoff_draft_plane_frame_wp (Γ : Env)
    (hGcd : Γ.Has "brep_shoff_gcd_abs" shoffGcdAbsSpec)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec) :
    ∀ xs m Q X, shoffDraftPlaneFrameSpec xs m Q X →
      Func.wp Γ brep_shoff_draft_plane_frame.body xs m Q X := by
  dsimp only [brep_shoff_draft_plane_frame, shoffDraftPlaneFrameSpec]
  rintro ⟨inPtr, drPtr, hBv, outPtr, ⟨⟩⟩ m Q X
    ⟨s, dr, R, hSVal, hDrVal, hhEq, hhSq, hh1, hh2, hMem, hRo, hQ⟩
  let h := hBv.toNat
  let out := shoffDraftPlane s dr
  have hHold : ShoffHoldPost (∀ rc m',
      (rc = 1#64 ↔ (1 ≤ out.frameScale ∧ out.frameScale ≤ vkabFrameScaleMax)) →
      (rc = 1#64 →
        ((cell64 (outPtr + 8#64) (BitVec.ofNat 64 out.frameScale) ⋆
          cell64 (outPtr + 40#64) (BitVec.ofInt 64 out.ux) ⋆
          cell64 (outPtr + 48#64) (BitVec.ofInt 64 out.uy) ⋆
          cell64 (outPtr + 56#64) (BitVec.ofInt 64 out.uz) ⋆
          cell64 (outPtr + 64#64) (BitVec.ofInt 64 out.vx) ⋆
          cell64 (outPtr + 72#64) (BitVec.ofInt 64 out.vy) ⋆
          cell64 (outPtr + 80#64) (BitVec.ofInt 64 out.vz) ⋆
          cell64 (outPtr + 88#64) (BitVec.ofInt 64 out.wx) ⋆
          cell64 (outPtr + 96#64) (BitVec.ofInt 64 out.wy) ⋆
          cell64 (outPtr + 104#64) (BitVec.ofInt 64 out.wz)) ⋆ R) m') →
      (rc ≠ 1#64 → rc = 3#64 ∧
        ((ShoffWord64Slots (outPtr + 8#64) 1 ⋆ ShoffWord64Slots (outPtr + 40#64) 9) ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hSRo := shoff_frame_surf hMem fun mR hR => (hRo mR hR).1
  have hDrRo := shoff_draftSpec_frame hMem fun mR hR => (hRo mR hR).2
  have hSV' := hSVal; unfold VkabSurfValid at hSV'
  rcases hSV' with ⟨_, _, hsc1, hsc2, _, _, _, _, _, _, _, _, _, hwxV, hwyV, hwzV, _⟩
  have hDV' := hDrVal; unfold ShoffDraftSpecValid at hDV'
  rcases hDV' with ⟨_, _, _, hpxV, hpyV, hpzV, hps1, hps2, _, hdnV, _, hdd1, hdd2⟩
  have hBvEq : BitVec.ofInt 64 (h : Int) = hBv := by
    rw [shoff_bv64_ofInt_ofNat]; exact BitVec.eq_of_toNat_eq (by simp [h])
  have hBvNatEq : BitVec.ofNat 64 h = hBv := BitVec.eq_of_toNat_eq (by simp [h])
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
  let sraw := h * dr.pullS * s.frameScale
  have hBnd : ∀ a b : Int, -1024 ≤ a ∧ a ≤ 1024 → -1024 ≤ b ∧ b ≤ 1024 →
      -(1024 * 1024 : Int) ≤ a * b ∧ a * b ≤ 1024 * 1024 := fun a b ha hb =>
    shoff_in_range_prod (A := 1024) (B := 1024) ha hb
  have hBnd3 : ∀ c a b : Int, -1024 ≤ c ∧ c ≤ 1024 → -1024 ≤ a ∧ a ≤ 1024 →
      -1024 ≤ b ∧ b ≤ 1024 →
      -(1024 * 1024 * 1024 : Int) ≤ c * a * b ∧ c * a * b ≤ 1024 * 1024 * 1024 :=
    fun c a b hc ha hb => shoff_in_range_prod (hBnd c a hc ha) hb
  dsimp only [vkabInFrame, vkabFrameScaleMaxI, shoffInDraft, shoffDraftBound,
    vkabFrameScaleMax] at hwxV hwyV hwzV hpxV hpyV hpzV hdnV hdd2 hh2 hsc2 hps2
  have hUxB : -(2 * 1024 ^ 3 : Int) ≤ ux ∧ ux ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd _ _ hpyV hwzV; have p2 := hBnd _ _ hpzV hwyV
    have p3 := shoff_in_range_prod (A := 1024) (B := 2 * 1024 * 1024)
      (a := hi) (b := dr.pullY * s.wz - dr.pullZ * s.wy) (by omega) (by omega)
    dsimp only [ux]; omega
  have hUyB : -(2 * 1024 ^ 3 : Int) ≤ uy ∧ uy ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd _ _ hpzV hwxV; have p2 := hBnd _ _ hpxV hwzV
    have p3 := shoff_in_range_prod (A := 1024) (B := 2 * 1024 * 1024)
      (a := hi) (b := dr.pullZ * s.wx - dr.pullX * s.wz) (by omega) (by omega)
    dsimp only [uy]; omega
  have hUzB : -(2 * 1024 ^ 3 : Int) ≤ uz ∧ uz ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd _ _ hpxV hwyV; have p2 := hBnd _ _ hpyV hwxV
    have p3 := shoff_in_range_prod (A := 1024) (B := 2 * 1024 * 1024)
      (a := hi) (b := dr.pullX * s.wy - dr.pullY * s.wx) (by omega) (by omega)
    dsimp only [uz]; omega
  have hVxB : -(2 * 1024 ^ 3 : Int) ≤ vx ∧ vx ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd3 dr.dDen sc dr.pullX (by omega) (by dsimp only [sc]; omega) hpxV
    have p2 := hBnd3 dr.dNum ps s.wx hdnV (by dsimp only [ps]; omega) hwxV; dsimp only [vx]; omega
  have hVyB : -(2 * 1024 ^ 3 : Int) ≤ vy ∧ vy ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd3 dr.dDen sc dr.pullY (by omega) (by dsimp only [sc]; omega) hpyV
    have p2 := hBnd3 dr.dNum ps s.wy hdnV (by dsimp only [ps]; omega) hwyV; dsimp only [vy]; omega
  have hVzB : -(2 * 1024 ^ 3 : Int) ≤ vz ∧ vz ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd3 dr.dDen sc dr.pullZ (by omega) (by dsimp only [sc]; omega) hpzV
    have p2 := hBnd3 dr.dNum ps s.wz hdnV (by dsimp only [ps]; omega) hwzV; dsimp only [vz]; omega
  have hWxB : -(2 * 1024 ^ 3 : Int) ≤ wx ∧ wx ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd3 dr.dNum sc dr.pullX hdnV (by dsimp only [sc]; omega) hpxV
    have p2 := hBnd3 dr.dDen ps s.wx (by omega) (by dsimp only [ps]; omega) hwxV
    dsimp only [wx]; omega
  have hWyB : -(2 * 1024 ^ 3 : Int) ≤ wy ∧ wy ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd3 dr.dNum sc dr.pullY hdnV (by dsimp only [sc]; omega) hpyV
    have p2 := hBnd3 dr.dDen ps s.wy (by omega) (by dsimp only [ps]; omega) hwyV
    dsimp only [wy]; omega
  have hWzB : -(2 * 1024 ^ 3 : Int) ≤ wz ∧ wz ≤ 2 * 1024 ^ 3 := by
    have p1 := hBnd3 dr.dNum sc dr.pullZ hdnV (by dsimp only [sc]; omega) hpzV
    have p2 := hBnd3 dr.dDen ps s.wz (by omega) (by dsimp only [ps]; omega) hwzV
    dsimp only [wz]; omega
  have hSrawPos : 0 < sraw := Nat.mul_pos (Nat.mul_pos hh1 hps1) hsc1
  have hSrawLe : sraw ≤ 1024 * 1024 * 1024 :=
    Nat.mul_le_mul (Nat.mul_le_mul hh2 hps2) hsc2
  have hSrawBv : hBv * BitVec.ofNat 64 dr.pullS * BitVec.ofNat 64 s.frameScale =
      BitVec.ofNat 64 sraw := by
    rw [← hBvNatEq]; apply BitVec.eq_of_toNat_eq
    have hm1 : h * dr.pullS < 2 ^ 64 := by
      have := Nat.mul_le_mul hh2 hps2; dsimp only [h]; omega
    have hSL : sraw < 2 ^ 64 := Nat.lt_of_le_of_lt hSrawLe (by decide)
    have hSL' : h * dr.pullS * s.frameScale < 2 ^ 64 := hSL
    have hhLt64 : h < 2 ^ 64 := by dsimp only [h]; omega
    rw [BitVec.toNat_mul, BitVec.toNat_mul, shoff_bv64_ofNat_toNat hhLt64,
        shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat hSL, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hSL']
  dsimp only [Func.wp, brep_shoff_draft_plane_frame_body]
  sym =>
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.1
    fsteps_nogrp
    ftactic =>
      have hUxBv : hBv * (BitVec.ofInt 64 dr.pullY * BitVec.ofInt 64 s.wz -
          BitVec.ofInt 64 dr.pullZ * BitVec.ofInt 64 s.wy) = BitVec.ofInt 64 ux := by
        rw [← hBvEq]; simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, ux, hi]
      have hUyBv : hBv * (BitVec.ofInt 64 dr.pullZ * BitVec.ofInt 64 s.wx -
          BitVec.ofInt 64 dr.pullX * BitVec.ofInt 64 s.wz) = BitVec.ofInt 64 uy := by
        rw [← hBvEq]; simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, uy, hi]
      have hUzBv : hBv * (BitVec.ofInt 64 dr.pullX * BitVec.ofInt 64 s.wy -
          BitVec.ofInt 64 dr.pullY * BitVec.ofInt 64 s.wx) = BitVec.ofInt 64 uz := by
        rw [← hBvEq]; simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, uz, hi]
      have hVxBv :
          BitVec.ofInt 64 dr.dDen * BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 dr.pullX -
          BitVec.ofInt 64 dr.dNum * BitVec.ofNat 64 dr.pullS * BitVec.ofInt 64 s.wx =
          BitVec.ofInt 64 vx := by
        rw [← shoff_bv64_ofInt_ofNat s.frameScale, ← shoff_bv64_ofInt_ofNat dr.pullS]
        simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, vx, sc, ps]
      have hVyBv :
          BitVec.ofInt 64 dr.dDen * BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 dr.pullY -
          BitVec.ofInt 64 dr.dNum * BitVec.ofNat 64 dr.pullS * BitVec.ofInt 64 s.wy =
          BitVec.ofInt 64 vy := by
        rw [← shoff_bv64_ofInt_ofNat s.frameScale, ← shoff_bv64_ofInt_ofNat dr.pullS]
        simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, vy, sc, ps]
      have hVzBv :
          BitVec.ofInt 64 dr.dDen * BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 dr.pullZ -
          BitVec.ofInt 64 dr.dNum * BitVec.ofNat 64 dr.pullS * BitVec.ofInt 64 s.wz =
          BitVec.ofInt 64 vz := by
        rw [← shoff_bv64_ofInt_ofNat s.frameScale, ← shoff_bv64_ofInt_ofNat dr.pullS]
        simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, vz, sc, ps]
      have hWxBv :
          BitVec.ofInt 64 dr.dNum * BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 dr.pullX +
          BitVec.ofInt 64 dr.dDen * BitVec.ofNat 64 dr.pullS * BitVec.ofInt 64 s.wx =
          BitVec.ofInt 64 wx := by
        rw [← shoff_bv64_ofInt_ofNat s.frameScale, ← shoff_bv64_ofInt_ofNat dr.pullS]
        simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add, wx, sc, ps]
      have hWyBv :
          BitVec.ofInt 64 dr.dNum * BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 dr.pullY +
          BitVec.ofInt 64 dr.dDen * BitVec.ofNat 64 dr.pullS * BitVec.ofInt 64 s.wy =
          BitVec.ofInt 64 wy := by
        rw [← shoff_bv64_ofInt_ofNat s.frameScale, ← shoff_bv64_ofInt_ofNat dr.pullS]
        simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add, wy, sc, ps]
      have hWzBv :
          BitVec.ofInt 64 dr.dNum * BitVec.ofNat 64 s.frameScale * BitVec.ofInt 64 dr.pullZ +
          BitVec.ofInt 64 dr.dDen * BitVec.ofNat 64 dr.pullS * BitVec.ofInt 64 s.wz =
          BitVec.ofInt 64 wz := by
        rw [← shoff_bv64_ofInt_ofNat s.frameScale, ← shoff_bv64_ofInt_ofNat dr.pullS]
        simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add, wz, sc, ps]
      rw [hSrawBv, hUxBv, hUyBv, hUzBv, hVxBv, hVyBv, hVzBv, hWxBv, hWyBv, hWzBv]
      have hStepGcd : ∀ {a : Nat} {b : Int} {k : Tup Val [i64] → Expr Val Cont [i64]},
          a ≤ sraw → -(2 * 1024 ^ 3 : Int) ≤ b ∧ b ≤ 2 * 1024 ^ 3 →
          wp Γ Q X (k (BitVec.ofNat 64 (Nat.gcd a b.natAbs), ())) m →
          wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_gcd_abs"
            (Arg.var (BitVec.ofNat 64 a), Arg.var (BitVec.ofInt 64 b), ()) k) m := by
        intro a b k ha hb hk
        apply wp_call_of_spec; apply hGcd
        dsimp only [vals, Arg.val, shoffGcdAbsSpec]
        have hbi : (BitVec.ofInt 64 b).toInt = b :=
          shoff_bv64_ofInt_toInt (by unfold vkabInI64; omega)
        refine ⟨by rw [hbi]; omega, ?_⟩
        rwa [shoff_bv64_ofNat_toNat (by omega), hbi]
      have hGLe : ∀ a b : Nat, 0 < a → a ≤ sraw → 0 < Nat.gcd a b ∧ Nat.gcd a b ≤ sraw :=
        fun a b hap ha => ⟨Nat.gcd_pos_of_pos_left b hap, Nat.le_trans (Nat.gcd_le_left b hap) ha⟩
      have hG1 := hGLe _ ux.natAbs hSrawPos (Nat.le_refl _)
      have hG2 := hGLe _ uy.natAbs hG1.1 hG1.2
      have hG3 := hGLe _ uz.natAbs hG2.1 hG2.2
      have hG4 := hGLe _ vx.natAbs hG3.1 hG3.2
      have hG5 := hGLe _ vy.natAbs hG4.1 hG4.2
      have hG6 := hGLe _ vz.natAbs hG5.1 hG5.2
      have hG7 := hGLe _ wx.natAbs hG6.1 hG6.2
      have hG8 := hGLe _ wy.natAbs hG7.1 hG7.2
      have hG9 := hGLe _ wz.natAbs hG8.1 hG8.2
      apply hStepGcd (Nat.le_refl _) hUxB
      apply hStepGcd hG1.2 hUyB
      apply hStepGcd hG2.2 hUzB
      apply hStepGcd hG3.2 hVxB
      apply hStepGcd hG4.2 hVyB
      apply hStepGcd hG5.2 hVzB
      apply hStepGcd hG6.2 hWxB
      apply hStepGcd hG7.2 hWyB
      apply hStepGcd hG8.2 hWzB
      let g := shoffDraftPlaneGcd s dr h
      have hgPos : 0 < g := hG9.1
      have hgLe : g ≤ sraw := hG9.2
      have hFsEq : out.frameScale = sraw / g := by
        dsimp only [out, shoffDraftPlane, g, sraw]; rw [← hhEq]
      have hDivBv : BitVec.ofNat 64 sraw / BitVec.ofNat 64 g = BitVec.ofNat 64 (sraw / g) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, shoff_bv64_ofNat_toNat (by omega),
            shoff_bv64_ofNat_toNat (by omega),
            shoff_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
      have hSrawLt64 : sraw < 2 ^ 64 := Nat.lt_of_le_of_lt hSrawLe (by decide)
      have hDivLt64 : sraw / g < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hSrawLt64
      dsimp only [g, shoffDraftPlaneGcd] at hDivBv hFsEq hDivLt64
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [hDivBv] at hc
            have h0 : out.frameScale = 0 := by
              rw [hFsEq]
              have := congrArg BitVec.toNat hc
              have hZ : (0 : BitVec 64).toNat = 0 := rfl
              rw [shoff_bv64_ofNat_toNat hDivLt64, hZ] at this; exact this
            exact hHold.val 3#64 m (shoff_fail3_iff fun hOk => by omega)
              (fun h => absurd h (by decide)) (fun _ => ⟨rfl, hMem⟩)
        · ftactic =>
            rw [hDivBv, shoff_bv64_ofNat_toNat hDivLt64,
                show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc
            exact hHold.val 3#64 m
              (shoff_fail3_iff fun hOk => by rw [hFsEq] at hOk; omega)
              (fun h => absurd h (by decide)) (fun _ => ⟨rfl, hMem⟩)
        ftactic =>
          rename_i hFsNe0
          rw [hDivBv] at hFsNe0
          rw [hDivBv, shoff_bv64_ofNat_toNat hDivLt64,
              show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc
          have hFs1 : 1 ≤ out.frameScale := by
            rw [hFsEq]
            have hne : sraw / g ≠ 0 := fun h0 => hFsNe0 (by
              apply BitVec.eq_of_toNat_eq
              have hZero : (0 : BitVec 64).toNat = 0 := rfl
              rw [shoff_bv64_ofNat_toNat hDivLt64, hZero]; exact h0)
            exact Nat.pos_of_ne_zero hne
          have hFs2 : out.frameScale ≤ vkabFrameScaleMax := by
            rw [hFsEq]; dsimp only [vkabFrameScaleMax]; omega
          rw [hDivBv]
          have hSlots : ((fun mx => ∃ w, cell64 (outPtr + 8#64) w mx) ⋆
              ((fun mx => ∃ w, cell64 (outPtr + 40#64) w mx) ⋆
               ((fun mx => ∃ w, cell64 (outPtr + 48#64) w mx) ⋆
                ((fun mx => ∃ w, cell64 (outPtr + 56#64) w mx) ⋆
                 ((fun mx => ∃ w, cell64 (outPtr + 64#64) w mx) ⋆
                  ((fun mx => ∃ w, cell64 (outPtr + 72#64) w mx) ⋆
                   ((fun mx => ∃ w, cell64 (outPtr + 80#64) w mx) ⋆
                    ((fun mx => ∃ w, cell64 (outPtr + 88#64) w mx) ⋆
                     ((fun mx => ∃ w, cell64 (outPtr + 96#64) w mx) ⋆
                      ((fun mx => ∃ w, cell64 (outPtr + 104#64) w mx) ⋆ R)))))))))) m := by
            rw [shoff_word64Slots_9_eq] at hMem
            simp only [ShoffWord64Slots, BitVec.add_assoc] at hMem
            have e48 : (40#64 : BitVec 64) + 8#64 = 48#64 := rfl
            have e56 : (40#64 : BitVec 64) + 16#64 = 56#64 := rfl
            have e64 : (40#64 : BitVec 64) + 24#64 = 64#64 := rfl
            have e72 : (40#64 : BitVec 64) + 32#64 = 72#64 := rfl
            have e80 : (40#64 : BitVec 64) + 40#64 = 80#64 := rfl
            have e88 : (40#64 : BitVec 64) + 48#64 = 88#64 := rfl
            have e96 : (40#64 : BitVec 64) + 56#64 = 96#64 := rfl
            have e104 : (40#64 : BitVec 64) + 64#64 = 104#64 := rfl
            simp only [e48, e56, e64, e72, e80, e88, e96, e104] at hMem
            fperm hMem
          have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
              wp Γ Q X (k' (a + b, ())) mx →
              wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
          have hSdivCall : ∀ {v : Int} {mx : Mem 64} {k' : Tup Val [i64] → Expr Val Cont [i64]},
              -(2 * 1024 ^ 3 : Int) ≤ v ∧ v ≤ 2 * 1024 ^ 3 →
              wp Γ Q X (k' (BitVec.ofInt 64 (shoffSDivPos v g), ())) mx →
              wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
                (Arg.var (BitVec.ofInt 64 v), Arg.var (BitVec.ofNat 64 g), ()) k') mx := by
            intro v mx k' hv hk
            apply wp_call_of_spec; apply hSdiv
            dsimp only [vals, Arg.val, shoffSDivPosSpec]
            have hvi : (BitVec.ofInt 64 v).toInt = v :=
              shoff_bv64_ofInt_toInt (by unfold vkabInI64; omega)
            refine ⟨by rw [hvi]; omega, by rw [hvi]; omega,
              by rw [shoff_bv64_ofNat_toNat (by omega)]; exact hgPos, ?_⟩
            rwa [hvi, shoff_bv64_ofNat_toNat (by omega)]
          apply shoff_wp_store64_slot hSlots; intro m1 hm1
          apply hSdivCall hUxB; apply hAdd; apply shoff_wp_store64_step hm1; intro m2 hm2
          apply hSdivCall hUyB; apply hAdd; apply shoff_wp_store64_step hm2; intro m3 hm3
          apply hSdivCall hUzB; apply hAdd; apply shoff_wp_store64_step hm3; intro m4 hm4
          apply hSdivCall hVxB; apply hAdd; apply shoff_wp_store64_step hm4; intro m5 hm5
          apply hSdivCall hVyB; apply hAdd; apply shoff_wp_store64_step hm5; intro m6 hm6
          apply hSdivCall hVzB; apply hAdd; apply shoff_wp_store64_step hm6; intro m7 hm7
          apply hSdivCall hWxB; apply hAdd; apply shoff_wp_store64_step hm7; intro m8 hm8
          apply hSdivCall hWyB; apply hAdd; apply shoff_wp_store64_step hm8; intro m9 hm9
          apply hSdivCall hWzB; apply hAdd; apply shoff_wp_store64_step hm9; intro m10 hm10
          have hFin :
              ((cell64 (outPtr + 8#64) (BitVec.ofNat 64 out.frameScale) ⋆
                cell64 (outPtr + 40#64) (BitVec.ofInt 64 out.ux) ⋆
                cell64 (outPtr + 48#64) (BitVec.ofInt 64 out.uy) ⋆
                cell64 (outPtr + 56#64) (BitVec.ofInt 64 out.uz) ⋆
                cell64 (outPtr + 64#64) (BitVec.ofInt 64 out.vx) ⋆
                cell64 (outPtr + 72#64) (BitVec.ofInt 64 out.vy) ⋆
                cell64 (outPtr + 80#64) (BitVec.ofInt 64 out.vz) ⋆
                cell64 (outPtr + 88#64) (BitVec.ofInt 64 out.wx) ⋆
                cell64 (outPtr + 96#64) (BitVec.ofInt 64 out.wy) ⋆
                cell64 (outPtr + 104#64) (BitVec.ofInt 64 out.wz)) ⋆ R) m10 := by
            dsimp only [out, shoffDraftPlane]
            rw [← hhEq]
            dsimp only [g, sraw, ux, uy, uz, vx, vy, vz, wx, wy, wz, hi, sc, ps] at hm10
            fperm hm10
          exact hHold.val 1#64 m10 ⟨fun _ => ⟨hFs1, hFs2⟩, fun _ => rfl⟩
            (fun _ => hFin) (fun h => absurd rfl h)

/-! ## 2b. Reusable Exact-Division Step Lemmas (Breaks Kernel Depth in Exports 5 & 6) -/

private theorem shoff_draft_sdiv_exact_step
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ptr off : BitVec 64} {a b : Int} {d : Nat}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (hLd : loadVal m i64 (ptr + off) = some (BitVec.ofInt 64 b))
    (hdPos : 0 < d) (hdLe : d ≤ 1024 * 1024)
    (habB : -(3 * 32768 * 1024 * 1024 : Int) ≤ a * b ∧ a * b ≤ 3 * 32768 * 1024 * 1024)
    (hFail : shoffSDivPos (a * b) d * (d : Int) ≠ a * b → Q (3#64, ()) m)
    (hOk : shoffSDivPos (a * b) d * (d : Int) = a * b →
      wp Γ Q X (k (BitVec.ofInt 64 (shoffSDivPos (a * b) d), ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var (BitVec.ofInt 64 (a * b)), Arg.var (BitVec.ofNat 64 d), ())
        fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.var (BitVec.ofNat 64 d), ()) } fun p_1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ptr, Arg.imm off, ()) } fun p_2 =>
          Expr.load i64 (Arg.var p_2.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var ld, ()) } fun p_3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                      args := (Arg.var p_1.fst, Arg.var p_3.fst, ()) } fun p_4 =>
          Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 3#64, ())) (k p)) m := by
  have habI : (BitVec.ofInt 64 (a * b)).toInt = a * b :=
    shoff_bv64_ofInt_toInt (by unfold vkabInI64; omega)
  have hdLt : d < 2 ^ 64 := by omega
  have hdInt : BitVec.ofNat 64 d = BitVec.ofInt 64 (d : Int) := (shoff_bv64_ofInt_ofNat d).symm
  apply wp_call_of_spec; apply hSdiv
  dsimp only [vals, Arg.val, shoffSDivPosSpec]
  refine ⟨by rw [habI]; omega, by rw [habI]; omega,
    by rw [shoff_bv64_ofNat_toNat hdLt]; exact hdPos, ?_⟩
  rw [habI, shoff_bv64_ofNat_toNat hdLt]
  apply shoff_wp_load64 hLd
  have hQMul : BitVec.ofInt 64 (shoffSDivPos (a * b) d) * BitVec.ofNat 64 d =
      BitVec.ofInt 64 (shoffSDivPos (a * b) d * (d : Int)) := by
    rw [hdInt, shoff_bv64_ofInt_mul]
  have hABMul : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
    shoff_bv64_ofInt_mul a b
  have hEqIff : BitVec.ofInt 64 (shoffSDivPos (a * b) d) * BitVec.ofNat 64 d =
      BitVec.ofInt 64 a * BitVec.ofInt 64 b ↔ shoffSDivPos (a * b) d * (d : Int) = a * b := by
    rw [hQMul, hABMul]
    exact shoff_bv64_ofInt_eq_iff (shoff_sdiv_mul_in64 (by omega)) (by unfold vkabInI64; omega)
  sym =>
    fsteps_nogrp
    · ftactic => exact mt hEqIff.mpr hc
    · ftactic => exact hOk (hEqIff.mp hc)

private theorem shoff_draft_load_sdiv_exact_step
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ptr off : BitVec 64} {a b : Int} {d : Nat}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (hLd : loadVal m i64 (ptr + off) = some (BitVec.ofInt 64 b))
    (hdPos : 0 < d) (hdLe : d ≤ 1024 * 1024)
    (habB : -(3 * 32768 * 1024 * 1024 : Int) ≤ a * b ∧ a * b ≤ 3 * 32768 * 1024 * 1024)
    (hFail : shoffSDivPos (a * b) d * (d : Int) ≠ a * b → Q (3#64, ()) m)
    (hOk : shoffSDivPos (a * b) d * (d : Int) = a * b →
      wp Γ Q X (k (BitVec.ofInt 64 (shoffSDivPos (a * b) d), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ptr, Arg.imm off, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofInt 64 a), Arg.var ld, ()) } fun p_1 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_1.fst, Arg.var (BitVec.ofNat 64 d), ())
        fun p_2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_2.fst, Arg.var (BitVec.ofNat 64 d), ()) } fun p_3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ptr, Arg.imm off, ()) } fun p_4 =>
          Expr.load i64 (Arg.var p_4.fst) fun ld2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var ld2, ()) } fun p_5 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                      args := (Arg.var p_3.fst, Arg.var p_5.fst, ()) } fun p_6 =>
          Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 3#64, ())) (k p_2)) m := by
  apply shoff_wp_load64 hLd
  change wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
    (Arg.var (BitVec.ofInt 64 a * BitVec.ofInt 64 b), Arg.var (BitVec.ofNat 64 d), ()) _) m
  rw [shoff_bv64_ofInt_mul]
  exact shoff_draft_sdiv_exact_step hSdiv hLd hdPos hdLe habB hFail hOk

private theorem shoff_draft_load3_sub_check_step
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr : BitVec 64} {cx cy cz qx qy qz : Int}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (lCx : loadVal m i64 (inPtr + 16#64) = some (BitVec.ofInt 64 cx))
    (lCy : loadVal m i64 (inPtr + 24#64) = some (BitVec.ofInt 64 cy))
    (lCz : loadVal m i64 (inPtr + 32#64) = some (BitVec.ofInt 64 cz))
    (hxIn : vkabInI64 (cx - qx)) (hyIn : vkabInI64 (cy - qy)) (hzIn : vkabInI64 (cz - qz))
    (hFailX : ¬ vkabInCoord (cx - qx) → Q (3#64, ()) m)
    (hFailY : ¬ vkabInCoord (cy - qy) → Q (3#64, ()) m)
    (hFailZ : ¬ vkabInCoord (cz - qz) → Q (3#64, ()) m)
    (hOk : vkabInCoord (cx - qx) → vkabInCoord (cy - qy) → vkabInCoord (cz - qz) →
      wp Γ Q X (k (BitVec.ofInt 64 (cx - qx), ()) (BitVec.ofInt 64 (cy - qy), ())
        (BitVec.ofInt 64 (cz - qz), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inPtr, Arg.imm 16#64, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var ld, Arg.var (BitVec.ofInt 64 qx), ()) } fun px =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 24#64, ()) } fun p_1 =>
      Expr.load i64 (Arg.var p_1.fst) fun ld_1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var ld_1, Arg.var (BitVec.ofInt 64 qy), ()) } fun py =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 32#64, ()) } fun p_2 =>
      Expr.load i64 (Arg.var p_2.fst) fun ld_2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var ld_2, Arg.var (BitVec.ofInt 64 qz), ()) } fun pz =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var px.fst, Arg.imm 16384#64, ()) } fun s1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var s1.fst, Arg.imm 32768#64, ()) } fun c1 =>
      Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var py.fst, Arg.imm 16384#64, ()) } fun s2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var s2.fst, Arg.imm 32768#64, ()) } fun c2 =>
      Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pz.fst, Arg.imm 16384#64, ()) } fun s3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var s3.fst, Arg.imm 32768#64, ()) } fun c3 =>
      Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3#64, ())) (k px py pz)) m := by
  sym =>
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lCx
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lCy
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lCz
    fsteps_nogrp
    · ftactic => rw [shoff_bv64_sub_shift_eq] at hc
                 exact hFailX (shoff_bv64_shift_fail hxIn (B := 16384) (by decide) hc)
    · ftactic => rw [shoff_bv64_sub_shift_eq] at hc
                 exact hFailY (shoff_bv64_shift_fail hyIn (B := 16384) (by decide) hc)
    · ftactic => rw [shoff_bv64_sub_shift_eq] at hc
                 exact hFailZ (shoff_bv64_shift_fail hzIn (B := 16384) (by decide) hc)
    ftactic =>
      rename_i bx by_
      rw [shoff_bv64_sub_shift_eq] at bx by_ hc
      have hox := shoff_bv64_shift_ok hxIn (B := 16384) (by decide) bx
      have hoy := shoff_bv64_shift_ok hyIn (B := 16384) (by decide) by_
      have hoz := shoff_bv64_shift_ok hzIn (B := 16384) (by decide) hc
      rw [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_sub, shoff_bv64_ofInt_sub]
      exact hOk hox hoy hoz

private theorem shoff_draft_add3_check_step
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {px py pz ax ay az : Int}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hxIn : vkabInI64 (px + ax)) (hyIn : vkabInI64 (py + ay)) (hzIn : vkabInI64 (pz + az))
    (hFailX : ¬ vkabInCoord (px + ax) → Q (3#64, ()) m)
    (hFailY : ¬ vkabInCoord (py + ay) → Q (3#64, ()) m)
    (hFailZ : ¬ vkabInCoord (pz + az) → Q (3#64, ()) m)
    (hOk : vkabInCoord (px + ax) → vkabInCoord (py + ay) → vkabInCoord (pz + az) →
      wp Γ Q X (k (BitVec.ofInt 64 (px + ax), ()) (BitVec.ofInt 64 (py + ay), ())
        (BitVec.ofInt 64 (pz + az), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofInt 64 px),
                            Arg.var (BitVec.ofInt 64 ax), ()) } fun cx =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 py),
                           Arg.var (BitVec.ofInt 64 ay), ()) } fun cy =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 pz),
                           Arg.var (BitVec.ofInt 64 az), ()) } fun cz =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var cx.fst, Arg.imm 16384#64, ()) } fun s1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var s1.fst, Arg.imm 32768#64, ()) } fun c1 =>
      Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var cy.fst, Arg.imm 16384#64, ()) } fun s2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var s2.fst, Arg.imm 32768#64, ()) } fun c2 =>
      Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var cz.fst, Arg.imm 16384#64, ()) } fun s3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var s3.fst, Arg.imm 32768#64, ()) } fun c3 =>
      Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3#64, ())) (k cx cy cz)) m := by
  sym =>
    fsteps_nogrp
    · ftactic => rw [shoff_bv64_add_shift_eq] at hc
                 exact hFailX (shoff_bv64_shift_fail hxIn (B := 16384) (by decide) hc)
    · ftactic => rw [shoff_bv64_add_shift_eq] at hc
                 exact hFailY (shoff_bv64_shift_fail hyIn (B := 16384) (by decide) hc)
    · ftactic => rw [shoff_bv64_add_shift_eq] at hc
                 exact hFailZ (shoff_bv64_shift_fail hzIn (B := 16384) (by decide) hc)
    ftactic =>
      rename_i bx by_
      rw [shoff_bv64_add_shift_eq] at bx by_ hc
      have hox := shoff_bv64_shift_ok hxIn (B := 16384) (by decide) bx
      have hoy := shoff_bv64_shift_ok hyIn (B := 16384) (by decide) by_
      have hoz := shoff_bv64_shift_ok hzIn (B := 16384) (by decide) hc
      rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_add, shoff_bv64_ofInt_add]
      exact hOk hox hoy hoz

/-! ## 3. Export 5 WP Proof: `brep_shoff_draft_plane_face` (`18`) -/

private theorem shoff_draft_plane_write_tail
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    {inPtr drPtr outPtr : BitVec 64} {s : VkabSurfModel} {dr : ShoffDraftSpecModel}
    {R : Mem 64 → Prop}
    (hOk : ShoffDraftPlaneOk s dr)
    (hRo : ∀ mR, R mR → ShoffSurfRoAt inPtr s mR ∧ ShoffDraftSpecRoAt drPtr dr mR)
    (hm2 : ((cell64 (outPtr + 8#64) (BitVec.ofNat 64 (shoffDraftPlane s dr).frameScale) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).ux) ⋆
        cell64 (outPtr + 48#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).uy) ⋆
        cell64 (outPtr + 56#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).uz) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).vx) ⋆
        cell64 (outPtr + 72#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).vy) ⋆
        cell64 (outPtr + 80#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).vz) ⋆
        cell64 (outPtr + 88#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).wx) ⋆
        cell64 (outPtr + 96#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).wy) ⋆
        cell64 (outPtr + 104#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).wz)) ⋆
      (((fun mx => ∃ w : BitVec 32, cell (t := i32) outPtr w mx) ⋆
        (fun mx => ∃ w : BitVec 32, cell (t := i32) (outPtr + 4#64) w mx) ⋆
        (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 16#64) w mx) ⋆
        (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 24#64) w mx) ⋆
        (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 32#64) w mx) ⋆
        (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 112#64) w mx) ⋆
        (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 120#64) w mx)) ⋆ R)) m2)
    (hRet : ∀ m', (ShoffSurfAt outPtr (shoffDraftPlane s dr) ⋆ R) m' → Q (1#64, ()) m') :
    let out := shoffDraftPlane s dr
    wp Γ Q X
      (Expr.load i32 (Arg.var inPtr) fun ld =>
      Expr.store (t := i32) (Arg.var ld) (Arg.var outPtr) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 4#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cx)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cy)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 32#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cz)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 112#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 120#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p) <|
      Expr.ret (Arg.imm 1#64, ())) m2 := by
  dsimp only
  have hOutRng := shoff_surf_inRange_of_valid (shoff_draft_plane_valid hOk)
  have lId2 := shoff_load32_frame (by fperm hm2 : (_ ⋆ R) m2) fun mx hx => (hRo mx hx).1.2.1
  let Frm :=
    (cell64 (outPtr + 8#64) (BitVec.ofNat 64 (shoffDraftPlane s dr).frameScale) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).ux) ⋆
     cell64 (outPtr + 48#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).uy) ⋆
     cell64 (outPtr + 56#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).uz) ⋆
     cell64 (outPtr + 64#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).vx) ⋆
     cell64 (outPtr + 72#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).vy) ⋆
     cell64 (outPtr + 80#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).vz) ⋆
     cell64 (outPtr + 88#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).wx) ⋆
     cell64 (outPtr + 96#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).wy) ⋆
     cell64 (outPtr + 104#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).wz)) ⋆ R
  have hm2' : ((fun mx => ∃ w : BitVec 32, cell (t := i32) outPtr w mx) ⋆
      ((fun mx => ∃ w : BitVec 32, cell (t := i32) (outPtr + 4#64) w mx) ⋆
       ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 16#64) w mx) ⋆
        ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 24#64) w mx) ⋆
         ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 32#64) w mx) ⋆
          ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 112#64) w mx) ⋆
           ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 120#64) w mx) ⋆ Frm))))))) m2 := by
    dsimp only [Frm]; fperm hm2
  have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
  apply shoff_wp_load32 lId2
  apply shoff_wp_store32_slot hm2'; intro m3 hm3
  apply hAdd; apply shoff_wp_store32_step hm3; intro m4 hm4
  apply hAdd; apply shoff_wp_store64_step hm4; intro m5 hm5
  apply hAdd; apply shoff_wp_store64_step hm5; intro m6 hm6
  apply hAdd; apply shoff_wp_store64_step hm6; intro m7 hm7
  apply hAdd
  obtain ⟨w1, hw1⟩ := shoff_sep_ex_l (shoff_sep_peel hm7)
  obtain ⟨st1, hm8'⟩ := store_cell64 0#64 hw1
  refine ⟨st1, ?_⟩
  have hm8 : (((((((cell (t := i32) outPtr (BitVec.ofNat 32 s.surfId) ⋆
      cell (t := i32) (outPtr + 4#64) 0#32) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).cx)) ⋆
      cell64 (outPtr + 24#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).cy)) ⋆
      cell64 (outPtr + 32#64) (BitVec.ofInt 64 (shoffDraftPlane s dr).cz)) ⋆
      cell64 (outPtr + 112#64) 0#64) ⋆
      ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 120#64) w mx) ⋆ Frm)))
      (storeMem m7 i64 (outPtr + 112#64) 0#64) := by fperm hm8'
  apply hAdd
  obtain ⟨w2, hw2⟩ := shoff_sep_ex_l (shoff_sep_peel hm8)
  obtain ⟨st2, hm9'⟩ := store_cell64 0#64 hw2
  refine ⟨st2, ?_⟩
  have hFin : (ShoffSurfAt outPtr (shoffDraftPlane s dr) ⋆ R)
      (storeMem (storeMem m7 i64 (outPtr + 112#64) 0#64) i64 (outPtr + 120#64) 0#64) := by
    apply shoff_sep_weaken_l _ (fun _ hC => ⟨hOutRng, hC⟩)
    dsimp only [Frm] at hm9'
    have hId : (shoffDraftPlane s dr).surfId = s.surfId := rfl
    have hKd : (shoffDraftPlane s dr).kind = 0 := rfl
    have hR1 : (shoffDraftPlane s dr).r1 = 0 := rfl
    have hR2 : (shoffDraftPlane s dr).r2 = 0 := rfl
    rw [hId, hKd, hR1, hR2]; fperm hm9'
  exact hRet _ hFin

/-- 18. **[EXPORT 5]** `brep_shoff_draft_plane_face`: complete two-way total-correctness
parting-plane planar face drafting WP proof. -/
public theorem shoff_draft_plane_face_wp (Γ : Env)
    (hChkS : Γ.Has "brep_shoff_check_surf" shoffCheckSurfSpec)
    (hChkD : Γ.Has "brep_shoff_check_draft_spec" shoffCheckDraftSpecSpec)
    (hIsqrt : Γ.Has "brep_shoff_isqrt_u64" shoffIsqrtU64Spec)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (hFrame : Γ.Has "brep_shoff_draft_plane_frame" shoffDraftPlaneFrameSpec) :
    ∀ xs m Q X, shoffDraftPlaneSpec xs m Q X →
      Func.wp Γ brep_shoff_draft_plane_face.body xs m Q X := by
  dsimp only [brep_shoff_draft_plane_face, shoffDraftPlaneSpec]
  rintro ⟨inPtr, drPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨s, dr, R, hInNe, hDrNe, hOutNe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_draft_plane_face_body]
    sym => fsteps_nogrp
  · dsimp only at hInNe hDrNe hOutNe hMem hRo hQ
    have hHold : ShoffHoldPost (∀ rc m',
        (rc = 1#64 ↔ ShoffDraftPlaneOk s dr) →
        (rc = 1#64 → (ShoffSurfAt outPtr (shoffDraftPlane s dr) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ ShoffDraftPlaneOk s dr → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (shoff_fail3_iff hN) (fun h => absurd h (by decide))
        (fun _ => ⟨rfl, hMem⟩)⟩
    have hSRo := shoff_frame_surf hMem fun mR hR => (hRo mR hR).1
    have hDrRo := shoff_draftSpec_frame hMem fun mR hR => (hRo mR hR).2
    dsimp only [Func.wp, brep_shoff_draft_plane_face_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChkS
        dsimp only [vals, Arg.val, shoffCheckSurfSpec]
        right; refine ⟨s, hInNe, hSRo, fun rcS hRcSIff _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hF3.val fun h => (mt hRcSIff.mpr hc) h.1
          ftactic =>
            have hSVal := hRcSIff.mp hc; clear hc hRcSIff
            sym =>
              fsteps_nogrp; ftactic => apply shoff_wp_load32 hSRo.2.2.1
              fsteps_nogrp
              · ftactic =>
                  have hNe : s.kind ≠ vkabSurfPlane := fun h0 => hc (by
                    apply BitVec.eq_of_toNat_eq
                    rw [shoff_bv32_zext64_toNat s.kind hSRo.1.2.1]; exact h0)
                  exact hF3.val fun h => hNe h.2.1
              ftactic =>
                have hKindP : s.kind = vkabSurfPlane := by
                  have := congrArg BitVec.toNat hc
                  rw [shoff_bv32_zext64_toNat s.kind hSRo.1.2.1] at this; exact this
                clear hc
                apply wp_call_of_spec; apply hChkD
                dsimp only [vals, Arg.val, shoffCheckDraftSpecSpec]
                right; refine ⟨dr, hDrNe, hDrRo, fun rcD hRcDIff _ => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hF3.val fun h => (mt hRcDIff.mpr hc) h.2.2.1
                  ftactic =>
                    have hDrVal := hRcDIff.mp hc; clear hc hRcDIff
                    have hSV' := hSVal; unfold VkabSurfValid at hSV'
                    rcases hSV' with ⟨_, _, _, _, hcxV, hcyV, hczV, _, _, _, _, _, _,
                      hwxV, hwyV, hwzV, _⟩
                    have hDV' := hDrVal; unfold ShoffDraftSpecValid at hDV'
                    rcases hDV' with ⟨hpartX, hpartY, hpartZ, hpxV, hpyV, hpzV,
                      hps1, hps2, _, hdnV, _, hdd1, hdd2⟩
                    have lwx := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lwy := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lwz := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lpx := hDrRo.2.2.2.2.2.2.2.2.2.1
                    have lpy := hDrRo.2.2.2.2.2.2.2.2.2.2.1
                    have lpz := hDrRo.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldx := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldy := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldz := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lps := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldn := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldd := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    sym =>
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldx
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwy
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldy
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwz
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldz
                      fsteps_nogrp
                      · ftactic =>
                          have hDotIff := shoff_bv64_dot3_eq_iff (A := 1024) (B := 1024) (R := 1)
                            hwxV hwyV hwzV hpxV hpyV hpzV
                            (by omega : -1 ≤ (0 : Int) ∧ (0 : Int) ≤ 1)
                            (by decide) (by decide)
                          exact hF3.val fun h => (mt hDotIff.mpr hc) h.2.2.2.1
                      ftactic =>
                        have hDotIff := shoff_bv64_dot3_eq_iff (A := 1024) (B := 1024) (R := 1)
                          hwxV hwyV hwzV hpxV hpyV hpzV
                          (by omega : -1 ≤ (0 : Int) ∧ (0 : Int) ≤ 1)
                          (by decide) (by decide)
                        have hPerp := hDotIff.mp hc; clear hc
                        sym =>
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldd
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldd
                          fsteps_nogrp
                          ftactic =>
                            let h2 := dr.dNum.natAbs * dr.dNum.natAbs +
                              dr.dDen.natAbs * dr.dDen.natAbs
                            let h := shoffIsqrt h2
                            dsimp only [shoffInDraft, shoffDraftBound,
                              vkabFrameScaleMax] at hdnV hdd2 hps2
                            have h2Lt : h2 < 2 ^ 32 := by
                              have h1 : dr.dNum.natAbs ≤ 1024 := by omega
                              have h2' : dr.dDen.natAbs ≤ 1024 := by omega
                              have := Nat.mul_le_mul h1 h1
                              have := Nat.mul_le_mul h2' h2'; dsimp only [h2]; omega
                            have h2Bv : BitVec.ofInt 64 dr.dNum * BitVec.ofInt 64 dr.dNum +
                                BitVec.ofInt 64 dr.dDen * BitVec.ofInt 64 dr.dDen =
                                BitVec.ofNat 64 h2 := by
                              simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add]
                              rw [← shoff_bv64_ofInt_ofNat]
                              congr 1; dsimp only [h2]
                              have h1 := shoff_natAbs_sq dr.dNum
                              have h2' := shoff_natAbs_sq dr.dDen
                              omega
                            have hhLe : h ≤ 65536 := by
                              have h1 := (shoff_isqrt_spec h2Lt).1
                              change h * h ≤ h2 at h1
                              by_cases hgt : 65536 < h
                              · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
                              · omega
                            rw [h2Bv]
                            apply wp_call_of_spec; apply hIsqrt
                            dsimp only [vals, Arg.val, shoffIsqrtU64Spec]
                            refine ⟨by rw [shoff_bv64_ofNat_toNat (by omega)]; exact h2Lt, ?_⟩
                            rw [shoff_bv64_ofNat_toNat (by omega)]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h0 : h = 0 := by
                                    have := congrArg BitVec.toNat hc
                                    rw [shoff_bv64_ofNat_toNat (by omega)] at this; exact this
                                  exact hF3.val fun hv => by
                                    have := hv.2.2.2.2.2.1; dsimp only [h, h2] at h0; omega
                              · ftactic =>
                                  rw [Nat.mod_eq_of_lt (by omega),
                                      show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc
                                  exact hF3.val fun hv => by
                                    have := hv.2.2.2.2.2.2.1
                                    unfold vkabFrameScaleMax at this
                                    dsimp only [h, h2] at hc; omega
                              · ftactic =>
                                  have hNe : h * h ≠ h2 := fun heq => hc (by
                                    apply BitVec.eq_of_toNat_eq
                                    have hSqLt : h * h < 2 ^ 64 := by
                                      have := Nat.mul_le_mul hhLe hhLe; omega
                                    rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
                                        shoff_bv64_ofNat_toNat (by omega),
                                        Nat.mod_eq_of_lt hSqLt]
                                    exact heq)
                                  exact hF3.val fun hv => hNe hv.2.2.2.2.1
                              ftactic =>
                                rename_i hhNe0 hhLeC
                                have hh1 : 1 ≤ h := by
                                  have h0 : h ≠ 0 := fun h0 => hhNe0 (by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [shoff_bv64_ofNat_toNat (by omega)]; exact h0)
                                  omega
                                have hh2' : h ≤ 1024 := by
                                  rw [Nat.mod_eq_of_lt (by omega),
                                      show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hhLeC
                                  omega
                                have hhSq : h * h = h2 := by
                                  have := congrArg BitVec.toNat hc
                                  have hSqLt : h * h < 2 ^ 64 := by
                                    have := Nat.mul_le_mul hhLe hhLe; omega
                                  rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
                                      shoff_bv64_ofNat_toNat (by omega),
                                      Nat.mod_eq_of_lt hSqLt] at this
                                  exact this
                                clear hhNe0 hhLeC hc
                                sym =>
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lps
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lps
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.1
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lpx
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 ldx
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.1
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lpy
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 ldy
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.1
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lpz
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 ldz
                                  fsteps_nogrp; ftactic => apply shoff_wp_load64 ldx
                                  fsteps_nogrp
                                  ftactic =>
                                    let ps2 := dr.pullS * dr.pullS
                                    let proj := (s.cx - dr.partX) * dr.pullX +
                                      (s.cy - dr.partY) * dr.pullY +
                                      (s.cz - dr.partZ) * dr.pullZ
                                    have hPs2Pos : 1 ≤ ps2 := Nat.mul_pos hps1 hps1
                                    have hPs2Le : ps2 ≤ 1024 * 1024 := Nat.mul_le_mul hps2 hps2
                                    have hPs2Bv :
                                        BitVec.ofNat 64 dr.pullS * BitVec.ofNat 64 dr.pullS =
                                        BitVec.ofNat 64 ps2 := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
                                          shoff_bv64_ofNat_toNat (by omega),
                                          Nat.mod_eq_of_lt (by omega)]
                                    have hProjB : -(3 * 32768 * 1024 : Int) ≤ proj ∧
                                        proj ≤ 3 * 32768 * 1024 := by
                                      unfold vkabInCoord vkabCoordBound at hcxV hcyV hczV
                                      unfold vkabInCoord vkabCoordBound at hpartX hpartY hpartZ
                                      unfold vkabInFrame vkabFrameScaleMaxI at hpxV hpyV hpzV
                                      have p1 := shoff_in_range_prod (A := 32768) (B := 1024)
                                        (a := s.cx - dr.partX) (b := dr.pullX) (by omega) hpxV
                                      have p2 := shoff_in_range_prod (A := 32768) (B := 1024)
                                        (a := s.cy - dr.partY) (b := dr.pullY) (by omega) hpyV
                                      have p3 := shoff_in_range_prod (A := 32768) (B := 1024)
                                        (a := s.cz - dr.partZ) (b := dr.pullZ) (by omega) hpzV
                                      dsimp only [proj]; omega
                                    have hPpxB := shoff_in_range_prod hProjB (B := 1024)
                                      (by unfold vkabInFrame vkabFrameScaleMaxI at hpxV; exact hpxV)
                                    have hPpyB := shoff_in_range_prod hProjB (B := 1024)
                                      (by unfold vkabInFrame vkabFrameScaleMaxI at hpyV; exact hpyV)
                                    have hPpzB := shoff_in_range_prod hProjB (B := 1024)
                                      (by unfold vkabInFrame vkabFrameScaleMaxI at hpzV; exact hpzV)
                                    have hProjBv :
                                        (BitVec.ofInt 64 s.cx - BitVec.ofInt 64 dr.partX) *
                                          BitVec.ofInt 64 dr.pullX +
                                        (BitVec.ofInt 64 s.cy - BitVec.ofInt 64 dr.partY) *
                                          BitVec.ofInt 64 dr.pullY +
                                        (BitVec.ofInt 64 s.cz - BitVec.ofInt 64 dr.partZ) *
                                          BitVec.ofInt 64 dr.pullZ =
                                        BitVec.ofInt 64 proj := by
                                      simp only [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_mul,
                                        shoff_bv64_ofInt_add, proj]
                                    rw [hPs2Bv, hProjBv, shoff_bv64_ofInt_mul]; dsimp only
                                    apply shoff_draft_sdiv_exact_step hSdiv
                                      ldx hPs2Pos hPs2Le hPpxB
                                      (fun hNe => hF3.val fun hv => hNe hv.2.2.2.2.2.2.2.1)
                                    intro hQxEq
                                    apply shoff_draft_load_sdiv_exact_step hSdiv
                                      ldy hPs2Pos hPs2Le hPpyB
                                      (fun hNe => hF3.val fun hv => hNe hv.2.2.2.2.2.2.2.2.1)
                                    intro hQyEq
                                    apply shoff_draft_load_sdiv_exact_step hSdiv
                                      ldz hPs2Pos hPs2Le hPpzB
                                      (fun hNe => hF3.val fun hv => hNe hv.2.2.2.2.2.2.2.2.2.1)
                                    intro hQzEq
                                    let hx := s.cx - shoffSDivPos (proj * dr.pullX) ps2
                                    let hy := s.cy - shoffSDivPos (proj * dr.pullY) ps2
                                    let hz := s.cz - shoffSDivPos (proj * dr.pullZ) ps2
                                    have hhxIn : vkabInI64 hx := by
                                      have := shoff_sdiv_pos_bound
                                        (v := proj * dr.pullX) (d := ps2) hPs2Pos
                                      dsimp only [vkabInCoord, vkabCoordBound] at hcxV
                                      unfold vkabInI64; dsimp only [hx]; omega
                                    have hhyIn : vkabInI64 hy := by
                                      have := shoff_sdiv_pos_bound
                                        (v := proj * dr.pullY) (d := ps2) hPs2Pos
                                      dsimp only [vkabInCoord, vkabCoordBound] at hcyV
                                      unfold vkabInI64; dsimp only [hy]; omega
                                    have hhzIn : vkabInI64 hz := by
                                      have := shoff_sdiv_pos_bound
                                        (v := proj * dr.pullZ) (d := ps2) hPs2Pos
                                      dsimp only [vkabInCoord, vkabCoordBound] at hczV
                                      unfold vkabInI64; dsimp only [hz]; omega
                                    dsimp only
                                    apply shoff_draft_load3_sub_check_step
                                      hSRo.2.2.2.2.1 hSRo.2.2.2.2.2.1 hSRo.2.2.2.2.2.2.1
                                      hhxIn hhyIn hhzIn
                                      (fun h => hF3.val fun hv => h hv.2.2.2.2.2.2.2.2.2.2.1)
                                      (fun h => hF3.val fun hv => h hv.2.2.2.2.2.2.2.2.2.2.2.1)
                                      (fun h => hF3.val fun hv => h hv.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                    intro hhxOk hhyOk hhzOk
                                    dsimp only
                                    let RestS : Mem 64 → Prop :=
                                      (fun mx => ∃ w : BitVec 32, cell (t := i32) outPtr w mx) ⋆
                                      (fun mx => ∃ w : BitVec 32,
                                        cell (t := i32) (outPtr + 4#64) w mx) ⋆
                                      (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 16#64) w mx) ⋆
                                      (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 24#64) w mx) ⋆
                                      (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 32#64) w mx) ⋆
                                      (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 112#64) w mx) ⋆
                                      (fun mx => ∃ w : BitVec 64, cell64 (outPtr + 120#64) w mx)
                                    let Rrem : Mem 64 → Prop := RestS ⋆ R
                                    have hSplitS : ShoffSurfSlot outPtr =
                                        ((ShoffWord64Slots (outPtr + 8#64) 1 ⋆
                                          ShoffWord64Slots (outPtr + 40#64) 9) ⋆ RestS) := by
                                      rw [shoff_surfSlot_eq, shoff_word64Slots_9_eq]
                                      simp only [ShoffWord64Slots, BitVec.add_assoc, RestS]
                                      have e48 : (40#64 : BitVec 64) + 8#64 = 48#64 := rfl
                                      have e56 : (40#64 : BitVec 64) + 16#64 = 56#64 := rfl
                                      have e64 : (40#64 : BitVec 64) + 24#64 = 64#64 := rfl
                                      have e72 : (40#64 : BitVec 64) + 32#64 = 72#64 := rfl
                                      have e80 : (40#64 : BitVec 64) + 40#64 = 80#64 := rfl
                                      have e88 : (40#64 : BitVec 64) + 48#64 = 88#64 := rfl
                                      have e96 : (40#64 : BitVec 64) + 56#64 = 96#64 := rfl
                                      have e104 : (40#64 : BitVec 64) + 64#64 = 104#64 := rfl
                                      simp only [e48, e56, e64, e72, e80, e88, e96, e104]
                                      funext mx
                                      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                                    apply wp_call_of_spec; apply hFrame
                                    dsimp only [vals, Arg.val, shoffDraftPlaneFrameSpec]
                                    refine ⟨s, dr, Rrem, hSVal, hDrVal,
                                      by rw [shoff_bv64_ofNat_toNat (by omega)],
                                      by rw [shoff_bv64_ofNat_toNat (by omega)]; exact hhSq,
                                      by rw [shoff_bv64_ofNat_toNat (by omega)]; exact hh1,
                                      by rw [shoff_bv64_ofNat_toNat (by omega)]
                                         unfold vkabFrameScaleMax; exact hh2',
                                      by rw [hSplitS] at hMem; dsimp only [Rrem]; fperm hMem,
                                      fun mR hRr =>
                                        ⟨shoff_frame_surf hRr fun mx hx => (hRo mx hx).1,
                                         shoff_draftSpec_frame hRr fun mx hx => (hRo mx hx).2⟩,
                                      fun frc m2 hFrcIff hFrcOk hFrcFail => ?_⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have ⟨hEq3, hS2⟩ := hFrcFail hc
                                          subst hEq3
                                          have hRest : (ShoffSurfSlot outPtr ⋆ R) m2 := by
                                            rw [hSplitS]; dsimp only [Rrem] at hS2; fperm hS2
                                          exact hHold.val 3#64 m2
                                            (shoff_fail3_iff fun hv =>
                                              (mt hFrcIff.mpr hc) hv.2.2.2.2.2.2.2.2.2.2.2.2.2)
                                            (fun h => absurd h (by decide)) (fun _ => ⟨rfl, hRest⟩)
                                      ftactic =>
                                        have hFsOk := hFrcIff.mp hc
                                        have hm2 := hFrcOk hc
                                        have hOk : ShoffDraftPlaneOk s dr :=
                                          ⟨hSVal, hKindP, hDrVal, hPerp, hhSq, hh1,
                                            by dsimp only [vkabFrameScaleMax]; exact hh2',
                                            hQxEq, hQyEq, hQzEq, hhxOk, hhyOk, hhzOk,
                                            hFsOk.1, hFsOk.2⟩
                                        exact shoff_draft_plane_write_tail hOk hRo hm2 fun m' hm' =>
                                          hHold.val 1#64 m' ⟨fun _ => hOk, fun _ => rfl⟩
                                            (fun _ => hm') (fun h => absurd rfl h)

/-! ## 4. Export 6 WP Proof: `brep_shoff_draft_cyl_to_cone` (`19`) -/

private theorem shoff_draft_cyl_write_out
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr drPtr outPtr : BitVec 64}
    {s : VkabSurfModel} {dr : ShoffDraftSpecModel} {hBot hTop : Int}
    {R : Mem 64 → Prop}
    (hMem : (ShoffDraftConeOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → ShoffSurfRoAt inPtr s mR ∧ ShoffDraftSpecRoAt drPtr dr mR)
    (hOk : ShoffDraftCylToConeOk s dr hBot hTop)
    (hRet : ∀ m', (ShoffDraftConeOutAt outPtr (shoffDraftCylToCone s dr hBot hTop) ⋆ R) m' →
      Q (1#64, ()) m') :
    let out := shoffDraftCylToCone s dr hBot hTop
    wp Γ Q X
      (Expr.load i32 (Arg.var inPtr) fun ld =>
      Expr.store (t := i32) (Arg.var ld) (Arg.var outPtr) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 4#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i32) (Arg.imm 2#32) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 s.frameScale)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cone.cx)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cone.cy)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 32#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cone.cz)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 40#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 40#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 48#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 48#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 56#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 56#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.group (sig := [[]])
        (fun _Js =>
          Blocks.cons
            (fun () =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 112#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 dr.dNum.natAbs)) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var drPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 120#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 128#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cPartX)) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 136#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cPartY)) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 144#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.cPartZ)) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 152#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.rBotNum)) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 160#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 out.rTopNum)) (Arg.var p) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var drPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var outPtr, Arg.imm 168#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
              Expr.ret (Arg.imm 1#64, ()))
            Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var drPtr, Arg.imm 56#64, ()) } fun ⟨p, ⟨⟩⟩ =>
          Expr.load i64 (Arg.var p) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 .bool rfl,
                      args := (Arg.var ld, Arg.imm 0#64, ()) } fun ⟨p, ⟨⟩⟩ =>
          Expr.jnz (Arg.var p)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.imm 0#64, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 64#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var p) (Arg.var p_1) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 72#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.imm 0#64, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 72#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var p) (Arg.var p_1) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 80#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.imm 0#64, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 80#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var p) (Arg.var p_1) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 88#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.imm 0#64, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 88#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var p) (Arg.var p_1) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 96#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.imm 0#64, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 96#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var p) (Arg.var p_1) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.imm 0#64, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 104#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var p) (Arg.var p_1) <|
            Expr.jump Js.1 ())
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var inPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 72#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 72#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 80#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 80#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 88#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 88#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 96#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 96#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var inPtr, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.load i64 (Arg.var p) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
            Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
            Expr.jump Js.1 ()))) m := by
  dsimp only
  let out := shoffDraftCylToCone s dr hBot hTop
  have hConeRng := shoff_surf_inRange_of_valid (shoff_draft_cyl_to_cone_valid hOk)
  have hOutRng : vkabInI64 out.cPartX ∧ vkabInI64 out.cPartY ∧ vkabInI64 out.cPartZ ∧
      vkabInI64 out.rBotNum ∧ vkabInI64 out.rTopNum ∧ out.rDen < 2 ^ 64 := by
    have hpx := hOk.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpy := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpz := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdd1 := hOk.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hdd2 := hOk.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2
    have hdnB := hOk.2.2.1.2.2.2.2.2.2.2.2.2.1
    have hr1B := hOk.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbB := hOk.2.2.2.2.1
    have htB := hOk.2.2.2.2.2.1
    dsimp only [vkabInCoord, vkabCoordBound, shoffInDraft,
      shoffDraftBound] at hpx hpy hpz hdd2 hdnB hr1B hbB htB
    have p1 := shoff_in_range_prod (A := 16384) (B := 1024) hr1B
      (by omega : -1024 ≤ dr.dDen ∧ dr.dDen ≤ 1024)
    have p2 := shoff_in_range_prod (A := 16384) (B := 1024) hbB hdnB
    have p3 := shoff_in_range_prod (A := 16384) (B := 1024) htB hdnB
    unfold vkabInI64; dsimp only [out, shoffDraftCylToCone] at hpx hpy hpz ⊢; omega
  have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
  have hSub0 : ∀ {a : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (0#64 - a, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.imm 0#64, Arg.var a, ()) } k') mx := fun h => h
  have hm0 : ((fun mx => ∃ w : BitVec 32, cell (t := i32) outPtr w mx) ⋆
      ((fun mx => ∃ w : BitVec 32, cell (t := i32) (outPtr + 4#64) w mx) ⋆
       ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 8#64) w mx) ⋆
        ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 16#64) w mx) ⋆
         ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 24#64) w mx) ⋆
          ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 32#64) w mx) ⋆
           ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 40#64) w mx) ⋆
            ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 48#64) w mx) ⋆
             ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 56#64) w mx) ⋆
              ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 64#64) w mx) ⋆
               ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 72#64) w mx) ⋆
                ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 80#64) w mx) ⋆
                 ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 88#64) w mx) ⋆
                  ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 96#64) w mx) ⋆
                   ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 104#64) w mx) ⋆
                    ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 112#64) w mx) ⋆
                     ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 120#64) w mx) ⋆
                      ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 128#64) w mx) ⋆
                       ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 136#64) w mx) ⋆
                        ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 144#64) w mx) ⋆
                         ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 152#64) w mx) ⋆
                          ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 160#64) w mx) ⋆
                           ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 168#64) w mx) ⋆
                            R))))))))))))))))))))))) m := by
    unfold ShoffDraftConeOutSlot at hMem
    rw [shoff_surfSlot_eq, shoff_word64Slots_6_eq] at hMem
    simp only [BitVec.add_assoc] at hMem
    have e136 : (128#64 : BitVec 64) + 8#64 = 136#64 := rfl
    have e144 : (128#64 : BitVec 64) + 16#64 = 144#64 := rfl
    have e152 : (128#64 : BitVec 64) + 24#64 = 152#64 := rfl
    have e160 : (128#64 : BitVec 64) + 32#64 = 160#64 := rfl
    have e168 : (128#64 : BitVec 64) + 40#64 = 168#64 := rfl
    simp only [e136, e144, e152, e160, e168] at hMem; fperm hMem
  have hSRo0 := shoff_frame_surf hMem fun mR hR => (hRo mR hR).1
  apply shoff_wp_load32 hSRo0.2.1
  apply shoff_wp_store32_slot hm0; intro m1 hm1; apply hAdd
  obtain ⟨w1, hw1⟩ := shoff_sep_ex_l (shoff_sep_peel hm1)
  obtain ⟨st1, hm2'⟩ := shoff_store_cell32 2#32 hw1
  refine ⟨st1, ?_⟩
  have hm2 : ((cell (t := i32) outPtr (BitVec.ofNat 32 s.surfId) ⋆
      cell (t := i32) (outPtr + 4#64) 2#32) ⋆
      ((fun mx => ∃ w, cell64 (outPtr + 8#64) w mx) ⋆
       ((fun mx => ∃ w, cell64 (outPtr + 16#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (outPtr + 24#64) w mx) ⋆
         ((fun mx => ∃ w, cell64 (outPtr + 32#64) w mx) ⋆
          ((fun mx => ∃ w, cell64 (outPtr + 40#64) w mx) ⋆
           ((fun mx => ∃ w, cell64 (outPtr + 48#64) w mx) ⋆
            ((fun mx => ∃ w, cell64 (outPtr + 56#64) w mx) ⋆
             ((fun mx => ∃ w, cell64 (outPtr + 64#64) w mx) ⋆
              ((fun mx => ∃ w, cell64 (outPtr + 72#64) w mx) ⋆
               ((fun mx => ∃ w, cell64 (outPtr + 80#64) w mx) ⋆
                ((fun mx => ∃ w, cell64 (outPtr + 88#64) w mx) ⋆
                 ((fun mx => ∃ w, cell64 (outPtr + 96#64) w mx) ⋆
                  ((fun mx => ∃ w, cell64 (outPtr + 104#64) w mx) ⋆
                   ((fun mx => ∃ w, cell64 (outPtr + 112#64) w mx) ⋆
                    ((fun mx => ∃ w, cell64 (outPtr + 120#64) w mx) ⋆
                     ((fun mx => ∃ w, cell64 (outPtr + 128#64) w mx) ⋆
                      ((fun mx => ∃ w, cell64 (outPtr + 136#64) w mx) ⋆
                       ((fun mx => ∃ w, cell64 (outPtr + 144#64) w mx) ⋆
                        ((fun mx => ∃ w, cell64 (outPtr + 152#64) w mx) ⋆
                         ((fun mx => ∃ w, cell64 (outPtr + 160#64) w mx) ⋆
                          ((fun mx => ∃ w, cell64 (outPtr + 168#64) w mx) ⋆
                           R))))))))))))))))))))))
      (storeMem m1 i32 (outPtr + 4#64) 2#32) := by fperm hm2'
  apply hAdd; apply shoff_wp_store64_step hm2; intro m3 hm3
  apply hAdd; apply shoff_wp_store64_step hm3; intro m4 hm4
  apply hAdd; apply shoff_wp_store64_step hm4; intro m5 hm5
  apply hAdd; apply shoff_wp_store64_step hm5; intro m6 hm6
  apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm6 : (_ ⋆ R) m6) fun _ hR =>
    (hRo _ hR).1.2.2.2.2.2.2.2.1)
  apply hAdd; apply shoff_wp_store64_step hm6; intro m7 hm7
  apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm7 : (_ ⋆ R) m7) fun _ hR =>
    (hRo _ hR).1.2.2.2.2.2.2.2.2.1)
  apply hAdd; apply shoff_wp_store64_step hm7; intro m8 hm8
  apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm8 : (_ ⋆ R) m8) fun _ hR =>
    (hRo _ hR).1.2.2.2.2.2.2.2.2.2.1)
  apply hAdd; apply shoff_wp_store64_step hm8; intro m9 hm9
  let Pre9 : Mem 64 → Prop :=
    cell (t := i32) outPtr (BitVec.ofNat 32 s.surfId) ⋆
    cell (t := i32) (outPtr + 4#64) 2#32 ⋆
    cell64 (outPtr + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
    cell64 (outPtr + 16#64) (BitVec.ofInt 64 out.cone.cx) ⋆
    cell64 (outPtr + 24#64) (BitVec.ofInt 64 out.cone.cy) ⋆
    cell64 (outPtr + 32#64) (BitVec.ofInt 64 out.cone.cz) ⋆
    cell64 (outPtr + 40#64) (BitVec.ofInt 64 s.ux) ⋆
    cell64 (outPtr + 48#64) (BitVec.ofInt 64 s.uy) ⋆
    cell64 (outPtr + 56#64) (BitVec.ofInt 64 s.uz)
  let Mid6 : Mem 64 → Prop :=
    cell64 (outPtr + 64#64) (BitVec.ofInt 64 out.cone.vx) ⋆
    cell64 (outPtr + 72#64) (BitVec.ofInt 64 out.cone.vy) ⋆
    cell64 (outPtr + 80#64) (BitVec.ofInt 64 out.cone.vz) ⋆
    cell64 (outPtr + 88#64) (BitVec.ofInt 64 out.cone.wx) ⋆
    cell64 (outPtr + 96#64) (BitVec.ofInt 64 out.cone.wy) ⋆
    cell64 (outPtr + 104#64) (BitVec.ofInt 64 out.cone.wz)
  let Post8 : Mem 64 → Prop :=
    ((fun mx => ∃ w, cell64 (outPtr + 112#64) w mx) ⋆
     ((fun mx => ∃ w, cell64 (outPtr + 120#64) w mx) ⋆
      ((fun mx => ∃ w, cell64 (outPtr + 128#64) w mx) ⋆
       ((fun mx => ∃ w, cell64 (outPtr + 136#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (outPtr + 144#64) w mx) ⋆
         ((fun mx => ∃ w, cell64 (outPtr + 152#64) w mx) ⋆
          ((fun mx => ∃ w, cell64 (outPtr + 160#64) w mx) ⋆
           ((fun mx => ∃ w, cell64 (outPtr + 168#64) w mx) ⋆ R))))))))
  apply wp_join_group (ts := []) (P := fun () mx => ((Pre9 ⋆ Mid6) ⋆ Post8) mx)
  · rintro _J ⟨⟩ m15 hm15
    apply hAdd; apply shoff_wp_store64_step hm15; intro m16 hm16
    apply hAdd; apply shoff_wp_load64 (shoff_load64_frame
      (by fperm hm16 : (_ ⋆ R) m16)
      fun _ hR => (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    apply hAdd; apply shoff_wp_store64_step hm16; intro m17 hm17
    apply hAdd; apply shoff_wp_store64_step hm17; intro m18 hm18
    apply hAdd; apply shoff_wp_store64_step hm18; intro m19 hm19
    apply hAdd; apply shoff_wp_store64_step hm19; intro m20 hm20
    apply hAdd; apply shoff_wp_store64_step hm20; intro m21 hm21
    apply hAdd; apply shoff_wp_store64_step hm21; intro m22 hm22
    apply hAdd; apply shoff_wp_load64 (shoff_load64_frame
      (by fperm hm22 : (_ ⋆ R) m22)
      fun _ hR => (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    apply hAdd; apply shoff_wp_store64_step hm22; intro m23 hm23
    have hDDenEq : BitVec.ofInt 64 dr.dDen = BitVec.ofNat 64 dr.dDen.toNat := by
      have h1 := hOk.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← shoff_bv64_ofInt_ofNat]; congr 1; omega
    have hR1Eq : BitVec.ofNat 64 dr.dNum.natAbs = BitVec.ofInt 64 out.cone.r1 :=
      (shoff_bv64_ofInt_ofNat _).symm
    rw [hR1Eq] at hm23
    have hC1 : (ShoffSurfAt outPtr out.cone ⋆
        ((cell64 (outPtr + 128#64) (BitVec.ofInt 64 out.cPartX) ⋆
          cell64 (outPtr + 136#64) (BitVec.ofInt 64 out.cPartY) ⋆
          cell64 (outPtr + 144#64) (BitVec.ofInt 64 out.cPartZ) ⋆
          cell64 (outPtr + 152#64) (BitVec.ofInt 64 out.rBotNum) ⋆
          cell64 (outPtr + 160#64) (BitVec.ofInt 64 out.rTopNum) ⋆
          cell64 (outPtr + 168#64) (BitVec.ofNat 64 out.rDen)) ⋆ R)) m23 := by
      apply shoff_sep_weaken_l _ (fun _ hS => ⟨hConeRng, hS⟩)
      dsimp only [Pre9, Mid6, out, shoffDraftCylToCone] at hm23 ⊢
      rw [← hDDenEq]; fperm hm23
    have hFin : (ShoffDraftConeOutAt outPtr out ⋆ R) m23 :=
      shoff_sep_weaken_l (by fperm hC1) fun _ hC =>
        ⟨hOutRng.1, hOutRng.2.1, hOutRng.2.2.1, hOutRng.2.2.2.1, hOutRng.2.2.2.2.1,
         hOutRng.2.2.2.2.2, hC⟩
    exact hRet m23 hFin
  · intro _J _hJ
    apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm9 : (_ ⋆ R) m9)
      fun _ hR => (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hdnIn : vkabInI64 dr.dNum := by
      have := hOk.2.2.1.2.2.2.2.2.2.2.2.2.1
      unfold shoffInDraft shoffDraftBound at this; unfold vkabInI64; omega
    have hNeg : ∀ x : Int, 0#64 - BitVec.ofInt 64 x = BitVec.ofInt 64 (-x) := fun x => by
      rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, shoff_bv64_ofInt_sub, Int.zero_sub]
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hdnIn] at hc
          have hPos : 0 < dr.dNum := by simpa using hc
          apply shoff_wp_load64 (shoff_load64_frame (by fperm hm9 : (_ ⋆ R) m9)
            fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.1)
          apply hSub0; apply hAdd; apply shoff_wp_store64_step hm9; intro m10 hm10
          apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm10 : (_ ⋆ R) m10)
            fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.1)
          apply hSub0; apply hAdd; apply shoff_wp_store64_step hm10; intro m11 hm11
          apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm11 : (_ ⋆ R) m11)
            fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.1)
          apply hSub0; apply hAdd; apply shoff_wp_store64_step hm11; intro m12 hm12
          apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm12 : (_ ⋆ R) m12)
            fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          apply hSub0; apply hAdd; apply shoff_wp_store64_step hm12; intro m13 hm13
          apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm13 : (_ ⋆ R) m13)
            fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          apply hSub0; apply hAdd; apply shoff_wp_store64_step hm13; intro m14 hm14
          apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm14 : (_ ⋆ R) m14)
            fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          apply hSub0; apply hAdd; apply shoff_wp_store64_step hm14; intro m15 hm15
          apply _hJ () m15
          rw [hNeg, hNeg, hNeg, hNeg, hNeg, hNeg] at hm15
          have hM6 : out.cone.vx = -s.vx ∧ out.cone.vy = -s.vy ∧ out.cone.vz = -s.vz ∧
              out.cone.wx = -s.wx ∧ out.cone.wy = -s.wy ∧ out.cone.wz = -s.wz := by
            dsimp only [out, shoffDraftCylToCone]; rw [ite_eq_left hPos]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          dsimp only [Pre9, Mid6, Post8]
          rw [hM6.1, hM6.2.1, hM6.2.2.1, hM6.2.2.2.1, hM6.2.2.2.2.1, hM6.2.2.2.2.2]
          dsimp only at hm15; fperm hm15
      ftactic =>
        rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hdnIn] at hc
        have hNotPos : ¬ (0 < dr.dNum) := by simpa using hc
        apply shoff_wp_load64 (shoff_load64_frame (by fperm hm9 : (_ ⋆ R) m9)
          fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.1)
        apply hAdd; apply shoff_wp_store64_step hm9; intro m10 hm10
        apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm10 : (_ ⋆ R) m10)
          fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.1)
        apply hAdd; apply shoff_wp_store64_step hm10; intro m11 hm11
        apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm11 : (_ ⋆ R) m11)
          fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply hAdd; apply shoff_wp_store64_step hm11; intro m12 hm12
        apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm12 : (_ ⋆ R) m12)
          fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply hAdd; apply shoff_wp_store64_step hm12; intro m13 hm13
        apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm13 : (_ ⋆ R) m13)
          fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply hAdd; apply shoff_wp_store64_step hm13; intro m14 hm14
        apply hAdd; apply shoff_wp_load64 (shoff_load64_frame (by fperm hm14 : (_ ⋆ R) m14)
          fun _ hR => (hRo _ hR).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        apply hAdd; apply shoff_wp_store64_step hm14; intro m15 hm15
        apply _hJ () m15
        have hM6 : out.cone.vx = s.vx ∧ out.cone.vy = s.vy ∧ out.cone.vz = s.vz ∧
            out.cone.wx = s.wx ∧ out.cone.wy = s.wy ∧ out.cone.wz = s.wz := by
          dsimp only [out, shoffDraftCylToCone]; rw [ite_eq_right hNotPos]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        dsimp only [Pre9, Mid6, Post8]
        rw [hM6.1, hM6.2.1, hM6.2.2.1, hM6.2.2.2.1, hM6.2.2.2.2.1, hM6.2.2.2.2.2]
        fperm hm15

private theorem shoff_draft_cyl_proj_bvs
    (s : VkabSurfModel) (dr : ShoffDraftSpecModel) (hBot hTop : BitVec 64)
    (hsc1 : 1 ≤ s.frameScale) (hsc2 : s.frameScale ≤ 1024)
    (hcxV : vkabInCoord s.cx) (hcyV : vkabInCoord s.cy) (hczV : vkabInCoord s.cz)
    (hwxV : vkabInFrame s.wx) (hwyV : vkabInFrame s.wy) (hwzV : vkabInFrame s.wz)
    (hr1V : vkabInCoord s.r1)
    (hpartX : vkabInCoord dr.partX) (hpartY : vkabInCoord dr.partY)
    (hpartZ : vkabInCoord dr.partZ)
    (hdnV : shoffInDraft dr.dNum) (hdnNe0 : dr.dNum ≠ 0)
    (hdd1 : 1 ≤ dr.dDen) (hdd2 : dr.dDen ≤ shoffDraftBound)
    (hbB : vkabInCoord hBot.toInt) (htB : vkabInCoord hTop.toInt) :
    let rBot := s.r1 * dr.dDen - hBot.toInt * dr.dNum
    let rTop := s.r1 * dr.dDen - hTop.toInt * dr.dNum
    let sc2 := s.frameScale * s.frameScale
    let proj := (s.cx - dr.partX) * s.wx +
      (s.cy - dr.partY) * s.wy + (s.cz - dr.partZ) * s.wz
    let sgn : Int := if 0 < dr.dNum then 1 else -1
    let absDn : Nat := dr.dNum.natAbs
    let numA := sgn * s.r1 * dr.dDen
    let denA := absDn * s.frameScale
    vkabInI64 rBot ∧ vkabInI64 rTop ∧
    BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 dr.dDen -
      hBot * BitVec.ofInt 64 dr.dNum = BitVec.ofInt 64 rBot ∧
    BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 dr.dDen -
      hTop * BitVec.ofInt 64 dr.dNum = BitVec.ofInt 64 rTop ∧
    1 ≤ sc2 ∧ sc2 ≤ 1024 * 1024 ∧
    BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64 sc2 ∧
    (-(3 * 32768 * 1024 * 1024 : Int) ≤ proj * s.wx ∧
      proj * s.wx ≤ 3 * 32768 * 1024 * 1024) ∧
    (-(3 * 32768 * 1024 * 1024 : Int) ≤ proj * s.wy ∧
      proj * s.wy ≤ 3 * 32768 * 1024 * 1024) ∧
    (-(3 * 32768 * 1024 * 1024 : Int) ≤ proj * s.wz ∧
      proj * s.wz ≤ 3 * 32768 * 1024 * 1024) ∧
    (BitVec.ofInt 64 s.cx - BitVec.ofInt 64 dr.partX) * BitVec.ofInt 64 s.wx +
      (BitVec.ofInt 64 s.cy - BitVec.ofInt 64 dr.partY) * BitVec.ofInt 64 s.wy +
      (BitVec.ofInt 64 s.cz - BitVec.ofInt 64 dr.partZ) * BitVec.ofInt 64 s.wz =
      BitVec.ofInt 64 proj ∧
    1 ≤ denA ∧ denA ≤ 1024 * 1024 ∧
    BitVec.ofNat 64 absDn * BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64 denA ∧
    (-(3 * 32768 * 1024 * 1024 : Int) ≤ numA * s.wx ∧
      numA * s.wx ≤ 3 * 32768 * 1024 * 1024) ∧
    (-(3 * 32768 * 1024 * 1024 : Int) ≤ numA * s.wy ∧
      numA * s.wy ≤ 3 * 32768 * 1024 * 1024) ∧
    (-(3 * 32768 * 1024 * 1024 : Int) ≤ numA * s.wz ∧
      numA * s.wz ≤ 3 * 32768 * 1024 * 1024) ∧
    BitVec.ofInt 64 sgn * BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 dr.dDen =
      BitVec.ofInt 64 numA := by
  intro rBot rTop sc2 proj sgn absDn numA denA
  have hBotEq : BitVec.ofInt 64 hBot.toInt = hBot := BitVec.ofInt_toInt
  have hTopEq : BitVec.ofInt 64 hTop.toInt = hTop := BitVec.ofInt_toInt
  dsimp only [vkabInCoord, vkabCoordBound] at hr1V hbB htB hcxV hcyV hczV
  dsimp only [vkabInCoord, vkabCoordBound] at hpartX hpartY hpartZ
  dsimp only [shoffInDraft, shoffDraftBound] at hdd2 hdnV
  dsimp only [vkabInFrame, vkabFrameScaleMaxI] at hwxV hwyV hwzV
  have hRbIn : vkabInI64 rBot := by
    have p1 := shoff_in_range_prod (A := 16384) (B := 1024) hr1V
      (by omega : -1024 ≤ dr.dDen ∧ dr.dDen ≤ 1024)
    have p2 := shoff_in_range_prod (A := 16384) (B := 1024) hbB hdnV
    unfold vkabInI64; dsimp only [rBot]; omega
  have hRtIn : vkabInI64 rTop := by
    have p1 := shoff_in_range_prod (A := 16384) (B := 1024) hr1V
      (by omega : -1024 ≤ dr.dDen ∧ dr.dDen ≤ 1024)
    have p2 := shoff_in_range_prod (A := 16384) (B := 1024) htB hdnV
    unfold vkabInI64; dsimp only [rTop]; omega
  have hSc2Pos : 1 ≤ sc2 := Nat.mul_pos hsc1 hsc1
  have hSc2Le : sc2 ≤ 1024 * 1024 := Nat.mul_le_mul hsc2 hsc2
  have hSc2Bv : BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale =
      BitVec.ofNat 64 sc2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have hProjB : -(3 * 32768 * 1024 : Int) ≤ proj ∧ proj ≤ 3 * 32768 * 1024 := by
    have p1 := shoff_in_range_prod (A := 32768) (B := 1024)
      (a := s.cx - dr.partX) (by omega) hwxV
    have p2 := shoff_in_range_prod (A := 32768) (B := 1024)
      (a := s.cy - dr.partY) (by omega) hwyV
    have p3 := shoff_in_range_prod (A := 32768) (B := 1024)
      (a := s.cz - dr.partZ) (by omega) hwzV
    dsimp only [proj]; omega
  have hAbsPos : 1 ≤ absDn := by dsimp only [absDn]; omega
  have hAbsLe : absDn ≤ 1024 := by dsimp only [absDn]; omega
  have hDenAPos : 1 ≤ denA := Nat.mul_pos hAbsPos hsc1
  have hDenALe : denA ≤ 1024 * 1024 := Nat.mul_le_mul hAbsLe hsc2
  have hDenABv : BitVec.ofNat 64 absDn * BitVec.ofNat 64 s.frameScale = BitVec.ofNat 64 denA := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hNumAB : -(16384 * 1024 : Int) ≤ numA ∧ numA ≤ 16384 * 1024 := by
    have p1 := shoff_in_range_prod (A := 16384) (B := 1024) hr1V
      (by omega : -1024 ≤ dr.dDen ∧ dr.dDen ≤ 1024)
    dsimp only [numA, sgn]; split <;> (simp only [Int.one_mul, Int.neg_mul]; omega)
  have hAwx := shoff_in_range_prod hNumAB (B := 1024) hwxV
  have hAwy := shoff_in_range_prod hNumAB (B := 1024) hwyV
  have hAwz := shoff_in_range_prod hNumAB (B := 1024) hwzV
  refine ⟨hRbIn, hRtIn,
    by rw [← hBotEq]; simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, rBot],
    by rw [← hTopEq]; simp only [shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub, rTop],
    hSc2Pos, hSc2Le, hSc2Bv,
    shoff_in_range_prod hProjB (B := 1024) hwxV,
    shoff_in_range_prod hProjB (B := 1024) hwyV,
    shoff_in_range_prod hProjB (B := 1024) hwzV,
    by simp only [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_add, proj],
    hDenAPos, hDenALe, hDenABv,
    by omega, by omega, by omega,
    by simp only [shoff_bv64_ofInt_mul, numA]⟩

/-- 19. **[EXPORT 6]** `brep_shoff_draft_cyl_to_cone`: complete two-way total-correctness
cylindrical boss/hole drafting (`Cylinder → Conical Surface`) WP proof. -/
public theorem shoff_draft_cyl_to_cone_wp (Γ : Env)
    (hChkS : Γ.Has "brep_shoff_check_surf" shoffCheckSurfSpec)
    (hChkD : Γ.Has "brep_shoff_check_draft_spec" shoffCheckDraftSpecSpec)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec) :
    ∀ xs m Q X, shoffDraftCylToConeSpec xs m Q X →
      Func.wp Γ brep_shoff_draft_cyl_to_cone.body xs m Q X := by
  dsimp only [brep_shoff_draft_cyl_to_cone, shoffDraftCylToConeSpec]
  rintro ⟨inPtr, drPtr, hBot, hTop, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨s, dr, R, hInNe, hDrNe, hOutNe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_draft_cyl_to_cone_body]
    sym => fsteps_nogrp
  · dsimp only at hInNe hDrNe hOutNe hMem hRo hQ
    have hHold : ShoffHoldPost (∀ rc m',
        (rc = 1#64 ↔ ShoffDraftCylToConeOk s dr hBot.toInt hTop.toInt) →
        (rc = 1#64 →
          (ShoffDraftConeOutAt outPtr (shoffDraftCylToCone s dr hBot.toInt hTop.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffDraftConeOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ ShoffDraftCylToConeOk s dr hBot.toInt hTop.toInt →
        Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (shoff_fail3_iff hN) (fun h => absurd h (by decide))
        (fun _ => ⟨rfl, hMem⟩)⟩
    have hSRo := shoff_frame_surf hMem fun mR hR => (hRo mR hR).1
    have hDrRo := shoff_draftSpec_frame hMem fun mR hR => (hRo mR hR).2
    have hBotIn : vkabInI64 hBot.toInt := ⟨hBot.le_toInt, hBot.toInt_lt⟩
    have hTopIn : vkabInI64 hTop.toInt := ⟨hTop.le_toInt, hTop.toInt_lt⟩
    have hBotEq : BitVec.ofInt 64 hBot.toInt = hBot := BitVec.ofInt_toInt
    have hTopEq : BitVec.ofInt 64 hTop.toInt = hTop := BitVec.ofInt_toInt
    dsimp only [Func.wp, brep_shoff_draft_cyl_to_cone_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChkS
        dsimp only [vals, Arg.val, shoffCheckSurfSpec]
        right; refine ⟨s, hInNe, hSRo, fun rcS hRcSIff _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hF3.val fun h => (mt hRcSIff.mpr hc) h.1
          ftactic =>
            have hSVal := hRcSIff.mp hc; clear hc hRcSIff
            sym =>
              fsteps_nogrp; ftactic => apply shoff_wp_load32 hSRo.2.2.1
              fsteps_nogrp
              · ftactic =>
                  have hNe : s.kind ≠ vkabSurfCylinder := fun h1 => hc (by
                    apply BitVec.eq_of_toNat_eq
                    rw [shoff_bv32_zext64_toNat s.kind hSRo.1.2.1,
                        show (1#64 : BitVec 64).toNat = 1 from rfl]; exact h1)
                  exact hF3.val fun h => hNe h.2.1
              ftactic =>
                have hKindC : s.kind = vkabSurfCylinder := by
                  have := congrArg BitVec.toNat hc
                  rw [shoff_bv32_zext64_toNat s.kind hSRo.1.2.1,
                      show (1#64 : BitVec 64).toNat = 1 from rfl] at this; exact this
                clear hc
                apply wp_call_of_spec; apply hChkD
                dsimp only [vals, Arg.val, shoffCheckDraftSpecSpec]
                right; refine ⟨dr, hDrNe, hDrRo, fun rcD hRcDIff _ => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hF3.val fun h => (mt hRcDIff.mpr hc) h.2.2.1
                  ftactic =>
                    have hDrVal := hRcDIff.mp hc; clear hc hRcDIff
                    have hSV' := hSVal; unfold VkabSurfValid at hSV'
                    rcases hSV' with ⟨_, _, hsc1, hsc2, hcxV, hcyV, hczV, _, _, _, _, _, _,
                      hwxV, hwyV, hwzV, hr1V, _, _, _, _, _, _, _, _, hCylR, _, _⟩
                    have hDV' := hDrVal; unfold ShoffDraftSpecValid at hDV'
                    rcases hDV' with ⟨hpartX, hpartY, hpartZ, hpxV, hpyV, hpzV,
                      hps1, hps2, _, hdnV, hdnNe0, hdd1, hdd2⟩
                    have hr1Pos : 0 < s.r1 := hCylR (Or.inl hKindC)
                    have lwx := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lwy := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lwz := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lr1 := hSRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lpx := hDrRo.2.2.2.2.2.2.2.2.2.1
                    have lpy := hDrRo.2.2.2.2.2.2.2.2.2.2.1
                    have lpz := hDrRo.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldx := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldy := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldz := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have lps := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldn := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have ldd := hDrRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    sym =>
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.1
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldx
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwy
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldy
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwz
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldz
                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lps
                      fsteps_nogrp
                      · ftactic =>
                          have hRhsBv : BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 dr.pullS =
                              BitVec.ofInt 64 ((s.frameScale : Int) * (dr.pullS : Int)) := by
                            rw [← shoff_bv64_ofInt_ofNat, ← shoff_bv64_ofInt_ofNat,
                                shoff_bv64_ofInt_mul]
                          rw [hRhsBv] at hc
                          have hDotIff := shoff_bv64_dot3_eq_iff (A := 1024) (B := 1024)
                            (R := 1024 * 1024) (rhs := (s.frameScale : Int) * (dr.pullS : Int))
                            hwxV hwyV hwzV hpxV hpyV hpzV
                            (by have hM : (s.frameScale : Int) * (dr.pullS : Int) =
                                  ((s.frameScale * dr.pullS : Nat) : Int) :=
                                  (Int.natCast_mul _ _).symm
                                have := Nat.mul_le_mul hsc2 hps2; omega)
                            (by decide) (by decide)
                          exact hF3.val fun h => (mt hDotIff.mpr hc) h.2.2.2.1
                      · ftactic =>
                          rw [← hBotEq] at hc
                          exact hF3.val fun h =>
                            shoff_bv64_shift_fail hBotIn (B := 16384) (by decide) hc h.2.2.2.2.1
                      · ftactic =>
                          rw [← hTopEq] at hc
                          exact hF3.val fun h =>
                            shoff_bv64_shift_fail hTopIn (B := 16384) (by decide) hc h.2.2.2.2.2.1
                      · ftactic =>
                          rw [BitVec.sle_eq_decide] at hc
                          have hGe : hTop.toInt ≤ hBot.toInt := by simpa using hc
                          exact hF3.val fun h => by have := h.2.2.2.2.2.2.1; omega
                      ftactic =>
                        rename_i hParC hbC htC
                        have hRhsBv : BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 dr.pullS =
                            BitVec.ofInt 64 ((s.frameScale : Int) * (dr.pullS : Int)) := by
                          rw [← shoff_bv64_ofInt_ofNat, ← shoff_bv64_ofInt_ofNat,
                              shoff_bv64_ofInt_mul]
                        rw [hRhsBv] at hParC
                        have hDotIff := shoff_bv64_dot3_eq_iff (A := 1024) (B := 1024)
                          (R := 1024 * 1024) (rhs := (s.frameScale : Int) * (dr.pullS : Int))
                          hwxV hwyV hwzV hpxV hpyV hpzV
                          (by have hM : (s.frameScale : Int) * (dr.pullS : Int) =
                                ((s.frameScale * dr.pullS : Nat) : Int) :=
                                (Int.natCast_mul _ _).symm
                              have := Nat.mul_le_mul hsc2 hps2; omega)
                          (by decide) (by decide)
                        have hPar := hDotIff.mp hParC
                        rw [← hBotEq] at hbC; rw [← hTopEq] at htC
                        have hbB := shoff_bv64_shift_ok hBotIn (B := 16384) (by decide) hbC
                        have htB := shoff_bv64_shift_ok hTopIn (B := 16384) (by decide) htC
                        rw [BitVec.sle_eq_decide] at hc
                        have hBtLt : hBot.toInt < hTop.toInt := by simp at hc; omega
                        clear hParC hbC htC hc
                        let rBot := s.r1 * dr.dDen - hBot.toInt * dr.dNum
                        let rTop := s.r1 * dr.dDen - hTop.toInt * dr.dNum
                        let sc2 := s.frameScale * s.frameScale
                        let proj := (s.cx - dr.partX) * s.wx +
                          (s.cy - dr.partY) * s.wy + (s.cz - dr.partZ) * s.wz
                        let sgn : Int := if 0 < dr.dNum then 1 else -1
                        let absDn : Nat := dr.dNum.natAbs
                        let numA := sgn * s.r1 * dr.dDen
                        let denA := absDn * s.frameScale
                        have hAll := shoff_draft_cyl_proj_bvs s dr hBot hTop hsc1 hsc2
                          hcxV hcyV hczV hwxV hwyV hwzV hr1V hpartX hpartY hpartZ
                          hdnV hdnNe0 hdd1 hdd2 hbB htB
                        rcases hAll with ⟨hRbIn, hRtIn, hRbBv, hRtBv, hSc2Pos, hSc2Le, hSc2Bv,
                          hPwxB, hPwyB, hPwzB, hProjBv, hDenAPos, hDenALe, hDenABv,
                          hAwxB, hAwyB, hAwzB, hNumABv⟩
                        sym =>
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 lr1
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldd
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 lr1
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldd
                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                          fsteps_nogrp
                          · ftactic =>
                              rw [hRbBv, BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hRbIn] at hc
                              have hLe : rBot ≤ 0 := by simpa using hc
                              exact hF3.val fun hv => by
                                have h0 := hv.2.2.2.2.2.2.2.1
                                dsimp only [shoffDraftCylToCone] at h0
                                dsimp only [rBot] at hLe; omega
                          · ftactic =>
                              rw [hRtBv, BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hRtIn] at hc
                              have hLe : rTop ≤ 0 := by simpa using hc
                              exact hF3.val fun hv => by
                                have h0 := hv.2.2.2.2.2.2.2.2.1
                                dsimp only [shoffDraftCylToCone] at h0
                                dsimp only [rTop] at hLe; omega
                          ftactic =>
                            rename_i hRbC
                            rw [hRbBv, BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hRbIn] at hRbC
                            have hRbPos : 0 < rBot := by simp at hRbC; omega
                            rw [hRtBv, BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hRtIn] at hc
                            have hRtPos : 0 < rTop := by simp at hc; omega
                            clear hRbC hc
                            sym =>
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.1
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lpx
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.1
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lpy
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lwy
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 hSRo.2.2.2.2.2.2.1
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lpz
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lwz
                              fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
                              fsteps_nogrp
                              ftactic =>
                                rw [hSc2Bv, hProjBv, shoff_bv64_ofInt_mul]; dsimp only
                                apply shoff_draft_sdiv_exact_step hSdiv lwx hSc2Pos hSc2Le hPwxB
                                  (fun hNe => hF3.val fun hv => hNe hv.2.2.2.2.2.2.2.2.2.1)
                                intro hQxEq
                                apply shoff_draft_load_sdiv_exact_step hSdiv lwy hSc2Pos hSc2Le
                                  hPwyB (fun hNe => hF3.val fun hv => hNe hv.2.2.2.2.2.2.2.2.2.2.1)
                                intro hQyEq
                                apply shoff_draft_load_sdiv_exact_step hSdiv lwz hSc2Pos hSc2Le
                                  hPwzB (fun hNe =>
                                    hF3.val fun hv => hNe hv.2.2.2.2.2.2.2.2.2.2.2.1)
                                intro hQzEq
                                let px := s.cx - shoffSDivPos (proj * s.wx) sc2
                                let py := s.cy - shoffSDivPos (proj * s.wy) sc2
                                let pz := s.cz - shoffSDivPos (proj * s.wz) sc2
                                have hpxIn : vkabInI64 px := by
                                  have := shoff_sdiv_pos_bound (v := proj * s.wx) (d := sc2) hSc2Pos
                                  dsimp only [vkabInCoord, vkabCoordBound] at hcxV
                                  unfold vkabInI64; dsimp only [px, proj, sc2] at this ⊢; omega
                                have hpyIn : vkabInI64 py := by
                                  have := shoff_sdiv_pos_bound (v := proj * s.wy) (d := sc2) hSc2Pos
                                  dsimp only [vkabInCoord, vkabCoordBound] at hcyV
                                  unfold vkabInI64; dsimp only [py, proj, sc2] at this ⊢; omega
                                have hpzIn : vkabInI64 pz := by
                                  have := shoff_sdiv_pos_bound (v := proj * s.wz) (d := sc2) hSc2Pos
                                  dsimp only [vkabInCoord, vkabCoordBound] at hczV
                                  unfold vkabInI64; dsimp only [pz, proj, sc2] at this ⊢; omega
                                dsimp only
                                apply shoff_draft_load3_sub_check_step
                                  hSRo.2.2.2.2.1 hSRo.2.2.2.2.2.1 hSRo.2.2.2.2.2.2.1
                                  hpxIn hpyIn hpzIn
                                  (fun h => hF3.val fun hv => h hv.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                  (fun h => hF3.val fun hv => h hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                  (fun h => hF3.val fun hv => h hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                intro hpxOk hpyOk hpzOk
                                dsimp only
                                clear hPwxB hPwyB hPwzB hProjBv hSc2Bv hSc2Pos hSc2Le hpxIn hpyIn
                                  hpzIn hBotIn hTopIn hChkS hChkD hInNe hDrNe hOutNe hcxV hcyV hczV
                                  hpartX hpartY hpartZ hpxV hpyV hpzV hps1 hps2 hr1Pos
                                have hdnIn : vkabInI64 dr.dNum := by
                                  unfold shoffInDraft shoffDraftBound at hdnV
                                  unfold vkabInI64; omega
                                apply wp_join_group (ts := [i64])
                                  (P := fun (v, ()) m2 => m = m2 ∧ v = BitVec.ofInt 64 sgn)
                                · rintro _Jsgn ⟨_, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                                  apply wp_join_group (ts := [i64])
                                    (P := fun (v, ()) m3 => m = m3 ∧ v = BitVec.ofNat 64 absDn)
                                  · rintro _Jabs ⟨_, ⟨⟩⟩ m3 ⟨rfl, rfl⟩
                                    sym =>
                                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lr1
                                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldd
                                      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [hDenABv, hNumABv, shoff_bv64_ofInt_mul]; dsimp only
                                        apply shoff_draft_sdiv_exact_step hSdiv lwx hDenAPos hDenALe
                                          hAwxB (fun hNe => hF3.val fun hv =>
                                            hNe hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                        intro hAxEq
                                        apply shoff_draft_load_sdiv_exact_step hSdiv lwy hDenAPos
                                          hDenALe hAwyB (fun hNe => hF3.val fun hv =>
                                            hNe hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                        intro hAyEq
                                        apply shoff_draft_load_sdiv_exact_step hSdiv lwz hDenAPos
                                          hDenALe hAwzB (fun hNe => hF3.val fun hv =>
                                            hNe hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                        intro hAzEq
                                        have hpxB := hpxOk; have hpyB := hpyOk; have hpzB := hpzOk
                                        unfold vkabInCoord vkabCoordBound at hpxB hpyB hpzB
                                        let cxc := px + shoffSDivPos (numA * s.wx) denA
                                        let cyc := py + shoffSDivPos (numA * s.wy) denA
                                        let czc := pz + shoffSDivPos (numA * s.wz) denA
                                        have hcxcIn : vkabInI64 cxc := by
                                          have := shoff_sdiv_pos_bound
                                            (v := numA * s.wx) (d := denA) hDenAPos
                                          unfold vkabInI64
                                          dsimp only [cxc, numA, sgn, denA, absDn] at this ⊢; omega
                                        have hcycIn : vkabInI64 cyc := by
                                          have := shoff_sdiv_pos_bound
                                            (v := numA * s.wy) (d := denA) hDenAPos
                                          unfold vkabInI64
                                          dsimp only [cyc, numA, sgn, denA, absDn] at this ⊢; omega
                                        have hczcIn : vkabInI64 czc := by
                                          have := shoff_sdiv_pos_bound
                                            (v := numA * s.wz) (d := denA) hDenAPos
                                          unfold vkabInI64
                                          dsimp only [czc, numA, sgn, denA, absDn] at this ⊢; omega
                                        dsimp only
                                        apply shoff_draft_add3_check_step hcxcIn hcycIn hczcIn
                                          (fun h => hF3.val fun hv =>
                                            h hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                          (fun h => hF3.val fun hv =>
                                            h hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                          (fun h => hF3.val fun hv =>
                                            h hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
                                        intro hcxcOk hcycOk hczcOk
                                        dsimp only
                                        have hOk :
                                            ShoffDraftCylToConeOk s dr hBot.toInt hTop.toInt :=
                                          ⟨hSVal, hKindC, hDrVal, hPar, hbB, htB, hBtLt,
                                           hRbPos, hRtPos, hQxEq, hQyEq, hQzEq, hpxOk, hpyOk, hpzOk,
                                           hAxEq, hAyEq, hAzEq, hcxcOk, hcycOk, hczcOk⟩
                                        let outC := shoffDraftCylToCone s dr hBot.toInt hTop.toInt
                                        have hRbBv' :
                                            BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 dr.dDen -
                                            hBot * BitVec.ofInt 64 dr.dNum =
                                            BitVec.ofInt 64 outC.rBotNum := hRbBv
                                        have hRtBv' :
                                            BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 dr.dDen -
                                            hTop * BitVec.ofInt 64 dr.dNum =
                                            BitVec.ofInt 64 outC.rTopNum := hRtBv
                                        have hCxE :
                                            BitVec.ofInt 64 (px + shoffSDivPos (numA * s.wx) denA) =
                                            BitVec.ofInt 64 outC.cone.cx := rfl
                                        have hCyE :
                                            BitVec.ofInt 64 (py + shoffSDivPos (numA * s.wy) denA) =
                                            BitVec.ofInt 64 outC.cone.cy := rfl
                                        have hCzE :
                                            BitVec.ofInt 64 (pz + shoffSDivPos (numA * s.wz) denA) =
                                            BitVec.ofInt 64 outC.cone.cz := rfl
                                        have hPxE : BitVec.ofInt 64 px =
                                            BitVec.ofInt 64 outC.cPartX := rfl
                                        have hPyE : BitVec.ofInt 64 py =
                                            BitVec.ofInt 64 outC.cPartY := rfl
                                        have hPzE : BitVec.ofInt 64 pz =
                                            BitVec.ofInt 64 outC.cPartZ := rfl
                                        rw [hRbBv', hRtBv', hCxE, hCyE, hCzE, hPxE, hPyE, hPzE]
                                        exact shoff_draft_cyl_write_out hMem hRo hOk fun m' hm' =>
                                          hHold.val 1#64 m' ⟨fun _ => hOk, fun _ => rfl⟩
                                            (fun _ => hm') (fun h => absurd rfl h)
                                  · intro _Jabs _hJabs
                                    sym =>
                                      fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                                      fsteps_nogrp
                                      · ftactic =>
                                          rw [BitVec.slt_eq_decide,
                                              shoff_bv64_ofInt_toInt hdnIn] at hc
                                          have hNeg : dr.dNum < 0 := by simpa using hc
                                          sym =>
                                            fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                                            fsteps_nogrp; ftactic =>
                                              refine ⟨rfl, ?_⟩
                                              rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                                                  shoff_bv64_ofInt_sub,
                                                  show (0 : Int) - dr.dNum = (absDn : Int) by
                                                    dsimp only [absDn]; omega,
                                                  shoff_bv64_ofInt_ofNat]
                                      ftactic =>
                                        rw [BitVec.slt_eq_decide,
                                            shoff_bv64_ofInt_toInt hdnIn] at hc
                                        have hNn : 0 ≤ dr.dNum := by simp at hc; omega
                                        sym =>
                                          fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                                          fsteps_nogrp; ftactic =>
                                            refine ⟨rfl, ?_⟩
                                            rw [← shoff_bv64_ofInt_ofNat]; congr 1
                                            dsimp only [absDn]; omega
                                · intro _Jsgn _hJsgn
                                  sym =>
                                    fsteps_nogrp; ftactic => apply shoff_wp_load64 ldn
                                    fsteps_nogrp
                                    · ftactic =>
                                        rw [BitVec.slt_eq_decide,
                                            shoff_bv64_ofInt_toInt hdnIn] at hc
                                        have hPos : 0 < dr.dNum := by simpa using hc
                                        refine ⟨rfl, ?_⟩; dsimp only [sgn]
                                        rw [ite_eq_left hPos]; rfl
                                    ftactic =>
                                      rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hdnIn] at hc
                                      have hNp : ¬ (0 < dr.dNum) := by simpa using hc
                                      refine ⟨rfl, ?_⟩; dsimp only [sgn]; rw [ite_eq_right hNp]; rfl

#assert_std3 shoff_draft_plane_frame_wp
#assert_std3 shoff_draft_plane_face_wp
#assert_std3 shoff_draft_cyl_to_cone_wp

end LeanQbe.T.Examples.BRep.Proofs
