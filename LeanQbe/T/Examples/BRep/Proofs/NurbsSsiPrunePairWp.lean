/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPrunePairHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs for Analytic Prune & Patch-Pair Cone Gate (Exports 5 & 6)
  (`BRep/Proofs/NurbsSsiPrunePairWp.lean`)

`Γ`-parametric total-correctness FrameCalc V2.10 WP proofs (`<= std3`, `0 sorry`,
`0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) for Functions `24`–`29` of
`NativeBRepNurbsSsi`:
* `nurbsSsi_local_hl_wp` (fn 24)
* `nurbsSsi_analytic_hull_prune_wp` (fn 25, **EXPORT 5**)
* `nurbsSsi_patch_tan_bound_wp` (fn 26)
* `nurbsSsi_patch_norm_bound_wp` (fn 27)
* `nurbsSsi_cones_transverse_axis_wp` (fn 28)
* `nurbsSsi_patch_pair_prune_and_cone_wp` (fn 29, **EXPORT 6**)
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
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem ns_fg_lt {a b B : Int}
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true)
    (ha : nurbsSsiInSym a B) (hb : nurbsSsiInSym b B) (hB : B < 2 ^ 63 := by decide) : a < b :=
  ns_lt ha hb h hB

private theorem ns_fg_ge {a b B : Int}
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false)
    (ha : nurbsSsiInSym a B) (hb : nurbsSsiInSym b B) (hB : B < 2 ^ 63 := by decide) :
    ¬ (a < b) :=
  ns_ge ha hb h hB

private theorem ns_fg_sle {a b : Int}
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true)
    (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b) : a ≤ b :=
  ns_sle_true ha hb h

private theorem ns_fg_sgt {a b : Int}
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false)
    (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b) : ¬ (a ≤ b) := by
  have := ns_sle_false ha hb h; omega

private theorem ns_fg_sle0 {a : Int} (h : BitVec.sle (BitVec.ofInt 64 a) 0#64 = true)
    (ha : NurbsSsiInI64 a) : a ≤ 0 := by
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at h
  exact ns_sle_true ha ns_inI64_zero h

private theorem ns_fg_sgt0 {a : Int} (h : BitVec.sle (BitVec.ofInt 64 a) 0#64 = false)
    (ha : NurbsSsiInI64 a) : ¬ (a ≤ 0) := by
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at h
  have := ns_sle_false ha ns_inI64_zero h; omega

private theorem ns_fg_0sle {a : Int} (h : BitVec.sle 0#64 (BitVec.ofInt 64 a) = true)
    (ha : NurbsSsiInI64 a) : 0 ≤ a := by
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at h
  exact ns_sle_true ns_inI64_zero ha h

private theorem ns_fg_0sgt {a : Int} (h : BitVec.sle 0#64 (BitVec.ofInt 64 a) = false)
    (ha : NurbsSsiInI64 a) : ¬ (0 ≤ a) := by
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl] at h
  have := ns_sle_false ns_inI64_zero ha h; omega

private theorem ns_fg_ule_t {a b : Nat}
    (h : (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a ≤ b := by
  rwa [ns_bv64_ofNat_toNat ha, ns_bv64_ofNat_toNat hb] at h

private theorem ns_fg_ule_f {a b : Nat}
    (h : (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : b < a := by
  rwa [ns_bv64_ofNat_toNat ha, ns_bv64_ofNat_toNat hb] at h

private theorem ns_axis_extract_ofNat {dir axis : Nat} (hd : dir ≤ 1) (ha : axis < 3) :
    BitVec.ofNat 64 (dir * 4 + axis) &&& 3#64 = BitVec.ofNat 64 axis :=
  ns_axis_extract hd ha

private theorem ns_patch_idx_addr_mod (p : BitVec 64) {i j : Nat} (hi : i < 4) (hj : j < 4) :
    p + (16 : BitVec 64) +
      (BitVec.ofNat 64 i <<< (BitVec.toNat (2 : BitVec 64) % 64) + BitVec.ofNat 64 j) *
        (32 : BitVec 64) = p + BitVec.ofNat 64 (16 + 32 * (i * 4 + j)) :=
  ns_patch_idx_addr p hi hj

private theorem ns_patch_idx_step_addr_mod (p : BitVec 64) {i j step : Nat}
    (hi : i < 4) (hj : j < 4) (hs : i * 4 + j + step < 16) :
    p + (16 : BitVec 64) +
      (BitVec.ofNat 64 i <<< (BitVec.toNat (2 : BitVec 64) % 64) + BitVec.ofNat 64 j +
        BitVec.ofNat 64 step) * (32 : BitVec 64) =
      p + BitVec.ofNat 64 (16 + 32 * (i * 4 + j + step)) :=
  ns_patch_idx_step_addr p hi hj hs

/-! ## 24. `brep_nurbs_local_hl` -/

/-- 24. `brep_nurbs_local_hl`: exact homogeneous local coordinate `w · l_axis(P)`. -/
public theorem nurbsSsi_local_hl_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiLocalHlSpec xs m Q X → Func.wp Γ brep_nurbs_local_hl.body xs m Q X := by
  dsimp only [brep_nurbs_local_hl, nurbsSsiLocalHlSpec]
  rintro ⟨sPtr, ptPtr, axBv, ⟨⟩⟩ m Q X ⟨s, pt, axis, _, _, _, _, _, _, haxLt, rfl, hSRo, hPRo, hQ⟩
  rcases hPRo with ⟨_, _, _, _, lWx, lWy, lWz, lW⟩
  rcases hSRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, lCx, lCy, lCz, lUx, lUy, lUz, lVx, lVy, lVz, lSWx, lSWy, lSWz, _, _⟩
  dsimp only [Func.wp, brep_nurbs_local_hl_body]
  apply ns_wp_load64 lW; apply ns_wp_load64 lWx; apply ns_wp_load64 lCx
  apply ns_wp_load64 lWy; apply ns_wp_load64 lCy; apply ns_wp_load64 lWz; apply ns_wp_load64 lCz
  sym =>
  fsteps_nogrp
  · ftactic =>
    have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc
    apply ns_wp_load64 lUx; apply ns_wp_load64 lUy; apply ns_wp_load64 lUz
    sym =>
    fsteps_nogrp
    ftactic =>
    unfold nurbsSsiLocalHl at hQ; simp only [h0, ↓reduceIte] at hQ
    dsimp only [lift2, Arg.val]
    simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub, ns_bv64_ofInt_add]; exact hQ
  · ftactic =>
    rename_i hc0
    have h1 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc
    apply ns_wp_load64 lVx; apply ns_wp_load64 lVy; apply ns_wp_load64 lVz
    sym =>
    fsteps_nogrp
    ftactic =>
    unfold nurbsSsiLocalHl at hQ; simp only [h1, ↓reduceIte] at hQ
    dsimp only [lift2, Arg.val]
    simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub, ns_bv64_ofInt_add]; exact hQ
  · ftactic =>
    rename_i hc0
    have h0 : axis ≠ 0 := fun h => hc0 (by subst h; rfl)
    have h1 : axis ≠ 1 := fun h => hc (by subst h; rfl)
    apply ns_wp_load64 lSWx; apply ns_wp_load64 lSWy; apply ns_wp_load64 lSWz
    sym =>
    fsteps_nogrp
    ftactic =>
    unfold nurbsSsiLocalHl at hQ; simp only [h0, h1, ↓reduceIte] at hQ
    dsimp only [lift2, Arg.val]
    simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub, ns_bv64_ofInt_add]; exact hQ

/-! ## 25. **[EXPORT 5]** `brep_nurbs_analytic_hull_prune` -/

/-- 25. **[EXPORT 5]** `brep_nurbs_analytic_hull_prune`: exact Analytic ∩ NURBS pruning gate. -/
public theorem nurbsSsi_analytic_hull_prune_wp (Γ : Env)
    (hCheckFrame : Γ.Has "brep_nurbs_check_frame" nurbsSsiCheckFrameSpec)
    (hCheckPatch : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec)
    (hLocalHl : Γ.Has "brep_nurbs_local_hl" nurbsSsiLocalHlSpec)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec)
    (hCeil : Γ.Has "brep_nurbs_ceil_div" nurbsSsiCeilDivSpec)
    (hMinSq : Γ.Has "brep_nurbs_min_sq" nurbsSsiMinSqSpec)
    (hMaxSq : Γ.Has "brep_nurbs_max_sq" nurbsSsiMaxSqSpec) :
    ∀ xs m Q X, nurbsSsiAnalyticHullPruneSpec xs m Q X →
      Func.wp Γ brep_nurbs_analytic_hull_prune.body xs m Q X := by
  dsimp only [brep_nurbs_analytic_hull_prune, nurbsSsiAnalyticHullPruneSpec]
  rintro ⟨sPtr, pPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ⟩ | ⟨s, pm, R, hsNe, hpNe, hoNe, hSlot, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_nurbs_analytic_hull_prune_body]
    rcases hNull with rfl | rfl | rfl <;> (
      sym => fsteps_nogrp; all_goals (ftactic => first | exact hQ | contradiction))
  have hSRo := ns_frame_surf hSlot fun mR hmR => (hRo mR hmR).1
  have hPRo := ns_frame_patch hSlot fun mR hmR => (hRo mR hmR).2
  have ⟨hk32, hr1I, hr2I, lKind, lSc, lR1, lR2⟩ := ns_surfRo_fields hSRo
  have hFail := ns_prune_fail_ret hSlot hQ
  dsimp only [Func.wp, brep_nurbs_analytic_hull_prune_body]
  sym =>
  fsteps_nogrp
  all_goals try (ftactic => contradiction)
  ftactic =>
  apply wp_call_of_spec; apply hCheckFrame
  refine Or.inr ⟨s, 64, 1024, hsNe, by decide, by decide, rfl, rfl, hSRo, fun rc hrcIff _ => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun hOk => hc (hrcIff.mpr hOk.1.1)
  ftactic =>
  have hFrame := hrcIff.mp hc
  apply ns_wp_load32 lKind
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun hOk => ns_kind_gt_3 hk32 hc hOk.1.2.1
  ftactic =>
  have hKindLe := ns_kind_le_3 hk32 hc
  apply ns_wp_load64 lR1; apply ns_wp_load64 lR2
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun hOk => ns_shift256_fail hr1I hc hOk.1.2.2.1
  · ftactic => exact hFail fun hOk => ns_shift256_fail hr2I hc hOk.1.2.2.2.1
  ftactic =>
  rename_i hcR1
  have hr1S := ns_shift256_ok hr1I hcR1; have hr2S := ns_shift256_ok hr2I hc
  apply ns_join0_same_rev
    (P := (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1)
  · intro _ _
    apply ns_join0_same_rev (P := s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere)
    · intro _ _
      sym =>
      fsteps_nogrp
      · ftactic => exact Or.inl (ns_k_eq hk32 (by decide) hc)
      · ftactic => exact Or.inr (ns_k_eq hk32 (by decide) hc)
      · ftactic =>
        rename_i hc1
        rintro (h | h)
        · exact absurd h (ns_k_ne hk32 hc1)
        · exact absurd h (ns_k_ne hk32 hc)
    intro _ hCS
    sym =>
    fsteps_nogrp
    · ftactic =>
      have := ns_sle_true hr1I ns_inI64_zero hc
      exact hFail fun hOk => by have := hOk.1.2.2.2.2.1 hCS; omega
    · ftactic => exact fun _ => ns_sle_false hr1I ns_inI64_zero hc
  intro _ hCSPos
  apply ns_join0_same_rev (P := s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2)
  · intro _ _
    sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i hcK2; have := ns_sle_true hr1I ns_inI64_zero hc
      exact hFail fun hOk => by
        have := (hOk.1.2.2.2.2.2 (ns_k_eq hk32 (by decide) hcK2)).1; omega
    · ftactic =>
      rename_i hcK2 _; have := ns_sle_true hr2I ns_inI64_zero hc
      exact hFail fun hOk => by
        have := (hOk.1.2.2.2.2.2 (ns_k_eq hk32 (by decide) hcK2)).2; omega
    · ftactic =>
      rename_i _ hc1; exact fun _ =>
        ⟨ns_sle_false hr1I ns_inI64_zero hc1, ns_sle_false hr2I ns_inI64_zero hc⟩
    · ftactic => exact fun h => absurd h (ns_k_ne hk32 hc)
  intro _ hConePos
  have hSurfV : NurbsSsiAnalyticSurfValid s := ⟨hFrame, hKindLe, hr1S, hr2S, hCSPos, hConePos⟩
  apply wp_call_of_spec; apply hCheckPatch
  refine Or.inr ⟨pm, 4096, 64, hpNe, by decide, by decide, rfl, rfl, hPRo, fun rc2 hrc2Iff _ => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun hOk => hc (hrc2Iff.mpr hOk.2)
  ftactic =>
  have hPatchV := hrc2Iff.mp hc
  have hOk : NurbsSsiAnalyticSurfValid s ∧ NurbsSsiPatchValid pm 4096 64 := ⟨hSurfV, hPatchV⟩
  rcases hPatchV with ⟨_, hdu1, hdu3, hdv1, hdv3, hctrlB⟩
  apply ns_wp_load64 hPRo.2.2.2.1; fsteps_straight
  apply ns_wp_load64 hPRo.2.2.2.2.1; fsteps_straight
  apply ns_wp_load64 lSc; fsteps_straight
  rw [← ns_bv64_ofInt_ofNat s.frameScale, ns_bv64_ofInt_mul, ns_bv64_ofInt_mul]
  clear hCheckFrame hCheckPatch lKind lSc lR1 lR2 hr1I hr2I hFrame hKindLe hr1S hr2S
    hCSPos hConePos hsNe hpNe hoNe hRo hFail
  apply FC.Ext.wp_loop_inv_same (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64])
    (Inv := fun (ap, an, fr, lx0, lx1, ly0, ly1, lz0, lz1, iBv, ()) =>
      ∃ i : Nat, i ≤ pm.degU + 1 ∧ iBv = BitVec.ofNat 64 i ∧
        nsPruneStateOk s pm (nsPatchPrefix pm.degV i 0) ap an fr lx0 lx1 ly0 ly1 lz0 lz1)
    (μ := fun (_, _, _, _, _, _, _, _, _, iBv, ()) => (pm.degU + 1) - iBv.toNat)
  · intro J hJ; fsteps_straight; exact hJ _ ⟨0, by omega, rfl, by
      unfold nsPruneStateOk nsPruneAllPos nsPruneAllNeg nsPruneLocLo nsPruneLocHi
        nsPatchPrefix nurbsSsiListMin nurbsSsiListMax; simp⟩
  intro J xs hInv hIH
  rcases xs with ⟨ap, an, fr, lx0, lx1, ly0, ly1, lz0, lz1, iBv, ⟨⟩⟩
  rcases hInv with ⟨i, hiLe, rfl, hSt⟩
  fguard => hIT hIF
  · fsteps_straight; have hiLt := ns_fg_ule_t hIT (by omega) (by omega)
    apply FC.Ext.wp_loop_inv_same (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64])
      (Inv := fun (ap', an', fr', x0', x1', y0', y1', z0', z1', jBv, ()) =>
        ∃ j : Nat, j ≤ pm.degV + 1 ∧ jBv = BitVec.ofNat 64 j ∧
          nsPruneStateOk s pm (nsPatchPrefix pm.degV i j) ap' an' fr' x0' x1' y0' y1' z0' z1')
      (μ := fun (_, _, _, _, _, _, _, _, _, jBv, ()) => (pm.degV + 1) - jBv.toNat)
    · intro J2 hJ2; fsteps_straight; exact hJ2 _ ⟨0, by omega, rfl, hSt⟩
    intro J2 ys hInvJ hIHJ
    rcases ys with ⟨ap', an', fr', x0', x1', y0', y1', z0', z1', jBv, ⟨⟩⟩
    rcases hInvJ with ⟨j, hjLe, rfl, hStJ⟩
    fguard => hJT hJF
    · fsteps_straight; have hjLt := ns_fg_ule_t hJT (by omega) (by omega)
      let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
      let xsP := nsPatchPrefix pm.degV i j; let xsN := nsPatchPrefix pm.degV i (j + 1)
      have hptB := hctrlB i j hiLt hjLt
      have hPtRo' : NurbsSsiCtrlPtRoAt (pPtr + (16 : BitVec 64) +
          (BitVec.ofNat 64 i <<< 2 + BitVec.ofNat 64 j) * (32 : BitVec 64)) pt m := by
        rw [ns_patch_idx_addr pPtr (by omega) (by omega)]
        exact hPRo.2.2.2.2.2 (i * 4 + j) (by omega)
      apply wp_call_of_spec; apply hLocalHl
      refine ns_localHl_spec 0 hSurfV hptB (by decide) hSRo hPtRo' ?_
      fsteps_straight; apply wp_call_of_spec; apply hLocalHl
      refine ns_localHl_spec 1 hSurfV hptB (by decide) hSRo hPtRo' ?_
      fsteps_straight; apply wp_call_of_spec; apply hLocalHl
      refine ns_localHl_spec 2 hSurfV hptB (by decide) hSRo hPtRo' ?_
      fsteps_straight; apply ns_wp_load64 hPtRo'.2.2.2.2.2.2.2; fsteps_straight
      have ⟨hxS, hyS, hzS, hhlzI, hrhsI, hxyI, hxyzI⟩ := ns_prune_inner_i64 hSurfV hptB
      rcases hStJ with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      apply ns_join_same_rev (ts := [i64, i64]) (P := fun (ap2, an2, ()) =>
        ap2 = (if nsPruneAllPos s pm xsN then 1#64 else 0#64) ∧
        an2 = (if nsPruneAllNeg s pm xsN then 1#64 else 0#64))
      · intro _ hJ0
        have hApS := ns_prune_allPos_step s pm i j; have hAnS := ns_prune_allNeg_step s pm i j
        fguard => hc0T hc0F
        · have hk0 := ns_k_eq (n := 0) hk32 (by decide) hc0T
          apply ns_join_same_rev (ts := [i64]) (P := fun (ap2, ()) =>
            ap2 = (if nsPruneAllPos s pm xsN then 1#64 else 0#64))
          · intro _ hJ1
            fguard => hT hF
            · fsteps_straight; exact hJ1 _ (by
                rw [hApS, ite_eq_left hk0, ite_eq_left (ns_fg_sle0 hT hhlzI)]; try rfl)
            · fsteps_straight; exact hJ1 _ (by
                rw [hApS, ite_eq_left hk0, ite_eq_right (ns_fg_sgt0 hF hhlzI)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl
          apply ns_join_same_rev (ts := [i64]) (P := fun (an2, ()) =>
            an2 = (if nsPruneAllNeg s pm xsN then 1#64 else 0#64))
          · intro _ hJ1
            fguard => hT hF
            · fsteps_straight; exact hJ1 _ (by
                rw [hAnS, ite_eq_left hk0, ite_eq_left (ns_fg_0sle hT hhlzI)]; try rfl)
            · fsteps_straight; exact hJ1 _ (by
                rw [hAnS, ite_eq_left hk0, ite_eq_right (ns_fg_0sgt hF hhlzI)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ0 _ ⟨rfl, rfl⟩
        · have hk0 := ns_k_ne (n := 0) hk32 hc0F
          apply ns_join_same_rev (ts := [i64]) (P := fun (an2, ()) =>
            an2 = (if nsPruneAllNeg s pm xsN then 1#64 else 0#64))
          · intro _ hJ1
            fguard => hc1T hc1F
            · have hk1 := ns_k_eq (n := 1) hk32 (by decide) hc1T
              apply ns_join_same_rev (ts := [i64]) (P := fun (an2, ()) =>
                an2 = (if nsPruneAllNeg s pm xsN then 1#64 else 0#64))
              · intro _ hJ2
                fguard => hT hF
                · fsteps_straight
                  simp only [lift2, Arg.val, ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hT
                  exact hJ2 _ (by
                    rw [hAnS, ite_eq_right hk0, ite_eq_left hk1,
                      ite_eq_left (ns_fg_sle hT hrhsI hxyI)]; try rfl)
                · fsteps_straight
                  simp only [lift2, Arg.val, ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hF
                  exact hJ2 _ (by
                    rw [hAnS, ite_eq_right hk0, ite_eq_left hk1,
                      ite_eq_right (ns_fg_sgt hF hrhsI hxyI)]; try rfl)
              rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ1 _ rfl
            · have hk1 := ns_k_ne (n := 1) hk32 hc1F
              apply ns_join_same_rev (ts := [i64]) (P := fun (an2, ()) =>
                an2 = (if nsPruneAllNeg s pm xsN then 1#64 else 0#64))
              · intro _ hJ2
                fguard => hc3T hc3F
                · have hk3 := ns_k_eq (n := 3) hk32 (by decide) hc3T
                  apply ns_join_same_rev (ts := [i64]) (P := fun (an2, ()) =>
                    an2 = (if nsPruneAllNeg s pm xsN then 1#64 else 0#64))
                  · intro _ hJ3
                    fguard => hT hF
                    · fsteps_straight
                      simp only [lift2, Arg.val, ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hT
                      exact hJ3 _ (by
                        rw [hAnS, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left hk3,
                          ite_eq_left (ns_fg_sle hT hrhsI hxyzI)]; try rfl)
                    · fsteps_straight
                      simp only [lift2, Arg.val, ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hF
                      exact hJ3 _ (by
                        rw [hAnS, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left hk3,
                          ite_eq_right (ns_fg_sgt hF hrhsI hxyzI)]; try rfl)
                  rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ2 _ rfl
                · have hk3 := ns_k_ne (n := 3) hk32 hc3F; fsteps_straight
                  exact hJ2 _ (by
                    rw [hAnS, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk3]; try rfl)
              rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ1 _ rfl
          rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight
          exact hJ0 _ ⟨by rw [hApS, ite_eq_right hk0]; try rfl, rfl⟩
      rintro _ ⟨_, _, ⟨⟩⟩ ⟨rfl, rfl⟩
      have hptW1 : 1 ≤ pt.w := hptB.2.2.2.1; have hptW64 : pt.w ≤ 64 := hptB.2.2.2.2
      have hUw : BitVec.ofInt 64 pt.w = BitVec.ofNat 64 pt.w.toNat := by
        rw [← ns_bv64_ofInt_ofNat, Int.toNat_of_nonneg (by omega)]
      fsteps_straight; apply wp_call_of_spec; apply hFloor
      refine ns_fdiv_spec hxS ?_ (by omega) (by omega) hUw
      fsteps_straight; apply wp_call_of_spec; apply hCeil
      refine ns_cdiv_spec hxS ?_ (by omega) (by omega) hUw
      fsteps_straight; apply wp_call_of_spec; apply hFloor
      refine ns_fdiv_spec hyS ?_ (by omega) (by omega) hUw
      fsteps_straight; apply wp_call_of_spec; apply hCeil
      refine ns_cdiv_spec hyS ?_ (by omega) (by omega) hUw
      fsteps_straight; apply wp_call_of_spec; apply hFloor
      refine ns_fdiv_spec hzS ?_ (by omega) (by omega) hUw
      fsteps_straight; apply wp_call_of_spec; apply hCeil
      refine ns_cdiv_spec hzS ?_ (by omega) (by omega) hUw
      fsteps_straight
      apply ns_join_same_rev (ts := [i64, i64, i64, i64, i64, i64, i64])
        (P := fun (fr2, x0', x1', y0', y1', z0', z1', ()) =>
          fr2 = (if xsN.isEmpty then 1#64 else 0#64) ∧
          x0' = BitVec.ofInt 64 (nsPruneLocLo s pm 0 xsN) ∧
          x1' = BitVec.ofInt 64 (nsPruneLocHi s pm 0 xsN) ∧
          y0' = BitVec.ofInt 64 (nsPruneLocLo s pm 1 xsN) ∧
          y1' = BitVec.ofInt 64 (nsPruneLocHi s pm 1 xsN) ∧
          z0' = BitVec.ofInt 64 (nsPruneLocLo s pm 2 xsN) ∧
          z1' = BitVec.ofInt 64 (nsPruneLocHi s pm 2 xsN))
      · intro _ hJF
        have hNeN : xsN.isEmpty = false := by dsimp [xsN]; rw [nsPatchPrefix_step_j]; simp
        fguard => hFT hFF
        · fsteps_straight; have hE := List.isEmpty_iff.mp (ns_flag_t hFT)
          have hxEq : xsN = [(i, j)] := by dsimp [xsN]; rw [nsPatchPrefix_step_j, hE]; rfl
          exact hJF _ ⟨by rw [hxEq]; rfl, by rw [hxEq]; rfl, by rw [hxEq]; rfl, by rw [hxEq]; rfl,
            by rw [hxEq]; rfl, by rw [hxEq]; rfl, by rw [hxEq]; rfl⟩
        · have hfr0 : (if (nsPatchPrefix pm.degV i j).isEmpty = true then 1#64 else 0#64) = 0#64 :=
            by first | exact hFF | exact Decidable.of_not_not hFF
          have hNe : xsP ≠ [] := fun h => by
            have := ns_flag_f hfr0; dsimp only [xsP] at h; simp [h] at this
          have hxsM : ∀ p ∈ xsP, p.1 ≤ pm.degU ∧ p.2 ≤ pm.degV := fun p h => by
            have := nsPatchPrefix_mem h; omega
          have h1m : ∀ p ∈ [(i, j)], p.1 ≤ pm.degU ∧ p.2 ≤ pm.degV := fun p h => by
            simp at h; subst h; exact ⟨hiLt, hjLt⟩
          have hB0 := ns_pruneLoc_sym hSurfV hOk.2 0 hxsM
          have hB1 := ns_pruneLoc_sym hSurfV hOk.2 1 hxsM
          have hB2 := ns_pruneLoc_sym hSurfV hOk.2 2 hxsM
          have hN0 := ns_pruneLoc_sym hSurfV hOk.2 0 h1m
          have hN1 := ns_pruneLoc_sym hSurfV hOk.2 1 h1m
          have hN2 := ns_pruneLoc_sym hSurfV hOk.2 2 h1m
          simp only [nsPruneLocLo, nsPruneLocHi, nurbsSsiListMin, nurbsSsiListMax,
            List.map_cons, List.map_nil, List.foldl_nil] at hN0 hN1 hN2
          dsimp only [xsP] at hB0 hB1 hB2
          have hS0 := ns_prune_loc_step s pm 0 i j hNe
          have hS1 := ns_prune_loc_step s pm 1 i j hNe; have hS2 := ns_prune_loc_step s pm 2 i j hNe
          let L := nsPruneLocLo s pm; let H := nsPruneLocHi s pm
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofInt 64 (L 0 xsN))
          · intro _ hJ
            fguard => hT hF
            · fsteps_straight; exact hJ _ (by
                dsimp only [L, xsN]; rw [hS0.1, ite_eq_left (ns_fg_lt hT hN0.1 hB0.1)]; try rfl)
            · fsteps_straight; exact hJ _ (by
                dsimp only [L, xsN]; rw [hS0.1, ite_eq_right (ns_fg_ge hF hN0.1 hB0.1)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofInt 64 (H 0 xsN))
          · intro _ hJ
            fguard => hT hF
            · fsteps_straight; exact hJ _ (by
                dsimp only [H, xsN]; rw [hS0.2, ite_eq_left (ns_fg_lt hT hB0.2 hN0.2)]; try rfl)
            · fsteps_straight; exact hJ _ (by
                dsimp only [H, xsN]; rw [hS0.2, ite_eq_right (ns_fg_ge hF hB0.2 hN0.2)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofInt 64 (L 1 xsN))
          · intro _ hJ
            fguard => hT hF
            · fsteps_straight; exact hJ _ (by
                dsimp only [L, xsN]; rw [hS1.1, ite_eq_left (ns_fg_lt hT hN1.1 hB1.1)]; try rfl)
            · fsteps_straight; exact hJ _ (by
                dsimp only [L, xsN]; rw [hS1.1, ite_eq_right (ns_fg_ge hF hN1.1 hB1.1)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofInt 64 (H 1 xsN))
          · intro _ hJ
            fguard => hT hF
            · fsteps_straight; exact hJ _ (by
                dsimp only [H, xsN]; rw [hS1.2, ite_eq_left (ns_fg_lt hT hB1.2 hN1.2)]; try rfl)
            · fsteps_straight; exact hJ _ (by
                dsimp only [H, xsN]; rw [hS1.2, ite_eq_right (ns_fg_ge hF hB1.2 hN1.2)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofInt 64 (L 2 xsN))
          · intro _ hJ
            fguard => hT hF
            · fsteps_straight; exact hJ _ (by
                dsimp only [L, xsN]; rw [hS2.1, ite_eq_left (ns_fg_lt hT hN2.1 hB2.1)]; try rfl)
            · fsteps_straight; exact hJ _ (by
                dsimp only [L, xsN]; rw [hS2.1, ite_eq_right (ns_fg_ge hF hN2.1 hB2.1)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofInt 64 (H 2 xsN))
          · intro _ hJ
            fguard => hT hF
            · fsteps_straight; exact hJ _ (by
                dsimp only [H, xsN]; rw [hS2.2, ite_eq_left (ns_fg_lt hT hB2.2 hN2.2)]; try rfl)
            · fsteps_straight; exact hJ _ (by
                dsimp only [H, xsN]; rw [hS2.2, ite_eq_right (ns_fg_ge hF hB2.2 hN2.2)]; try rfl)
          rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight
          exact hJF _ ⟨by rw [ns_flag_f hfr0, hNeN], rfl, rfl, rfl, rfl, rfl, rfl⟩
      rintro _ ⟨_, _, _, _, _, _, _, ⟨⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      fsteps_straight
      exact hIHJ _ (ns_step_mu (by omega) (by omega))
        ⟨j + 1, by omega, ns_step_bv j, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hjEq : j = pm.degV + 1 := by
        have := ns_fg_ule_f hJF (by omega) (by omega); omega
      subst hjEq; fsteps_straight
      exact hIH _ (ns_step_mu (by omega) (by omega))
        ⟨i + 1, by omega, ns_step_bv i, by rw [nsPatchPrefix_step_i]; exact hStJ⟩
  · have hiEq : i = pm.degU + 1 := by
      have := ns_fg_ule_f hIF (by omega) (by omega); omega
    subst hiEq; clear hIF; rw [nsPatchPrefix_done] at hSt
    rcases hSt with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hPost := ns_prune_post_eq s pm
    have ⟨bx0, bx1, by0, by1, bz0, bz1, hsr1_2I, hrhoMinI, hrhoLzI,
        hc1I, hc2I, hc3I, hc4I⟩ := ns_prune_post_i64 hSurfV hOk.2
    have hOkS {vArg : Arg Val i64} :=
      ns_prune_ok_store (Γ := Γ) (X := X) (Q := Q) (vArg := vArg) hSlot hOk
    sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i hcK0; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_left (ns_k_eq hk32 (by decide) hcK0), ns_flag_t hc]
      simp only [↓reduceIte]; decide
    · ftactic =>
      rename_i hcK0 hcAp; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_left (ns_k_eq hk32 (by decide) hcK0), ns_flag_f hcAp, ns_flag_t hc]
      simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · ftactic =>
      rename_i hcK0 hcAp; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_left (ns_k_eq hk32 (by decide) hcK0), ns_flag_f hcAp, ns_flag_f hc]
      simp only [Bool.false_eq_true, ↓reduceIte]; decide
    ftactic =>
    have hk0 := ns_k_ne hk32 hc; clear hc
    apply wp_call_of_spec; apply hMinSq; refine ⟨_, _, bx0, bx1, rfl, rfl, ?_⟩
    apply wp_call_of_spec; apply hMinSq; refine ⟨_, _, by0, by1, rfl, rfl, ?_⟩
    fsteps_straight; rw [ns_bv64_ofInt_add]
    apply wp_call_of_spec; apply hMaxSq; refine ⟨_, _, bx0, bx1, rfl, rfl, ?_⟩
    apply wp_call_of_spec; apply hMaxSq; refine ⟨_, _, by0, by1, rfl, rfl, ?_⟩
    fsteps_straight; rw [ns_bv64_ofInt_add]
    apply wp_call_of_spec; apply hMinSq; refine ⟨_, _, bz0, bz1, rfl, rfl, ?_⟩
    apply wp_call_of_spec; apply hMaxSq; refine ⟨_, _, bz0, bz1, rfl, rfl, ?_⟩
    apply FC.Ext.wp_join0_same (P := nurbsSsiAnalyticPrune s pm = 0)
    · intro _ hZ; refine hOkS ?_ hQ; dsimp only [Arg.val]; rw [hZ]; decide
    intro _ hJ0
    sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i hcK1; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_right hk0, ite_eq_left (ns_k_eq hk32 (by decide) hcK1), ns_flag_t hc]
      simp only [↓reduceIte]; decide
    · ftactic =>
      rename_i hcK1 hcAn; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_right hk0, ite_eq_left (ns_k_eq hk32 (by decide) hcK1), ns_flag_f hcAn]
      simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left (ns_slt_true hsr1_2I hrhoMinI hc)]
      decide
    · ftactic =>
      rename_i hcK1 hcAn
      have := ns_slt_false hsr1_2I hrhoMinI hc
      rw [hPost, ite_eq_right hk0, ite_eq_left (ns_k_eq hk32 (by decide) hcK1), ns_flag_f hcAn]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega)]
    ftactic =>
    have hk1 := ns_k_ne hk32 hc; clear hc
    apply FC.Ext.wp_join0_same (P := nurbsSsiAnalyticPrune s pm = 0)
    · intro _ hZ; exact hJ0 hZ
    intro _ _
    sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i hcK3; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left (ns_k_eq hk32 (by decide) hcK3),
        ns_flag_t hc]; simp only [↓reduceIte]; decide
    · ftactic =>
      rename_i hcK3 hcAn; rw [ns_bv64_ofInt_add] at hc; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left (ns_k_eq hk32 (by decide) hcK3),
        ns_flag_f hcAn]
      simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left (ns_slt_true hsr1_2I hrhoLzI hc)]
      decide
    · ftactic =>
      rename_i hcK3 hcAn; rw [ns_bv64_ofInt_add] at hc
      have := ns_slt_false hsr1_2I hrhoLzI hc
      rw [hPost, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left (ns_k_eq hk32 (by decide) hcK3),
        ns_flag_f hcAn]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega)]
    · ftactic =>
      rename_i hcK3; simp only [ns_bv64_ofInt_mul] at hc; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right (ns_k_ne hk32 hcK3),
        ite_eq_left (ns_slt_true hc2I hc1I hc)]; decide
    · ftactic =>
      rename_i hcK3 hcGt; simp only [ns_bv64_ofInt_mul] at hcGt hc
      have := ns_slt_false hc2I hc1I hcGt; refine hOkS ?_ hQ; dsimp only [Arg.val]
      rw [hPost, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right (ns_k_ne hk32 hcK3),
        ite_eq_right (by omega), ite_eq_left (ns_slt_true hc3I hc4I hc)]; decide
    · ftactic =>
      rename_i hcK3 hcGt; simp only [ns_bv64_ofInt_mul] at hcGt hc
      have := ns_slt_false hc2I hc1I hcGt; have := ns_slt_false hc3I hc4I hc
      rw [hPost, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right (ns_k_ne hk32 hcK3),
        ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## 26. `brep_nurbs_patch_tan_bound` -/

/-- 26. `brep_nurbs_patch_tan_bound`: exact control-net tangent interval endpoint. -/
public theorem nurbsSsi_patch_tan_bound_wp (Γ : Env)
    (hIvMul : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec) :
    ∀ xs m Q X, nurbsSsiPatchTanBoundSpec xs m Q X →
      Func.wp Γ brep_nurbs_patch_tan_bound.body xs m Q X := by
  dsimp only [brep_nurbs_patch_tan_bound, nurbsSsiPatchTanBoundSpec]
  rintro ⟨pPtr, daBv, imBv, ⟨⟩⟩ m Q X ⟨pm, dir, axis, isMax, hpV, hdir, hax, rfl, rfl, hPRo, hQ⟩
  rcases hpV with ⟨hlen, hdu1, hdu3, hdv1, hdv3, hctrlB⟩
  have hpV : NurbsSsiPatchValid pm 4096 64 := ⟨hlen, hdu1, hdu3, hdv1, hdv3, hctrlB⟩
  have hPt0 := hPRo.2.2.2.2.2 0 0 (by omega) (by omega)
  dsimp only [Func.wp, brep_nurbs_patch_tan_bound_body]
  fsteps_straight
  first | rw [ns_dir_extract hdir hax] | rw [ns_dir_extract_mod hdir hax]
  first | rw [ns_axis_extract hdir hax] | rw [ns_axis_extract_ofNat hdir hax]
  apply ns_wp_load64 hPRo.2.2.2.1; fsteps_straight
  apply ns_wp_load64 hPRo.2.2.2.2.1; fsteps_straight
  apply ns_wp_load64_eq hPt0.2.2.2.2.2.2.2 (by rw [ns_patch_ctrl0_addr pPtr]; try rfl)
  fsteps_straight
  apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
    v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl 0) axis))
  · intro _ hJ0
    fguard => hc0T hc0F
    · have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc0T
      fsteps_straight
      apply ns_wp_load64_eq hPt0.2.2.2.2.1 (by rw [ns_patch_ctrl0_addr pPtr]; try rfl)
      fsteps_straight; exact hJ0 _ (by unfold nurbsSsiCtrlComp; simp [h0])
    · have h0 : axis ≠ 0 := fun h => hc0F (by rw [h])
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
        v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl 0) axis))
      · intro _ hJ1
        fguard => hc1T hc1F
        · have h1 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc1T
          fsteps_straight
          apply ns_wp_load64_eq hPt0.2.2.2.2.2.1 (by rw [ns_patch_ctrl0_addr pPtr]; try rfl)
          fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h1])
        · have h1 : axis ≠ 1 := fun h => hc1F (by rw [h])
          have h2 : axis = 2 := by omega
          fsteps_straight
          apply ns_wp_load64_eq hPt0.2.2.2.2.2.2.1 (by rw [ns_patch_ctrl0_addr pPtr]; try rfl)
          fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h2])
      rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ0 _ rfl
  rintro _ ⟨_, ⟨⟩⟩ rfl
  apply FC.Ext.wp_loop_inv_same (ts := [i64, i64, i64, i64, i64])
    (Inv := fun (wl, wh, hl, hh, iBv, ()) =>
      ∃ i : Nat, i ≤ pm.degU + 1 ∧ iBv = BitVec.ofNat 64 i ∧
        let xs := (0, 0) :: nsPatchPrefix pm.degV i 0
        wl = BitVec.ofInt 64 (nsTanWLo pm xs) ∧ wh = BitVec.ofInt 64 (nsTanWHi pm xs) ∧
        hl = BitVec.ofInt 64 (nsTanHLo pm axis xs) ∧ hh = BitVec.ofInt 64 (nsTanHHi pm axis xs))
    (μ := fun (_, _, _, _, iBv, ()) => (pm.degU + 1) - iBv.toNat)
  · intro J hJ; fsteps_straight; exact hJ _ ⟨0, by omega, rfl, rfl, rfl, rfl, rfl⟩
  intro J xs hInv hIH
  rcases xs with ⟨wl, wh, hl, hh, iBv, ⟨⟩⟩; rcases hInv with ⟨i, hiLe, rfl, hSt1⟩
  fguard => hIT hIF
  · fsteps_straight; have hiLt := ns_fg_ule_t hIT (by omega) (by omega)
    apply FC.Ext.wp_loop_inv_same (ts := [i64, i64, i64, i64, i64])
      (Inv := fun (wl', wh', hl', hh', jBv, ()) =>
        ∃ j : Nat, j ≤ pm.degV + 1 ∧ jBv = BitVec.ofNat 64 j ∧
          let xs := (0, 0) :: nsPatchPrefix pm.degV i j
          wl' = BitVec.ofInt 64 (nsTanWLo pm xs) ∧ wh' = BitVec.ofInt 64 (nsTanWHi pm xs) ∧
          hl' = BitVec.ofInt 64 (nsTanHLo pm axis xs) ∧ hh' = BitVec.ofInt 64 (nsTanHHi pm axis xs))
      (μ := fun (_, _, _, _, jBv, ()) => (pm.degV + 1) - jBv.toNat)
    · intro J2 hJ2; fsteps_straight; exact hJ2 _ ⟨0, by omega, rfl, hSt1⟩
    intro J2 ys hInvJ hIHJ
    rcases ys with ⟨wl', wh', hl', hh', jBv, ⟨⟩⟩
    rcases hInvJ with ⟨j, hjLe, rfl, rfl, rfl, rfl, rfl⟩
    fguard => hJT hJF
    · fsteps_straight; have hjLt := ns_fg_ule_t hJT (by omega) (by omega)
      have hPt := hPRo.2.2.2.2.2 i j hiLt hjLt
      have hAddr := ns_patch_idx_addr pPtr (i := i) (j := j) (by omega) (by omega)
      have hAddrM := ns_patch_idx_addr_mod pPtr (i := i) (j := j) (by omega) (by omega)
      apply ns_wp_load64_eq hPt.2.2.2.2.2.2.2 (by (first | rw [hAddr] | rw [hAddrM]); try rfl)
      fsteps_straight
      let xsP := (0, 0) :: nsPatchPrefix pm.degV i j
      let xsN := (0, 0) :: nsPatchPrefix pm.degV i (j + 1)
      have hB := ns_tan1_bounds hpV hax (xs := xsP) (by simp [xsP]) fun p hpM => by
        simp only [xsP, List.mem_cons] at hpM
        rcases hpM with rfl | hpM
        · omega
        · have := nsPatchPrefix_mem hpM; omega
      have hcPt := hctrlB i j hiLt hjLt
      have hwPt : nurbsSsiInSym (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w 64 := by
        unfold nurbsSsiInSym; omega
      have hhPt := ns_ctrlComp_sym hax hcPt.1 hcPt.2.1 hcPt.2.2.1
      have hStp := ns_tan1_step pm axis i j
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
        v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis))
      · intro _ hJ0
        fguard => hc0T hc0F
        · have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc0T
          fsteps_straight
          apply ns_wp_load64_eq hPt.2.2.2.2.1 (by (first | rw [hAddr] | rw [hAddrM]); try rfl)
          fsteps_straight; exact hJ0 _ (by unfold nurbsSsiCtrlComp; simp [h0])
        · have h0 : axis ≠ 0 := fun h => hc0F (by rw [h])
          apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
            v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis))
          · intro _ hJ1
            fguard => hc1T hc1F
            · have h1 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc1T
              fsteps_straight
              apply ns_wp_load64_eq hPt.2.2.2.2.2.1
                (by (first | rw [hAddr] | rw [hAddrM]); try rfl)
              fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h1])
            · have h1 : axis ≠ 1 := fun h => hc1F (by rw [h])
              have h2 : axis = 2 := by omega
              fsteps_straight
              apply ns_wp_load64_eq hPt.2.2.2.2.2.2.1
                (by (first | rw [hAddr] | rw [hAddrM]); try rfl)
              fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h2])
          rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ0 _ rfl
      rintro _ ⟨_, ⟨⟩⟩ rfl
      apply ns_join_same_rev (ts := [i64])
        (P := fun (v, ()) => v = BitVec.ofInt 64 (nsTanWLo pm xsN))
      · intro _ hJ
        fguard => hT hF
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.1, ite_eq_left (ns_fg_lt hT hwPt hB.1)]; try rfl)
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.1, ite_eq_right (ns_fg_ge hF hwPt hB.1)]; try rfl)
      rintro _ ⟨_, ⟨⟩⟩ rfl
      apply ns_join_same_rev (ts := [i64])
        (P := fun (v, ()) => v = BitVec.ofInt 64 (nsTanWHi pm xsN))
      · intro _ hJ
        fguard => hT hF
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.2.1, ite_eq_left (ns_fg_lt hT hB.2.1 hwPt)]; try rfl)
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.2.1, ite_eq_right (ns_fg_ge hF hB.2.1 hwPt)]; try rfl)
      rintro _ ⟨_, ⟨⟩⟩ rfl
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
        v = BitVec.ofInt 64 (nsTanHLo pm axis xsN))
      · intro _ hJ
        fguard => hT hF
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.2.2.1, ite_eq_left (ns_fg_lt hT hhPt hB.2.2.1)]; try rfl)
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.2.2.1, ite_eq_right (ns_fg_ge hF hhPt hB.2.2.1)]; try rfl)
      rintro _ ⟨_, ⟨⟩⟩ rfl
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
        v = BitVec.ofInt 64 (nsTanHHi pm axis xsN))
      · intro _ hJ
        fguard => hT hF
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.2.2.2, ite_eq_left (ns_fg_lt hT hB.2.2.2 hhPt)]; try rfl)
        · fsteps_straight; exact hJ _ (by
            dsimp only [xsN]; rw [hStp.2.2.2, ite_eq_right (ns_fg_ge hF hB.2.2.2 hhPt)]; try rfl)
      rintro _ ⟨_, ⟨⟩⟩ rfl
      fsteps_straight
      exact hIHJ _ (ns_step_mu (by omega) (by omega))
        ⟨j + 1, by omega, ns_step_bv j, rfl, rfl, rfl, rfl⟩
    · have hjEq : j = pm.degV + 1 := by
        have := ns_fg_ule_f hJF (by omega) (by omega); omega
      subst hjEq; fsteps_straight
      exact hIH _ (ns_step_mu (by omega) (by omega))
        ⟨i + 1, by omega, ns_step_bv i, by rw [nsPatchPrefix_step_i]; try rfl,
          by rw [nsPatchPrefix_step_i]; try rfl, by rw [nsPatchPrefix_step_i]; try rfl,
          by rw [nsPatchPrefix_step_i]; try rfl⟩
  · have hiEq : i = pm.degU + 1 := by
      have := ns_fg_ule_f hIF (by omega) (by omega); omega
    subst hiEq; clear hIF hPt0 hIH; dsimp only at hSt1; rw [nsPatchPrefix_done] at hSt1
    have hDup := ns_tan1_dup_eq pm axis
    rw [hDup.1, hDup.2.1, hDup.2.2.1, hDup.2.2.2] at hSt1; rcases hSt1 with ⟨rfl, rfl, rfl, rfl⟩
    clear hDup
    let uLim := if dir = 0 then pm.degU - 1 else pm.degU
    let vLim := if dir = 0 then pm.degV else pm.degV - 1
    let stepN := if dir = 0 then 4 else 1
    have huLim3 : uLim ≤ 3 := by dsimp [uLim]; split <;> omega
    have hvLim3 : vLim ≤ 3 := by dsimp [vLim]; split <;> omega
    apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 uLim)
    · intro _ hJ
      fguard => hT hF
      · fsteps_straight; refine hJ _ ?_
        have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hT
        simp only [uLim, h0, ↓reduceIte]; exact bv_sub_ofNat (by omega) (by omega)
      · fsteps_straight; refine hJ _ ?_
        have h0 : dir ≠ 0 := fun h => hF (by rw [h]); simp [uLim, h0]
    rintro _ ⟨_, ⟨⟩⟩ rfl
    apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 vLim)
    · intro _ hJ
      fguard => hT hF
      · fsteps_straight; refine hJ _ ?_
        have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hT; simp [vLim, h0]
      · fsteps_straight; refine hJ _ ?_
        have h0 : dir ≠ 0 := fun h => hF (by rw [h])
        simp only [vLim, h0, ↓reduceIte]; exact bv_sub_ofNat (by omega) (by omega)
    rintro _ ⟨_, ⟨⟩⟩ rfl
    apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 stepN)
    · intro _ hJ
      fguard => hT hF
      · fsteps_straight; refine hJ _ ?_
        have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hT; simp [stepN, h0]
      · fsteps_straight; refine hJ _ ?_
        have h0 : dir ≠ 0 := fun h => hF (by rw [h]); simp [stepN, h0]
    rintro _ ⟨_, ⟨⟩⟩ rfl
    apply FC.Ext.wp_loop_inv_same (ts := [i64, i64, i64, i64, i64, i64])
      (Inv := fun (iBv2, dwl, dwh, dhl, dhh, fr, ()) =>
        ∃ i : Nat, i ≤ uLim + 1 ∧ iBv2 = BitVec.ofNat 64 i ∧
          let xs := nsPatchPrefix vLim i 0
          dwl = BitVec.ofInt 64 (nsTanDwLo pm stepN xs) ∧
          dwh = BitVec.ofInt 64 (nsTanDwHi pm stepN xs) ∧
          dhl = BitVec.ofInt 64 (nsTanDhLo pm axis stepN xs) ∧
          dhh = BitVec.ofInt 64 (nsTanDhHi pm axis stepN xs) ∧
          fr  = (if xs.isEmpty then 1#64 else 0#64))
      (μ := fun (iBv2, _, _, _, _, _, ()) => (uLim + 1) - iBv2.toNat)
    · intro J hJ; fsteps_straight; exact hJ _ ⟨0, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro J xs hInv hIH
    rcases xs with ⟨iBv2, dwl, dwh, dhl, dhh, fr, ⟨⟩⟩; rcases hInv with ⟨i, hiLe, rfl, hSt2⟩
    fguard => hIT hIF
    · fsteps_straight; have hiLt := ns_fg_ule_t hIT (by omega) (by omega)
      apply FC.Ext.wp_loop_inv_same (ts := [i64, i64, i64, i64, i64, i64])
        (Inv := fun (dwl', dwh', dhl', dhh', fr', jBv2, ()) =>
          ∃ j : Nat, j ≤ vLim + 1 ∧ jBv2 = BitVec.ofNat 64 j ∧
            let xs := nsPatchPrefix vLim i j
            dwl' = BitVec.ofInt 64 (nsTanDwLo pm stepN xs) ∧
            dwh' = BitVec.ofInt 64 (nsTanDwHi pm stepN xs) ∧
            dhl' = BitVec.ofInt 64 (nsTanDhLo pm axis stepN xs) ∧
            dhh' = BitVec.ofInt 64 (nsTanDhHi pm axis stepN xs) ∧
            fr'  = (if xs.isEmpty then 1#64 else 0#64))
        (μ := fun (_, _, _, _, _, jBv2, ()) => (vLim + 1) - jBv2.toNat)
      · intro J2 hJ2; fsteps_straight; exact hJ2 _ ⟨0, by omega, rfl, hSt2⟩
      intro J2 ys hInvJ hIHJ
      rcases ys with ⟨dwl', dwh', dhl', dhh', fr', jBv2, ⟨⟩⟩
      rcases hInvJ with ⟨j, hjLe, rfl, rfl, rfl, rfl, rfl, rfl⟩
      fguard => hJT hJF
      · fsteps_straight; have hjLt := ns_fg_ule_t hJT (by omega) (by omega)
        have hiDu : i ≤ pm.degU := by dsimp [uLim] at hiLt; split at hiLt <;> omega
        have hjDv : j ≤ pm.degV := by dsimp [vLim] at hjLt; split at hjLt <;> omega
        have hPt0' := hPRo.2.2.2.2.2 i j hiDu hjDv
        have hPt1' := ns_tan2_pt1_ro hPRo hdu1 hdv1 hiLt hjLt
        have hA0 := ns_patch_idx_addr pPtr (i := i) (j := j) (by omega) (by omega)
        have hA0M := ns_patch_idx_addr_mod pPtr (i := i) (j := j) (by omega) (by omega)
        have hStepLt : i * 4 + j + stepN < 16 := by
          dsimp [uLim, vLim, stepN] at hiLt hjLt ⊢
          by_cases h0 : dir = 0 <;> simp only [h0, ↓reduceIte] at hiLt hjLt ⊢ <;> omega
        have hA1 := ns_patch_idx_step_addr pPtr (i := i) (j := j) (step := stepN)
          (by omega) (by omega) hStepLt
        have hA1M := ns_patch_idx_step_addr_mod pPtr (i := i) (j := j) (step := stepN)
          (by omega) (by omega) hStepLt
        apply ns_wp_load64_eq hPt1'.2.2.2.2.2.2.2 (by (first | rw [hA1] | rw [hA1M]); try rfl)
        fsteps_straight
        apply ns_wp_load64_eq hPt0'.2.2.2.2.2.2.2 (by (first | rw [hA0] | rw [hA0M]); try rfl)
        fsteps_straight; rw [ns_bv64_ofInt_sub]
        apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
          v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis))
        · intro _ hJ0
          fguard => hc0T hc0F
          · have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc0T
            fsteps_straight
            apply ns_wp_load64_eq hPt0'.2.2.2.2.1 (by (first | rw [hA0] | rw [hA0M]); try rfl)
            fsteps_straight; exact hJ0 _ (by unfold nurbsSsiCtrlComp; simp [h0])
          · have h0 : axis ≠ 0 := fun h => hc0F (by rw [h])
            apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
              v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis))
            · intro _ hJ1
              fguard => hc1T hc1F
              · have h1 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc1T
                fsteps_straight
                apply ns_wp_load64_eq hPt0'.2.2.2.2.2.1
                  (by (first | rw [hA0] | rw [hA0M]); try rfl)
                fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h1])
              · have h1 : axis ≠ 1 := fun h => hc1F (by rw [h])
                have h2 : axis = 2 := by omega
                fsteps_straight
                apply ns_wp_load64_eq hPt0'.2.2.2.2.2.2.1
                  (by (first | rw [hA0] | rw [hA0M]); try rfl)
                fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h2])
            rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ0 _ rfl
        rintro _ ⟨_, ⟨⟩⟩ rfl
        apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
          v = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + stepN)) axis))
        · intro _ hJ0
          fguard => hc0T hc0F
          · have h0 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc0T
            fsteps_straight
            apply ns_wp_load64_eq hPt1'.2.2.2.2.1 (by (first | rw [hA1] | rw [hA1M]); try rfl)
            fsteps_straight; exact hJ0 _ (by unfold nurbsSsiCtrlComp; simp [h0]; try rfl)
          · have h0 : axis ≠ 0 := fun h => hc0F (by rw [h])
            apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
              v = BitVec.ofInt 64 (nurbsSsiCtrlComp
                (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + stepN)) axis))
            · intro _ hJ1
              fguard => hc1T hc1F
              · have h1 := (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc1T
                fsteps_straight
                apply ns_wp_load64_eq hPt1'.2.2.2.2.2.1
                  (by (first | rw [hA1] | rw [hA1M]); try rfl)
                fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h1]; try rfl)
              · have h1 : axis ≠ 1 := fun h => hc1F (by rw [h])
                have h2 : axis = 2 := by omega
                fsteps_straight
                apply ns_wp_load64_eq hPt1'.2.2.2.2.2.2.1
                  (by (first | rw [hA1] | rw [hA1M]); try rfl)
                fsteps_straight; exact hJ1 _ (by unfold nurbsSsiCtrlComp; simp [h2]; try rfl)
            rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight; exact hJ0 _ rfl
        rintro _ ⟨_, ⟨⟩⟩ rfl
        fsteps_straight; rw [ns_bv64_ofInt_sub]
        let xsP := nsPatchPrefix vLim i j; let xsN := nsPatchPrefix vLim i (j + 1)
        apply ns_join_same_rev (ts := [i64, i64, i64, i64, i64])
          (P := fun (dwl2, dwh2, dhl2, dhh2, fr2, ()) =>
            dwl2 = BitVec.ofInt 64 (nsTanDwLo pm stepN xsN) ∧
            dwh2 = BitVec.ofInt 64 (nsTanDwHi pm stepN xsN) ∧
            dhl2 = BitVec.ofInt 64 (nsTanDhLo pm axis stepN xsN) ∧
            dhh2 = BitVec.ofInt 64 (nsTanDhHi pm axis stepN xsN) ∧
            fr2  = (if xsN.isEmpty then 1#64 else 0#64))
        · intro _ hJF
          have hNeN : xsN.isEmpty = false := by dsimp [xsN]; rw [nsPatchPrefix_step_j]; simp
          fguard => hFT hFF
          · fsteps_straight; have hE := List.isEmpty_iff.mp (ns_flag_t hFT)
            have hxEq : xsN = [(i, j)] := by dsimp [xsN]; rw [nsPatchPrefix_step_j, hE]; rfl
            exact hJF _ ⟨by rw [hxEq]; rfl, by rw [hxEq]; rfl, by rw [hxEq]; rfl,
              by rw [hxEq]; rfl, by rw [hxEq]; rfl⟩
          · have hfr0 : (if (nsPatchPrefix vLim i j).isEmpty = true then 1#64 else 0#64) = 0#64 :=
              by first | exact hFF | exact Decidable.of_not_not hFF
            have hNe : xsP ≠ [] := fun h => by
              have := ns_flag_f hfr0; dsimp only [xsP] at h; simp [h] at this
            have ⟨b1, b2, b3, b4⟩ := ns_tan2_bounds hpV hdir hax (xs := xsP) hNe fun p hm => by
              have := nsPatchPrefix_mem hm; omega
            have hN2 := ns_tan2_bounds hpV hdir hax (xs := [(i, j)]) (by simp) fun p hm => by
              simp at hm; subst hm; exact ⟨hiLt, hjLt⟩
            have ⟨s1, s2, s3, s4⟩ := ns_tan2_step pm axis stepN vLim i j hNe
            simp only [nsTanDwLo, nsTanDwHi, nsTanDhLo, nsTanDhHi, nurbsSsiListMin,
              nurbsSsiListMax, List.map_cons, List.map_nil, List.foldl_nil] at hN2
            dsimp only [xsP] at b1 b2 b3 b4; dsimp only [stepN] at s1 s2 s3 s4
            have ⟨n1, n2, n3, n4⟩ := hN2
            apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
              v = BitVec.ofInt 64 (nsTanDwLo pm stepN xsN))
            · intro _ hJ
              fguard => hT hF
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s1, ite_eq_left (ns_fg_lt hT n1 b1)]; try rfl)
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s1, ite_eq_right (ns_fg_ge hF n1 b1)]; try rfl)
            rintro _ ⟨_, ⟨⟩⟩ rfl
            apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
              v = BitVec.ofInt 64 (nsTanDwHi pm stepN xsN))
            · intro _ hJ
              fguard => hT hF
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s2, ite_eq_left (ns_fg_lt hT b2 n2)]; try rfl)
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s2, ite_eq_right (ns_fg_ge hF b2 n2)]; try rfl)
            rintro _ ⟨_, ⟨⟩⟩ rfl
            apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
              v = BitVec.ofInt 64 (nsTanDhLo pm axis stepN xsN))
            · intro _ hJ
              fguard => hT hF
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s3, ite_eq_left (ns_fg_lt hT n3 b3)]; try rfl)
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s3, ite_eq_right (ns_fg_ge hF n3 b3)]; try rfl)
            rintro _ ⟨_, ⟨⟩⟩ rfl
            apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) =>
              v = BitVec.ofInt 64 (nsTanDhHi pm axis stepN xsN))
            · intro _ hJ
              fguard => hT hF
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s4, ite_eq_left (ns_fg_lt hT b4 n4)]; try rfl)
              · fsteps_straight; exact hJ _ (by
                  dsimp only [xsN, stepN]; rw [s4, ite_eq_right (ns_fg_ge hF b4 n4)]; try rfl)
            rintro _ ⟨_, ⟨⟩⟩ rfl; fsteps_straight
            exact hJF _ ⟨rfl, rfl, rfl, rfl, by rw [ns_flag_f hfr0, hNeN]⟩
        rintro _ ⟨_, _, _, _, _, ⟨⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
        fsteps_straight
        exact hIHJ _ (ns_step_mu (by omega) (by omega))
          ⟨j + 1, by omega, ns_step_bv j, rfl, rfl, rfl, rfl, rfl⟩
      · have hjEq : j = vLim + 1 := by
          have := ns_fg_ule_f hJF (by omega) (by omega); omega
        subst hjEq; fsteps_straight
        exact hIH _ (ns_step_mu (by omega) (by omega))
          ⟨i + 1, by omega, ns_step_bv i, by rw [nsPatchPrefix_step_i]; try rfl,
            by rw [nsPatchPrefix_step_i]; try rfl, by rw [nsPatchPrefix_step_i]; try rfl,
            by rw [nsPatchPrefix_step_i]; try rfl, by rw [nsPatchPrefix_step_i]; try rfl⟩
    · have hiEq : i = uLim + 1 := by
        have := ns_fg_ule_f hIF (by omega) (by omega); omega
      subst hiEq; dsimp only at hSt2; rw [nsPatchPrefix_done] at hSt2
      rcases hSt2 with ⟨rfl, rfl, rfl, rfl, _⟩
      have hne1 : nurbsSsiPatchIndices pm.degU pm.degV ≠ [] := by
        rcases ns_patchIndices_head pm.degU pm.degV with ⟨_, h⟩; rw [h]; simp
      have hne2 : nurbsSsiPatchIndices uLim vLim ≠ [] := by
        rcases ns_patchIndices_head uLim vLim with ⟨_, h⟩; rw [h]; simp
      have hB1 := ns_tan1_bounds hpV hax hne1 fun p hm => by
        rw [← nsPatchPrefix_done] at hm; have := nsPatchPrefix_mem hm; omega
      have hB2 := ns_tan2_bounds hpV hdir hax hne2 fun p hm => by
        rw [← nsPatchPrefix_done] at hm; have := nsPatchPrefix_mem hm; omega
      cases isMax with
      | false =>
        fguard; fsteps_straight
        apply wp_call_of_spec; apply hIvMul
        refine ns_ivMul_spec_of_sym false hB1.1 hB1.2.1 hB2.2.2.1 hB2.2.2.2 ?_
        fsteps_straight; apply wp_call_of_spec; apply hIvMul
        refine ns_ivMul_spec_of_sym true hB1.2.2.1 hB1.2.2.2 hB2.1 hB2.2.1 ?_
        fsteps_straight; rw [ns_bv64_ofInt_sub]; exact hQ
      | true =>
        fguard; fsteps_straight
        apply wp_call_of_spec; apply hIvMul
        refine ns_ivMul_spec_of_sym true hB1.1 hB1.2.1 hB2.2.2.1 hB2.2.2.2 ?_
        fsteps_straight; apply wp_call_of_spec; apply hIvMul
        refine ns_ivMul_spec_of_sym false hB1.2.2.1 hB1.2.2.2 hB2.1 hB2.2.1 ?_
        fsteps_straight; rw [ns_bv64_ofInt_sub]; exact hQ

/-! ## 27. `brep_nurbs_patch_norm_bound` -/

/-- 27. `brep_nurbs_patch_norm_bound`: exact control-net normal-cone interval endpoint. -/
public theorem nurbsSsi_patch_norm_bound_wp (Γ : Env)
    (hTan : Γ.Has "brep_nurbs_patch_tan_bound" nurbsSsiPatchTanBoundSpec)
    (hIvMul : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec) :
    ∀ xs m Q X, nurbsSsiPatchNormBoundSpec xs m Q X →
      Func.wp Γ brep_nurbs_patch_norm_bound.body xs m Q X := by
  dsimp only [brep_nurbs_patch_norm_bound, nurbsSsiPatchNormBoundSpec]
  rintro ⟨pPtr, axBv, imBv, ⟨⟩⟩ m Q X ⟨pm, axis, isMax, hpV, hax, rfl, rfl, hPRo, hQ⟩
  let a := if axis = 0 then 1 else if axis = 1 then 2 else 0
  let b := if axis = 0 then 2 else if axis = 1 then 0 else 1
  have ⟨haLt, hbLt⟩ := ns_axis_ab_lt axis
  dsimp only [Func.wp, brep_nurbs_patch_norm_bound_body]
  apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 a)
  · intro _ hJ0
    sym =>
    fsteps_nogrp
    · ftactic => simp [a, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
    · ftactic =>
      have h0 : axis ≠ 0 := fun h => hc (by rw [h]; rfl)
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 a)
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic => simp [a, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
        · ftactic =>
          have h1 : axis ≠ 1 := fun h => hc (by rw [h]; rfl)
          simp [a, h0, h1]
      rintro _ ⟨_, ⟨⟩⟩ rfl; exact hJ0 _ rfl
  rintro _ ⟨_, ⟨⟩⟩ rfl
  apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 b)
  · intro _ hJ0
    sym =>
    fsteps_nogrp
    · ftactic => simp [b, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
    · ftactic =>
      have h0 : axis ≠ 0 := fun h => hc (by rw [h]; rfl)
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 b)
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic => simp [b, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
        · ftactic =>
          have h1 : axis ≠ 1 := fun h => hc (by rw [h]; rfl)
          simp [b, h0, h1]
      rintro _ ⟨_, ⟨⟩⟩ rfl; exact hJ0 _ rfl
  rintro _ ⟨_, ⟨⟩⟩ rfl
  have h4a : (4 : BitVec 64) + BitVec.ofNat 64 a = BitVec.ofNat 64 (1 * 4 + a) := by
    rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]
  have h4b : (4 : BitVec 64) + BitVec.ofNat 64 b = BitVec.ofNat 64 (1 * 4 + b) := by
    rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 0 a false hpV (by decide) haLt (by simp) hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 0 a true hpV (by decide) haLt (by simp) hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 0 b false hpV (by decide) hbLt (by simp) hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 0 b true hpV (by decide) hbLt (by simp) hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 1 a false hpV (by decide) haLt h4a hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 1 a true hpV (by decide) haLt h4a hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 1 b false hpV (by decide) hbLt h4b hPRo ?_
  apply wp_call_of_spec; apply hTan
  refine ns_tan_spec 1 b true hpV (by decide) hbLt h4b hPRo ?_
  have ht (d x : Nat) (im : Bool) (hd : d ≤ 1) (hx : x < 3) :=
    ns_patchTanBound_sym (dir := d) (axis := x) (isMax := im) hpV hd hx
  cases isMax with
  | false =>
    sym =>
    fsteps_nogrp
    ftactic =>
    apply wp_call_of_spec; apply hIvMul
    refine ns_ivMul_spec_of_sym false (ht 0 a false (by decide) haLt) (ht 0 a true (by decide) haLt)
      (ht 1 b false (by decide) hbLt) (ht 1 b true (by decide) hbLt) ?_
    apply wp_call_of_spec; apply hIvMul
    refine ns_ivMul_spec_of_sym true (ht 0 b false (by decide) hbLt) (ht 0 b true (by decide) hbLt)
      (ht 1 a false (by decide) haLt) (ht 1 a true (by decide) haLt) ?_
    sym => fsteps_nogrp; ftactic => rw [ns_bv64_ofInt_sub]; exact hQ
  | true =>
    sym =>
    fsteps_nogrp
    ftactic =>
    apply wp_call_of_spec; apply hIvMul
    refine ns_ivMul_spec_of_sym true (ht 0 a false (by decide) haLt) (ht 0 a true (by decide) haLt)
      (ht 1 b false (by decide) hbLt) (ht 1 b true (by decide) hbLt) ?_
    apply wp_call_of_spec; apply hIvMul
    refine ns_ivMul_spec_of_sym false (ht 0 b false (by decide) hbLt) (ht 0 b true (by decide) hbLt)
      (ht 1 a false (by decide) haLt) (ht 1 a true (by decide) haLt) ?_
    sym => fsteps_nogrp; ftactic => rw [ns_bv64_ofInt_sub]; exact hQ

/-! ## 28. `brep_nurbs_cones_transverse_axis` -/

/-- 28. `brep_nurbs_cones_transverse_axis`: exact normal-cone cross-product axis exclusion. -/
public theorem nurbsSsi_cones_transverse_axis_wp (Γ : Env)
    (hNorm : Γ.Has "brep_nurbs_patch_norm_bound" nurbsSsiPatchNormBoundSpec)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec)
    (hCeil : Γ.Has "brep_nurbs_ceil_div" nurbsSsiCeilDivSpec)
    (hIvMul : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec) :
    ∀ xs m Q X, nurbsSsiConesTransverseAxisSpec xs m Q X →
      Func.wp Γ brep_nurbs_cones_transverse_axis.body xs m Q X := by
  dsimp only [brep_nurbs_cones_transverse_axis, nurbsSsiConesTransverseAxisSpec]
  rintro ⟨p1Ptr, p2Ptr, axBv, ⟨⟩⟩ m Q X ⟨p1, p2, axis, hp1, hp2, hax, rfl, hP1Ro, hP2Ro, hQ⟩
  let a := if axis = 0 then 1 else if axis = 1 then 2 else 0
  let b := if axis = 0 then 2 else if axis = 1 then 0 else 1
  have ⟨haLt, hbLt⟩ := ns_axis_ab_lt axis
  have hLimI : NurbsSsiInI64 nurbsSsiNormShiftLim := by
    unfold NurbsSsiInI64 nurbsSsiNormShiftLim; omega
  have hNLimI : NurbsSsiInI64 (-nurbsSsiNormShiftLim) := by
    unfold NurbsSsiInI64 nurbsSsiNormShiftLim; omega
  dsimp only [Func.wp, brep_nurbs_cones_transverse_axis_body]
  apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 a)
  · intro _ hJ0
    sym =>
    fsteps_nogrp
    · ftactic => simp [a, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
    · ftactic =>
      have h0 : axis ≠ 0 := fun h => hc (by rw [h]; rfl)
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 a)
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic => simp [a, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
        · ftactic =>
          have h1 : axis ≠ 1 := fun h => hc (by rw [h]; rfl)
          simp [a, h0, h1]
      rintro _ ⟨_, ⟨⟩⟩ rfl; exact hJ0 _ rfl
  rintro _ ⟨_, ⟨⟩⟩ rfl
  apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 b)
  · intro _ hJ0
    sym =>
    fsteps_nogrp
    · ftactic => simp [b, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
    · ftactic =>
      have h0 : axis ≠ 0 := fun h => hc (by rw [h]; rfl)
      apply ns_join_same_rev (ts := [i64]) (P := fun (v, ()) => v = BitVec.ofNat 64 b)
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic => simp [b, (ns_bv64_ofNat_eq_iff (by omega) (by decide)).mp hc]
        · ftactic =>
          have h1 : axis ≠ 1 := fun h => hc (by rw [h]; rfl)
          simp [b, h0, h1]
      rintro _ ⟨_, ⟨⟩⟩ rfl; exact hJ0 _ rfl
  rintro _ ⟨_, ⟨⟩⟩ rfl
  apply wp_call_of_spec; apply hNorm; refine ⟨p1, a, false, hp1, haLt, rfl, rfl, hP1Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p1, a, true, hp1, haLt, rfl, rfl, hP1Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p1, b, false, hp1, hbLt, rfl, rfl, hP1Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p1, b, true, hp1, hbLt, rfl, rfl, hP1Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p2, a, false, hp2, haLt, rfl, rfl, hP2Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p2, a, true, hp2, haLt, rfl, rfl, hP2Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p2, b, false, hp2, hbLt, rfl, rfl, hP2Ro, ?_⟩
  apply wp_call_of_spec; apply hNorm; refine ⟨p2, b, true, hp2, hbLt, rfl, rfl, hP2Ro, ?_⟩
  have h1a0 := ns_patchNormBound_sym (isMax := false) hp1 haLt
  have h1a1 := ns_patchNormBound_sym (isMax := true) hp1 haLt
  have h1b0 := ns_patchNormBound_sym (isMax := false) hp1 hbLt
  have h1b1 := ns_patchNormBound_sym (isMax := true) hp1 hbLt
  have h2a0 := ns_patchNormBound_sym (isMax := false) hp2 haLt
  have h2a1 := ns_patchNormBound_sym (isMax := true) hp2 haLt
  have h2b0 := ns_patchNormBound_sym (isMax := false) hp2 hbLt
  have h2b1 := ns_patchNormBound_sym (isMax := true) hp2 hbLt
  have hTo61 {v : Int} (h : nurbsSsiInSym v 1224099233792) : nurbsSsiInSym v (2 ^ 61) := by
    unfold nurbsSsiInSym at h ⊢; omega
  let r1 := nsScaleNorm p1 a b; let r2 := nsScaleNorm p2 a b
  apply ns_join_same_rev (ts := [i64, i64, i64, i64]) (P := fun (v0, v1, v2, v3, ()) =>
    v0 = BitVec.ofInt 64 r1.1 ∧ v1 = BitVec.ofInt 64 r1.2.1 ∧
    v2 = BitVec.ofInt 64 r1.2.2.1 ∧ v3 = BitVec.ofInt 64 r1.2.2.2)
  · intro _ _
    apply ns_join0_same_rev
      (P := nurbsSsiPatchNormBound p1 a false < -nurbsSsiNormShiftLim ∨
            nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p1 a true ∨
            nurbsSsiPatchNormBound p1 b false < -nurbsSsiNormShiftLim ∨
            nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p1 b true)
    · intro _ _
      sym =>
      fsteps_nogrp
      · ftactic =>
        rw [ns_bv64_negLim] at hc
        exact Or.inl (ns_slt_true (ns_inI64_of_sym h1a0 (by decide)) hNLimI hc)
      · ftactic =>
        exact Or.inr (Or.inl (ns_slt_true hLimI (ns_inI64_of_sym h1a1 (by decide)) hc))
      · ftactic =>
        rw [ns_bv64_negLim] at hc
        exact Or.inr (Or.inr (Or.inl (ns_slt_true (ns_inI64_of_sym h1b0 (by decide)) hNLimI hc)))
      · ftactic =>
        exact Or.inr (Or.inr (Or.inr (ns_slt_true hLimI (ns_inI64_of_sym h1b1 (by decide)) hc)))
      · ftactic =>
        rename_i hc1 hc2 hc3; rw [ns_bv64_negLim] at hc1 hc3
        have := ns_slt_false (ns_inI64_of_sym h1a0 (by decide)) hNLimI hc1
        have := ns_slt_false hLimI (ns_inI64_of_sym h1a1 (by decide)) hc2
        have := ns_slt_false (ns_inI64_of_sym h1b0 (by decide)) hNLimI hc3
        have := ns_slt_false hLimI (ns_inI64_of_sym h1b1 (by decide)) hc
        dsimp only [r1, nsScaleNorm]
        rw [ite_eq_right (by dsimp only [a, b] at *; unfold nurbsSsiNormShiftLim at *; omega)]
        exact ⟨rfl, rfl, rfl, rfl⟩
    intro _ hCond
    apply wp_call_of_spec; apply hFloor
    refine ns_fdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h1a0) ?_
    apply wp_call_of_spec; apply hCeil
    refine ns_cdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h1a1) ?_
    apply wp_call_of_spec; apply hFloor
    refine ns_fdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h1b0) ?_
    apply wp_call_of_spec; apply hCeil
    refine ns_cdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h1b1) ?_
    sym =>
    fsteps_nogrp
    ftactic =>
    dsimp only [r1, nsScaleNorm]; rw [ite_eq_left hCond]; exact ⟨rfl, rfl, rfl, rfl⟩
  rintro _ ⟨_, _, _, _, ⟨⟩⟩ ⟨rfl, rfl, rfl, rfl⟩
  apply ns_join_same_rev (ts := [i64, i64, i64, i64]) (P := fun (v0, v1, v2, v3, ()) =>
    v0 = BitVec.ofInt 64 r2.1 ∧ v1 = BitVec.ofInt 64 r2.2.1 ∧
    v2 = BitVec.ofInt 64 r2.2.2.1 ∧ v3 = BitVec.ofInt 64 r2.2.2.2)
  · intro _ _
    apply ns_join0_same_rev
      (P := nurbsSsiPatchNormBound p2 a false < -nurbsSsiNormShiftLim ∨
            nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p2 a true ∨
            nurbsSsiPatchNormBound p2 b false < -nurbsSsiNormShiftLim ∨
            nurbsSsiNormShiftLim < nurbsSsiPatchNormBound p2 b true)
    · intro _ _
      sym =>
      fsteps_nogrp
      · ftactic =>
        rw [ns_bv64_negLim] at hc
        exact Or.inl (ns_slt_true (ns_inI64_of_sym h2a0 (by decide)) hNLimI hc)
      · ftactic =>
        exact Or.inr (Or.inl (ns_slt_true hLimI (ns_inI64_of_sym h2a1 (by decide)) hc))
      · ftactic =>
        rw [ns_bv64_negLim] at hc
        exact Or.inr (Or.inr (Or.inl (ns_slt_true (ns_inI64_of_sym h2b0 (by decide)) hNLimI hc)))
      · ftactic =>
        exact Or.inr (Or.inr (Or.inr (ns_slt_true hLimI (ns_inI64_of_sym h2b1 (by decide)) hc)))
      · ftactic =>
        rename_i hc1 hc2 hc3; rw [ns_bv64_negLim] at hc1 hc3
        have := ns_slt_false (ns_inI64_of_sym h2a0 (by decide)) hNLimI hc1
        have := ns_slt_false hLimI (ns_inI64_of_sym h2a1 (by decide)) hc2
        have := ns_slt_false (ns_inI64_of_sym h2b0 (by decide)) hNLimI hc3
        have := ns_slt_false hLimI (ns_inI64_of_sym h2b1 (by decide)) hc
        dsimp only [r2, nsScaleNorm]
        rw [ite_eq_right (by dsimp only [a, b] at *; unfold nurbsSsiNormShiftLim at *; omega)]
        exact ⟨rfl, rfl, rfl, rfl⟩
    intro _ hCond
    apply wp_call_of_spec; apply hFloor
    refine ns_fdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h2a0) ?_
    apply wp_call_of_spec; apply hCeil
    refine ns_cdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h2a1) ?_
    apply wp_call_of_spec; apply hFloor
    refine ns_fdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h2b0) ?_
    apply wp_call_of_spec; apply hCeil
    refine ns_cdiv_spec (d := nurbsSsiNormShiftDen) (hTo61 h2b1) ?_
    sym =>
    fsteps_nogrp
    ftactic =>
    dsimp only [r2, nsScaleNorm]; rw [ite_eq_left hCond]; exact ⟨rfl, rfl, rfl, rfl⟩
  rintro _ ⟨_, _, _, _, ⟨⟩⟩ ⟨rfl, rfl, rfl, rfl⟩
  have ⟨a0, a1, b0, b1⟩ := ns_scaleNorm_sym hp1 haLt hbLt
  have ⟨c0, c1, d0, d1⟩ := ns_scaleNorm_sym hp2 haLt hbLt
  apply wp_call_of_spec; apply hIvMul; refine ns_ivMul_spec_of_sym false a0 a1 d0 d1 ?_
  apply wp_call_of_spec; apply hIvMul; refine ns_ivMul_spec_of_sym true b0 b1 c0 c1 ?_
  apply ns_wp_let; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]; rw [ns_bv64_ofInt_sub]
  apply wp_call_of_spec; apply hIvMul; refine ns_ivMul_spec_of_sym true a0 a1 d0 d1 ?_
  apply wp_call_of_spec; apply hIvMul; refine ns_ivMul_spec_of_sym false b0 b1 c0 c1 ?_
  apply ns_wp_let; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]; rw [ns_bv64_ofInt_sub]
  have hm1 := ns_ivMul_sym_bound (by decide) a0 a1 d0 d1 false
  have hm2 := ns_ivMul_sym_bound (by decide) b0 b1 c0 c1 true
  have hm3 := ns_ivMul_sym_bound (by decide) a0 a1 d0 d1 true
  have hm4 := ns_ivMul_sym_bound (by decide) b0 b1 c0 c1 false
  have hcLoI : NurbsSsiInI64 (nurbsSsiIvMul r1.1 r1.2.1 r2.2.2.1 r2.2.2.2 false -
      nurbsSsiIvMul r1.2.2.1 r1.2.2.2 r2.1 r2.2.1 true) := by
    unfold nurbsSsiInSym nurbsSsiNormShiftLim at hm1 hm2; unfold NurbsSsiInI64
    dsimp only [r1, r2, a, b]; omega
  have hcHiI : NurbsSsiInI64 (nurbsSsiIvMul r1.1 r1.2.1 r2.2.2.1 r2.2.2.2 true -
      nurbsSsiIvMul r1.2.2.1 r1.2.2.2 r2.1 r2.2.1 false) := by
    unfold nurbsSsiInSym nurbsSsiNormShiftLim at hm3 hm4; unfold NurbsSsiInI64
    dsimp only [r1, r2, a, b]; omega
  have hDef : nurbsSsiConesTransverseAxis p1 p2 axis =
      decide (0 < nurbsSsiIvMul r1.1 r1.2.1 r2.2.2.1 r2.2.2.2 false -
        nurbsSsiIvMul r1.2.2.1 r1.2.2.2 r2.1 r2.2.1 true ∨
        nurbsSsiIvMul r1.1 r1.2.1 r2.2.2.1 r2.2.2.2 true -
        nurbsSsiIvMul r1.2.2.1 r1.2.2.2 r2.1 r2.2.1 false < 0) := rfl
  sym =>
  fsteps_nogrp
  · ftactic =>
    rw [hDef, decide_eq_true (Or.inl (ns_slt_true ns_inI64_zero hcLoI hc))] at hQ; exact hQ
  · ftactic =>
    rw [hDef, decide_eq_true (Or.inr (ns_slt_true hcHiI ns_inI64_zero hc))] at hQ; exact hQ
  · ftactic =>
    rename_i hc1
    have := ns_slt_false ns_inI64_zero hcLoI hc1; have := ns_slt_false hcHiI ns_inI64_zero hc
    rw [hDef, decide_eq_false (by omega)] at hQ; exact hQ

/-! ## 29. **[EXPORT 6]** `brep_nurbs_patch_pair_prune_and_cone` -/

/-- 29. **[EXPORT 6]** `brep_nurbs_patch_pair_prune_and_cone`: AABB & normal-cone gate. -/
public theorem nurbsSsi_patch_pair_prune_and_cone_wp (Γ : Env)
    (hCheckPatch : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec)
    (hAxisBnd : Γ.Has "brep_nurbs_patch_axis_bound" nurbsSsiPatchAxisBoundSpec)
    (hCones : Γ.Has "brep_nurbs_cones_transverse_axis" nurbsSsiConesTransverseAxisSpec) :
    ∀ xs m Q X, nurbsSsiPatchPairPruneAndConeSpec xs m Q X →
      Func.wp Γ brep_nurbs_patch_pair_prune_and_cone.body xs m Q X := by
  dsimp only [brep_nurbs_patch_pair_prune_and_cone, nurbsSsiPatchPairPruneAndConeSpec]
  rintro ⟨p1Ptr, p2Ptr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ⟩ | ⟨p1, p2, R, h1Ne, h2Ne, hoNe, hSlot, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_nurbs_patch_pair_prune_and_cone_body]
    rcases hNull with rfl | rfl | rfl <;> (
      sym => fsteps_nogrp; all_goals (ftactic => first | exact hQ | contradiction))
  have hP1Ro := ns_frame_patch hSlot fun mR hmR => (hRo mR hmR).1
  have hP2Ro := ns_frame_patch hSlot fun mR hmR => (hRo mR hmR).2
  have hFail := ns_pair_fail_ret hSlot hQ
  dsimp only [Func.wp, brep_nurbs_patch_pair_prune_and_cone_body]
  sym =>
  fsteps_nogrp
  all_goals try (ftactic => contradiction)
  ftactic =>
  apply wp_call_of_spec; apply hCheckPatch
  refine Or.inr ⟨p1, 4096, 64, h1Ne, by decide, by decide, rfl, rfl, hP1Ro, fun rc1 hIff1 _ => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun hOk => hc (hIff1.mpr hOk.1)
  ftactic =>
  have hp1 := hIff1.mp hc
  apply wp_call_of_spec; apply hCheckPatch
  refine Or.inr ⟨p2, 4096, 64, h2Ne, by decide, by decide, rfl, rfl, hP2Ro, fun rc2 hIff2 _ => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun hOk => hc (hIff2.mpr hOk.2)
  ftactic =>
  have hp2 := hIff2.mp hc
  have hOk : NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64 := ⟨hp1, hp2⟩
  have hP1A := ns_patchRo_to_active hp1.2.2.1 hp1.2.2.2.2.1 hP1Ro
  have hP2A := ns_patchRo_to_active hp2.2.2.1 hp2.2.2.2.2.1 hP2Ro
  apply FC.Ext.wp_loop_inv_same (ts := [i64])
    (Inv := fun (axBv, ()) =>
      ∃ ax : Nat, ax ≤ 3 ∧ axBv = BitVec.ofNat 64 ax ∧ ∀ k, k < ax → ¬ nsPairSepAxis p1 p2 k)
    (μ := fun (axBv, ()) => 3 - axBv.toNat)
  · intro J hJ; exact hJ _ ⟨0, by decide, rfl, fun k hk => by omega⟩
  intro J xs hInv hIH
  rcases xs with ⟨axBv, ⟨⟩⟩; rcases hInv with ⟨ax, haxLe, rfl, hNoSep⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
    have haxLt := ns_ult3_true (by omega) hc
    apply wp_call_of_spec; apply hAxisBnd
    refine ⟨p1, 4096, 64, ax, false, hp1, by decide, by decide, haxLt, rfl, rfl, hP1A, ?_⟩
    apply wp_call_of_spec; apply hAxisBnd
    refine ⟨p1, 4096, 64, ax, true, hp1, by decide, by decide, haxLt, rfl, rfl, hP1A, ?_⟩
    apply wp_call_of_spec; apply hAxisBnd
    refine ⟨p2, 4096, 64, ax, false, hp2, by decide, by decide, haxLt, rfl, rfl, hP2A, ?_⟩
    apply wp_call_of_spec; apply hAxisBnd
    refine ⟨p2, 4096, 64, ax, true, hp2, by decide, by decide, haxLt, rfl, rfl, hP2A, ?_⟩
    have hlo1 := ns_patchAxisBound_sym (isMax := false) hp1 haxLt
    have hhi1 := ns_patchAxisBound_sym (isMax := true) hp1 haxLt
    have hlo2 := ns_patchAxisBound_sym (isMax := false) hp2 haxLt
    have hhi2 := ns_patchAxisBound_sym (isMax := true) hp2 haxLt
    apply FC.Ext.wp_join0_same (P := nsPairSepAxis p1 p2 ax)
    · intro _ hSep
      have hGate := ns_pairGate_disjoint haxLt hNoSep hSep
      obtain ⟨w0, w1, hCells⟩ := ns_word64Slots_unpack2 hSlot
      apply ns_wp_store64_any
        (fperm% hCells : (cell64 outPtr w0 ⋆ (cell64 (outPtr + 8#64) w1 ⋆ R)) m)
      intro m1 hm1
      apply ns_wp_store64_any
        (fperm% hm1 : (cell64 (outPtr + 8#64) w1 ⋆ (cell64 outPtr 1#64 ⋆ R)) m1)
      intro m2 hm2
      exact ns_pair_finish hm2 hOk (by rw [hGate]; try rfl) (by rw [hGate]; try rfl) hQ
    intro _ _
    sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl (ns_lt hhi1 hlo2 hc)
    · ftactic => exact Or.inr (ns_lt hhi2 hlo1 hc)
    · ftactic => exact ns_step_mu (by omega) (by decide)
    · ftactic =>
      rename_i hc1; have hn1 := ns_ge hhi1 hlo2 hc1; have hn2 := ns_ge hhi2 hlo1 hc
      refine ⟨ax + 1, by omega, ns_step_bv ax, fun k hk => ?_⟩
      by_cases hke : k = ax
      · subst hke
        rintro (h | h)
        · exact hn1 h
        · exact hn2 h
      · exact hNoSep k (by omega)
  · ftactic =>
    have haxEq : ax = 3 := by have := ns_ult3_false (by omega) hc; omega
    subst haxEq
    apply FC.Ext.wp_loop_inv_same (ts := [i64])
      (Inv := fun (axBv2, ()) =>
        ∃ ax2 : Nat, ax2 ≤ 3 ∧ axBv2 = BitVec.ofNat 64 ax2 ∧
          ∀ k, k < ax2 → nurbsSsiConesTransverseAxis p1 p2 k = false)
      (μ := fun (axBv2, ()) => 3 - axBv2.toNat)
    · intro J2 hJ2; exact hJ2 _ ⟨0, by decide, rfl, fun k hk => by omega⟩
    intro J2 ys hInv2 hIH2
    rcases ys with ⟨axBv2, ⟨⟩⟩; rcases hInv2 with ⟨ax2, hax2Le, rfl, hNoTr⟩
    sym =>
    fsteps_nogrp
    · ftactic =>
      have hax2Lt := ns_ult3_true (by omega) hc
      apply wp_call_of_spec; apply hCones
      refine ⟨p1, p2, ax2, hp1, hp2, hax2Lt, rfl, hP1A, hP2A, ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
        have hGate := ns_pairGate_transverse hax2Lt hNoSep hNoTr (ns_flag_t hc)
        obtain ⟨w0, w1, hCells⟩ := ns_word64Slots_unpack2 hSlot
        apply ns_wp_store64_any
          (fperm% hCells : (cell64 outPtr w0 ⋆ (cell64 (outPtr + 8#64) w1 ⋆ R)) m)
        intro m1 hm1
        apply ns_wp_store64_any
          (fperm% hm1 : (cell64 (outPtr + 8#64) w1 ⋆ (cell64 outPtr 2#64 ⋆ R)) m1)
        intro m2 hm2
        exact ns_pair_finish hm2 hOk (by rw [hGate]; try rfl) (by rw [hGate]; try rfl) hQ
      · ftactic => exact ns_step_mu (by omega) (by decide)
      · ftactic =>
        have hF := ns_flag_f hc
        refine ⟨ax2 + 1, by omega, ns_step_bv ax2, fun k hk => ?_⟩
        by_cases hke : k = ax2
        · subst hke; exact hF
        · exact hNoTr k (by omega)
    · ftactic =>
      have hax2Eq : ax2 = 3 := by have := ns_ult3_false (by omega) hc; omega
      subst hax2Eq
      have hGate := ns_pairGate_indet hNoSep hNoTr
      obtain ⟨w0, w1, hCells⟩ := ns_word64Slots_unpack2 hSlot
      apply ns_wp_store64_any
        (fperm% hCells : (cell64 outPtr w0 ⋆ (cell64 (outPtr + 8#64) w1 ⋆ R)) m)
      intro m1 hm1
      apply ns_wp_store64_any
        (fperm% hm1 : (cell64 (outPtr + 8#64) w1 ⋆ (cell64 outPtr 0#64 ⋆ R)) m1)
      intro m2 hm2
      exact ns_pair_finish hm2 hOk (by rw [hGate]; try rfl) (by rw [hGate]; try rfl) hQ

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_local_hl_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_analytic_hull_prune_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_tan_bound_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_norm_bound_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_cones_transverse_axis_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_pair_prune_and_cone_wp

end LeanQbe.T.Examples.BRep.Proofs
