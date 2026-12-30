/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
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
# VKernelCad3DAutonomousPipelineWp — Tier-1 WP Proof for Function `30` (`build_autonomous`)

100% Tier-1 full functional `Γ`-parametric FrameCalc V2.10 (`framecalc.check true`,
`framecalc.foldPk true`, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
CPS `wp` proof for the top-level 1-arg self-contained autonomous 3D Collins CAD pipeline:
* `30`. `brep_vkcad3d_build_autonomous` (`vkCad3d_build_autonomous_wp`)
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

/-! ## 1. Header & Slot Helpers -/

private theorem apl_actx_loads {p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr : BitVec 64}
    {fCap yCap yU zsCap zCap zU xCap nx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAutoCtxHdrAt p pctxPtr fBufPtr yPoolPtr zsBufPtr zPoolPtr xIntsPtr
      fCap yCap yU zsCap zCap zU xCap nx ⋆ R) m) :
    zsCap < 2 ^ 64 ∧ zCap < 2 ^ 64 ∧
    loadVal m i64 p = some pctxPtr ∧
    loadVal m i64 (p + 8#64) = some fBufPtr ∧
    loadVal m i64 (p + 24#64) = some yPoolPtr ∧
    loadVal m i64 (p + 48#64) = some zsBufPtr ∧
    loadVal m i64 (p + 64#64) = some zPoolPtr ∧
    loadVal m i64 (p + 88#64) = some xIntsPtr := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, hzsC, hzC, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hzsC, hzC,
    loadVal_cell64 (fperm% hF : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 64#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 88#64) _ ⋆ _) m)⟩

private theorem apl_pctx_loads {p fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr : BitVec 64}
    {nF bCap nbOut ncOut op nEx fl pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dPipelineCtxHdrAt p fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr
      nF bCap nbOut ncOut op nEx fl pad ⋆ R) m) :
    op < 2 ^ 64 ∧ fl < 2 ^ 64 ∧
    loadVal m i64 (p + 16#64) = some lPtr ∧
    loadVal m i64 (p + 24#64) = some asPtr ∧
    loadVal m i64 (p + 32#64) = some riPtr ∧
    loadVal m i64 (p + 40#64) = some roPtr ∧
    loadVal m i64 (p + 48#64) = some smPtr ∧
    loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 op) ∧
    loadVal m i64 (p + 88#64) = some evPtr ∧
    loadVal m i64 (p + 96#64) = some exPtr ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 nEx) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 fl) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hop, _, hfl, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hop, hfl,
    loadVal_cell64 (fperm% hF : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 40#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 80#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 88#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 96#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 104#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 112#64) _ ⋆ _) m)⟩

private theorem apl_word3_store {p v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dWord64Slots p 3 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    let m2 := storeMem m1 i64 (p + 16#64) v2
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ R) m2 := by
  have h3 : VkCad3dWord64Slots p 3 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 16#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h3] at hm
  obtain ⟨ma0, mb0, u0, d0, ⟨_, c0⟩, r0⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨s0, h0⟩ := store_cell64 v0 (sep_iff.mpr ⟨ma0, mb0, u0, d0, c0, r0⟩)
  obtain ⟨ma1, mb1, u1, d1, ⟨_, c1⟩, r1⟩ := sep_iff.mp
    (fperm% h0 : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, h1⟩ := store_cell64 v1 (sep_iff.mpr ⟨ma1, mb1, u1, d1, c1, r1⟩)
  obtain ⟨ma2, mb2, u2, d2, ⟨_, c2⟩, r2⟩ := sep_iff.mp
    (fperm% h1 : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, h2⟩ := store_cell64 v2 (sep_iff.mpr ⟨ma2, mb2, u2, d2, c2, r2⟩)
  exact ⟨s0, s1, s2, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, by fperm h2⟩

private theorem apl_regIn_five_stores {riPtr adP naBv shP nsBv opBv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dWord64Slots riPtr 4 ⋆ VkCad3dWord64Slots (riPtr + 96#64) 1 ⋆ R) m) :
    let m0 := storeMem m  i64 riPtr           adP
    let m1 := storeMem m0 i64 (riPtr + 8#64)  naBv
    let m2 := storeMem m1 i64 (riPtr + 16#64) shP
    let m3 := storeMem m2 i64 (riPtr + 24#64) nsBv
    let m4 := storeMem m3 i64 (riPtr + 96#64) opBv
    storeOk m i64 riPtr ∧ storeOk m0 i64 (riPtr + 8#64) ∧ storeOk m1 i64 (riPtr + 16#64) ∧
    storeOk m2 i64 (riPtr + 24#64) ∧ storeOk m3 i64 (riPtr + 96#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧ (∃ P, (P ⋆ R) m3) ∧
    (cell64 riPtr adP ⋆ cell64 (riPtr + 8#64) naBv ⋆ cell64 (riPtr + 16#64) shP ⋆
     cell64 (riPtr + 24#64) nsBv ⋆ cell64 (riPtr + 96#64) opBv ⋆ R) m4 := by
  obtain ⟨s0, s1, s2, s3, ⟨P0, h0⟩, ⟨P1, h1⟩, ⟨P2, h2⟩, h3⟩ := vkCad3d_word4_store
    (v0 := adP) (v1 := naBv) (v2 := shP) (v3 := nsBv)
    (fperm% hm : (VkCad3dWord64Slots riPtr 4 ⋆ _) m)
  obtain ⟨s4, h4⟩ := vkCad3d_word64Slots_one_store opBv
    (fperm% h3 : (VkCad3dWord64Slots (riPtr + 96#64) 1 ⋆ _) _)
  exact ⟨s0, s1, s2, s3, s4, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩,
    ⟨_, by fperm h3⟩, by fperm h4⟩

/-! ## 2. Function `30`: `vkCad3d_build_autonomous_wp` -/

/-- 30. `brep_vkcad3d_build_autonomous`: top-level 1-arg self-contained autonomous 3D CAD WP. -/
public theorem vkCad3d_build_autonomous_wp (Γ : Env)
    (hCol : Γ.Has "brep_vkcad3d_collect_x_events" vkCad3dCollectXEventsSpec)
    (hSrt : Γ.Has "brep_vkcad3d_sort_dedup_events" vkCad3dSortDedupEventsSpec)
    (hFib : Γ.Has "brep_vkcad3d_build_autonomous_fibers" vkCad3dBuildAutonomousFibersSpec)
    (hBas : Γ.Has "brep_vkcad3d_build_base_2d" vkCad3dBuildBase2DSpec)
    (hSlv : Γ.Has "brep_vkcad3d_solve_z_stack_autonomous" vkCad3dSolveZStackAutoSpec)
    (hLif : Γ.Has "brep_vkcad3d_lift_one_stack" vkCad3dLiftOneStackSpec)
    (hAdj : Γ.Has "brep_vkcad3d_build_adjs_and_sheets" vkCad3dBuildAdjsAndSheetsSpec)
    (hReg : Γ.Has "brep_vkcad3d_regularize_and_extract" vkCad3dRegularizeAndExtractSpec)
    (hPin : Γ.Has "brep_vkcad3d_verify_pinch_and_stars" vkCad3dVerifyPinchAndStarsSpec) :
    ∀ xs m Q X, vkCad3dBuildAutonomousSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_build_autonomous.body xs m Q X := by
  dsimp only [brep_vkcad3d_build_autonomous, vkCad3dBuildAutonomousSpec]
  rintro ⟨actxPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hActxNe, pctxPtr, fBufPtr, yPoolPtr, zsBufPtr, zPoolPtr, xIntsPtr,
      fCap, yCap, yU0, zsCap, zCap, zU0, xCap, nx0, R0, hmA, hPctxOr⟩)
  · dsimp only at hNull; subst hNull
    unfold Func.wp brep_vkcad3d_build_autonomous_body; c0_hfast_nogrp
    · exact hQ0
    · exact absurd rfl hc
  · dsimp only at hActxNe hmA hPctxOr
    obtain ⟨hzsC64, hzC64, lPctx, lFBuf, lYPool, lZsBuf, lZPool, lXInts⟩ := apl_actx_loads hmA
    unfold Func.wp brep_vkcad3d_build_autonomous_body; c0_hfast_nogrp
    · exact absurd hc hActxNe
    apply vkCad3d_wp_load64 lPctx; c0_hfast_nogrp
    · rcases hPctxOr with ⟨_, hQ3⟩ | ⟨hPne, _⟩; exact hQ3; exact absurd hc hPne
    rcases hPctxOr with ⟨hP0, _⟩ | ⟨_, fPtr0, lPtr, asPtr, riPtr, roPtr, smPtr, evPtr, exPtr,
      nF0, bCap, nbOut0, ncOut0, op, nEx, fl, pad, R1, _, _, hmP, hFlOr⟩
    · exact absurd hP0 hc
    obtain ⟨hop64, hfl64, llP, lasP, lriP, lroP, lsmP, lop, levP, lexP, lnEx, lfl⟩ :=
      apl_pctx_loads hmP
    have hflN := vkCad3d_bv64_ofNat_toNat hfl64
    have hopN := vkCad3d_bv64_ofNat_toNat hop64
    have h1N : (1 : BitVec 64).toNat = 1 := rfl
    have h2N : (2 : BitVec 64).toNat = 2 := rfl
    apply vkCad3d_wp_load64 lfl; c0_hfast_nogrp
    · rcases hFlOr with ⟨_, hQ6⟩ | ⟨hFl1, _, _⟩
      · exact hQ6
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hflN, hFl1, h1N])) hc
    apply vkCad3d_wp_load64 lop; c0_hfast_nogrp
    · rcases hFlOr with ⟨_, hQ6⟩ | ⟨_, hOpLe, _⟩
      · exact hQ6
      · rw [Nat.mod_eq_of_lt hop64] at hc; omega
    rename_i hFl1
    rcases hFlOr with ⟨hBad, _⟩ | ⟨_, _, hPtrsOr⟩
    · have hFlOk : fl = vkCad3dCtxActive := by
        have := congrArg BitVec.toNat hFl1; rw [hflN, h1N] at this; exact this
      have hOpOk : op ≤ 2 := by rw [Nat.mod_eq_of_lt hop64] at hc; omega
      exact absurd hFlOk (hBad.elim id fun hGt => by omega)
    apply vkCad3d_wp_load64 llP; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lasP; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lriP; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lroP; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lsmP; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 levP; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lFBuf; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, _, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lYPool; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, _, _, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lZsBuf; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, _, _, _, _, hNe, _⟩
      · exact hQ3
      · exact absurd hc hNe
    apply vkCad3d_wp_load64 lZPool; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, _, _, _, _, _, hNe, _⟩
      exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lXInts; c0_hfast_nogrp
    · rcases hPtrsOr with ⟨_, hQ3⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hNe, _⟩
      exact hQ3; exact absurd hc hNe
    rcases hPtrsOr with ⟨hBad, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, saPtr, sbPtr, basePtr, lSa, lSb, lBase, hSolOr⟩
    · rcases hBad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd rfl ‹_›
    apply vkCad3d_wp_load64 llP; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lBase; c0_hfast_nogrp
    · rcases hSolOr with ⟨_, hQ3⟩ | ⟨hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lSa; c0_hfast_nogrp
    · rcases hSolOr with ⟨_, hQ3⟩ | ⟨_, hNe, _⟩; exact hQ3; exact absurd hc hNe
    apply vkCad3d_wp_load64 lSb; c0_hfast_nogrp
    · rcases hSolOr with ⟨_, hQ3⟩ | ⟨_, _, hNe, _⟩; exact hQ3; exact absurd hc hNe
    rcases hSolOr with ⟨hBad, _⟩ | ⟨_, _, _, hColSpec⟩
    · rcases hBad with rfl | rfl | rfl <;> exact absurd rfl ‹_›
    -- Stage 1a: `brep_vkcad3d_collect_x_events`
    apply vkCad3d_wp_load64 lSa; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lSb; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lexP; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lnEx; c0_hfast_nogrp
    apply vkCad3d_wp_load64 levP; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hCol _ _ _ _ (by dsimp only [vals, Arg.val]; exact hColSpec), ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨rc0, ⟨⟩⟩ m0 hPost0; c0_hfast_nogrp
    · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
      simp only [hc, ↓reduceIte] at hPost0; exact hPost0
    rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
    simp only [hc, ↓reduceIte] at hPost0
    rcases hPost0 with ⟨lEv0, hSrtSpec⟩
    -- Stage 1b: `brep_vkcad3d_sort_dedup_events`
    apply vkCad3d_wp_load64 lEv0; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hSrt _ _ _ _ (by dsimp only [vals, Arg.val]; exact hSrtSpec), ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨rc1, ⟨⟩⟩ m1 hPost1; c0_hfast_nogrp
    · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
      simp only [hc, ↓reduceIte] at hPost1; exact hPost1
    rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
    simp only [hc, ↓reduceIte] at hPost1
    rcases hPost1 with ⟨lSa1, lSb1, lEv1, hFibSpec⟩
    -- Stage 2a: `brep_vkcad3d_build_autonomous_fibers`
    apply vkCad3d_wp_load64 lSa1; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lSb1; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lEv1; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hFib _ _ _ _ (by dsimp only [vals, Arg.val]; exact hFibSpec), ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨rc2, ⟨⟩⟩ m2 hPost2; c0_hfast_nogrp
    · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
      simp only [hc, ↓reduceIte] at hPost2; exact hPost2
    rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
    simp only [hc, ↓reduceIte] at hPost2
    rcases hPost2 with ⟨nF, R2, hnF64, hSlotF, hLoadF2, hAfter2⟩
    have lFBuf2 := hLoadF2 m2 _ hSlotF
    obtain ⟨sF, hm3⟩ := vkCad3d_word64Slots_one_store fBufPtr hSlotF
    obtain ⟨lFBuf3, lnF3, lBase3, lSm3, lbC3, hBasSpec⟩ := hAfter2 _ hm3
    apply vkCad3d_wp_load64 lFBuf2
    apply vkCad3d_wp_store64 sF; c0_hfast_nogrp
    -- Stage 2b: `brep_vkcad3d_build_base_2d`
    apply vkCad3d_wp_load64 lFBuf3; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lnF3; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lBase3; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lSm3; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lbC3; c0_hfast_nogrp
    refine ⟨_, (fun _ _ _ _ => False),
      hBas _ _ _ _ (by dsimp only [vals, Arg.val]; exact hBasSpec), ?_, fun _ _ _ _ h => h.elim⟩
    rintro ⟨rc3, ⟨⟩⟩ m4 hPost3; c0_hfast_nogrp
    · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
      simp only [hc, ↓reduceIte] at hPost3; exact hPost3
    rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
    simp only [hc, ↓reduceIte] at hPost3
    rcases hPost3 with ⟨nb, hnb64, lNb4, lZsC4, hCapOr⟩
    apply vkCad3d_wp_load64 lNb4; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lZsC4; c0_hfast_nogrp
    · -- `zs_stacks_cap < nb` -> `BREP_ERR_CAPACITY`
      have hGt : zsCap < nb := by
        rw [Nat.mod_eq_of_lt hzsC64, Nat.mod_eq_of_lt hnb64] at hc; exact hc
      rcases hCapOr with ⟨_, hQ5⟩ | ⟨hLe, _⟩; exact hQ5; omega
    have hNbLe : nb ≤ zsCap := by
      rw [Nat.mod_eq_of_lt hzsC64, Nat.mod_eq_of_lt hnb64] at hc; omega
    rcases hCapOr with ⟨hGt, _⟩ | ⟨_, R4, hSlot3, hL4, hAfter4⟩
    · omega
    obtain ⟨sSm, sNb, sZs, ⟨P0, h0⟩, ⟨P1, h1⟩, hm5⟩ := apl_word3_store
      (v0 := smPtr) (v1 := BitVec.ofNat 64 nb) (v2 := zsBufPtr) hSlot3
    rw [show lPtr + 24#64 + 8#64 = lPtr + 32#64 by rw [BitVec.add_assoc]; rfl] at sNb sZs h1 hm5
    rw [show lPtr + 24#64 + 16#64 = lPtr + 40#64 by rw [BitVec.add_assoc]; rfl] at sZs hm5
    have hSm4 := (hL4 m4 _ hSlot3).1
    have hZs4 := (hL4 _ P1 h1).2
    apply vkCad3d_wp_load64 hSm4; c0_hfast_nogrp
    apply vkCad3d_wp_store64 sSm; c0_hfast_nogrp
    apply vkCad3d_wp_store64 sNb; c0_hfast_nogrp
    apply vkCad3d_wp_load64 hZs4; c0_hfast_nogrp
    apply vkCad3d_wp_store64 sZs; c0_hfast_nogrp
    obtain ⟨lZs5, lZp5, lZc5, inv, hInv0, hInvStep⟩ := hAfter4 _ hm5
    apply vkCad3d_wp_load64 lZs5; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lZp5; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lZc5; c0_hfast_nogrp
    -- Stage 3 autonomous loop: `b = 0..nb-1` calling `solve_z_stack_autonomous` + `lift_one_stack`
    floop_inv
      (inv := fun (zuBv, curBv, bBv, ()) mS =>
        bBv.toNat ≤ nb ∧ inv bBv.toNat zuBv.toNat curBv.toNat mS)
      (μ := fun (_, _, bBv, ()) => nb - bBv.toNat)
    · fjump; exact ⟨Nat.zero_le _, hInv0⟩
    · rename_i mS ihL hbLe hInvS; c0_hfast_nogrp
      · have hbLt : bBv.toNat < nb := by rw [Nat.mod_eq_of_lt hnb64] at hc; omega
        have hb1 := vkCad3d_bv64_add1_toNat (x := bBv) (by omega)
        obtain ⟨hZuLe, lSaS, lSbS, lSmS, hSlvSpec⟩ :=
          (hInvStep bBv.toNat zuBv.toNat curBv.toNat mS hInvS).1 hbLt
        have hSubZ : BitVec.ofNat 64 zCap - zuBv = BitVec.ofNat 64 (zCap - zuBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (by rw [vkCad3d_bv64_ofNat_toNat hzC64]; exact hZuLe)),
            vkCad3d_bv64_ofNat_toNat hzC64, vkCad3d_bv64_ofNat_toNat (by omega)]
        have hSmOff : smPtr + bBv * 48#64 = smPtr + BitVec.ofNat 64 (48 * bBv.toNat) :=
          vkCad3d_bv64_mul_off smPtr bBv 48
        have hZpOff : zPoolPtr + zuBv * 16#64 = zPoolPtr + BitVec.ofNat 64 (16 * zuBv.toNat) :=
          vkCad3d_bv64_mul_off zPoolPtr zuBv 16
        have hZsOff : zsBufPtr + bBv * 16#64 = zsBufPtr + BitVec.ofNat 64 (16 * bBv.toNat) :=
          vkCad3d_bv64_mul_off zsBufPtr bBv 16
        apply vkCad3d_wp_load64 lSaS; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lSbS; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lSmS; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hSlv _ _ _ _ (by
            dsimp only [vals, Arg.val]
            simp only [show (48 : BitVec 64) = 48#64 from rfl,
              show (16 : BitVec 64) = 16#64 from rfl,
              show (8 : BitVec 64) = 8#64 from rfl]
            rw [hSmOff, hZpOff, hSubZ, hZsOff]; exact hSlvSpec),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨rcz, ⟨⟩⟩ mS1 hPostZ; c0_hfast_nogrp
        · dsimp only at hPostZ; rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          split at hPostZ
          · exact absurd ‹_› hc
          · exact hPostZ
        dsimp only at hPostZ; rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
        split at hPostZ
        · rcases hPostZ with ⟨nr, RS, hnr64, hZuNrLe, hSlotZ, hAfterZ⟩
          obtain ⟨sZr, hmS2⟩ := vkCad3d_word64Slots_one_store
            (zPoolPtr + BitVec.ofNat 64 (16 * zuBv.toNat)) hSlotZ
          rw [← hZsOff] at sZr
          obtain ⟨lNr2, hLifSpec⟩ := hAfterZ _ hmS2
          rw [← hZsOff, ← hZpOff, show (16#64 : BitVec 64) = 16 from rfl,
            show (8#64 : BitVec 64) = 8 from rfl] at lNr2
          rw [← hZsOff, ← hZpOff, show (16#64 : BitVec 64) = 16 from rfl] at hLifSpec
          apply vkCad3d_wp_store64 sZr; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lNr2; c0_hfast_nogrp
          have hBEq : bBv = BitVec.ofNat 64 bBv.toNat := BitVec.eq_of_toNat_eq (by simp)
          have hCurEq : curBv = BitVec.ofNat 64 curBv.toNat := BitVec.eq_of_toNat_eq (by simp)
          refine ⟨_, (fun _ _ _ _ => False),
            hLif _ _ _ _ (by
              dsimp only [vals, Arg.val]
              rw [← hBEq] at hLifSpec; rw [← hCurEq] at hLifSpec; exact hLifSpec),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨rcl, ⟨⟩⟩ mS3 hPostL; c0_hfast_nogrp
          · dsimp only at hPostL; rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
            split at hPostL
            · exact absurd ‹_› hc
            · exact hPostL
          dsimp only at hPostL; rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          split at hPostL
          · rcases hPostL with ⟨sl, hsl64, hSum64, lSl, hInvNext⟩
            apply vkCad3d_wp_load64 lSl; c0_hfast_nogrp
            have hZuNext : (zuBv + BitVec.ofNat 64 nr).toNat = zuBv.toNat + nr := by
              rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat hnr64, Nat.mod_eq_of_lt (by omega)]
            have hCurNext : (curBv + BitVec.ofNat 64 sl).toNat = curBv.toNat + sl := by
              rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat hsl64, Nat.mod_eq_of_lt hSum64]
            apply ihL _ _ (by dsimp only; rw [hb1]; omega); dsimp only
            rw [hb1, hZuNext, hCurNext]; exact ⟨by omega, hInvNext⟩
          · exact absurd hc ‹_›
        · exact absurd hc ‹_›
      · -- Loop exit (`b = nb`): store `z_pool_used` & `n_cells_out`, then Stages 3b + 4!
        have hbEq : bBv.toNat = nb := by rw [Nat.mod_eq_of_lt hnb64] at hc; omega
        obtain ⟨c3Ptr, baseP', R5, hzu64, hcur64, hSlots5, hAfter5⟩ :=
          (hInvStep bBv.toNat zuBv.toNat curBv.toNat mS hInvS).2 hbEq
        have hZuEq : zuBv = BitVec.ofNat 64 zuBv.toNat := BitVec.eq_of_toNat_eq (by simp)
        have hCurEq : curBv = BitVec.ofNat 64 curBv.toNat := BitVec.eq_of_toNat_eq (by simp)
        obtain ⟨sZu, hm5a⟩ := vkCad3d_word64Slots_one_store (BitVec.ofNat 64 zuBv.toNat)
          (fperm% hSlots5 : (VkCad3dWord64Slots (actxPtr + 80#64) 1 ⋆ _) mS)
        obtain ⟨sNc, hm6⟩ := vkCad3d_word64Slots_one_store (BitVec.ofNat 64 curBv.toNat)
          (fperm% hm5a : (VkCad3dWord64Slots (pctxPtr + 72#64) 1 ⋆ _) _)
        obtain ⟨lBa6, lC36, lAs6, hAdjSpec⟩ := hAfter5 _ (by fperm hm6)
        rw [hZuEq]; apply vkCad3d_wp_store64 sZu; c0_hfast_nogrp
        rw [hCurEq]; apply vkCad3d_wp_store64 sNc; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lBa6; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lC36; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lAs6; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hAdj _ _ _ _ (by dsimp only [vals, Arg.val]; exact hAdjSpec),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨rc4, ⟨⟩⟩ m7 hPost4; c0_hfast_nogrp
        · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost4; exact hPost4
        rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
        simp only [hc, ↓reduceIte] at hPost4
        rcases hPost4 with ⟨adP, shP, naV, nsV, R6, _, _, hSlots6, hLoads6, hAfter6⟩
        obtain ⟨s0, s1, s2, s3, s4, ⟨P0, h0⟩, ⟨P1, h1⟩, ⟨P2, h2⟩, ⟨P3, h3⟩, hm8⟩ :=
          apl_regIn_five_stores (adP := adP) (naBv := BitVec.ofNat 64 naV)
            (shP := shP) (nsBv := BitVec.ofNat 64 nsV) (opBv := BitVec.ofNat 64 op) hSlots6
        have hL7 := hLoads6 m7 _ (fperm% hSlots6 : (_ ⋆ R6) m7)
        have hL0 := hLoads6 _ P0 h0; have hL1 := hLoads6 _ P1 h1
        have hL2 := hLoads6 _ P2 h2; have hL3 := hLoads6 _ P3 h3
        apply vkCad3d_wp_load64 hL7.2.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL7.1
        apply vkCad3d_wp_load64 hL7.2.2.2.1
        apply vkCad3d_wp_store64 s0; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL0.2.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL0.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL0.2.2.2.2.1
        apply vkCad3d_wp_store64 s1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL1.2.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL1.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL1.2.2.2.2.2.1
        apply vkCad3d_wp_store64 s2; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL2.2.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL2.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL2.2.2.2.2.2.2
        apply vkCad3d_wp_store64 s3; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL3.2.1; c0_hfast_nogrp
        apply vkCad3d_wp_load64 hL3.2.2.1
        apply vkCad3d_wp_store64 s4; c0_hfast_nogrp
        obtain ⟨lBa8, lC38, lRi8, lRo8, hRegSpec⟩ := hAfter6 _ hm8
        apply vkCad3d_wp_load64 lBa8; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lC38; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lRi8; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lRo8; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hReg _ _ _ _ (by dsimp only [vals, Arg.val]; exact hRegSpec),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨rc5, ⟨⟩⟩ m9 hPost5; c0_hfast_nogrp
        · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost5; exact hPost5
        rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
        simp only [hc, ↓reduceIte] at hPost5
        rcases hPost5 with ⟨lC39, lRi9, lRo9, hPinSpec⟩
        apply vkCad3d_wp_load64 lC39; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lRi9; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lRo9; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hPin _ _ _ _ (by dsimp only [vals, Arg.val]; exact hPinSpec),
          fun _ _ h => h, fun _ _ _ _ h => h.elim⟩

#assert_std3 vkCad3d_build_autonomous_wp

end LeanQbe.T.Examples.BRep.Proofs
