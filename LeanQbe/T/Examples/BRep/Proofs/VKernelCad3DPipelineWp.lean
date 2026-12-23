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
# VKernelCad3DPipelineWp — Tier-1 Functional WP Proof for Function `16` (`build_and_regularize`)

Proves 100% Tier-1 full functional CPS `wp` for the top-level 1-arg constructive 3D Collins CAD
Boolean & regularization orchestrator:
- `16`. `brep_vkcad3d_build_and_regularize` (`vkCad3d_build_and_regularize_wp`)

Composes Stages 1–4 (`collect_x_events`, `sort_dedup_events`, `build_base_2d`, `lift_one_stack`,
`build_adjs_and_sheets`, `regularize_and_extract`, `verify_pinch_and_stars`) (`<= std3`, `0 sorry`).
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

/-! ## 1. Pipeline Header & Slot Helpers -/

private theorem pl_hdr_loads {p fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr : BitVec 64}
    {nF bCap nbOut ncOut op nEx fl pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dPipelineCtxHdrAt p fPtr lPtr asPtr riPtr roPtr smPtr evPtr exPtr
      nF bCap nbOut ncOut op nEx fl pad ⋆ R) m) :
    nF < 2 ^ 64 ∧ bCap < 2 ^ 64 ∧ op < 2 ^ 64 ∧ nEx < 2 ^ 64 ∧ fl < 2 ^ 64 ∧
    loadVal m i64 p = some fPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nF) ∧
    loadVal m i64 (p + 16#64) = some lPtr ∧
    loadVal m i64 (p + 24#64) = some asPtr ∧
    loadVal m i64 (p + 32#64) = some riPtr ∧
    loadVal m i64 (p + 40#64) = some roPtr ∧
    loadVal m i64 (p + 48#64) = some smPtr ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 bCap) ∧
    loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 op) ∧
    loadVal m i64 (p + 88#64) = some evPtr ∧
    loadVal m i64 (p + 96#64) = some exPtr ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 nEx) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 fl) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hnF, hbC, _, _, hop, hnE, hfl, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hnF, hbC, hop, hnE, hfl,
    loadVal_cell64 (fperm% hF : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 40#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 56#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 80#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 88#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 96#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 104#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 112#64) _ ⋆ _) m)⟩

private theorem pl_word2_store {p v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dWord64Slots p 2 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ R) m1 := by
  have h2 : VkCad3dWord64Slots p 2 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h2] at hm
  obtain ⟨ma0, mb0, u0, d0, ⟨_, c0⟩, r0⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨s0, h0⟩ := store_cell64 v0 (sep_iff.mpr ⟨ma0, mb0, u0, d0, c0, r0⟩)
  obtain ⟨ma1, mb1, u1, d1, ⟨_, c1⟩, r1⟩ := sep_iff.mp
    (fperm% h0 : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, h1⟩ := store_cell64 v1 (sep_iff.mpr ⟨ma1, mb1, u1, d1, c1, r1⟩)
  exact ⟨s0, s1, by fperm h1⟩

private theorem pl_regIn_five_stores {riPtr adP naBv shP nsBv opBv : BitVec 64}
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
  have h4 : VkCad3dWord64Slots riPtr 4 =
      ((fun mx => ∃ w, cell64 riPtr w mx) ⋆ (fun mx => ∃ w, cell64 (riPtr + 8#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (riPtr + 16#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (riPtr + 24#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show riPtr + 8#64 + 8#64 = riPtr + 16#64 by rw [BitVec.add_assoc]; rfl,
        show riPtr + 16#64 + 8#64 = riPtr + 24#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h4] at hm
  obtain ⟨ma0, mb0, u0, d0, ⟨_, c0⟩, r0⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ w, cell64 riPtr w mx) ⋆ _) m)
  obtain ⟨s0, h0⟩ := store_cell64 adP (sep_iff.mpr ⟨ma0, mb0, u0, d0, c0, r0⟩)
  obtain ⟨ma1, mb1, u1, d1, ⟨_, c1⟩, r1⟩ := sep_iff.mp
    (fperm% h0 : ((fun mx => ∃ w, cell64 (riPtr + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, h1⟩ := store_cell64 naBv (sep_iff.mpr ⟨ma1, mb1, u1, d1, c1, r1⟩)
  obtain ⟨ma2, mb2, u2, d2, ⟨_, c2⟩, r2⟩ := sep_iff.mp
    (fperm% h1 : ((fun mx => ∃ w, cell64 (riPtr + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, h2⟩ := store_cell64 shP (sep_iff.mpr ⟨ma2, mb2, u2, d2, c2, r2⟩)
  obtain ⟨ma3, mb3, u3, d3, ⟨_, c3⟩, r3⟩ := sep_iff.mp
    (fperm% h2 : ((fun mx => ∃ w, cell64 (riPtr + 24#64) w mx) ⋆ _) _)
  obtain ⟨s3, h3⟩ := store_cell64 nsBv (sep_iff.mpr ⟨ma3, mb3, u3, d3, c3, r3⟩)
  obtain ⟨s4, h4'⟩ := vkCad3d_word64Slots_one_store opBv
    (fperm% h3 : (VkCad3dWord64Slots (riPtr + 96#64) 1 ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩,
    ⟨_, by fperm h3⟩, by fperm h4'⟩

/-! ## 2. Function `16`: `vkCad3d_build_and_regularize_wp` -/

/-- 16. `brep_vkcad3d_build_and_regularize`: CPS top-level 1-arg end-to-end pipeline proof. -/
public theorem vkCad3d_build_and_regularize_wp (Γ : Env)
    (hCol : Γ.Has "brep_vkcad3d_collect_x_events" vkCad3dCollectXEventsSpec)
    (hSrt : Γ.Has "brep_vkcad3d_sort_dedup_events" vkCad3dSortDedupEventsSpec)
    (hBas : Γ.Has "brep_vkcad3d_build_base_2d" vkCad3dBuildBase2DSpec)
    (hLif : Γ.Has "brep_vkcad3d_lift_one_stack" vkCad3dLiftOneStackSpec)
    (hAdj : Γ.Has "brep_vkcad3d_build_adjs_and_sheets" vkCad3dBuildAdjsAndSheetsSpec)
    (hReg : Γ.Has "brep_vkcad3d_regularize_and_extract" vkCad3dRegularizeAndExtractSpec)
    (hPin : Γ.Has "brep_vkcad3d_verify_pinch_and_stars" vkCad3dVerifyPinchAndStarsSpec) :
    ∀ xs m Q X, vkCad3dBuildAndRegularizeSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_build_and_regularize.body xs m Q X := by
  dsimp only [brep_vkcad3d_build_and_regularize, vkCad3dBuildAndRegularizeSpec]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hCtxNe, hNbOutNe, fPtr, lPtr, asPtr, riPtr, roPtr, smPtr, evPtr, exPtr,
      nF, bCap, nbOut, ncOut, op, nEx, fl, pad, R, hMem, hRest⟩)
  · dsimp only at hNull; subst hNull
    unfold Func.wp brep_vkcad3d_build_and_regularize_body; c0_hfast_nogrp
    · exact hQ0
    · exact absurd rfl hc
  · dsimp only at hCtxNe hNbOutNe hMem hRest
    obtain ⟨hnF64, hbC64, hop64, hnE64, hfl64, lfP, lnF, llP, lasP, lriP, lroP, lsmP, lbC,
      lop, levP, lexP, lnEx, lfl⟩ := pl_hdr_loads hMem
    have hflN := vkCad3d_bv64_ofNat_toNat hfl64
    have hopN := vkCad3d_bv64_ofNat_toNat hop64
    have h1N : (1 : BitVec 64).toNat = 1 := rfl
    have h2N : (2 : BitVec 64).toNat = 2 := rfl
    unfold Func.wp brep_vkcad3d_build_and_regularize_body
    c0_hfast_nogrp
    · exact absurd hc hCtxNe
    apply vkCad3d_wp_load64 lfl; c0_hfast_nogrp
    · rcases hRest with ⟨_, hQ6⟩ | ⟨hFlEq, _, _⟩
      · exact hQ6
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hflN, hFlEq, h1N])) hc
    apply vkCad3d_wp_load64 lop; c0_hfast_nogrp
    · rcases hRest with ⟨_, hQ6⟩ | ⟨_, hOpLe, _⟩
      · exact hQ6
      · rw [Nat.mod_eq_of_lt hop64] at hc; omega
    rename_i hFl1
    rcases hRest with ⟨hBad, _⟩ | ⟨_, _, hRest2⟩
    · have hFlOk : fl = vkCad3dCtxActive := by
        have := congrArg BitVec.toNat hFl1; rw [hflN, h1N] at this; exact this
      have hOpOk : op ≤ 2 := by rw [Nat.mod_eq_of_lt hop64] at hc; omega
      exact absurd hFlOk (hBad.elim id fun hGt => by omega)
    apply vkCad3d_wp_load64 llP; c0_hfast_nogrp
    · rcases hRest2 with ⟨_, hQ3⟩ | ⟨hLne, _⟩; exact hQ3; exact absurd hc hLne
    apply vkCad3d_wp_load64 lasP; c0_hfast_nogrp
    · rcases hRest2 with ⟨_, hQ3⟩ | ⟨_, hAne, _⟩; exact hQ3; exact absurd hc hAne
    apply vkCad3d_wp_load64 lriP; c0_hfast_nogrp
    · rcases hRest2 with ⟨_, hQ3⟩ | ⟨_, _, hRne, _⟩; exact hQ3; exact absurd hc hRne
    apply vkCad3d_wp_load64 lroP; c0_hfast_nogrp
    · rcases hRest2 with ⟨_, hQ3⟩ | ⟨_, _, _, hOne, _⟩; exact hQ3; exact absurd hc hOne
    apply vkCad3d_wp_load64 lsmP; c0_hfast_nogrp
    · rcases hRest2 with ⟨_, hQ3⟩ | ⟨_, _, _, _, hSne, _⟩; exact hQ3; exact absurd hc hSne
    rcases hRest2 with ⟨hBad, _⟩ | ⟨_, _, _, _, _, basePtr, lBase, hRest3⟩
    · rename_i hL hA hRi hRo hSm
      rcases hBad with rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl ‹_›
    apply vkCad3d_wp_load64 llP; c0_hfast_nogrp
    apply vkCad3d_wp_load64 lBase; c0_hfast_nogrp
    · rcases hRest3 with ⟨_, hQ3⟩ | ⟨hBne, _⟩; exact hQ3; exact absurd hc hBne
    rcases hRest3 with ⟨hB0, _⟩ | ⟨_, hPipe⟩
    · exact absurd hB0 hc
    apply vkCad3d_wp_load64 llP; c0_hfast_nogrp
    -- Join after optional Stage 1 (`if (ctx->ev_buf != 0)`)
    let After1 (m1 : Mem 64) : Prop :=
      loadVal m1 i64 ctxPtr = some fPtr ∧
      loadVal m1 i64 (ctxPtr + 8#64) = some (BitVec.ofNat 64 nF) ∧
      loadVal m1 i64 (lPtr + 16#64) = some basePtr ∧
      loadVal m1 i64 (ctxPtr + 48#64) = some smPtr ∧
      loadVal m1 i64 (ctxPtr + 56#64) = some (BitVec.ofNat 64 bCap) ∧
      vkCad3dBuildBase2DSpec
        (fPtr, BitVec.ofNat 64 nF, basePtr, smPtr, BitVec.ofNat 64 bCap, ctxPtr + 64#64, ()) m1
        (fun (rc2, ()) m2 =>
          if rc2 = 1#64 then
            ∃ (nb : Nat) (R2 : Mem 64 → Prop),
              nb < 2 ^ 64 ∧
              loadVal m2 i64 (ctxPtr + 64#64) = some (BitVec.ofNat 64 nb) ∧
              loadVal m2 i64 (ctxPtr + 48#64) = some smPtr ∧
              (VkCad3dWord64Slots (lPtr + 24#64) 2 ⋆ R2) m2 ∧
              ∀ m3, (cell64 (lPtr + 24#64) smPtr ⋆
                     cell64 (lPtr + 32#64) (BitVec.ofNat 64 nb) ⋆ R2) m3 →
                ∃ (inv : Nat → Nat → Mem 64 → Prop),
                  inv 0 0 m3 ∧
                  ∀ b cur mS, inv b cur mS →
                    (b < nb →
                      vkCad3dLiftOneStackSpec (lPtr, BitVec.ofNat 64 b,
                        BitVec.ofNat 64 cur, ()) mS
                        (fun (rc3, ()) mS' =>
                          if rc3 = 1#64 then
                            ∃ sl : Nat, sl < 2 ^ 64 ∧ cur + sl < 2 ^ 64 ∧
                              loadVal mS' i64 (lPtr + 96#64) = some (BitVec.ofNat 64 sl) ∧
                              inv (b + 1) (cur + sl) mS'
                          else Q (rc3, ()) mS')
                        (fun _ _ _ _ => False)) ∧
                    (b = nb →
                      ∃ (c3Ptr baseP' : BitVec 64) (R3 : Mem 64 → Prop),
                        (VkCad3dWord64Slots (ctxPtr + 72#64) 1 ⋆ R3) mS ∧
                        ∀ m4, (cell64 (ctxPtr + 72#64) (BitVec.ofNat 64 cur) ⋆ R3) m4 →
                          loadVal m4 i64 (lPtr + 16#64) = some baseP' ∧
                          loadVal m4 i64 (lPtr + 48#64) = some c3Ptr ∧
                          loadVal m4 i64 (ctxPtr + 24#64) = some asPtr ∧
                          vkCad3dBuildAdjsAndSheetsSpec
                            (baseP', BitVec.ofNat 64 nb, c3Ptr, BitVec.ofNat 64 cur,
                             asPtr, ()) m4
                            (fun (rc4, ()) m5 =>
                              if rc4 = 1#64 then
                                ∃ (adP shP : BitVec 64) (naV nsV : Nat) (R4 : Mem 64 → Prop),
                                  naV < 2 ^ 64 ∧ nsV < 2 ^ 64 ∧
                                  (VkCad3dWord64Slots riPtr 4 ⋆
                                   VkCad3dWord64Slots (riPtr + 96#64) 1 ⋆ R4) m5 ∧
                                  (∀ mx P, (P ⋆ R4) mx →
                                    loadVal mx i64 (ctxPtr + 24#64) = some asPtr ∧
                                    loadVal mx i64 (ctxPtr + 32#64) = some riPtr ∧
                                    loadVal mx i64 (ctxPtr + 80#64) =
                                      some (BitVec.ofNat 64 op) ∧
                                    loadVal mx i64 asPtr = some adP ∧
                                    loadVal mx i64 (asPtr + 16#64) = some (BitVec.ofNat 64 naV) ∧
                                    loadVal mx i64 (asPtr + 24#64) = some shP ∧
                                    loadVal mx i64 (asPtr + 40#64) = some (BitVec.ofNat 64 nsV)) ∧
                                  ∀ m6,
                                    (cell64 riPtr adP ⋆
                                     cell64 (riPtr + 8#64) (BitVec.ofNat 64 naV) ⋆
                                     cell64 (riPtr + 16#64) shP ⋆
                                     cell64 (riPtr + 24#64) (BitVec.ofNat 64 nsV) ⋆
                                     cell64 (riPtr + 96#64) (BitVec.ofNat 64 op) ⋆ R4) m6 →
                                    loadVal m6 i64 (lPtr + 16#64) = some baseP' ∧
                                    loadVal m6 i64 (lPtr + 48#64) = some c3Ptr ∧
                                    loadVal m6 i64 (ctxPtr + 32#64) = some riPtr ∧
                                    loadVal m6 i64 (ctxPtr + 40#64) = some roPtr ∧
                                    vkCad3dRegularizeAndExtractSpec
                                      (baseP', BitVec.ofNat 64 nb, c3Ptr,
                                       BitVec.ofNat 64 cur, riPtr, roPtr, ()) m6
                                      (fun (rc5, ()) m7 =>
                                        if rc5 = 1#64 then
                                          loadVal m7 i64 (lPtr + 48#64) = some c3Ptr ∧
                                          loadVal m7 i64 (ctxPtr + 32#64) = some riPtr ∧
                                          loadVal m7 i64 (ctxPtr + 40#64) = some roPtr ∧
                                          vkCad3dVerifyPinchAndStarsSpec
                                            (c3Ptr, BitVec.ofNat 64 cur, riPtr,
                                             roPtr, ()) m7 Q (fun _ _ _ _ => False)
                                        else Q (rc5, ()) m7)
                                      (fun _ _ _ _ => False)
                              else Q (rc4, ()) m5)
                            (fun _ _ _ _ => False))
          else Q (rc2, ()) m2)
        (fun _ _ _ _ => False)
    apply wp_join_group (ts := []) (P := fun () m1 => After1 m1)
    · -- Stage 2, 3, 4 after optional Stage 1
      rintro _J1 ⟨⟩ m1 ⟨lf1, lnF1, lb1, lsm1, lbC1, hBasSpec⟩
      dsimp only [Blocks.get_here]
      apply vkCad3d_wp_load64 lf1; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lnF1; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lb1; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lsm1; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lbC1; c0_hfast_nogrp
      refine ⟨_, (fun _ _ _ _ => False),
        hBas _ _ _ _ (by dsimp only [vals, Arg.val]; exact hBasSpec), ?_,
        fun _ _ _ _ h => h.elim⟩
      rintro ⟨rc2, ⟨⟩⟩ m2 hPost2
      c0_hfast_nogrp
      · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
        simp only [hc, ↓reduceIte] at hPost2; exact hPost2
      rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
      simp only [hc, ↓reduceIte] at hPost2
      rcases hPost2 with ⟨nb, R2, hnb64, lNb2, lSm2, hSlots2, hAfter2⟩
      obtain ⟨sSm, sNb, hm3⟩ := pl_word2_store (v0 := smPtr) (v1 := BitVec.ofNat 64 nb) hSlots2
      rw [show lPtr + 24#64 + 8#64 = lPtr + 32#64 by rw [BitVec.add_assoc]; rfl] at sNb hm3
      apply vkCad3d_wp_load64 lNb2; c0_hfast_nogrp
      apply vkCad3d_wp_load64 lSm2; c0_hfast_nogrp
      apply vkCad3d_wp_store64 sSm; c0_hfast_nogrp
      apply vkCad3d_wp_store64 sNb; c0_hfast_nogrp
      obtain ⟨inv, hInv0, hInvStep⟩ := hAfter2 _ hm3
      -- Stage 3 loop: `b = 0..nb-1` calling `brep_vkcad3d_lift_one_stack`
      floop_inv
        (inv := fun (curBv, bBv, ()) mS => bBv.toNat ≤ nb ∧ inv bBv.toNat curBv.toNat mS)
        (μ := fun (_, bBv, ()) => nb - bBv.toNat)
      · fjump; exact ⟨Nat.zero_le _, hInv0⟩
      · rename_i mS ihL hbLe hInvS; c0_hfast_nogrp
        · have hbLt : bBv.toNat < nb := by rw [Nat.mod_eq_of_lt hnb64] at hc; omega
          have hb1 := vkCad3d_bv64_add1_toNat (x := bBv) (by omega)
          have hLifSpec := (hInvStep bBv.toNat curBv.toNat mS hInvS).1 hbLt
          have hCurEq : curBv = BitVec.ofNat 64 curBv.toNat := BitVec.eq_of_toNat_eq (by simp)
          have hBEq : bBv = BitVec.ofNat 64 bBv.toNat := BitVec.eq_of_toNat_eq (by simp)
          refine ⟨_, (fun _ _ _ _ => False),
            hLif _ _ _ _ (by dsimp only [vals, Arg.val]; rw [hCurEq, hBEq]; exact hLifSpec),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨rc3, ⟨⟩⟩ mS' hPost3
          c0_hfast_nogrp
          · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
            simp only [hc, ↓reduceIte] at hPost3; exact hPost3
          rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost3
          rcases hPost3 with ⟨sl, hsl64, hSum64, lSl, hInvNext⟩
          apply vkCad3d_wp_load64 lSl; c0_hfast_nogrp
          have hCurNext : (curBv + BitVec.ofNat 64 sl).toNat = curBv.toNat + sl := by
            rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat hsl64, Nat.mod_eq_of_lt hSum64]
          apply ihL _ _ (by dsimp only; rw [hb1]; omega); dsimp only
          rw [hb1, hCurNext]; exact ⟨by omega, hInvNext⟩
        · -- Stage 3 exit (`b = nb`): store `n_cells_out`, Stage 3b (`build_adjs_and_sheets`),
          -- Stage 4a (`regularize_and_extract`), Stage 4b (`verify_pinch_and_stars`)
          have hbEq : bBv.toNat = nb := by rw [Nat.mod_eq_of_lt hnb64] at hc; omega
          obtain ⟨c3Ptr, baseP', R3, hSlotNc, hAfter3⟩ :=
            (hInvStep bBv.toNat curBv.toNat mS hInvS).2 hbEq
          obtain ⟨stNc, hm4⟩ := vkCad3d_word64Slots_one_store curBv hSlotNc
          have hCurEq : curBv = BitVec.ofNat 64 curBv.toNat := BitVec.eq_of_toNat_eq (by simp)
          rw [hCurEq] at hm4
          obtain ⟨lBa4, lC34, lAs4, hAdjSpec⟩ := hAfter3 _ hm4
          rw [hCurEq]; apply vkCad3d_wp_store64 stNc; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lBa4; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lC34; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lAs4; c0_hfast_nogrp
          refine ⟨_, (fun _ _ _ _ => False),
            hAdj _ _ _ _ (by dsimp only [vals, Arg.val]; exact hAdjSpec),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨rc4, ⟨⟩⟩ m5 hPost4
          c0_hfast_nogrp
          · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
            simp only [hc, ↓reduceIte] at hPost4; exact hPost4
          rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost4
          rcases hPost4 with ⟨adP, shP, naV, nsV, R4, hna64, hns64, hSlots4, hLoads4, hAfter4⟩
          obtain ⟨s0, s1, s2, s3, s4, ⟨P0, h0⟩, ⟨P1, h1⟩, ⟨P2, h2⟩, ⟨P3, h3⟩, hm6⟩ :=
            pl_regIn_five_stores (adP := adP) (naBv := BitVec.ofNat 64 naV)
              (shP := shP) (nsBv := BitVec.ofNat 64 nsV) (opBv := BitVec.ofNat 64 op) hSlots4
          have hL5 := hLoads4 m5 _ (fperm% hSlots4 : (_ ⋆ R4) m5)
          have hL0 := hLoads4 _ P0 h0; have hL1 := hLoads4 _ P1 h1
          have hL2 := hLoads4 _ P2 h2; have hL3 := hLoads4 _ P3 h3
          apply vkCad3d_wp_load64 hL5.2.1; c0_hfast_nogrp
          apply vkCad3d_wp_load64 hL5.1
          apply vkCad3d_wp_load64 hL5.2.2.2.1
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
          obtain ⟨lBa6, lC36, lRi6, lRo6, hRegSpec⟩ := hAfter4 _ hm6
          apply vkCad3d_wp_load64 lBa6; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lC36; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lRi6; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lRo6; c0_hfast_nogrp
          refine ⟨_, (fun _ _ _ _ => False),
            hReg _ _ _ _ (by dsimp only [vals, Arg.val]; exact hRegSpec),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨rc5, ⟨⟩⟩ m7 hPost5
          c0_hfast_nogrp
          · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
            simp only [hc, ↓reduceIte] at hPost5; exact hPost5
          rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost5
          rcases hPost5 with ⟨lC37, lRi7, lRo7, hPinSpec⟩
          apply vkCad3d_wp_load64 lC37; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lRi7; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lRo7; c0_hfast_nogrp
          refine ⟨_, (fun _ _ _ _ => False),
            hPin _ _ _ _ (by dsimp only [vals, Arg.val]; exact hPinSpec),
            fun _ _ h => h, fun _ _ _ _ h => h.elim⟩
    · intro _J1 hJ1; c0_hfast_nogrp
      apply vkCad3d_wp_load64 levP; c0_hfast_nogrp
      · -- `evPtr != 0#64`: run `collect_x_events` & `sort_dedup_events`
        have hEvNe : evPtr ≠ 0#64 := hc
        simp only [hEvNe, ↓reduceIte] at hPipe
        rcases hPipe with ⟨saP, sbP, lSa, lSb, hColSpec⟩
        apply vkCad3d_wp_load64 lSa; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lSb; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lexP; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lnEx; c0_hfast_nogrp
        apply vkCad3d_wp_load64 levP; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hCol _ _ _ _ (by dsimp only [vals, Arg.val]; exact hColSpec), ?_,
          fun _ _ _ _ h => h.elim⟩
        rintro ⟨rc0, ⟨⟩⟩ m0 hPost0
        c0_hfast_nogrp
        · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost0; exact hPost0
        rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
        simp only [hc, ↓reduceIte] at hPost0
        rcases hPost0 with ⟨lEv0, hSrtSpec⟩
        apply vkCad3d_wp_load64 lEv0; c0_hfast_nogrp
        refine ⟨_, (fun _ _ _ _ => False),
          hSrt _ _ _ _ (by dsimp only [vals, Arg.val]; exact hSrtSpec), ?_,
          fun _ _ _ _ h => h.elim⟩
        rintro ⟨rc1, ⟨⟩⟩ m1 hPost1
        c0_hfast_nogrp
        · rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
          simp only [hc, ↓reduceIte] at hPost1; exact hPost1
        rw [show (1 : BitVec 64) = 1#64 from rfl] at hc
        simp only [hc, ↓reduceIte] at hPost1
        exact hJ1 () m1 hPost1
      · -- `evPtr == 0#64`: jump straight to Stage 2
        have hEv0 : evPtr = 0#64 := hc
        simp only [hEv0, ↓reduceIte] at hPipe
        exact hJ1 () m hPipe

#assert_std3 vkCad3d_build_and_regularize_wp

end LeanQbe.T.Examples.BRep.Proofs
