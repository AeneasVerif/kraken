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
# FrameCalc V2.10 Function `20` (`brep_vkcad3d_promote_poly_to_pbt`) WP Proof (100% Tier-1)
  (`BRep/Proofs/VKernelCad3DPromoteWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines, `<= 100` cols).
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

local macro "pr_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "pr_s64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store64 $h; c0_hfast_nogrp))
local macro "pr_s64a " h:term : tactic =>
  `(tactic| (apply vkCad3d_wp_store64_arg $h; c0_hfast_nogrp))

/-! ## 1. PBT Slot, Array, & Model Recursion Helpers -/

private theorem pr_word4_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 4 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem pr_word16_split (p : BitVec 64) :
    VkCad3dWord64Slots p 16 =
      (VkCad3dWord64Slots p 4 ⋆ VkCad3dWord64Slots (p + 32#64) 4 ⋆
       VkCad3dWord64Slots (p + 64#64) 4 ⋆ VkCad3dWord64Slots (p + 96#64) 4) := by
  have h1 : ∀ q : BitVec 64, ∀ a b : Nat,
      VkCad3dWord64Slots q (a + b) =
        (VkCad3dWord64Slots q a ⋆ VkCad3dWord64Slots (q + BitVec.ofNat 64 (8 * a)) b) := by
    intro q a; induction a generalizing q with
    | zero =>
        intro b; simp [VkCad3dWord64Slots]; funext m
        exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    | succ k ih =>
        intro b; rw [Nat.succ_add, VkCad3dWord64Slots, VkCad3dWord64Slots, ih (q + 8#64) b,
          BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * k = 8 * (k + 1) by omega]
        funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) by decide, h1, h1, h1]
  rw [show p + BitVec.ofNat 64 (8 * 4) = p + 32#64 from rfl,
      show p + 32#64 + BitVec.ofNat 64 (8 * 4) = p + 64#64 by rw [BitVec.add_assoc]; rfl,
      show p + 64#64 + BitVec.ofNat 64 (8 * 4) = p + 96#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem pr_pbtNum_to_word4 {p : BitVec 64} {n : VkCad3dPbtNumModel} {m : Mem 64}
    (h : VkCad3dPbtNumAt p n m) : VkCad3dWord64Slots p 4 m := by
  rw [pr_word4_eq]; rcases h with ⟨_, _, _, _, hC⟩
  obtain ⟨m1, m2, u1, d1, c0, r1⟩ := sep_iff.mp (fperm% hC : (cell64 p _ ⋆ _) m)
  obtain ⟨m3, m4, u2, d2, c1, r2⟩ := sep_iff.mp (fperm% r1 : (cell64 (p + 8#64) _ ⋆ _) m2)
  obtain ⟨m5, m6, u3, d3, c2, c3⟩ := sep_iff.mp (fperm% r2 : (cell64 (p + 16#64) _ ⋆ _) m4)
  have h0 : (fun mx => ∃ w, cell64 p w mx) m1 := ⟨_, c0⟩
  have h1 : (fun mx => ∃ w, cell64 (p + 8#64) w mx) m3 := ⟨_, c1⟩
  have h2 : (fun mx => ∃ w, cell64 (p + 16#64) w mx) m5 := ⟨_, c2⟩
  have h3 : (fun mx => ∃ w, cell64 (p + 24#64) w mx) m6 := ⟨_, c3⟩
  have ha : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆
      (fun mx => ∃ w, cell64 (p + 24#64) w mx)) m4 := sep_iff.mpr ⟨m5, m6, u3, d3, h2, h3⟩
  have hb : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
      ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 24#64) w mx))) m2 := sep_iff.mpr ⟨m3, m4, u2, d2, h1, ha⟩
  have hc : ((fun mx => ∃ w, cell64 p w mx) ⋆
      ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆
        (fun mx => ∃ w, cell64 (p + 24#64) w mx)))) m := sep_iff.mpr ⟨m1, m2, u1, d1, h0, hb⟩
  fperm hc

private theorem pr_plane_to_slot {p : BitVec 64} {pl : VkCad3dPbtPlaneModel} {m : Mem 64}
    (h : VkCad3dPbtPlaneAt p pl m) : VkCad3dWord64Slots p 16 m := by
  unfold VkCad3dPbtPlaneAt at h; rw [pr_word16_split]
  obtain ⟨m1, m2, u1, d1, h0, r1⟩ := sep_iff.mp (fperm% h : (VkCad3dPbtNumAt p pl.a ⋆ _) m)
  obtain ⟨m3, m4, u2, d2, h1, r2⟩ :=
    sep_iff.mp (fperm% r1 : (VkCad3dPbtNumAt (p + 32#64) pl.b ⋆ _) m2)
  obtain ⟨m5, m6, u3, d3, h2, h3⟩ :=
    sep_iff.mp (fperm% r2 : (VkCad3dPbtNumAt (p + 64#64) pl.c ⋆ _) m4)
  have ha : (VkCad3dWord64Slots (p + 64#64) 4 ⋆ VkCad3dWord64Slots (p + 96#64) 4) m4 :=
    sep_iff.mpr ⟨m5, m6, u3, d3, pr_pbtNum_to_word4 h2, pr_pbtNum_to_word4 h3⟩
  have hb : (VkCad3dWord64Slots (p + 32#64) 4 ⋆
      (VkCad3dWord64Slots (p + 64#64) 4 ⋆ VkCad3dWord64Slots (p + 96#64) 4)) m2 :=
    sep_iff.mpr ⟨m3, m4, u2, d2, pr_pbtNum_to_word4 h1, ha⟩
  have hc : (VkCad3dWord64Slots p 4 ⋆
      (VkCad3dWord64Slots (p + 32#64) 4 ⋆
       (VkCad3dWord64Slots (p + 64#64) 4 ⋆ VkCad3dWord64Slots (p + 96#64) 4))) m :=
    sep_iff.mpr ⟨m1, m2, u1, d1, pr_pbtNum_to_word4 h0, hb⟩
  fperm hc

private theorem pr_u64x8_write_at {base idxBv : BitVec 64} {idx cap : Nat}
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hLt : idx < cap)
    (hm : (VkCad3dU64x8Slots (base + BitVec.ofNat 64 (64 * idx)) (cap - idx) ⋆ R) m) :
    let p := base + idxBv * 64#64
    let m0 := storeMem m  i64 p           w0
    let m1 := storeMem m0 i64 (p + 8#64)  w1
    let m2 := storeMem m1 i64 (p + 16#64) w2
    let m3 := storeMem m2 i64 (p + 24#64) w3
    let m4 := storeMem m3 i64 (p + 32#64) w4
    let m5 := storeMem m4 i64 (p + 40#64) w5
    let m6 := storeMem m5 i64 (p + 48#64) w6
    let m7 := storeMem m6 i64 (p + 56#64) w7
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    storeOk m2 i64 (p + 24#64) ∧ storeOk m3 i64 (p + 32#64) ∧ storeOk m4 i64 (p + 40#64) ∧
    storeOk m5 i64 (p + 48#64) ∧ storeOk m6 i64 (p + 56#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧ (∃ P, (P ⋆ R) m3) ∧
    (∃ P, (P ⋆ R) m4) ∧ (∃ P, (P ⋆ R) m5) ∧ (∃ P, (P ⋆ R) m6) ∧
    ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
      cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
      cell64 (p + 56#64) w7) ⋆
     VkCad3dU64x8Slots (base + BitVec.ofNat 64 (64 * (idx + 1))) (cap - (idx + 1)) ⋆ R) m7 := by
  have hUn := vkCad3d_gen_slots_uncons (base := base) (s := 64)
    (Sl := fun q => VkCad3dWord64Slots q 8) (S := VkCad3dU64x8Slots) (fun _ _ => rfl) hLt
  rw [hUn] at hm
  have hP : base + idxBv * 64#64 = base + BitVec.ofNat 64 (64 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  let p := base + idxBv * 64#64
  have hW8 : VkCad3dWord64Slots p 8 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 48#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 56#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
        show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
        show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
        show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
        show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [← hP, hW8] at hm
  obtain ⟨ma0, mb0, u0, d0, ⟨_, c0⟩, r0⟩ :=
    sep_iff.mp (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨s0, h0⟩ := store_cell64 w0 (sep_iff.mpr ⟨ma0, mb0, u0, d0, c0, r0⟩)
  obtain ⟨ma1, mb1, u1, d1, ⟨_, c1⟩, r1⟩ :=
    sep_iff.mp (fperm% h0 : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, h1⟩ := store_cell64 w1 (sep_iff.mpr ⟨ma1, mb1, u1, d1, c1, r1⟩)
  obtain ⟨ma2, mb2, u2, d2, ⟨_, c2⟩, r2⟩ :=
    sep_iff.mp (fperm% h1 : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, h2⟩ := store_cell64 w2 (sep_iff.mpr ⟨ma2, mb2, u2, d2, c2, r2⟩)
  obtain ⟨ma3, mb3, u3, d3, ⟨_, c3⟩, r3⟩ :=
    sep_iff.mp (fperm% h2 : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) _)
  obtain ⟨s3, h3⟩ := store_cell64 w3 (sep_iff.mpr ⟨ma3, mb3, u3, d3, c3, r3⟩)
  obtain ⟨ma4, mb4, u4, d4, ⟨_, c4⟩, r4⟩ :=
    sep_iff.mp (fperm% h3 : ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) _)
  obtain ⟨s4, h4⟩ := store_cell64 w4 (sep_iff.mpr ⟨ma4, mb4, u4, d4, c4, r4⟩)
  obtain ⟨ma5, mb5, u5, d5, ⟨_, c5⟩, r5⟩ :=
    sep_iff.mp (fperm% h4 : ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) _)
  obtain ⟨s5, h5⟩ := store_cell64 w5 (sep_iff.mpr ⟨ma5, mb5, u5, d5, c5, r5⟩)
  obtain ⟨ma6, mb6, u6, d6, ⟨_, c6⟩, r6⟩ :=
    sep_iff.mp (fperm% h5 : ((fun mx => ∃ w, cell64 (p + 48#64) w mx) ⋆ _) _)
  obtain ⟨s6, h6⟩ := store_cell64 w6 (sep_iff.mpr ⟨ma6, mb6, u6, d6, c6, r6⟩)
  obtain ⟨ma7, mb7, u7, d7, ⟨_, c7⟩, r7⟩ :=
    sep_iff.mp (fperm% h6 : ((fun mx => ∃ w, cell64 (p + 56#64) w mx) ⋆ _) _)
  obtain ⟨s7, h7⟩ := store_cell64 w7 (sep_iff.mpr ⟨ma7, mb7, u7, d7, c7, r7⟩)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩,
    ⟨_, by fperm h2⟩, ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩, ⟨_, by fperm h5⟩,
    ⟨_, by fperm h6⟩, ?_⟩
  fperm h7

private theorem pr_pbtBspNode_write_at {pndPtr idxBv : BitVec 64}
    {acc : List VkCad3dPbtBspNodeModel} {cap : Nat} (nd : VkCad3dPbtBspNodeModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hIdx : idxBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧ nd.planeId < 2 ^ 64 ∧
           nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64)
    (hm : (VkCad3dPbtBspNodeArrayAt pndPtr acc ⋆
      VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := pndPtr + idxBv * 64#64
    let m0 := storeMem m  i64 p           (BitVec.ofNat 64 nd.isLeaf)
    let m1 := storeMem m0 i64 (p + 8#64)  (BitVec.ofNat 64 nd.solid)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 nd.planeId)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 nd.childNeg)
    let m4 := storeMem m3 i64 (p + 32#64) (BitVec.ofNat 64 nd.childPos)
    let m5 := storeMem m4 i64 (p + 40#64) 0#64
    let m6 := storeMem m5 i64 (p + 48#64) 0#64
    let m7 := storeMem m6 i64 (p + 56#64) 0#64
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    storeOk m2 i64 (p + 24#64) ∧ storeOk m3 i64 (p + 32#64) ∧ storeOk m4 i64 (p + 40#64) ∧
    storeOk m5 i64 (p + 48#64) ∧ storeOk m6 i64 (p + 56#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m2) ∧ (∃ P, (P ⋆ R) m3) ∧
    (VkCad3dPbtBspNodeArrayAt pndPtr (acc ++ [nd]) ⋆
     VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m7 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨P0, h0⟩, _, ⟨P2, h2⟩, ⟨P3, h3⟩, _, _, _, hEnd⟩ :=
    pr_u64x8_write_at (base := pndPtr) (idxBv := idxBv) (idx := acc.length) (cap := cap)
      (BitVec.ofNat 64 nd.isLeaf) (BitVec.ofNat 64 nd.solid) (BitVec.ofNat 64 nd.planeId)
      (BitVec.ofNat 64 nd.childNeg) (BitVec.ofNat 64 nd.childPos) 0#64 0#64 0#64 hIdx hLt
      (fperm% hm : (VkCad3dU64x8Slots _ _ ⋆ (VkCad3dPbtBspNodeArrayAt pndPtr acc ⋆ R)) m)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7,
    ⟨P0 ⋆ VkCad3dPbtBspNodeArrayAt pndPtr acc, by fperm h0⟩,
    ⟨P2 ⋆ VkCad3dPbtBspNodeArrayAt pndPtr acc, by fperm h2⟩,
    ⟨P3 ⋆ VkCad3dPbtBspNodeArrayAt pndPtr acc, by fperm h3⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dPbtBspNodeAt) (F := VkCad3dPbtBspNodeArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl)]
  have hP : pndPtr + idxBv * 64#64 = pndPtr + BitVec.ofNat 64 (64 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  let p := pndPtr + idxBv * 64#64
  obtain ⟨ma, mb, hu, hdj, hCa, hRb⟩ := sep_iff.mp (fperm% hEnd :
    ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _ ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆
      cell64 (p + 56#64) _) ⋆ _) _)
  dsimp only [p] at hCa; rw [hP] at hCa
  have hAt : VkCad3dPbtBspNodeAt (pndPtr + BitVec.ofNat 64 (64 * acc.length)) nd ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRb⟩; fperm hOut

public theorem pr_pbtPoly_write_at {ppPtr idxBv : BitVec 64}
    {acc : List VkCad3dPbtPolyModel} {cap : Nat} (po : VkCad3dPbtPolyModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hIdx : idxBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : po.planeId < 2 ^ 64 ∧ po.vStart < 2 ^ 64 ∧ po.vCount < 2 ^ 64 ∧
           po.srcSolid < 2 ^ 64 ∧ po.faceId < 2 ^ 64 ∧ po.flipped < 2 ^ 64)
    (hm : (VkCad3dPbtPolyArrayAt ppPtr acc ⋆
      VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := ppPtr + idxBv * 64#64
    let m0 := storeMem m  i64 p           (BitVec.ofNat 64 po.planeId)
    let m1 := storeMem m0 i64 (p + 8#64)  (BitVec.ofNat 64 po.vStart)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 po.vCount)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 po.srcSolid)
    let m4 := storeMem m3 i64 (p + 32#64) (BitVec.ofNat 64 po.faceId)
    let m5 := storeMem m4 i64 (p + 40#64) (BitVec.ofNat 64 po.flipped)
    let m6 := storeMem m5 i64 (p + 48#64) 0#64
    let m7 := storeMem m6 i64 (p + 56#64) 0#64
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    storeOk m2 i64 (p + 24#64) ∧ storeOk m3 i64 (p + 32#64) ∧ storeOk m4 i64 (p + 40#64) ∧
    storeOk m5 i64 (p + 48#64) ∧ storeOk m6 i64 (p + 56#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧ (∃ P, (P ⋆ R) m3) ∧
    (∃ P, (P ⋆ R) m4) ∧ (∃ P, (P ⋆ R) m5) ∧ (∃ P, (P ⋆ R) m6) ∧
    (VkCad3dPbtPolyArrayAt ppPtr (acc ++ [po]) ⋆
     VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m7 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨P0, h0⟩, ⟨P1, h1⟩, ⟨P2, h2⟩, ⟨P3, h3⟩,
    ⟨P4, h4⟩, ⟨P5, h5⟩, ⟨P6, h6⟩, hEnd⟩ :=
    pr_u64x8_write_at (base := ppPtr) (idxBv := idxBv) (idx := acc.length) (cap := cap)
      (BitVec.ofNat 64 po.planeId) (BitVec.ofNat 64 po.vStart) (BitVec.ofNat 64 po.vCount)
      (BitVec.ofNat 64 po.srcSolid) (BitVec.ofNat 64 po.faceId) (BitVec.ofNat 64 po.flipped)
      0#64 0#64 hIdx hLt
      (fperm% hm : (VkCad3dU64x8Slots _ _ ⋆ (VkCad3dPbtPolyArrayAt ppPtr acc ⋆ R)) m)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7,
    ⟨P0 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h0⟩,
    ⟨P1 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h1⟩,
    ⟨P2 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h2⟩,
    ⟨P3 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h3⟩,
    ⟨P4 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h4⟩,
    ⟨P5 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h5⟩,
    ⟨P6 ⋆ VkCad3dPbtPolyArrayAt ppPtr acc, by fperm h6⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dPbtPolyAt) (F := VkCad3dPbtPolyArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl)]
  have hP : ppPtr + idxBv * 64#64 = ppPtr + BitVec.ofNat 64 (64 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  let p := ppPtr + idxBv * 64#64
  obtain ⟨ma, mb, hu, hdj, hCa, hRb⟩ := sep_iff.mp (fperm% hEnd :
    ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _ ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆
      cell64 (p + 56#64) _) ⋆ _) _)
  dsimp only [p] at hCa; rw [hP] at hCa
  have hAt : VkCad3dPbtPolyAt (ppPtr + BitVec.ofNat 64 (64 * acc.length)) po ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRb⟩; fperm hOut

public theorem pr_pbtNode_planeId_lt {pndPtr : BitVec 64}
    {pns : List VkCad3dPbtBspNodeModel} {j : Nat} (hj : j < pns.length)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆ R) m) :
    (pns[j]'hj).planeId < 2 ^ 64 := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dPbtBspNodeAt) (F := VkCad3dPbtBspNodeArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hj] at hm
  obtain ⟨_, _, _, _, ⟨_, _, hP, _, _, _⟩, _⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dPbtBspNodeAt (pndPtr + BitVec.ofNat 64 (64 * j)) (pns[j]'hj) ⋆ _) m)
  exact hP

public theorem pr_pbtNode_load_planeId {pndPtr : BitVec 64}
    {pnds : List VkCad3dPbtBspNodeModel} {j : Nat} (hj : j < pnds.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dPbtBspNodeArrayAt pndPtr pnds ⋆ R) m) :
    loadVal m i64 (pndPtr + BitVec.ofNat 64 (64 * j) + 16#64) =
      some (BitVec.ofNat 64 (pnds[j]'hj).planeId) := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dPbtBspNodeAt) (F := VkCad3dPbtBspNodeArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hj] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dPbtBspNodeAt (pndPtr + BitVec.ofNat 64 (64 * j)) (pnds[j]'hj) ⋆ _) m)
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact loadVal_cell64 (fperm% hF : (cell64 (pndPtr + BitVec.ofNat 64 (64 * j) + 16#64) _ ⋆ _) m)

private theorem pr_nodes_aux_append (limbs : List Nat) (planes : List VkCad3dPbtPlaneModel)
    (xs ys : List VkCad3dBspNodeModel) :
    vkCad3dPromoteNodesAux limbs planes (xs ++ ys) =
      match vkCad3dPromoteNodesAux limbs planes xs with
      | none => none
      | some (l1, p1, n1) =>
          match vkCad3dPromoteNodesAux l1 p1 ys with
          | none => none
          | some (l2, p2, n2) => some (l2, p2, n1 ++ n2) := by
  induction xs generalizing limbs planes with
  | nil =>
      simp only [List.nil_append, vkCad3dPromoteNodesAux]
      cases vkCad3dPromoteNodesAux limbs planes ys <;> rfl
  | cons nd rest ih =>
      simp only [List.cons_append, vkCad3dPromoteNodesAux]
      by_cases h1 : nd.isLeaf = 1
      · simp only [h1, ↓reduceIte]
        by_cases hS : nd.solid ≤ 1
        · simp only [hS, ↓reduceIte, ih]
          cases vkCad3dPromoteNodesAux limbs planes rest with
          | none => rfl
          | some r =>
              rcases r with ⟨l1, p1, n1⟩; dsimp only
              cases vkCad3dPromoteNodesAux l1 p1 ys with
              | none => rfl
              | some r2 => rcases r2 with ⟨l2, p2, n2⟩; rfl
        · simp only [hS, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h0 : nd.isLeaf = 0
        · simp only [h0, ↓reduceIte, ih]
          cases vkCad3dPromoteNodesAux _ _ rest with
          | none => rfl
          | some r =>
              rcases r with ⟨l1, p1, n1⟩; dsimp only
              cases vkCad3dPromoteNodesAux l1 p1 ys with
              | none => rfl
              | some r2 => rcases r2 with ⟨l2, p2, n2⟩; rfl
        · simp only [h0, ↓reduceIte]

public theorem pr_nodes_aux_mono {limbs : List Nat} {planes : List VkCad3dPbtPlaneModel}
    {xs : List VkCad3dBspNodeModel} {l' : List Nat} {p' : List VkCad3dPbtPlaneModel}
    {ns' : List VkCad3dPbtBspNodeModel}
    (h : vkCad3dPromoteNodesAux limbs planes xs = some (l', p', ns')) :
    limbs.length ≤ l'.length ∧ planes.length ≤ p'.length ∧ ns'.length = xs.length := by
  induction xs generalizing limbs planes l' p' ns' with
  | nil =>
      simp only [vkCad3dPromoteNodesAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  | cons nd rest ih =>
      simp only [vkCad3dPromoteNodesAux] at h
      by_cases h1 : nd.isLeaf = 1
      · simp only [h1, ↓reduceIte] at h
        by_cases hS : nd.solid ≤ 1
        · simp only [hS, ↓reduceIte] at h
          cases hR : vkCad3dPromoteNodesAux limbs planes rest with
          | none => rw [hR] at h; cases h
          | some r =>
              rw [hR] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have := ih hR; exact ⟨this.1, this.2.1, by simp [this.2.2]⟩
        · simp only [hS, ↓reduceIte] at h; cases h
      · simp only [h1, ↓reduceIte] at h
        by_cases h0 : nd.isLeaf = 0
        · simp only [h0, ↓reduceIte] at h
          cases hR : vkCad3dPromoteNodesAux _ _ rest with
          | none => rw [hR] at h; cases h
          | some r =>
              rw [hR] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have hM := ih hR
              have hPush : ∀ ls v, ls.length ≤ (vkCad3dPbtPushI64 ls v).1.length := fun ls v => by
                unfold vkCad3dPbtPushI64; simp
              let l1 := (vkCad3dPbtPushI64 limbs nd.a).1
              let l2 := (vkCad3dPbtPushI64 l1 nd.b).1
              let l3 := (vkCad3dPbtPushI64 l2 nd.c).1
              have hP1 := hPush limbs nd.a; have hP2 := hPush l1 nd.b
              have hP3 := hPush l2 nd.c; have hP4 := hPush l3 nd.d
              dsimp only [l1, l2, l3] at hP1 hP2 hP3 hP4
              simp only [List.length_append, List.length_singleton] at hM
              exact ⟨by omega, by omega, by simp [hM.2.2]⟩
        · simp only [h0, ↓reduceIte] at h; cases h

public theorem pr_loopVerts_mono {verts : List VkCad3dPolyVertModel}
    {hes : List VkCad3dPolyHeModel} {limbs : List Nat} {pVerts : List VkCad3dPbtHomPtModel}
    {cur k : Nat} {l' : List Nat} {v' : List VkCad3dPbtHomPtModel}
    (h : vkCad3dPromoteLoopVerts verts hes limbs pVerts cur k = some (l', v')) :
    limbs.length ≤ l'.length ∧ v'.length = pVerts.length + k := by
  induction k generalizing limbs pVerts cur with
  | zero =>
      simp only [vkCad3dPromoteLoopVerts, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, by omega⟩
  | succ m ih =>
      simp only [vkCad3dPromoteLoopVerts] at h
      split at h
      · split at h
        · have hM := ih h
          have hPush : ∀ ls v, ls.length ≤ (vkCad3dPbtPushI64 ls v).1.length := fun ls v => by
            unfold vkCad3dPbtPushI64; simp
          let he := hes.getD cur default
          let v := verts.getD he.v0 default
          let l1 := (vkCad3dPbtPushI64 limbs v.x).1
          let l2 := (vkCad3dPbtPushI64 l1 v.y).1
          let l3 := (vkCad3dPbtPushI64 l2 v.z).1
          have hP1 := hPush limbs v.x; have hP2 := hPush l1 v.y
          have hP3 := hPush l2 v.z; have hP4 := hPush l3 v.w
          dsimp only [he, v, l1, l2, l3] at hP1 hP2 hP3 hP4
          simp only [List.length_append, List.length_singleton] at hM
          exact ⟨by omega, by omega⟩
        · cases h
      · cases h

public theorem pr_faces_aux_mono {verts : List VkCad3dPolyVertModel}
    {surfs : List VkCad3dPolySurfModel} {faces : List VkCad3dPolyFaceModel}
    {loops : List VkCad3dPolyLoopModel} {hes : List VkCad3dPolyHeModel}
    {bspNodes : List VkCad3dBspNodeModel} {pbtNodes : List VkCad3dPbtBspNodeModel}
    {solidId : Nat} {limbs : List Nat} {pVerts : List VkCad3dPbtHomPtModel}
    {planes : List VkCad3dPbtPlaneModel} {f rem : Nat}
    {l' : List Nat} {v' : List VkCad3dPbtHomPtModel} {pl' : List VkCad3dPbtPlaneModel}
    {ps' : List VkCad3dPbtPolyModel}
    (h : vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
        limbs pVerts planes f rem = some (l', v', pl', ps')) :
    limbs.length ≤ l'.length ∧ pVerts.length ≤ v'.length ∧ planes.length ≤ pl'.length ∧
    ps'.length = rem := by
  induction rem generalizing f limbs pVerts planes l' v' pl' ps' with
  | zero =>
      simp only [vkCad3dPromoteFacesAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | succ m ih =>
      simp only [vkCad3dPromoteFacesAux] at h
      split at h
      · split at h
        · cases h
        · let sf := surfs.getD (faces.getD f default).surfId default
          let pa := if sf.orient < 0 then -sf.p0 else sf.p0
          let pb := if sf.orient < 0 then -sf.p1 else sf.p1
          let pc := if sf.orient < 0 then -sf.p2 else sf.p2
          let pd := if sf.orient < 0 then -sf.p3 else sf.p3
          let stepA : Nat × List Nat × List VkCad3dPbtPlaneModel :=
            match vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd bspNodes.length with
            | some id => (id, limbs, planes)
            | none =>
                let (l1, na) := vkCad3dPbtPushI64 limbs pa
                let (l2, nb) := vkCad3dPbtPushI64 l1 pb
                let (l3, nc) := vkCad3dPbtPushI64 l2 pc
                let (l4, ndd) := vkCad3dPbtPushI64 l3 pd
                (planes.length, l4, planes ++ [{ a := na, b := nb, c := nc, d := ndd }])
          have hA : limbs.length ≤ stepA.2.1.length ∧ planes.length ≤ stepA.2.2.length := by
            dsimp only [stepA]
            cases vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd bspNodes.length with
            | some _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            | none =>
                dsimp only
                have hPush : ∀ ls v, ls.length ≤ (vkCad3dPbtPushI64 ls v).1.length :=
                  fun ls v => by unfold vkCad3dPbtPushI64; simp
                let l1 := (vkCad3dPbtPushI64 limbs pa).1
                let l2 := (vkCad3dPbtPushI64 l1 pb).1
                let l3 := (vkCad3dPbtPushI64 l2 pc).1
                have hP1 := hPush limbs pa; have hP2 := hPush l1 pb
                have hP3 := hPush l2 pc; have hP4 := hPush l3 pd
                dsimp only [l1, l2, l3] at hP1 hP2 hP3 hP4
                simp; omega
          dsimp only [stepA, sf, pa, pb, pc, pd] at hA
          split at h
          · split at h
            · cases h
            · rename_i lB vB hV
              split at h
              · cases h
              · rename_i l2 v2 pl2 ps2 hF
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl⟩
                have hMv := pr_loopVerts_mono hV
                have hMf := ih hF
                have hA1 : limbs.length ≤ stepA.2.1.length := hA.1
                have hA2 : planes.length ≤ stepA.2.2.length := hA.2
                have hMv1 : stepA.2.1.length ≤ lB.length := hMv.1
                have hMf2 : stepA.2.2.length ≤ pl2.length := hMf.2.2.1
                exact ⟨by omega, by omega, by omega, by simp [hMf.2.2.2]⟩
          · cases h
      · cases h

public theorem pr_plane_slots_uncons {plPtr : BitVec 64} {n cap : Nat} (hLt : n < cap) :
    VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * n)) (cap - n) =
      (VkCad3dWord64Slots (plPtr + BitVec.ofNat 64 (128 * n)) 4 ⋆
       VkCad3dWord64Slots (plPtr + BitVec.ofNat 64 (128 * n) + 32#64) 4 ⋆
       VkCad3dWord64Slots (plPtr + BitVec.ofNat 64 (128 * n) + 64#64) 4 ⋆
       VkCad3dWord64Slots (plPtr + BitVec.ofNat 64 (128 * n) + 96#64) 4 ⋆
       VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (n + 1))) (cap - (n + 1))) := by
  have hUn := vkCad3d_gen_slots_uncons (base := plPtr) (s := 128)
    (Sl := fun q => VkCad3dWord64Slots q 16) (S := VkCad3dPbtHomPtSlots) (fun _ _ => rfl) hLt
  rw [hUn, pr_word16_split]

public theorem pr_plane_snoc {plPtr : BitVec 64} {pls : List VkCad3dPbtPlaneModel}
    {pl : VkCad3dPbtPlaneModel} :
    VkCad3dPbtPlaneArrayAt plPtr (pls ++ [pl]) =
      (VkCad3dPbtPlaneArrayAt plPtr pls ⋆
       VkCad3dPbtPlaneAt (plPtr + BitVec.ofNat 64 (128 * pls.length)) pl) :=
  vkCad3d_gen_arr_snoc (A := VkCad3dPbtPlaneAt) (F := VkCad3dPbtPlaneArrayAt) (s := 128)
    (fun _ => rfl) (fun _ _ _ => rfl) pls pl

private theorem pr_homPt_snoc {vPtr : BitVec 64} {vs : List VkCad3dPbtHomPtModel}
    {v : VkCad3dPbtHomPtModel} :
    VkCad3dPbtHomPtArrayAt vPtr (vs ++ [v]) =
      (VkCad3dPbtHomPtArrayAt vPtr vs ⋆
       VkCad3dPbtHomPtAt (vPtr + BitVec.ofNat 64 (128 * vs.length)) v) :=
  vkCad3d_gen_arr_snoc (A := VkCad3dPbtHomPtAt) (F := VkCad3dPbtHomPtArrayAt) (s := 128)
    (fun _ => rfl) (fun _ _ _ => rfl) vs v

public theorem pr_getD_eq {α : Type} [Inhabited α] {xs : List α} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

public theorem pr_findPlane_step {bspNodes : List VkCad3dBspNodeModel}
    {pbtNodes : List VkCad3dPbtBspNodeModel} {pa pb pc pd : Int} {j : Nat}
    (hj : j < bspNodes.length) :
    vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd (bspNodes.length - j) =
      let bn := bspNodes[j]'hj
      if bn.isLeaf = 0 ∧ bn.a = pa ∧ bn.b = pb ∧ bn.c = pc ∧ bn.d = pd then
        some (pbtNodes.getD j default).planeId
      else vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd (bspNodes.length - (j + 1)) := by
  have hEq : vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd (bspNodes.length - j) =
      vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd ((bspNodes.length - (j + 1)) + 1) :=
    congrArg (vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd) (by omega)
  rw [hEq, vkCad3dFindPlaneInBsp]
  have hJ : bspNodes.length - (bspNodes.length - (j + 1) + 1) = j := by omega
  dsimp only; rw [hJ, pr_getD_eq hj]

/-- Fold any intermediate plane/vertex/node/poly arrays back to a valid `VkCad3dPromoteOutStateAt`
on an error return (with `out->n_planes` still holding `initPlLen`). -/
public theorem pr_planes_drop_to_slots {plPtr : BitVec 64} {pre suf : List VkCad3dPbtPlaneModel}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hLe : pre.length + suf.length ≤ cap)
    (hm : (VkCad3dPbtPlaneArrayAt plPtr (pre ++ suf) ⋆
      VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (pre.length + suf.length)))
        (cap - (pre.length + suf.length)) ⋆ R) m) :
    (VkCad3dPbtPlaneArrayAt plPtr pre ⋆
     VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * pre.length))
       (cap - pre.length) ⋆ R) m := by
  have hSplit := vkCad3d_gen_arr_append (base := plPtr) (A := VkCad3dPbtPlaneAt)
    (F := VkCad3dPbtPlaneArrayAt) (s := 128) (fun _ => rfl) (fun _ _ _ => rfl) pre suf
  rw [hSplit] at hm
  have hJoin := vkCad3d_gen_arr_slots_join (A := VkCad3dPbtPlaneAt) (F := VkCad3dPbtPlaneArrayAt)
    (Sl := fun q => VkCad3dWord64Slots q 16) (S := VkCad3dPbtHomPtSlots) (s := 128)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ h => pr_plane_to_slot h)
    (base := plPtr + BitVec.ofNat 64 (128 * pre.length)) (xs := suf)
    (rem := cap - (pre.length + suf.length))
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]; fperm hm)
  rw [show suf.length + (cap - (pre.length + suf.length)) = cap - pre.length by omega] at hJoin
  fperm hJoin

public theorem pr_pbtNodes_to_slots {pndPtr : BitVec 64} {pns : List VkCad3dPbtBspNodeModel}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hLe : pns.length ≤ cap)
    (hm : (VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
      VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (cap - pns.length) ⋆ R) m) :
    (VkCad3dU64x8Slots pndPtr cap ⋆ R) m := by
  have h1 : ∀ p nd mx, VkCad3dPbtBspNodeAt p nd mx → VkCad3dWord64Slots p 8 mx := by
    intro p nd mx ⟨_, _, _, _, _, hC⟩
    have hW8 : VkCad3dWord64Slots p 8 =
        ((fun my => ∃ w, cell64 p w my) ⋆ (fun my => ∃ w, cell64 (p + 8#64) w my) ⋆
         (fun my => ∃ w, cell64 (p + 16#64) w my) ⋆ (fun my => ∃ w, cell64 (p + 24#64) w my) ⋆
         (fun my => ∃ w, cell64 (p + 32#64) w my) ⋆ (fun my => ∃ w, cell64 (p + 40#64) w my) ⋆
         (fun my => ∃ w, cell64 (p + 48#64) w my) ⋆ (fun my => ∃ w, cell64 (p + 56#64) w my)) := by
      simp only [VkCad3dWord64Slots]
      rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
          show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
          show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
          show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
          show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
          show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl]
      funext my; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    rw [hW8]
    obtain ⟨m0, r0, u0, d0, c0, hr0⟩ := sep_iff.mp (fperm% hC : (cell64 p _ ⋆ _) mx)
    obtain ⟨m1, r1, u1, d1, c1, hr1⟩ := sep_iff.mp (fperm% hr0 : (cell64 (p + 8#64) _ ⋆ _) r0)
    obtain ⟨m2, r2, u2, d2, c2, hr2⟩ := sep_iff.mp (fperm% hr1 : (cell64 (p + 16#64) _ ⋆ _) r1)
    obtain ⟨m3, r3, u3, d3, c3, hr3⟩ := sep_iff.mp (fperm% hr2 : (cell64 (p + 24#64) _ ⋆ _) r2)
    obtain ⟨m4, r4, u4, d4, c4, hr4⟩ := sep_iff.mp (fperm% hr3 : (cell64 (p + 32#64) _ ⋆ _) r3)
    obtain ⟨m5, r5, u5, d5, c5, hr5⟩ := sep_iff.mp (fperm% hr4 : (cell64 (p + 40#64) _ ⋆ _) r4)
    obtain ⟨m6, m7, u6, d6, c6, c7⟩ := sep_iff.mp (fperm% hr5 : (cell64 (p + 48#64) _ ⋆ _) r5)
    have h67 : ((fun my => ∃ w, cell64 (p + 48#64) w my) ⋆
        (fun my => ∃ w, cell64 (p + 56#64) w my)) r5 :=
      sep_iff.mpr ⟨m6, m7, u6, d6, ⟨_, c6⟩, ⟨_, c7⟩⟩
    have h57 : ((fun my => ∃ w, cell64 (p + 40#64) w my) ⋆ _) r4 :=
      sep_iff.mpr ⟨m5, r5, u5, d5, ⟨_, c5⟩, h67⟩
    have h47 : ((fun my => ∃ w, cell64 (p + 32#64) w my) ⋆ _) r3 :=
      sep_iff.mpr ⟨m4, r4, u4, d4, ⟨_, c4⟩, h57⟩
    have h37 : ((fun my => ∃ w, cell64 (p + 24#64) w my) ⋆ _) r2 :=
      sep_iff.mpr ⟨m3, r3, u3, d3, ⟨_, c3⟩, h47⟩
    have h27 : ((fun my => ∃ w, cell64 (p + 16#64) w my) ⋆ _) r1 :=
      sep_iff.mpr ⟨m2, r2, u2, d2, ⟨_, c2⟩, h37⟩
    have h17 : ((fun my => ∃ w, cell64 (p + 8#64) w my) ⋆ _) r0 :=
      sep_iff.mpr ⟨m1, r1, u1, d1, ⟨_, c1⟩, h27⟩
    have h07 : ((fun my => ∃ w, cell64 p w my) ⋆ _) mx :=
      sep_iff.mpr ⟨m0, r0, u0, d0, ⟨_, c0⟩, h17⟩
    fperm h07
  have hJ := vkCad3d_gen_arr_slots_join (A := VkCad3dPbtBspNodeAt) (F := VkCad3dPbtBspNodeArrayAt)
    (Sl := fun q => VkCad3dWord64Slots q 8) (S := VkCad3dU64x8Slots) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) h1 hm
  rw [show pns.length + (cap - pns.length) = cap by omega] at hJ; exact hJ

public theorem pr_pbtPolys_to_slots {ppPtr : BitVec 64} {pps : List VkCad3dPbtPolyModel}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hLe : pps.length ≤ cap)
    (hm : (VkCad3dPbtPolyArrayAt ppPtr pps ⋆
      VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (cap - pps.length) ⋆ R) m) :
    (VkCad3dU64x8Slots ppPtr cap ⋆ R) m := by
  have h1 : ∀ p po mx, VkCad3dPbtPolyAt p po mx → VkCad3dWord64Slots p 8 mx := by
    intro p po mx ⟨_, _, _, _, _, _, hC⟩
    have hW8 : VkCad3dWord64Slots p 8 =
        ((fun my => ∃ w, cell64 p w my) ⋆ (fun my => ∃ w, cell64 (p + 8#64) w my) ⋆
         (fun my => ∃ w, cell64 (p + 16#64) w my) ⋆ (fun my => ∃ w, cell64 (p + 24#64) w my) ⋆
         (fun my => ∃ w, cell64 (p + 32#64) w my) ⋆ (fun my => ∃ w, cell64 (p + 40#64) w my) ⋆
         (fun my => ∃ w, cell64 (p + 48#64) w my) ⋆ (fun my => ∃ w, cell64 (p + 56#64) w my)) := by
      simp only [VkCad3dWord64Slots]
      rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
          show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
          show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
          show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
          show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
          show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl]
      funext my; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
    rw [hW8]
    obtain ⟨m0, r0, u0, d0, c0, hr0⟩ := sep_iff.mp (fperm% hC : (cell64 p _ ⋆ _) mx)
    obtain ⟨m1, r1, u1, d1, c1, hr1⟩ := sep_iff.mp (fperm% hr0 : (cell64 (p + 8#64) _ ⋆ _) r0)
    obtain ⟨m2, r2, u2, d2, c2, hr2⟩ := sep_iff.mp (fperm% hr1 : (cell64 (p + 16#64) _ ⋆ _) r1)
    obtain ⟨m3, r3, u3, d3, c3, hr3⟩ := sep_iff.mp (fperm% hr2 : (cell64 (p + 24#64) _ ⋆ _) r2)
    obtain ⟨m4, r4, u4, d4, c4, hr4⟩ := sep_iff.mp (fperm% hr3 : (cell64 (p + 32#64) _ ⋆ _) r3)
    obtain ⟨m5, r5, u5, d5, c5, hr5⟩ := sep_iff.mp (fperm% hr4 : (cell64 (p + 40#64) _ ⋆ _) r4)
    obtain ⟨m6, m7, u6, d6, c6, c7⟩ := sep_iff.mp (fperm% hr5 : (cell64 (p + 48#64) _ ⋆ _) r5)
    have h67 : ((fun my => ∃ w, cell64 (p + 48#64) w my) ⋆
        (fun my => ∃ w, cell64 (p + 56#64) w my)) r5 :=
      sep_iff.mpr ⟨m6, m7, u6, d6, ⟨_, c6⟩, ⟨_, c7⟩⟩
    have h57 : ((fun my => ∃ w, cell64 (p + 40#64) w my) ⋆ _) r4 :=
      sep_iff.mpr ⟨m5, r5, u5, d5, ⟨_, c5⟩, h67⟩
    have h47 : ((fun my => ∃ w, cell64 (p + 32#64) w my) ⋆ _) r3 :=
      sep_iff.mpr ⟨m4, r4, u4, d4, ⟨_, c4⟩, h57⟩
    have h37 : ((fun my => ∃ w, cell64 (p + 24#64) w my) ⋆ _) r2 :=
      sep_iff.mpr ⟨m3, r3, u3, d3, ⟨_, c3⟩, h47⟩
    have h27 : ((fun my => ∃ w, cell64 (p + 16#64) w my) ⋆ _) r1 :=
      sep_iff.mpr ⟨m2, r2, u2, d2, ⟨_, c2⟩, h37⟩
    have h17 : ((fun my => ∃ w, cell64 (p + 8#64) w my) ⋆ _) r0 :=
      sep_iff.mpr ⟨m1, r1, u1, d1, ⟨_, c1⟩, h27⟩
    have h07 : ((fun my => ∃ w, cell64 p w my) ⋆ _) mx :=
      sep_iff.mpr ⟨m0, r0, u0, d0, ⟨_, c0⟩, h17⟩
    fperm h07
  have hJ := vkCad3d_gen_arr_slots_join (A := VkCad3dPbtPolyAt) (F := VkCad3dPbtPolyArrayAt)
    (Sl := fun q => VkCad3dWord64Slots q 8) (S := VkCad3dU64x8Slots) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) h1 hm
  rw [show pps.length + (cap - pps.length) = cap by omega] at hJ; exact hJ

public theorem pr_faces_aux_split (verts : List VkCad3dPolyVertModel)
    (surfs : List VkCad3dPolySurfModel) (faces : List VkCad3dPolyFaceModel)
    (loops : List VkCad3dPolyLoopModel) (hes : List VkCad3dPolyHeModel)
    (bspNodes : List VkCad3dBspNodeModel) (pbtNodes : List VkCad3dPbtBspNodeModel)
    (solidId : Nat) :
    ∀ (f r1 r2 : Nat) (limbs : List Nat) (pVerts : List VkCad3dPbtHomPtModel)
      (planes : List VkCad3dPbtPlaneModel),
      vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
          limbs pVerts planes f (r1 + r2) =
        match vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
                limbs pVerts planes f r1 with
        | none => none
        | some (l1, v1, pl1, ps1) =>
            match vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
                    l1 v1 pl1 (f + r1) r2 with
            | none => none
            | some (l2, v2, pl2, ps2) => some (l2, v2, pl2, ps1 ++ ps2) := by
  intro f r1; induction r1 generalizing f with
  | zero =>
      intro r2 limbs pVerts planes
      simp only [Nat.zero_add, Nat.add_zero, vkCad3dPromoteFacesAux]
      cases vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
        limbs pVerts planes f r2 <;> rfl
  | succ m ih =>
      intro r2 limbs pVerts planes
      rw [Nat.succ_add]
      have hStep : ∀ rem, vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes
          solidId limbs pVerts planes f (rem + 1) = _ := fun _ => rfl
      simp only [vkCad3dPromoteFacesAux]
      split
      · split
        · rfl
        · split
          · cases vkCad3dPromoteLoopVerts verts hes _ pVerts _ _ with
            | none => rfl
            | some rv =>
                rcases rv with ⟨lB, vB⟩; dsimp only
                rw [ih (f + 1) r2 lB vB _, show f + 1 + m = f + (m + 1) by omega]
                cases vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
                    lB vB _ (f + 1) m with
                | none => rfl
                | some rf1 =>
                    rcases rf1 with ⟨l1, v1, pl1, ps1⟩; dsimp only
                    cases vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes
                        solidId l1 v1 pl1 (f + (m + 1)) r2 with
                    | none => rfl
                    | some rf2 => rcases rf2 with ⟨l2, v2, pl2, ps2⟩; rfl
          · rfl
      · rfl

public theorem pr_pbt_push_len_le (limbs : List Nat) (v : Int) :
    limbs.length ≤ (vkCad3dPbtPushI64 limbs v).1.length := by
  unfold vkCad3dPbtPushI64; simp

public theorem pr_pbt_neg_imin (v : Int) (hv : vkCad3dInI64 v) :
    (BitVec.ofInt 64 v = BitVec.ofNat 64 0x8000000000000000 ↔ v = -(2 ^ 63 : Int)) := by
  have hIm : BitVec.ofNat 64 0x8000000000000000 = BitVec.ofInt 64 (-(2 ^ 63 : Int)) := by decide
  rw [hIm]; exact vkCad3d_bv64_ofInt_eq_iff hv ⟨by decide, by decide⟩

/-! ## 2. Function `20a`: `vkCad3d_promote_bsp_nodes_wp` -/

/-- Shared intermediate memory predicate for `promote_bsp_nodes` & `promote_poly_to_pbt`. -/
private def PrRunMem (outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr
    ppPtr : BitVec 64) (limCap pvCap eCap plCap pnCap ppCap padC padO : Nat) (mR : Mem 64)
    (ls : List Nat) (vs : List VkCad3dPbtHomPtModel) (pls : List VkCad3dPbtPlaneModel)
    (pns : List VkCad3dPbtBspNodeModel) (pps : List VkCad3dPbtPolyModel) (nplHdr npHdr : Nat)
    (mx : Mem 64) : Prop :=
  (cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
   cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
   cell64 (outPtr + 24#64) (BitVec.ofNat 64 nplHdr) ⋆
   cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
   cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
   cell64 (outPtr + 64#64) (BitVec.ofNat 64 npHdr) ⋆
   cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
   cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
   cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
   cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
   cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
   cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
   VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
   VkCad3dPbtHomPtArrayAt vPtr vs ⋆
   VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
   VkCad3dPbtPlaneArrayAt plPtr pls ⋆
   VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * pls.length)) (plCap - pls.length) ⋆
   VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
   VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆
   VkCad3dPbtPolyArrayAt ppPtr pps ⋆
   VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆
   Eq mR) mx

private theorem pr_runMem_to_outState_fail {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64} {limCap pvCap eCap plCap pnCap ppCap initNp padC padO : Nat}
    {R : Mem 64 → Prop} {mR mx : Mem 64} {ls : List Nat} {vs : List VkCad3dPbtHomPtModel}
    {basePls exPls : List VkCad3dPbtPlaneModel} {pns : List VkCad3dPbtBspNodeModel}
    {pps : List VkCad3dPbtPolyModel}
    (hNe : vPtr ≠ 0#64 ∧ ctxPtr ≠ 0#64 ∧ arPtr ≠ 0#64 ∧ plPtr ≠ 0#64 ∧ pndPtr ≠ 0#64 ∧ ppPtr ≠ 0#64)
    (hCaps : pvCap < 2 ^ 56 ∧ eCap < 2 ^ 64 ∧ plCap < 2 ^ 56 ∧ pnCap < 2 ^ 57 ∧ ppCap < 2 ^ 57 ∧
      initNp < 2 ^ 64 ∧ padC < 2 ^ 64 ∧ padO < 2 ^ 64)
    (hRm : R mR) (hvL : vs.length ≤ pvCap) (hbPlL : basePls.length ≤ plCap)
    (hplL : basePls.length + exPls.length ≤ plCap) (hpnL : pns.length ≤ pnCap)
    (hppL : pps.length ≤ ppCap)
    (hRun : PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs (basePls ++ exPls) pns pps
      basePls.length initNp mx) :
    (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr
      pndPtr ppPtr ls limCap vs pvCap eCap basePls plCap [] pnCap [] ppCap initNp
      padC padO ⋆ R) mx := by
  dsimp only [PrRunMem] at hRun; rw [List.length_append] at hRun
  have h1 := pr_planes_drop_to_slots hplL (fperm% hRun :
    (VkCad3dPbtPlaneArrayAt plPtr (basePls ++ exPls) ⋆
     VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (basePls.length + exPls.length)))
       (plCap - (basePls.length + exPls.length)) ⋆ _) mx)
  have h2 := pr_pbtNodes_to_slots hpnL (fperm% h1 :
    (VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
     VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆ _) mx)
  have h3 := pr_pbtPolys_to_slots hppL (fperm% h2 :
    (VkCad3dPbtPolyArrayAt ppPtr pps ⋆
     VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆ _) mx)
  obtain ⟨ma, mb, hu, hdj, hCore, hEq⟩ := sep_iff.mp (fperm% h3 :
    ((cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 basePls.length) ⋆
      cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
      cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 initNp) ⋆
      cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
      cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
      cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
      cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
      cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
      cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
      VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
      VkCad3dPbtHomPtArrayAt vPtr vs ⋆
      VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
      VkCad3dPbtPlaneArrayAt plPtr basePls ⋆
      VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * basePls.length))
        (plCap - basePls.length) ⋆
      VkCad3dU64x8Slots pndPtr pnCap ⋆ VkCad3dU64x8Slots ppPtr ppCap) ⋆ Eq mR) mx)
  have hCore' : (cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 basePls.length) ⋆
      cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
      cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 initNp) ⋆
      cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
      cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
      cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
      cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
      cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
      cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
      VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
      VkCad3dPbtHomPtArrayAt vPtr vs ⋆
      VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
      VkCad3dPbtPlaneArrayAt plPtr basePls ⋆
      VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * basePls.length))
        (plCap - basePls.length) ⋆
      VkCad3dPbtBspNodeArrayAt pndPtr [] ⋆
      VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * 0)) (pnCap - 0) ⋆
      VkCad3dPbtPolyArrayAt ppPtr [] ⋆
      VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * 0)) (ppCap - 0)) ma := by
    simp only [VkCad3dPbtBspNodeArrayAt, VkCad3dPbtPolyArrayAt, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero]; fperm hCore
  have hSt : VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
      plPtr pndPtr ppPtr ls limCap vs pvCap eCap basePls plCap [] pnCap [] ppCap initNp
      padC padO ma :=
    ⟨hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2, hvL, hCaps.1,
     hCaps.2.1, hbPlL, hCaps.2.2.1, Nat.zero_le _, hCaps.2.2.2.1, Nat.zero_le _, hCaps.2.2.2.2.1,
     hCaps.2.2.2.2.2.1, hCaps.2.2.2.2.2.2.1, hCaps.2.2.2.2.2.2.2, hCore'⟩
  exact vkCad3d_sep_eq_weaken (sep_iff.mpr ⟨ma, mb, hu, hdj, hSt, hEq⟩) hRm

private theorem pr_num1_to_word4 {p : BitVec 64} {n1 : VkCad3dPbtNumModel}
    {P : Mem 64 → Prop} {mx : Mem 64} (hm : (VkCad3dPbtNumAt p n1 ⋆ P) mx) :
    (VkCad3dWord64Slots p 4 ⋆ P) mx := by
  obtain ⟨ma, mb, hu, hdj, h1, hr⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨ma, mb, hu, hdj, pr_pbtNum_to_word4 h1, hr⟩

private theorem pr_num2_to_word4 {p : BitVec 64} {n1 n2 : VkCad3dPbtNumModel}
    {P : Mem 64 → Prop} {mx : Mem 64}
    (hm : (VkCad3dPbtNumAt p n1 ⋆ VkCad3dPbtNumAt (p + 32#64) n2 ⋆ P) mx) :
    (VkCad3dWord64Slots p 4 ⋆ VkCad3dWord64Slots (p + 32#64) 4 ⋆ P) mx := by
  have h1 := pr_num1_to_word4 (fperm% hm : (VkCad3dPbtNumAt p n1 ⋆ _) mx)
  have h2 := pr_num1_to_word4 (fperm% h1 : (VkCad3dPbtNumAt (p + 32#64) n2 ⋆ _) mx)
  fperm h2

private theorem pr_num3_to_word4 {p : BitVec 64} {n1 n2 n3 : VkCad3dPbtNumModel}
    {P : Mem 64 → Prop} {mx : Mem 64}
    (hm : (VkCad3dPbtNumAt p n1 ⋆ VkCad3dPbtNumAt (p + 32#64) n2 ⋆
           VkCad3dPbtNumAt (p + 64#64) n3 ⋆ P) mx) :
    (VkCad3dWord64Slots p 4 ⋆ VkCad3dWord64Slots (p + 32#64) 4 ⋆
     VkCad3dWord64Slots (p + 64#64) 4 ⋆ P) mx := by
  have h1 := pr_num2_to_word4 (fperm% hm :
    (VkCad3dPbtNumAt p n1 ⋆ VkCad3dPbtNumAt (p + 32#64) n2 ⋆ _) mx)
  have h2 := pr_num1_to_word4 (fperm% h1 : (VkCad3dPbtNumAt (p + 64#64) n3 ⋆ _) mx)
  fperm h2

private theorem pr_runMem_plane_snoc {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64}
    {limCap pvCap eCap plCap pnCap ppCap nplHdr npHdr padC padO : Nat}
    {mR mx : Mem 64} {ls : List Nat} {vs : List VkCad3dPbtHomPtModel}
    {basePls exPls : List VkCad3dPbtPlaneModel} {pns : List VkCad3dPbtBspNodeModel}
    {pps : List VkCad3dPbtPolyModel} {a b c d : VkCad3dPbtNumModel}
    (hm : (let pPl := plPtr + BitVec.ofNat 64 (128 * (basePls.length + exPls.length))
      VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
      VkCad3dPbtNumAt pPl a ⋆ VkCad3dPbtNumAt (pPl + 32#64) b ⋆
      VkCad3dPbtNumAt (pPl + 64#64) c ⋆ VkCad3dPbtNumAt (pPl + 96#64) d ⋆
      (cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 nplHdr) ⋆
       cell64 (outPtr + 32#64) pndPtr ⋆ cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆
       cell64 (outPtr + 48#64) ppPtr ⋆ cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 npHdr) ⋆
       cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆
       cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
       cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
       cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
       cell64 (ctxPtr + 32#64) evalPtr ⋆ cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆
       cell64 (ctxPtr + 48#64) ptmpPtr ⋆ cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆
       VkCad3dPbtHomPtArrayAt vPtr vs ⋆
       VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
       VkCad3dPbtPlaneArrayAt plPtr (basePls ++ exPls) ⋆
       VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (basePls.length + exPls.length + 1)))
         (plCap - (basePls.length + exPls.length + 1)) ⋆
       VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
       VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆
       VkCad3dPbtPolyArrayAt ppPtr pps ⋆
       VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆
       Eq mR)) mx) :
    PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs
      (basePls ++ (exPls ++ [{ a := a, b := b, c := c, d := d }])) pns pps nplHdr npHdr mx := by
  dsimp only [PrRunMem]
  rw [← List.append_assoc, pr_plane_snoc, List.length_append, List.length_append,
    List.length_singleton]
  let pPl := plPtr + BitVec.ofNat 64 (128 * (basePls.length + exPls.length))
  let plNew : VkCad3dPbtPlaneModel := { a := a, b := b, c := c, d := d }
  obtain ⟨ma, mb, hu, hdj, hPlAt, hRb⟩ := sep_iff.mp (fperm% hm :
    ((VkCad3dPbtNumAt pPl a ⋆ VkCad3dPbtNumAt (pPl + 32#64) b ⋆
      VkCad3dPbtNumAt (pPl + 64#64) c ⋆ VkCad3dPbtNumAt (pPl + 96#64) d) ⋆ _) mx)
  have hPlAt' : VkCad3dPbtPlaneAt pPl plNew ma := hPlAt
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hPlAt', hRb⟩
  dsimp only [pPl] at hOut; simp only [List.length_append, Nat.add_assoc] at hOut ⊢; fperm hOut

private theorem pr_runMem_to_outState_ok {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64} {limCap pvCap eCap plCap pnCap ppCap padC padO : Nat}
    {R : Mem 64 → Prop} {mR mx : Mem 64} {ls : List Nat} {vs : List VkCad3dPbtHomPtModel}
    {pls : List VkCad3dPbtPlaneModel} {pns : List VkCad3dPbtBspNodeModel}
    {pps : List VkCad3dPbtPolyModel} {np : Nat}
    (hNe : vPtr ≠ 0#64 ∧ ctxPtr ≠ 0#64 ∧ arPtr ≠ 0#64 ∧ plPtr ≠ 0#64 ∧ pndPtr ≠ 0#64 ∧ ppPtr ≠ 0#64)
    (hCaps : pvCap < 2 ^ 56 ∧ eCap < 2 ^ 64 ∧ plCap < 2 ^ 56 ∧ pnCap < 2 ^ 57 ∧ ppCap < 2 ^ 57 ∧
      np < 2 ^ 64 ∧ padC < 2 ^ 64 ∧ padO < 2 ^ 64)
    (hRm : R mR) (hvL : vs.length ≤ pvCap) (hplL : pls.length ≤ plCap)
    (hpnL : pns.length ≤ pnCap) (hppL : pps.length ≤ ppCap)
    (hRun : PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs pls pns pps pls.length np mx) :
    ls.length ≤ limCap ∧
    (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr
      pndPtr ppPtr ls limCap vs pvCap eCap pls plCap pns pnCap pps ppCap np padC padO ⋆ R) mx := by
  dsimp only [PrRunMem] at hRun
  obtain ⟨mAr, _, _, _, ⟨hLsLe, _, _, _⟩, _⟩ := sep_iff.mp (fperm% hRun :
    (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆ _) mx)
  obtain ⟨ma, mb, hu, hdj, hCore, hEq⟩ := sep_iff.mp (fperm% hRun : (_ ⋆ Eq mR) mx)
  have hSt : VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
      plPtr pndPtr ppPtr ls limCap vs pvCap eCap pls plCap pns pnCap pps ppCap np padC padO ma :=
    ⟨hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2, hvL, hCaps.1,
     hCaps.2.1, hplL, hCaps.2.2.1, hpnL, hCaps.2.2.2.1, hppL, hCaps.2.2.2.2.1,
     hCaps.2.2.2.2.2.1, hCaps.2.2.2.2.2.2.1, hCaps.2.2.2.2.2.2.2, by fperm hCore⟩
  exact ⟨hLsLe, vkCad3d_sep_eq_weaken (sep_iff.mpr ⟨ma, mb, hu, hdj, hSt, hEq⟩) hRm⟩

private theorem pr_bsp_core0_loads {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64} {limCap pvCap eCap plCap pnCap ppCap npl np padC padO : Nat}
    {ls : List Nat} {vs : List VkCad3dPbtHomPtModel} {pls : List VkCad3dPbtPlaneModel}
    {pns : List VkCad3dPbtBspNodeModel} {pps : List VkCad3dPbtPolyModel} {mR m : Mem 64}
    (h : PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs pls pns pps npl np m) :
    ls.length ≤ limCap ∧ limCap < 2 ^ 60 ∧ limbsPtr ≠ 0#64 ∧
    loadVal m i64 arPtr = some limbsPtr ∧
    loadVal m i64 (arPtr + 8#64) = some (BitVec.ofNat 64 ls.length) ∧
    loadVal m i64 (arPtr + 16#64) = some (BitVec.ofNat 64 limCap) ∧
    loadVal m i64 outPtr = some ctxPtr ∧ loadVal m i64 (outPtr + 8#64) = some plPtr ∧
    loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 plCap) ∧
    loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 npl) ∧
    loadVal m i64 (outPtr + 32#64) = some pndPtr ∧
    loadVal m i64 (outPtr + 40#64) = some (BitVec.ofNat 64 pnCap) ∧
    loadVal m i64 (outPtr + 48#64) = some ppPtr ∧
    loadVal m i64 (outPtr + 56#64) = some (BitVec.ofNat 64 ppCap) ∧
    loadVal m i64 ctxPtr = some arPtr ∧ loadVal m i64 (ctxPtr + 8#64) = some vPtr ∧
    loadVal m i64 (ctxPtr + 16#64) = some (BitVec.ofNat 64 vs.length) ∧
    loadVal m i64 (ctxPtr + 24#64) = some (BitVec.ofNat 64 pvCap) := by
  dsimp only [PrRunMem] at h
  obtain ⟨mAr, mRest, hu, hdj, ⟨hL, hC, hNe, hArC⟩, hR⟩ := sep_iff.mp
    (fperm% h : (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆ _) m)
  have hArF := sep_iff.mpr ⟨mAr, mRest, hu, hdj, hArC, hR⟩
  exact ⟨hL, hC, hNe, loadVal_cell64 (fperm% hArF : (cell64 arPtr _ ⋆ _) m),
    loadVal_cell64 (fperm% hArF : (cell64 (arPtr + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hArF : (cell64 (arPtr + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 outPtr _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 40#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (outPtr + 56#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 ctxPtr _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (ctxPtr + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (ctxPtr + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h : (cell64 (ctxPtr + 24#64) _ ⋆ _) m)⟩

private theorem pr_bsp_uncons_pl {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64} {limCap pvCap eCap plCap pnCap ppCap npl np padC padO : Nat}
    {ls : List Nat} {vs : List VkCad3dPbtHomPtModel}
    {initPlanes exPls : List VkCad3dPbtPlaneModel}
    {pns : List VkCad3dPbtBspNodeModel} {pps : List VkCad3dPbtPolyModel} {mR m : Mem 64}
    (hPlLt : initPlanes.length + exPls.length < plCap)
    (h : PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs (initPlanes ++ exPls) pns pps
      npl np m) :
    let n := initPlanes.length + exPls.length
    let p := plPtr + BitVec.ofNat 64 (128 * n)
    (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
     VkCad3dWord64Slots p 4 ⋆ VkCad3dWord64Slots (p + 32#64) 4 ⋆
     VkCad3dWord64Slots (p + 64#64) 4 ⋆ VkCad3dWord64Slots (p + 96#64) 4 ⋆
     (cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 npl) ⋆ cell64 (outPtr + 32#64) pndPtr ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆ cell64 (outPtr + 48#64) ppPtr ⋆
      cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 np) ⋆
      cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆ cell64 ctxPtr arPtr ⋆
      cell64 (ctxPtr + 8#64) vPtr ⋆ cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
      cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
      cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
      cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆ VkCad3dPbtHomPtArrayAt vPtr vs ⋆
      VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
      VkCad3dPbtPlaneArrayAt plPtr (initPlanes ++ exPls) ⋆
      VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (n + 1))) (plCap - (n + 1)) ⋆
      VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
      VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆
      VkCad3dPbtPolyArrayAt ppPtr pps ⋆
      VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆
      Eq mR)) m := by
  dsimp only [PrRunMem] at h ⊢; rw [List.length_append, pr_plane_slots_uncons hPlLt] at h; fperm h

private theorem pr_bsp_recons_pl {outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
    plPtr pndPtr ppPtr : BitVec 64} {limCap pvCap eCap plCap pnCap ppCap npl np padC padO : Nat}
    {ls : List Nat} {vs : List VkCad3dPbtHomPtModel}
    {initPlanes exPls : List VkCad3dPbtPlaneModel}
    {pns : List VkCad3dPbtBspNodeModel} {pps : List VkCad3dPbtPolyModel} {mR m : Mem 64}
    (hPlLt : initPlanes.length + exPls.length < plCap)
    (h : let n := initPlanes.length + exPls.length; let p := plPtr + BitVec.ofNat 64 (128 * n)
      (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
       VkCad3dWord64Slots p 4 ⋆ VkCad3dWord64Slots (p + 32#64) 4 ⋆
       VkCad3dWord64Slots (p + 64#64) 4 ⋆ VkCad3dWord64Slots (p + 96#64) 4 ⋆
       (cell64 outPtr ctxPtr ⋆ cell64 (outPtr + 8#64) plPtr ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 plCap) ⋆
        cell64 (outPtr + 24#64) (BitVec.ofNat 64 npl) ⋆ cell64 (outPtr + 32#64) pndPtr ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 pnCap) ⋆ cell64 (outPtr + 48#64) ppPtr ⋆
        cell64 (outPtr + 56#64) (BitVec.ofNat 64 ppCap) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 np) ⋆
        cell64 (outPtr + 72#64) (BitVec.ofNat 64 padO) ⋆ cell64 ctxPtr arPtr ⋆
        cell64 (ctxPtr + 8#64) vPtr ⋆ cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
        cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆ cell64 (ctxPtr + 32#64) evalPtr ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 eCap) ⋆ cell64 (ctxPtr + 48#64) ptmpPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 padC) ⋆ VkCad3dPbtHomPtArrayAt vPtr vs ⋆
        VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
        VkCad3dPbtPlaneArrayAt plPtr (initPlanes ++ exPls) ⋆
        VkCad3dPbtHomPtSlots (plPtr + BitVec.ofNat 64 (128 * (n + 1))) (plCap - (n + 1)) ⋆
        VkCad3dPbtBspNodeArrayAt pndPtr pns ⋆
        VkCad3dU64x8Slots (pndPtr + BitVec.ofNat 64 (64 * pns.length)) (pnCap - pns.length) ⋆
        VkCad3dPbtPolyArrayAt ppPtr pps ⋆
        VkCad3dU64x8Slots (ppPtr + BitVec.ofNat 64 (64 * pps.length)) (ppCap - pps.length) ⋆
        Eq mR)) m) :
    PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr
      limCap pvCap eCap plCap pnCap ppCap padC padO mR ls vs (initPlanes ++ exPls) pns pps
      npl np m := by
  dsimp only [PrRunMem] at h ⊢; rw [List.length_append, pr_plane_slots_uncons hPlLt]; fperm h

/-- 20a. Internal `brep_vkcad3d_promote_bsp_nodes`: header/cap check & BSP node promoter. -/
public theorem vkCad3d_promote_bsp_nodes_wp (Γ : Env)
    (hPush : Γ.Has "brep_vkcad3d_pbt_push_i64" vkCad3dPbtPushI64Spec) :
    ∀ xs m Q X, vkCad3dPromoteBspNodesSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_promote_bsp_nodes.body xs m Q X := by
  dsimp only [brep_vkcad3d_promote_bsp_nodes, vkCad3dPromoteBspNodesSpec]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hInNe, hOutNe, hdr, verts, surfs, faces, loops, hes, bspNodes, vCap, sCap, fCap, lCap, hCap,
      solidId, ctxPtr, arPtr, limbsPtr, tmpPtr, vPtr, evalPtr, ptmpPtr, plPtr, pndPtr, ppPtr,
      initLimbs, limCap, initVerts, pvCap, eCap, initPlanes, plCap, pnCap, ppCap, initNp, padC,
      padO, R, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_promote_bsp_nodes_body
    rcases hNull with rfl | rfl <;> (c0_hfast_nogrp <;> first | exact hQ0 | simp_all)
  · dsimp only at hInNe hOutNe hMem hRo hQ
    let baseOk := 1 ≤ bspNodes.length ∧ bspNodes.length ≤ vkCad3dMaxPoly ∧
      1 ≤ hdr.nFaces ∧ hdr.nFaces ≤ vkCad3dMaxPoly ∧
      hdr.nVerts ≤ vCap ∧ hdr.nSurfs ≤ sCap ∧ hdr.nFaces ≤ fCap ∧
      hdr.nLoops ≤ lCap ∧ hdr.nHes ≤ hCap ∧ solidId ≤ 1 ∧
      bspNodes.length ≤ pnCap ∧ hdr.nFaces ≤ ppCap
    let mNodes := vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes
    let fullOk := baseOk ∧ ∃ l1 pl1 pns1, mNodes = some (l1, pl1, pns1) ∧
      l1.length ≤ limCap ∧ pl1.length ≤ plCap
    have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ fullOk) →
        (rc = 1#64 → ∃ l1 pl1 pns1, mNodes = some (l1, pl1, pns1) ∧
          (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
             plPtr pndPtr ppPtr l1 limCap initVerts pvCap eCap pl1 plCap
             pns1 pnCap [] ppCap initNp padC padO ⋆ R) m') →
        (rc ≠ 1#64 → ∃ ls' vs' pls' pns' pps' np',
          (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
             plPtr pndPtr ppPtr ls' limCap vs' pvCap eCap pls' plCap
             pns' pnCap pps' ppCap np' padC padO ⋆ R) m') → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp hMem
    have hRoR := hRo mR emp (by fperm hRm)
    rcases hRoR with ⟨hPtr, bPtr, bnPtr, vp, sp, fp, lp, hp,
      hhNe, hbNe, hbnNe, hvNe, hsNe, hfNe, hlNe, hheNe,
      hVlen, hSlen, hFlen, hLlen, hHlen,
      hvC64, hsC64, hfC64, hlC64, hhC64, hNv58, hNs57, hNf58, hNl58, hNh57, hNn57, hSid64,
      lHptr, lBptr, lBnptr, lNn, lSid, lNv, lNs, lNf, lNl, lNh,
      lVp, lVc, lSp, lSc, lFp, lFc, lLp, lLc, lHp, lHc,
      hVertsR, hSurfsR, hFacesR, hLoopsR, hHesR, hBspR⟩
    rcases hWm with ⟨hvPNe, hctxNe, harNe, hplNe, hpndNe, hppNe,
      hiVle, hvCap56, heCap64, hiPlLe, hplCap56, _, hpnCap57, _, hppCap57, hiNp64,
      hpadC64, hpadO64, hOutC⟩
    let RunMem := PrRunMem outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr
      ppPtr limCap pvCap eCap plCap pnCap ppCap padC padO mR
    have hNeTuple := (⟨hvPNe, hctxNe, harNe, hplNe, hpndNe, hppNe⟩ :
      vPtr ≠ 0#64 ∧ ctxPtr ≠ 0#64 ∧ arPtr ≠ 0#64 ∧ plPtr ≠ 0#64 ∧ pndPtr ≠ 0#64 ∧ ppPtr ≠ 0#64)
    have hCapsTuple := (⟨hvCap56, heCap64, hplCap56, hpnCap57, hppCap57, hiNp64, hpadC64,
      hpadO64⟩ : pvCap < 2 ^ 56 ∧ eCap < 2 ^ 64 ∧ plCap < 2 ^ 56 ∧ pnCap < 2 ^ 57 ∧
      ppCap < 2 ^ 57 ∧ initNp < 2 ^ 64 ∧ padC < 2 ^ 64 ∧ padO < 2 ^ 64)
    have hCore0 : RunMem initLimbs initVerts initPlanes [] [] initPlanes.length initNp m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hOutC, rfl⟩
      dsimp only [RunMem, PrRunMem]; fperm h1
    have hFail : VkCad3dHold (∀ (rc : BitVec 64) ls vs exPls pns pps mx,
        (rc = 5#64 ∨ rc = 6#64) → ¬ fullOk → vs.length ≤ pvCap →
        initPlanes.length + exPls.length ≤ plCap → pns.length ≤ pnCap → pps.length ≤ ppCap →
        RunMem ls vs (initPlanes ++ exPls) pns pps initPlanes.length initNp mx → Q (rc, ()) mx) :=
      ⟨fun rc ls vs exPls pns pps mx hRc hNotOk hvL hplL hpnL hppL hRm' =>
        have hW := pr_runMem_to_outState_fail hNeTuple hCapsTuple hRm hvL hiPlLe hplL hpnL hppL hRm'
        hHold.val rc mx (Or.inr (Or.inr hRc))
          ⟨fun h1 => by rcases hRc with rfl | rfl <;> exact absurd h1 (by decide),
           fun hOk => absurd hOk hNotOk⟩
          (fun h1 => by rcases hRc with rfl | rfl <;> exact absurd h1 (by decide))
          (fun _ => ⟨ls, vs, initPlanes, [], [], initNp, hW⟩)⟩
    have hRun0 : RunMem initLimbs initVerts (initPlanes ++ []) [] []
        initPlanes.length initNp m := by
      dsimp only [RunMem]; rw [List.append_nil]; exact hCore0
    have hF60 : ¬ fullOk → Q (6#64, ()) m := fun hN =>
      hFail.val 6#64 initLimbs initVerts [] [] [] m (Or.inr rfl) hN hiVle (by simp; exact hiPlLe)
        (Nat.zero_le _) (Nat.zero_le _) hRun0
    have hF50 : ¬ fullOk → Q (5#64, ()) m := fun hN =>
      hFail.val 5#64 initLimbs initVerts [] [] [] m (Or.inl rfl) hN hiVle (by simp; exact hiPlLe)
        (Nat.zero_le _) (Nat.zero_le _) hRun0
    have hMfr := (by dsimp only [RunMem, PrRunMem] at hCore0; fperm hCore0 : (Eq mR ⋆ _) m)
    obtain ⟨hInitLLe, hLimCap60, hLimNe, lArLim, lArLen, lArCap, lOutCtx, lOutPl, lOutPlC,
      lOutNpl, lOutPnd, lOutPnC, lOutPp, lOutPpC, lCtxAr, lCtxV, lCtxVl, lCtxVc⟩ :=
      pr_bsp_core0_loads hCore0
    have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
    have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
    have hNnM : bspNodes.length % 2 ^ 64 = bspNodes.length := Nat.mod_eq_of_lt (by omega)
    have hNfM : hdr.nFaces % 2 ^ 64 = hdr.nFaces := Nat.mod_eq_of_lt (by omega)
    have hNvM : hdr.nVerts % 2 ^ 64 = hdr.nVerts := Nat.mod_eq_of_lt (by omega)
    have hNsM : hdr.nSurfs % 2 ^ 64 = hdr.nSurfs := Nat.mod_eq_of_lt (by omega)
    have hNlM : hdr.nLoops % 2 ^ 64 = hdr.nLoops := Nat.mod_eq_of_lt (by omega)
    have hNhM : hdr.nHes % 2 ^ 64 = hdr.nHes := Nat.mod_eq_of_lt (by omega)
    have hSidM : solidId % 2 ^ 64 = solidId := Nat.mod_eq_of_lt hSid64
    have hvCM := Nat.mod_eq_of_lt hvC64; have hsCM := Nat.mod_eq_of_lt hsC64
    have hfCM := Nat.mod_eq_of_lt hfC64; have hlCM := Nat.mod_eq_of_lt hlC64
    have hhCM := Nat.mod_eq_of_lt hhC64
    have hpnCM : pnCap % 2 ^ 64 = pnCap := Nat.mod_eq_of_lt (by omega)
    have hppCM : ppCap % 2 ^ 64 = ppCap := Nat.mod_eq_of_lt (by omega)
    have hplCM : plCap % 2 ^ 64 = plCap := Nat.mod_eq_of_lt (by omega)
    have hpvCM : pvCap % 2 ^ 64 = pvCap := Nat.mod_eq_of_lt (by omega)
    unfold Func.wp brep_vkcad3d_promote_bsp_nodes_body; c0_hfast_nogrp
    · exact absurd hc hInNe
    · exact absurd hc hOutNe
    pr_l64 loadVal_frame hMfr lHptr; · exact absurd hc hhNe
    pr_l64 loadVal_frame hMfr lBptr; · exact absurd hc hbNe
    pr_l64 loadVal_frame hMfr lBnptr; · exact absurd hc hbnNe
    pr_l64 lOutCtx; · exact absurd hc hctxNe
    pr_l64 lOutPl; · exact absurd hc hplNe
    pr_l64 lOutPnd; · exact absurd hc hpndNe
    pr_l64 lOutPp; · exact absurd hc hppNe
    apply vkCad3d_wp_load64 lOutCtx; pr_l64 lCtxAr; · exact absurd hc harNe
    apply vkCad3d_wp_load64 lCtxAr; pr_l64 lArLim; · exact absurd hc hLimNe
    pr_l64 lCtxV; · exact absurd hc hvPNe
    pr_l64 loadVal_frame hMfr lHptr
    apply vkCad3d_wp_load64 (loadVal_frame hMfr lBptr); pr_l64 loadVal_frame hMfr lVp
    · exact absurd hc hvNe
    pr_l64 loadVal_frame hMfr lSp; · exact absurd hc hsNe
    pr_l64 loadVal_frame hMfr lFp; · exact absurd hc hfNe
    pr_l64 loadVal_frame hMfr lLp; · exact absurd hc hlNe
    pr_l64 loadVal_frame hMfr lHp; · exact absurd hc hheNe
    pr_l64 loadVal_frame hMfr lNn; apply vkCad3d_wp_load64 (loadVal_frame hMfr lNf)
    pr_l64 loadVal_frame hMfr lNv; pr_l64 loadVal_frame hMfr lNs
    pr_l64 loadVal_frame hMfr lNl; pr_l64 loadVal_frame hMfr lNh
    · exact hF60 fun h => by
        have := congrArg BitVec.toNat hc
        rw [vkCad3d_bv64_ofNat_toNat (by omega), h0N] at this; have := h.1.1; omega
    · exact hF60 fun h => by have := h.1.2.1; unfold vkCad3dMaxPoly at this; omega
    · exact hF60 fun h => by
        have := congrArg BitVec.toNat hc
        rw [vkCad3d_bv64_ofNat_toNat (by omega), h0N] at this; have := h.1.2.2.1; omega
    · exact hF60 fun h => by have := h.1.2.2.2.1; unfold vkCad3dMaxPoly at this; omega
    pr_l64 loadVal_frame hMfr lVc; · exact hF60 fun h => by have := h.1.2.2.2.2.1; omega
    pr_l64 loadVal_frame hMfr lSc; · exact hF60 fun h => by have := h.1.2.2.2.2.2.1; omega
    pr_l64 loadVal_frame hMfr lFc; · exact hF60 fun h => by have := h.1.2.2.2.2.2.2.1; omega
    pr_l64 loadVal_frame hMfr lLc; · exact hF60 fun h => by have := h.1.2.2.2.2.2.2.2.1; omega
    pr_l64 loadVal_frame hMfr lHc; · exact hF60 fun h => by have := h.1.2.2.2.2.2.2.2.2.1; omega
    pr_l64 loadVal_frame hMfr lSid; · exact hF60 fun h => by have := h.1.2.2.2.2.2.2.2.2.2.1; omega
    rename_i hNnNe0 hNnMax0 hNfNe0 hNfMax0 hNvLe0 hNsLe0 hNfLe0 hNlLe0 hNhLe0
    have hNnPos : 1 ≤ bspNodes.length :=
      Nat.pos_of_ne_zero fun h0 => hNnNe0 (by rw [h0]; rfl)
    have hNnMax : bspNodes.length ≤ vkCad3dMaxPoly := by unfold vkCad3dMaxPoly; omega
    have hNfPos : 1 ≤ hdr.nFaces := Nat.pos_of_ne_zero fun h0 => hNfNe0 (by rw [h0]; rfl)
    have hNfMax : hdr.nFaces ≤ vkCad3dMaxPoly := by unfold vkCad3dMaxPoly; omega
    have hSidLe : solidId ≤ 1 := by omega
    pr_l64 lOutPnC; · exact hF50 fun h => by have := h.1.2.2.2.2.2.2.2.2.2.2.1; omega
    pr_l64 lOutPpC; · exact hF50 fun h => by have := h.1.2.2.2.2.2.2.2.2.2.2.2; omega
    pr_l64 lOutNpl; pr_l64 lOutPlC
    · have : initPlanes.length % 2 ^ 64 = initPlanes.length := Nat.mod_eq_of_lt (by omega); omega
    pr_l64 lCtxVl; pr_l64 lCtxVc
    · have : initVerts.length % 2 ^ 64 = initVerts.length := Nat.mod_eq_of_lt (by omega); omega
    pr_l64 lCtxAr; apply vkCad3d_wp_load64 lArLen; pr_l64 lCtxAr; pr_l64 lArCap
    · have : initLimbs.length % 2 ^ 64 = initLimbs.length := Nat.mod_eq_of_lt (by omega)
      have : limCap % 2 ^ 64 = limCap := Nat.mod_eq_of_lt (by omega); omega
    rename_i hPnFit0 hPpFit0 _ _ _
    have hBaseOk : baseOk := ⟨hNnPos, hNnMax, hNfPos, hNfMax, by omega, by omega, by omega,
      by omega, by omega, hSidLe, by omega, by omega⟩
    pr_l64 lCtxAr; pr_l64 lOutPl; pr_l64 lOutPnd; pr_l64 lOutNpl
    -- Loop 1: promote `bsp_nodes[0..nn-1]` into `pbt_nodes` & `planes`
    floop_inv
      (inv := fun (nplBv, i, ()) ml1 => i.toNat ≤ bspNodes.length ∧
        ∃ (ls1 : List Nat) (exPls1 : List VkCad3dPbtPlaneModel)
          (pns1 : List VkCad3dPbtBspNodeModel),
          vkCad3dPromoteNodesAux initLimbs initPlanes (bspNodes.take i.toNat) =
            some (ls1, initPlanes ++ exPls1, pns1) ∧
          nplBv.toNat = initPlanes.length + exPls1.length ∧
          initPlanes.length + exPls1.length ≤ plCap ∧
          pns1.length = i.toNat ∧
          RunMem ls1 initVerts (initPlanes ++ exPls1) pns1 [] initPlanes.length initNp ml1)
      (μ := fun (_, i, ()) => bspNodes.length - i.toNat)
    · fjump
      refine ⟨Nat.zero_le _, initLimbs, [], [], by simp [vkCad3dPromoteNodesAux],
        by rw [vkCad3d_bv64_ofNat_toNat (by omega), List.length_nil, Nat.add_zero],
        by simp; exact hiPlLe, rfl, hRun0⟩
    · rename_i ml1 ih1 hiLe ls1 exPls1 pns1 hAux1 hNpl1 hPl1Le hPns1L hm1; c0_hfast_nogrp
      · have hiLt : i.toNat < bspNodes.length := by omega
        have hi1 := vkCad3d_bv64_add1_toNat (x := i)
          (by unfold vkCad3dMaxPoly at hNnMax; omega)
        let bn := bspNodes[i.toNat]'hiLt
        have hFr1 := (by dsimp only [RunMem, PrRunMem] at hm1; fperm hm1 : (Eq mR ⋆ _) ml1)
        obtain ⟨haR, hbR, hcR, hdR, hlf64, hsol64, hcn64, hcp64,
          la, lb, lc, ld, llf, lsol, lcn, lcp⟩ := hBspR i.toNat hiLt
        have hBaddr := vkCad3d_bv64_mul_off bnPtr i 64
        rw [← hBaddr] at la lb lc ld llf lsol lcn lcp
        have hAuxSplit : vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes =
            match vkCad3dPromoteNodesAux ls1 (initPlanes ++ exPls1) (bspNodes.drop i.toNat) with
            | none => none
            | some (l', p', ns') => some (l', p', pns1 ++ ns') := by
          have hD := List.take_append_drop i.toNat bspNodes
          conv => lhs; rw [← hD]
          rw [pr_nodes_aux_append, hAux1]
        have hDropCons : bspNodes.drop i.toNat = bn :: bspNodes.drop (i.toNat + 1) :=
          List.drop_eq_getElem_cons hiLt
        apply vkCad3d_wp_load64 (loadVal_frame hFr1 lBnptr); c0_hfast_nogrp
        apply vkCad3d_wp_load64 (loadVal_frame hFr1 llf); c0_hfast_nogrp
        apply wp_join_group (ts := [i64]) (P := fun (nplN, ()) mlN =>
          ∃ lsN exPlsN pnsN,
            vkCad3dPromoteNodesAux initLimbs initPlanes (bspNodes.take (i.toNat + 1)) =
              some (lsN, initPlanes ++ exPlsN, pnsN) ∧
            nplN.toNat = initPlanes.length + exPlsN.length ∧
            initPlanes.length + exPlsN.length ≤ plCap ∧
            pnsN.length = i.toNat + 1 ∧
            RunMem lsN initVerts (initPlanes ++ exPlsN) pnsN [] initPlanes.length initNp mlN)
        · rintro _Jl1 ⟨nplN, ⟨⟩⟩ mlN ⟨lsN, exPlsN, pnsN, hAuxN, hNplN, hPlNLe, hPnsNL, hmN⟩
          dsimp only [Blocks.get_here]; c0_hfast_nogrp
          apply ih1 _ _ (by dsimp only; omega); dsimp only
          rw [hi1]; exact ⟨by omega, lsN, exPlsN, pnsN, hAuxN, hNplN, hPlNLe, hPnsNL, hmN⟩
        · intro _Jl1 hJl1; c0_hfast_nogrp
          · -- Leaf node (`is_leaf == 1`)
            have hLf1 : bn.isLeaf = 1 := by
              have := congrArg BitVec.toNat hc
              rw [vkCad3d_bv64_ofNat_toNat hlf64, h1N] at this; exact this
            apply vkCad3d_wp_load64 (loadVal_frame hFr1 lBnptr); c0_hfast_nogrp
            apply vkCad3d_wp_load64 (loadVal_frame hFr1 lsol); c0_hfast_nogrp
            · exact hFail.val 6#64 ls1 initVerts exPls1 pns1 [] ml1 (Or.inr rfl) (fun h => by
                rcases h.2 with ⟨l1, pl1, pns1, hM, _⟩
                dsimp only [mNodes] at hM
                rw [hAuxSplit, hDropCons, vkCad3dPromoteNodesAux] at hM
                have hGt : ¬ bn.solid ≤ 1 := by
                  dsimp only [bn] at hsol64 ⊢
                  rw [Nat.mod_eq_of_lt hsol64, h1N] at hc; omega
                simp only [hLf1, hGt, ↓reduceIte] at hM; cases hM)
                hiVle hPl1Le (by omega) (Nat.zero_le _) hm1
            have hSolLe : bn.solid ≤ 1 := by
              dsimp only [bn] at hsol64 ⊢
              rw [Nat.mod_eq_of_lt hsol64, h1N] at hc; omega
            let ndNew : VkCad3dPbtBspNodeModel :=
              { isLeaf := 1, solid := bn.solid, planeId := 0, childNeg := 0, childPos := 0 }
            obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨P0, hP0⟩, _, _, hmW⟩ :=
              pr_pbtBspNode_write_at (pndPtr := pndPtr) (idxBv := i) (acc := pns1) (cap := pnCap)
                ndNew (by omega) (by omega)
                ⟨by dsimp only [ndNew]; omega, by dsimp only [ndNew]; omega,
                 by dsimp only [ndNew]; omega, by dsimp only [ndNew]; omega,
                 by dsimp only [ndNew]; omega⟩
                (by dsimp only [RunMem, PrRunMem] at hm1; fperm hm1)
            have hFr1a := (fperm% hP0 : (Eq mR ⋆ _) _)
            pr_s64a s0; pr_l64 loadVal_frame hFr1a lBnptr
            apply vkCad3d_wp_load64 (loadVal_frame hFr1a lsol); pr_s64 s1
            pr_s64a s2; pr_s64a s3; pr_s64a s4; pr_s64a s5; pr_s64a s6; pr_s64a s7
            apply hJl1; refine ⟨ls1, exPls1, pns1 ++ [ndNew], ?_, hNpl1, hPl1Le,
              by simp [hPns1L], ?_⟩
            · rw [List.take_succ_eq_append_getElem hiLt, pr_nodes_aux_append, hAux1]
              unfold vkCad3dPromoteNodesAux; dsimp only [bn] at hLf1 hSolLe
              simp only [hLf1, hSolLe, ↓reduceIte, vkCad3dPromoteNodesAux]; rfl
            · dsimp only [RunMem, PrRunMem, Arg.val]
              simp only [List.length_append, List.length_singleton] at hmW ⊢
              fperm hmW
          · -- Internal node (`is_leaf == 0`)
            have hLf0 : bn.isLeaf = 0 := by
              have := congrArg BitVec.toNat hc
              rw [vkCad3d_bv64_ofNat_toNat hlf64, h0N] at this; exact this
            have hLfNe1 : bn.isLeaf ≠ 1 := by omega
            have lPlC1 := loadVal_cell64 (by dsimp only [RunMem, PrRunMem] at hm1; fperm hm1 :
              (cell64 (outPtr + 16#64) _ ⋆ _) ml1)
            apply vkCad3d_wp_load64 lPlC1; c0_hfast_nogrp
            · exact hFail.val 5#64 ls1 initVerts exPls1 pns1 [] ml1 (Or.inl rfl) (fun h => by
                rcases h.2 with ⟨l1, pl1, pns1, hM, _, hPlCap⟩
                dsimp only [mNodes] at hM
                rw [hAuxSplit, hDropCons, vkCad3dPromoteNodesAux] at hM
                simp only [hLf0, ↓reduceIte] at hM
                cases hR1 : vkCad3dPromoteNodesAux _ ((initPlanes ++ exPls1) ++ _) _ with
                | none => rw [hR1] at hM; cases hM
                | some r1 =>
                    rcases r1 with ⟨l', p', ns'⟩
                    rw [hR1] at hM; cases hM
                    have hM1 := pr_nodes_aux_mono hR1
                    simp only [List.length_append, List.length_singleton] at hM1
                    omega)
                hiVle hPl1Le (by omega) (Nat.zero_le _) hm1
            have hPlLt : initPlanes.length + exPls1.length < plCap := by omega
            have hNpl1_add := vkCad3d_bv64_add1_toNat (x := nplBv) (by omega)
            have hPlAddr : plPtr + nplBv * 128 =
                plPtr + BitVec.ofNat 64 (128 * (initPlanes.length + exPls1.length)) := by
              rw [show (128 : BitVec 64) = 128#64 from rfl, vkCad3d_bv64_mul_off, hNpl1]
            let pPl := plPtr + BitVec.ofNat 64 (128 * (initPlanes.length + exPls1.length))
            have hmUn := pr_bsp_uncons_pl hPlLt hm1
            -- 4 `pbt_push_i64` calls for `(bn.a, bn.b, bn.c, bn.d)`
            let pA := vkCad3dPbtPushI64 ls1 bn.a
            let pB := vkCad3dPbtPushI64 pA.1 bn.b
            let pC := vkCad3dPbtPushI64 pB.1 bn.c
            let pD := vkCad3dPbtPushI64 pC.1 bn.d
            let plNew : VkCad3dPbtPlaneModel := { a := pA.2, b := pB.2, c := pC.2, d := pD.2 }
            have hLimFail : ∀ (k : Nat), k ≤ pD.1.length → limCap < k → ¬ fullOk :=
              fun k hk hGt h => by
              rcases h.2 with ⟨l1, pl1, pns1, hM, hLimOk, _⟩
              dsimp only [mNodes] at hM
              rw [hAuxSplit, hDropCons, vkCad3dPromoteNodesAux] at hM
              simp only [hLf0, ↓reduceIte] at hM
              cases hR1 : vkCad3dPromoteNodesAux pD.1 ((initPlanes ++ exPls1) ++ [plNew]) _ with
              | none => rw [hR1] at hM; cases hM
              | some r1 =>
                  rcases r1 with ⟨l', p', ns'⟩; rw [hR1] at hM; cases hM
                  have hM1 := pr_nodes_aux_mono hR1; omega
            have hMonoAD : pA.1.length ≤ pD.1.length ∧ pB.1.length ≤ pD.1.length ∧
                pC.1.length ≤ pD.1.length := by
              have h1 := pr_pbt_push_len_le pA.1 bn.b
              have h2 := pr_pbt_push_len_le pB.1 bn.c
              have h3 := pr_pbt_push_len_le pC.1 bn.d
              dsimp only [pA, pB, pC, pD] at h1 h2 h3 ⊢; exact ⟨by omega, by omega, by omega⟩
            pr_l64 loadVal_frame hFr1 lBnptr; pr_l64 loadVal_frame hFr1 la; rw [hPlAddr]
            apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
            refine ⟨limbsPtr, tmpPtr, ls1, limCap, _, (by dsimp only at hmUn; fperm hmUn),
              fun _ mA _ hIffA hOkA hBadA => ?_⟩
            rw [vkCad3d_bv64_ofInt_toInt haR] at hIffA hOkA; c0_hfast_nogrp
            · rw [hBadA hc]
              exact hFail.val 5#64 ls1 initVerts exPls1 pns1 [] ml1 (Or.inl rfl)
                (hLimFail pA.1.length hMonoAD.1 (by
                  have hN := mt hIffA.mpr hc; dsimp only [pA, bn] at hN ⊢; omega))
                hiVle (by omega) (by omega) (Nat.zero_le _) (pr_bsp_recons_pl hPlLt hmUn)
            have hmA := hOkA hc; have hFrA := (fperm% hmA : (Eq mR ⋆ _) mA)
            pr_l64 loadVal_frame hFrA lBnptr; pr_l64 loadVal_frame hFrA lb; rw [hPlAddr]
            apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
            refine ⟨limbsPtr, tmpPtr, pA.1, limCap, _, fperm% hmA,
              fun _ mB _ hIffB hOkB hBadB => ?_⟩
            rw [vkCad3d_bv64_ofInt_toInt hbR] at hIffB hOkB; c0_hfast_nogrp
            · rw [hBadB hc]
              have hA4 := pr_num1_to_word4 (fperm% hmA : (VkCad3dPbtNumAt pPl pA.2 ⋆ _) mA)
              exact hFail.val 5#64 pA.1 initVerts exPls1 pns1 [] mA (Or.inl rfl)
                (hLimFail pB.1.length hMonoAD.2.1 (by
                  have hN := mt hIffB.mpr hc; dsimp only [pB, bn] at hN ⊢; omega))
                hiVle (by omega) (by omega) (Nat.zero_le _)
                (pr_bsp_recons_pl hPlLt (by dsimp only; fperm hA4))
            have hmB := hOkB hc; have hFrB := (fperm% hmB : (Eq mR ⋆ _) mB)
            pr_l64 loadVal_frame hFrB lBnptr; pr_l64 loadVal_frame hFrB lc; rw [hPlAddr]
            apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
            refine ⟨limbsPtr, tmpPtr, pB.1, limCap, _, fperm% hmB,
              fun _ mC _ hIffC hOkC hBadC => ?_⟩
            rw [vkCad3d_bv64_ofInt_toInt hcR] at hIffC hOkC; c0_hfast_nogrp
            · rw [hBadC hc]
              have h2 := pr_num2_to_word4 (fperm% hmB :
                (VkCad3dPbtNumAt pPl pA.2 ⋆ VkCad3dPbtNumAt (pPl + 32#64) pB.2 ⋆ _) mB)
              exact hFail.val 5#64 pB.1 initVerts exPls1 pns1 [] mB (Or.inl rfl)
                (hLimFail pC.1.length hMonoAD.2.2 (by
                  have hN := mt hIffC.mpr hc; dsimp only [pC, bn] at hN ⊢; omega))
                hiVle (by omega) (by omega) (Nat.zero_le _)
                (pr_bsp_recons_pl hPlLt (by dsimp only; fperm h2))
            have hmC := hOkC hc; have hFrC := (fperm% hmC : (Eq mR ⋆ _) mC)
            pr_l64 loadVal_frame hFrC lBnptr; pr_l64 loadVal_frame hFrC ld; rw [hPlAddr]
            apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
            refine ⟨limbsPtr, tmpPtr, pC.1, limCap, _, fperm% hmC,
              fun _ mD _ hIffD hOkD hBadD => ?_⟩
            rw [vkCad3d_bv64_ofInt_toInt hdR] at hIffD hOkD; c0_hfast_nogrp
            · rw [hBadD hc]
              have t3 := pr_num3_to_word4 (fperm% hmC :
                (VkCad3dPbtNumAt pPl pA.2 ⋆ VkCad3dPbtNumAt (pPl + 32#64) pB.2 ⋆
                 VkCad3dPbtNumAt (pPl + 64#64) pC.2 ⋆ _) mC)
              exact hFail.val 5#64 pC.1 initVerts exPls1 pns1 [] mC (Or.inl rfl)
                (hLimFail pD.1.length (Nat.le_refl _) (by
                  have hN := mt hIffD.mpr hc; dsimp only [pD, bn] at hN ⊢; omega))
                hiVle (by omega) (by omega) (Nat.zero_le _)
                (pr_bsp_recons_pl hPlLt (by dsimp only; fperm t3))
            have hmD := hOkD hc
            have hmDPl : RunMem pD.1 initVerts (initPlanes ++ (exPls1 ++ [plNew])) pns1 []
                initPlanes.length initNp mD := pr_runMem_plane_snoc (by fperm hmD)
            let ndNew : VkCad3dPbtBspNodeModel :=
              { isLeaf := 0, solid := 0, planeId := initPlanes.length + exPls1.length,
                childNeg := bn.childNeg, childPos := bn.childPos }
            obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, _, ⟨P2, hP2⟩, ⟨P3, hP3⟩, hmW⟩ :=
              pr_pbtBspNode_write_at (pndPtr := pndPtr) (idxBv := i) (acc := pns1) (cap := pnCap)
                ndNew (by omega) (by omega)
                ⟨by dsimp only [ndNew]; omega, by dsimp only [ndNew]; omega,
                 by dsimp only [ndNew]; omega, hcn64, hcp64⟩
                (by dsimp only [RunMem, PrRunMem] at hmDPl; fperm hmDPl)
            have hNplBv : nplBv = BitVec.ofNat 64 (initPlanes.length + exPls1.length) :=
              BitVec.eq_of_toNat_eq (by rw [hNpl1, vkCad3d_bv64_ofNat_toNat (by omega)])
            have hFr2 := (fperm% hP2 : (Eq mR ⋆ _) _); have hFr3 := (fperm% hP3 : (Eq mR ⋆ _) _)
            pr_s64a s0; pr_s64a s1; rw [hNplBv]; pr_s64 s2
            pr_l64 loadVal_frame hFr2 lBnptr
            apply vkCad3d_wp_load64 (loadVal_frame hFr2 lcn); pr_s64 s3
            pr_l64 loadVal_frame hFr3 lBnptr
            apply vkCad3d_wp_load64 (loadVal_frame hFr3 lcp); pr_s64 s4
            pr_s64a s5; pr_s64a s6; pr_s64a s7
            apply hJl1; refine ⟨pD.1, exPls1 ++ [plNew], pns1 ++ [ndNew], ?_,
              by rw [← hNplBv, hNpl1_add, hNpl1]; simp; omega, by simp; omega, by simp [hPns1L], ?_⟩
            · rw [List.take_succ_eq_append_getElem hiLt, pr_nodes_aux_append, hAux1,
                ← List.append_assoc]
              unfold vkCad3dPromoteNodesAux; dsimp only [bn] at hLf0
              simp only [hLf0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, vkCad3dPromoteNodesAux,
                List.length_append]; rfl
            · dsimp only [RunMem, PrRunMem, Arg.val]
              simp only [List.length_append, List.length_singleton] at hmW ⊢
              fperm hmW
          · -- Invalid `is_leaf` (`∉ {0, 1}`)
            rename_i hNe1
            have hLfNe1 : bn.isLeaf ≠ 1 := fun h1 => hNe1 (by rw [h1]; rfl)
            have hLfNe0 : bn.isLeaf ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
            exact hFail.val 6#64 ls1 initVerts exPls1 pns1 [] ml1 (Or.inr rfl) (fun h => by
              rcases h.2 with ⟨l1, pl1, pns1, hM, _⟩
              dsimp only [mNodes] at hM
              rw [hAuxSplit, hDropCons, vkCad3dPromoteNodesAux] at hM
              simp only [hLfNe1, hLfNe0, ↓reduceIte] at hM; cases hM)
              hiVle hPl1Le (by omega) (Nat.zero_le _) hm1
      · -- End of Loop 1: store `out->n_planes = npl` and return `1`!
        have hiEq : i.toNat = bspNodes.length := by omega
        rw [hiEq] at hPns1L; rw [hiEq, List.take_length] at hAux1
        have hNplEq : nplBv = BitVec.ofNat 64 (initPlanes ++ exPls1).length :=
          BitVec.eq_of_toNat_eq (by
            rw [hNpl1, List.length_append, vkCad3d_bv64_ofNat_toNat (by omega)])
        obtain ⟨stNpl, hmS1⟩ := store_cell64 (BitVec.ofNat 64 (initPlanes ++ exPls1).length)
          (by dsimp only [RunMem, PrRunMem] at hm1; fperm hm1 : (cell64 (outPtr + 24#64) _ ⋆ _) ml1)
        dsimp only; rw [hNplEq]; pr_s64 stNpl
        obtain ⟨hLs1Le, hW⟩ := pr_runMem_to_outState_ok (pns := pns1) (pps := [])
          hNeTuple hCapsTuple hRm hiVle
          (by rw [List.length_append]; exact hPl1Le) (by omega) (Nat.zero_le _)
          (by dsimp only [PrRunMem]; fperm hmS1)
        exact hHold.val 1#64 _ (Or.inl rfl)
          ⟨fun _ => ⟨hBaseOk, ls1, initPlanes ++ exPls1, pns1, hAux1, hLs1Le,
             by rw [List.length_append]; exact hPl1Le⟩, fun _ => rfl⟩
          (fun _ => ⟨ls1, initPlanes ++ exPls1, pns1, hAux1, hW⟩) (fun h => absurd rfl h)

#assert_std3 vkCad3d_promote_bsp_nodes_wp

/-! ## 3. Function `20b`: `vkCad3d_promote_loop_verts_wp` -/

/-- 20b. Internal `brep_vkcad3d_promote_loop_verts`: single face loop vertex promoter. -/
public theorem vkCad3d_promote_loop_verts_wp (Γ : Env)
    (hPush : Γ.Has "brep_vkcad3d_pbt_push_i64" vkCad3dPbtPushI64Spec) :
    ∀ xs m Q X, vkCad3dPromoteLoopVertsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_promote_loop_verts.body xs m Q X := by
  dsimp only [brep_vkcad3d_promote_loop_verts, vkCad3dPromoteLoopVertsSpec]
  rintro ⟨bPtr, nvBv, nhBv, firstHeBv, nheBv, ctxPtr, ⟨⟩⟩ m Q X
    ⟨verts, hes, arPtr, limbsPtr, tmpPtr, vPtr, initLimbs, limCap, initVerts, pvCap, R,
     hNv, hNh, hInitVLe, hPvCap56, hMem, hRo, hQ⟩
  dsimp only at hNv hNh hInitVLe hPvCap56 hMem hRo hQ
  let mLoop := vkCad3dPromoteLoopVerts verts hes initLimbs initVerts firstHeBv.toNat nheBv.toNat
  let ok := 3 ≤ nheBv.toNat ∧ nheBv.toNat ≤ vkCad3dMaxPoly ∧
    ∃ lB vB, mLoop = some (lB, vB) ∧ lB.length ≤ limCap ∧ vB.length ≤ pvCap
  obtain ⟨mS, mR, huM, hdjM, hCore, hRm⟩ := sep_iff.mp (fperm% hMem :
    ((cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
      cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 initVerts.length) ⋆
      cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
      VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr initLimbs limCap ⋆
      VkCad3dPbtHomPtArrayAt vPtr initVerts ⋆
      VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * initVerts.length))
        (pvCap - initVerts.length)) ⋆ R) m)
  have hRoR : VkCad3dPromoteLoopBufsRoAt bPtr verts hes mR :=
    hRo mR emp (by rw [sep_comm, sep_emp]; exact hRm)
  rcases hRoR with ⟨vp, hp, _, _, hV58, hH57, lVp, lHp, hVertsR, hHesR⟩
  have hCoreEq : (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
      cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 initVerts.length) ⋆
      cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
      VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr initLimbs limCap ⋆
      VkCad3dPbtHomPtArrayAt vPtr initVerts ⋆
      VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * initVerts.length))
        (pvCap - initVerts.length) ⋆ Eq mR) m := by
    have h0 := sep_iff.mpr ⟨mS, mR, huM, hdjM, hCore, rfl⟩; fperm h0
  let RunLoop (ls : List Nat) (vs : List VkCad3dPbtHomPtModel) (mx : Mem 64) : Prop :=
    (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
     cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
     cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
     VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
     VkCad3dPbtHomPtArrayAt vPtr vs ⋆
     VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs.length)) (pvCap - vs.length) ⋆
     Eq mR) mx
  have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) →
      (rc = 1#64 → ∃ lB vB, mLoop = some (lB, vB) ∧
        (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
         cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vB.length) ⋆
         cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
         VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr lB limCap ⋆
         VkCad3dPbtHomPtArrayAt vPtr vB ⋆
         VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vB.length))
           (pvCap - vB.length) ⋆ R) m') →
      (rc ≠ 1#64 → ∃ ls' vs', vs'.length ≤ pvCap ∧
        (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
         cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs'.length) ⋆
         cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
         VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls' limCap ⋆
         VkCad3dPbtHomPtArrayAt vPtr vs' ⋆
         VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * vs'.length))
           (pvCap - vs'.length) ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ hMem hRo hCore huM hdjM mS
  have hFail : VkCad3dHold (∀ (rc : BitVec 64) ls vs mx, (rc = 5#64 ∨ rc = 6#64) →
      ¬ ok → vs.length ≤ pvCap → RunLoop ls vs mx → Q (rc, ()) mx) :=
    ⟨fun rc ls vs mx hrc hNot hVLe hMx => by
      have hNe1 : rc ≠ 1#64 := by rcases hrc with rfl | rfl <;> decide
      dsimp only [RunLoop] at hMx
      have hW := vkCad3d_sep_eq_weaken (fperm% hMx : (_ ⋆ Eq mR) mx) hRm
      exact hHold.val rc mx (Or.inr hrc) ⟨fun h => absurd h hNe1, fun h => absurd h hNot⟩
        (fun h => absurd h hNe1) (fun _ => ⟨ls, vs, hVLe, fperm% hW⟩)⟩
  have hFailUnr : ∀ (rc : BitVec 64) ls vs mx, (rc = 5#64 ∨ rc = 6#64) → ¬ ok →
      vs.length < pvCap →
      (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr ls limCap ⋆
       VkCad3dWord64Slots (vPtr + BitVec.ofNat 64 (128 * vs.length)) 4 ⋆
       VkCad3dWord64Slots (vPtr + BitVec.ofNat 64 (128 * vs.length) + 32#64) 4 ⋆
       VkCad3dWord64Slots (vPtr + BitVec.ofNat 64 (128 * vs.length) + 64#64) 4 ⋆
       VkCad3dWord64Slots (vPtr + BitVec.ofNat 64 (128 * vs.length) + 96#64) 4 ⋆
       (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
        cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vs.length) ⋆
        cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
        VkCad3dPbtHomPtArrayAt vPtr vs ⋆
        VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * (vs.length + 1)))
          (pvCap - (vs.length + 1)) ⋆ Eq mR)) mx →
      Q (rc, ()) mx := fun rc ls vs mx hrc hNot hVLt hMx => by
    have hRun : RunLoop ls vs mx := by
      dsimp only [RunLoop]
      rw [pr_plane_slots_uncons (plPtr := vPtr) hVLt]; fperm hMx
    exact hFail.val rc ls vs mx hrc hNot (by omega) hRun
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have h16kN : (16384 : BitVec 64).toNat = 16384 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  unfold Func.wp brep_vkcad3d_promote_loop_verts_body
  c0_hfast_nogrp
  · exact hFail.val 6#64 initLimbs initVerts m (Or.inr rfl)
      (fun h => by rw [h3N] at hc; omega) hInitVLe hCoreEq
  · exact hFail.val 6#64 initLimbs initVerts m (Or.inr rfl)
      (fun h => by have := h.2.1; unfold vkCad3dMaxPoly at this; rw [h16kN] at hc; omega)
      hInitVLe hCoreEq
  rename_i hNhe30
  have hNhe3 : 3 ≤ nheBv.toNat := by rw [h3N] at hNhe30; omega
  have hNheMax : nheBv.toNat ≤ vkCad3dMaxPoly := by
    unfold vkCad3dMaxPoly; rw [h16kN] at hc; omega
  have lCtxVc := loadVal_cell64 (fperm% hCoreEq : (cell64 (ctxPtr + 24#64) _ ⋆ _) m)
  have lCtxVl := loadVal_cell64 (fperm% hCoreEq : (cell64 (ctxPtr + 16#64) _ ⋆ _) m)
  have lCtxAr := loadVal_cell64 (fperm% hCoreEq : (cell64 ctxPtr _ ⋆ _) m)
  have hSubV : (2 ^ 64 - initVerts.length % 2 ^ 64 + pvCap) % 2 ^ 64 =
      pvCap - initVerts.length := by
    rw [Nat.mod_eq_of_lt (by omega : initVerts.length < 2 ^ 64)]
    have h1 : 2 ^ 64 - initVerts.length + pvCap = 2 ^ 64 + (pvCap - initVerts.length) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  apply vkCad3d_wp_load64 lCtxVc; c0_hfast_nogrp
  apply vkCad3d_wp_load64 lCtxVl; c0_hfast_nogrp
  · rw [hSubV] at hc
    exact hFail.val 5#64 initLimbs initVerts m (Or.inl rfl)
      (fun h => by
        rcases h.2.2 with ⟨lB, vB, hLv, _, hVCapOk⟩
        have hMv := pr_loopVerts_mono hLv; omega) hInitVLe hCoreEq
  rw [hSubV] at hc
  have hVFit : initVerts.length + nheBv.toNat ≤ pvCap := by omega
  apply vkCad3d_wp_load64 lCtxAr; c0_hfast_nogrp
  floop_inv
    (inv := fun (curBv, k, ()) mlK => k.toNat ≤ nheBv.toNat ∧
      ∃ (lsK : List Nat) (vsK : List VkCad3dPbtHomPtModel),
        vsK.length = initVerts.length + k.toNat ∧
        mLoop = vkCad3dPromoteLoopVerts verts hes lsK vsK curBv.toNat (nheBv.toNat - k.toNat) ∧
        RunLoop lsK vsK mlK)
    (μ := fun (_, k, ()) => nheBv.toNat - k.toNat)
  · fjump
    refine ⟨Nat.zero_le _, initLimbs, initVerts, by simp,
      by rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero], hCoreEq⟩
  · rename_i mlK ihK hkLe lsK vsK hVsKL hLvEq hmK; c0_hfast_nogrp
    · rename_i hkLt0
      have hkLt : k.toNat < nheBv.toNat := by omega
      have hKremS : nheBv.toNat - k.toNat = (nheBv.toNat - (k.toNat + 1)) + 1 := by omega
      have hCurBad : ¬ curBv.toNat < hes.length := by omega
      exact hFail.val 6#64 lsK vsK mlK (Or.inr rfl)
        (fun h => by
          rcases h.2.2 with ⟨lB, vB, hM, _, _⟩
          rw [hLvEq, hKremS] at hM; unfold vkCad3dPromoteLoopVerts at hM
          simp only [hCurBad, ↓reduceIte] at hM; cases hM)
        (by omega) hmK
    · rename_i hkLt0
      have hkLt : k.toNat < nheBv.toNat := by omega
      have hk1 := vkCad3d_bv64_add1_toNat (x := k)
        (by unfold vkCad3dMaxPoly at hNheMax; omega)
      have hFrK := (by dsimp only [RunLoop] at hmK; fperm hmK : (Eq mR ⋆ _) mlK)
      have hKremS : nheBv.toNat - k.toNat = (nheBv.toNat - (k.toNat + 1)) + 1 := by omega
      have hCurLt : curBv.toNat < hes.length := by omega
      let he := hes[curBv.toNat]'hCurLt
      obtain ⟨hv0_64, hnx_64, lv0, lnx⟩ := hHesR curBv.toNat hCurLt
      have hHeAddr := vkCad3d_bv64_mul_off hp curBv 48
      rw [← hHeAddr] at lv0 lnx
      have hv0M : he.v0 % 2 ^ 64 = he.v0 := Nat.mod_eq_of_lt hv0_64
      apply vkCad3d_wp_load64 (loadVal_frame hFrK lHp); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrK lv0); c0_hfast_nogrp
      · exact hFail.val 6#64 lsK vsK mlK (Or.inr rfl)
          (fun h => by
            rcases h.2.2 with ⟨lB, vB, hM, _, _⟩
            rw [hLvEq, hKremS] at hM; unfold vkCad3dPromoteLoopVerts at hM
            rw [pr_getD_eq hCurLt] at hM; dsimp only at hM
            have hVBad : ¬ (hes[curBv.toNat]'hCurLt).v0 < verts.length := by
              dsimp only [he] at hv0M; rw [hv0M] at hc; omega
            simp only [hCurLt, hVBad, ↓reduceIte] at hM; cases hM)
          (by omega) hmK
      have hv0Lt : he.v0 < verts.length := by
        dsimp only [he] at hv0M ⊢; rw [hv0M] at hc; omega
      let vt := verts[he.v0]'hv0Lt
      obtain ⟨hvxR, hvyR, hvzR, hvwR, lvx, lvy, lvz, lvw⟩ := hVertsR he.v0 hv0Lt
      have hVtAddr : vp + BitVec.ofNat 64 he.v0 * 32#64 = vp + BitVec.ofNat 64 (32 * he.v0) := by
        rw [vkCad3d_bv64_mul_off, vkCad3d_bv64_ofNat_toNat hv0_64]
      rw [← hVtAddr] at lvx lvy lvz lvw
      have lCtxVlK := loadVal_cell64 (by dsimp only [RunLoop] at hmK; fperm hmK :
        (cell64 (ctxPtr + 16#64) _ ⋆ _) mlK)
      have lCtxVK := loadVal_cell64 (by dsimp only [RunLoop] at hmK; fperm hmK :
        (cell64 (ctxPtr + 8#64) _ ⋆ _) mlK)
      have hVLt : vsK.length < pvCap := by omega
      have hUnV := pr_plane_slots_uncons (plPtr := vPtr) (n := vsK.length) (cap := pvCap) hVLt
      let pV := vPtr + BitVec.ofNat 64 (128 * vsK.length)
      have hVAddr : vPtr + BitVec.ofNat 64 vsK.length * 128 = pV := by
        rw [show (128 : BitVec 64) = 128#64 from rfl, vkCad3d_bv64_mul_off,
          vkCad3d_bv64_ofNat_toNat (by omega)]
      have hmUnV : (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr lsK limCap ⋆
          VkCad3dWord64Slots pV 4 ⋆ VkCad3dWord64Slots (pV + 32#64) 4 ⋆
          VkCad3dWord64Slots (pV + 64#64) 4 ⋆ VkCad3dWord64Slots (pV + 96#64) 4 ⋆
          (cell64 ctxPtr arPtr ⋆ cell64 (ctxPtr + 8#64) vPtr ⋆
           cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vsK.length) ⋆
           cell64 (ctxPtr + 24#64) (BitVec.ofNat 64 pvCap) ⋆
           VkCad3dPbtHomPtArrayAt vPtr vsK ⋆
           VkCad3dPbtHomPtSlots (vPtr + BitVec.ofNat 64 (128 * (vsK.length + 1)))
             (pvCap - (vsK.length + 1)) ⋆ Eq mR)) mlK := by
        dsimp only [RunLoop] at hmK; rw [hUnV] at hmK; fperm hmK
      let px := vkCad3dPbtPushI64 lsK vt.x; let py := vkCad3dPbtPushI64 px.1 vt.y
      let pz := vkCad3dPbtPushI64 py.1 vt.z; let pw := vkCad3dPbtPushI64 pz.1 vt.w
      let vNew : VkCad3dPbtHomPtModel := { x := px.2, y := py.2, z := pz.2, w := pw.2 }
      have hLimFailV : ∀ t, t ≤ pw.1.length → limCap < t → ¬ ok := fun t ht hGt h => by
        rcases h.2.2 with ⟨lB, vB, hM, hLimOk, _⟩
        rw [hLvEq, hKremS] at hM; unfold vkCad3dPromoteLoopVerts at hM
        rw [pr_getD_eq hCurLt] at hM; dsimp only at hM
        dsimp only [he] at hv0Lt ⊢; rw [pr_getD_eq hv0Lt] at hM
        simp only [hCurLt, hv0Lt, ↓reduceIte] at hM
        have hMv := pr_loopVerts_mono hM
        dsimp only [pw, px, py, pz, vt, he] at ht; omega
      have hMonoXW : px.1.length ≤ pw.1.length ∧ py.1.length ≤ pw.1.length ∧
          pz.1.length ≤ pw.1.length := by
        have h1 := pr_pbt_push_len_le px.1 vt.y; have h2 := pr_pbt_push_len_le py.1 vt.z
        have h3 := pr_pbt_push_len_le pz.1 vt.w
        dsimp only [px, py, pz, pw] at h1 h2 h3 ⊢; exact ⟨by omega, by omega, by omega⟩
      apply vkCad3d_wp_load64 lCtxVlK
      apply vkCad3d_wp_load64 (loadVal_frame hFrK lVp); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrK lvx); c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCtxVK; c0_hfast_nogrp
      rw [hVAddr]
      apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
      refine ⟨limbsPtr, tmpPtr, lsK, limCap, _, fperm% hmUnV, fun _ mX _ hIffX hOkX hBadX => ?_⟩
      rw [vkCad3d_bv64_ofInt_toInt hvxR] at hIffX hOkX
      c0_hfast_nogrp
      · rw [hBadX hc]
        exact hFailUnr 5#64 lsK vsK mlK (Or.inl rfl)
          (hLimFailV px.1.length hMonoXW.1 (by
            have hN := mt hIffX.mpr hc; dsimp only [px, vt] at hN ⊢; omega)) hVLt (by fperm hmUnV)
      have hmX := hOkX hc
      have hFrX := (fperm% hmX : (Eq mR ⋆ _) mX)
      have lCtxVX := loadVal_cell64 (fperm% hmX : (cell64 (ctxPtr + 8#64) _ ⋆ _) mX)
      apply vkCad3d_wp_load64 (loadVal_frame hFrX lVp); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrX lvy); c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCtxVX; c0_hfast_nogrp
      rw [hVAddr]
      apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
      refine ⟨limbsPtr, tmpPtr, px.1, limCap, _, fperm% hmX, fun _ mY _ hIffY hOkY hBadY => ?_⟩
      rw [vkCad3d_bv64_ofInt_toInt hvyR] at hIffY hOkY
      c0_hfast_nogrp
      · rw [hBadY hc]
        obtain ⟨m1, r1, u1, d1, h1, hr1⟩ :=
          sep_iff.mp (fperm% hmX : (VkCad3dPbtNumAt pV px.2 ⋆ _) mX)
        have t1 := sep_iff.mpr ⟨m1, r1, u1, d1, pr_pbtNum_to_word4 h1, hr1⟩
        exact hFailUnr 5#64 px.1 vsK mX (Or.inl rfl)
          (hLimFailV py.1.length hMonoXW.2.1 (by
            have hN := mt hIffY.mpr hc; dsimp only [py, vt] at hN ⊢; omega)) hVLt (by fperm t1)
      have hmY := hOkY hc
      have hFrY := (fperm% hmY : (Eq mR ⋆ _) mY)
      have lCtxVY := loadVal_cell64 (fperm% hmY : (cell64 (ctxPtr + 8#64) _ ⋆ _) mY)
      apply vkCad3d_wp_load64 (loadVal_frame hFrY lVp); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrY lvz); c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCtxVY; c0_hfast_nogrp
      rw [hVAddr]
      apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
      refine ⟨limbsPtr, tmpPtr, py.1, limCap, _, fperm% hmY, fun _ mZ _ hIffZ hOkZ hBadZ => ?_⟩
      rw [vkCad3d_bv64_ofInt_toInt hvzR] at hIffZ hOkZ
      c0_hfast_nogrp
      · rw [hBadZ hc]
        obtain ⟨m1, r1, u1, d1, h1, hr1⟩ :=
          sep_iff.mp (fperm% hmY : (VkCad3dPbtNumAt pV px.2 ⋆ _) mY)
        have t1 := sep_iff.mpr ⟨m1, r1, u1, d1, pr_pbtNum_to_word4 h1, hr1⟩
        obtain ⟨m2, r2, u2, d2, h2, hr2⟩ :=
          sep_iff.mp (fperm% t1 : (VkCad3dPbtNumAt (pV + 32#64) py.2 ⋆ _) mY)
        have t2 := sep_iff.mpr ⟨m2, r2, u2, d2, pr_pbtNum_to_word4 h2, hr2⟩
        exact hFailUnr 5#64 py.1 vsK mY (Or.inl rfl)
          (hLimFailV pz.1.length hMonoXW.2.2 (by
            have hN := mt hIffZ.mpr hc; dsimp only [pz, vt] at hN ⊢; omega)) hVLt (by fperm t2)
      have hmZ := hOkZ hc
      have hFrZ := (fperm% hmZ : (Eq mR ⋆ _) mZ)
      have lCtxVZ := loadVal_cell64 (fperm% hmZ : (cell64 (ctxPtr + 8#64) _ ⋆ _) mZ)
      apply vkCad3d_wp_load64 (loadVal_frame hFrZ lVp); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrZ lvw); c0_hfast_nogrp
      apply vkCad3d_wp_load64 lCtxVZ; c0_hfast_nogrp
      rw [hVAddr]
      apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val, vkCad3dPbtPushI64Spec]
      refine ⟨limbsPtr, tmpPtr, pz.1, limCap, _, fperm% hmZ, fun _ mW' _ hIffW hOkW hBadW => ?_⟩
      rw [vkCad3d_bv64_ofInt_toInt hvwR] at hIffW hOkW
      c0_hfast_nogrp
      · rw [hBadW hc]
        obtain ⟨m1, r1, u1, d1, h1, hr1⟩ :=
          sep_iff.mp (fperm% hmZ : (VkCad3dPbtNumAt pV px.2 ⋆ _) mZ)
        have t1 := sep_iff.mpr ⟨m1, r1, u1, d1, pr_pbtNum_to_word4 h1, hr1⟩
        obtain ⟨m2, r2, u2, d2, h2, hr2⟩ :=
          sep_iff.mp (fperm% t1 : (VkCad3dPbtNumAt (pV + 32#64) py.2 ⋆ _) mZ)
        have t2 := sep_iff.mpr ⟨m2, r2, u2, d2, pr_pbtNum_to_word4 h2, hr2⟩
        obtain ⟨m3, r3, u3, d3, h3, hr3⟩ :=
          sep_iff.mp (fperm% t2 : (VkCad3dPbtNumAt (pV + 64#64) pz.2 ⋆ _) mZ)
        have t3 := sep_iff.mpr ⟨m3, r3, u3, d3, pr_pbtNum_to_word4 h3, hr3⟩
        exact hFailUnr 5#64 pz.1 vsK mZ (Or.inl rfl)
          (hLimFailV pw.1.length (Nat.le_refl _) (by
            have hN := mt hIffW.mpr hc; dsimp only [pw, vt] at hN ⊢; omega)) hVLt (by fperm t3)
      have hmW' := hOkW hc
      obtain ⟨stVl, hmVl⟩ := store_cell64 (BitVec.ofNat 64 (vsK.length + 1))
        (fperm% hmW' : (cell64 (ctxPtr + 16#64) _ ⋆ _) mW')
      have hVlAdd : BitVec.ofNat 64 vsK.length + (1 : BitVec 64) =
          BitVec.ofNat 64 (vsK.length + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat (by omega), h1N,
          vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hFrVl := (fperm% hmVl : (Eq mR ⋆ _) _)
      rw [hVlAdd]; apply vkCad3d_wp_store64 stVl; c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrVl lHp); c0_hfast_nogrp
      apply vkCad3d_wp_load64 (loadVal_frame hFrVl lnx); c0_hfast_nogrp
      apply ihK _ _ (by dsimp only; omega); dsimp only
      rw [hk1]
      refine ⟨by omega, pw.1, vsK ++ [vNew], by simp [hVsKL]; omega, ?_, ?_⟩
      · rw [hLvEq, hKremS]
        conv => lhs; unfold vkCad3dPromoteLoopVerts
        rw [pr_getD_eq hCurLt]; dsimp only
        dsimp only [he] at hv0Lt ⊢; rw [pr_getD_eq hv0Lt]
        simp only [hCurLt, hv0Lt, ↓reduceIte, vkCad3d_bv64_ofNat_toNat hnx_64]
        dsimp only [vNew, px, py, pz, pw, vt, he]
      · dsimp only [RunLoop]
        rw [pr_homPt_snoc, List.length_append, List.length_singleton]
        obtain ⟨ma, mb, hu, hdj, hVtAt, hRb⟩ := sep_iff.mp (fperm% hmVl :
          ((VkCad3dPbtNumAt pV px.2 ⋆ VkCad3dPbtNumAt (pV + 32#64) py.2 ⋆
            VkCad3dPbtNumAt (pV + 64#64) pz.2 ⋆ VkCad3dPbtNumAt (pV + 96#64) pw.2) ⋆ _) _)
        have hVtAt' : VkCad3dPbtHomPtAt pV vNew ma := hVtAt
        have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hVtAt', hRb⟩
        dsimp only [pV] at hOut; fperm hOut
    · have hkEq : k.toNat = nheBv.toNat := by omega
      rw [hkEq, Nat.sub_self, vkCad3dPromoteLoopVerts] at hLvEq
      obtain ⟨mArK, _, _, _, ⟨hLsKLe, _, _, _⟩, _⟩ := sep_iff.mp
        (by dsimp only [RunLoop] at hmK; fperm hmK :
          (VkCad3dPbtArenaAt arPtr limbsPtr tmpPtr lsK limCap ⋆ _) mlK)
      have hW := vkCad3d_sep_eq_weaken (by dsimp only [RunLoop] at hmK; fperm hmK : (_ ⋆ Eq mR) mlK)
        hRm
      exact hHold.val 1#64 mlK (Or.inl rfl)
        ⟨fun _ => ⟨hNhe3, hNheMax, lsK, vsK, hLvEq, hLsKLe, by omega⟩, fun _ => rfl⟩
        (fun _ => ⟨lsK, vsK, hLvEq, fperm% hW⟩) (fun h => absurd rfl h)

#assert_std3 pr_pbtNum_to_word4
#assert_std3 pr_pbtPoly_write_at
#assert_std3 pr_pbtNode_planeId_lt
#assert_std3 pr_pbtNode_load_planeId
#assert_std3 pr_nodes_aux_mono
#assert_std3 pr_loopVerts_mono
#assert_std3 pr_faces_aux_mono
#assert_std3 pr_plane_slots_uncons
#assert_std3 pr_plane_snoc
#assert_std3 pr_getD_eq
#assert_std3 pr_findPlane_step
#assert_std3 pr_planes_drop_to_slots
#assert_std3 pr_pbtNodes_to_slots
#assert_std3 pr_pbtPolys_to_slots
#assert_std3 pr_faces_aux_split
#assert_std3 pr_pbt_push_len_le
#assert_std3 pr_pbt_neg_imin
#assert_std3 vkCad3d_promote_loop_verts_wp

end LeanQbe.T.Examples.BRep.Proofs
