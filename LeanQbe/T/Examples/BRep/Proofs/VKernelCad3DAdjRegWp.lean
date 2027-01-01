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
# FrameCalc V2.10 Adjacencies/Sheets & Regularize/Extract WP Proofs (`12`–`13`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DAdjRegWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols):
12. `vkCad3d_build_adjs_and_sheets_wp`
13. `vkCad3d_regularize_and_extract_wp`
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

local macro "ar_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "ar_l32 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load32 $h; c0_hfast_nogrp))
local macro "ar_s32 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store32 $h; c0_hfast_nogrp))
local macro "ar_s32a " h:term : tactic =>
  `(tactic| (apply vkCad3d_wp_store32_arg $h; c0_hfast_nogrp))
local macro "ar_s64a " h:term : tactic =>
  `(tactic| (apply vkCad3d_wp_store64_arg $h; c0_hfast_nogrp))

/-! ## 1. Reusable `Adj`, `Sheet`, `BndFace`, & `Cell3` Array/Header Helpers -/

private theorem ar_list_len4 {α : Type} {ws : List α} (h : ws.length = 4) :
    ∃ w0 w1 w2 w3, ws = [w0, w1, w2, w3] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨w0, w1, w2, w3, rfl⟩

private theorem ar_list_len8 {α : Type} {ws : List α} (h : ws.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  rcases ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    <;> simp at h
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

private theorem ar_arr32_4_eq (p : BitVec 64) (w0 w1 w2 w3 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3) := by
  simp only [array]
  rw [show BitVec.ofNat 64 i32.bytes = 4#64 from rfl,
      show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
      show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ar_arr32_8_eq (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell (t := i32) (p + 24#64) w6 ⋆ cell (t := i32) (p + 28#64) w7) := by
  simp only [array]
  rw [show BitVec.ofNat 64 i32.bytes = 4#64 from rfl,
      show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
      show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
      show p + 12#64 + 4#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl,
      show p + 20#64 + 4#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 4#64 = p + 28#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ar_word2_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 2 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ar_adj_write_at {aPtr naBv : BitVec 64} {acc : List AtotalCadAdjModel}
    {cap : Nat} (a : AtotalCadAdjModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hNa : naBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : a.lowCell < 2 ^ 32 ∧ a.openCell < 2 ^ 32 ∧ a.adjKind < 2 ^ 32 ∧
           a.pad0 < 2 ^ 64 ∧ a.pad1 < 2 ^ 64)
    (hm : (VkCad3dAdjArrayAt aPtr acc ⋆
      VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := aPtr + naBv * 32#64
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 a.lowCell)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 a.openCell)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 a.adjKind)
    let m3 := storeMem m2 i32 (p + 12#64) a.flags
    let m4 := storeMem m3 i64 (p + 16#64) (BitVec.ofNat 64 a.pad0)
    let m5 := storeMem m4 i64 (p + 24#64) (BitVec.ofNat 64 a.pad1)
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i64 (p + 16#64) ∧ storeOk m4 i64 (p + 24#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧
    (VkCad3dAdjArrayAt aPtr (acc ++ [a]) ⋆
     VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m5 := by
  have hUn := vkCad3d_gen_slots_uncons (base := aPtr) (s := 32)
    (Sl := fun p => (fun m => ∃ ws : List (BitVec 32), ws.length = 4 ∧ array (t := i32) p ws m) ⋆
      VkCad3dWord64Slots (p + 16#64) 2)
    (S := VkCad3dAdjSlots) (fun _ _ => rfl) hLt
  rw [hUn] at hm
  have hP : aPtr + naBv * 32#64 = aPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hNa]
  rw [← hP, ar_word2_eq] at hm
  have hP24 : aPtr + naBv * 32#64 + 16#64 + 8#64 = aPtr + naBv * 32#64 + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hP24] at hm
  obtain ⟨mA, mRest, hu, hdj, ⟨ws, hwL, hwA⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ ws : List (BitVec 32), ws.length = 4 ∧
      array (t := i32) (aPtr + naBv * 32#64) ws mx) ⋆ _) m)
  rcases ar_list_len4 hwL with ⟨_, _, _, _, rfl⟩
  rw [ar_arr32_4_eq] at hwA
  have hF := sep_iff.mpr ⟨mA, mRest, hu, hdj, hwA, hRest⟩
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 a.lowCell)
    (fperm% hF : (cell (t := i32) (aPtr + naBv * 32#64) _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 a.openCell)
    (fperm% h0 : (cell (t := i32) (aPtr + naBv * 32#64 + 4#64) _ ⋆ _) _)
  obtain ⟨s2, h2⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 a.adjKind)
    (fperm% h1 : (cell (t := i32) (aPtr + naBv * 32#64 + 8#64) _ ⋆ _) _)
  obtain ⟨s3, h3⟩ := vkCad3d_store_cell32 a.flags
    (fperm% h2 : (cell (t := i32) (aPtr + naBv * 32#64 + 12#64) _ ⋆ _) _)
  obtain ⟨ma4, mb4, u4, d4, ⟨_, c4⟩, hr4⟩ := sep_iff.mp (fperm% h3 :
    ((fun mx => ∃ w, cell64 (aPtr + naBv * 32#64 + 16#64) w mx) ⋆ _) _)
  obtain ⟨s4, h4⟩ := store_cell64 (BitVec.ofNat 64 a.pad0) (sep_iff.mpr ⟨ma4, mb4, u4, d4, c4, hr4⟩)
  obtain ⟨ma5, mb5, u5, d5, ⟨_, c5⟩, hr5⟩ := sep_iff.mp (fperm% h4 :
    ((fun mx => ∃ w, cell64 (aPtr + naBv * 32#64 + 24#64) w mx) ⋆ _) _)
  obtain ⟨s5, h5⟩ := store_cell64 (BitVec.ofNat 64 a.pad1) (sep_iff.mpr ⟨ma5, mb5, u5, d5, c5, hr5⟩)
  refine ⟨s0, s1, s2, s3, s4, s5, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dAdjAt) (F := VkCad3dAdjArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl), ← hP]
  let p := aPtr + naBv * 32#64
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h5 :
    (((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
       cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _) ⋆
      cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _) ⋆ _) _)
  rw [← ar_arr32_4_eq] at hCa
  have hAt : VkCad3dAdjAt p a ma := ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem ar_u32x8_write_at {base idxBv : BitVec 64} {idx cap : Nat}
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hLt : idx < cap)
    (hm : (VkCad3dU32x8Slots (base + BitVec.ofNat 64 (32 * idx)) (cap - idx) ⋆ R) m) :
    let p := base + idxBv * 32#64
    let m0 := storeMem m  i32 p           w0
    let m1 := storeMem m0 i32 (p + 4#64)  w1
    let m2 := storeMem m1 i32 (p + 8#64)  w2
    let m3 := storeMem m2 i32 (p + 12#64) w3
    let m4 := storeMem m3 i32 (p + 16#64) w4
    let m5 := storeMem m4 i32 (p + 20#64) w5
    let m6 := storeMem m5 i32 (p + 24#64) w6
    let m7 := storeMem m6 i32 (p + 28#64) w7
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧
    (∃ P, (P ⋆ R) m3) ∧ (∃ P, (P ⋆ R) m4) ∧ (∃ P, (P ⋆ R) m5) ∧
    (array (t := i32) p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
     VkCad3dU32x8Slots (base + BitVec.ofNat 64 (32 * (idx + 1))) (cap - (idx + 1)) ⋆ R) m7 := by
  have hUn := vkCad3d_gen_slots_uncons (base := base) (s := 32)
    (Sl := fun p => fun m => ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) p ws m)
    (S := VkCad3dU32x8Slots) (fun _ _ => rfl) hLt
  rw [hUn] at hm
  have hP : base + idxBv * 32#64 = base + BitVec.ofNat 64 (32 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  rw [← hP] at hm
  obtain ⟨mA, mRest, hu, hdj, ⟨ws, hwL, hwA⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (base + idxBv * 32#64) ws mx) ⋆ _) m)
  rcases ar_list_len8 hwL with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [ar_arr32_8_eq] at hwA
  have hF := sep_iff.mpr ⟨mA, mRest, hu, hdj, hwA, hRest⟩
  let p := base + idxBv * 32#64
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 w0 (fperm% hF : (cell (t := i32) p _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := vkCad3d_store_cell32 w1 (fperm% h0 : (cell (t := i32) (p + 4#64) _ ⋆ _) _)
  obtain ⟨s2, h2⟩ := vkCad3d_store_cell32 w2 (fperm% h1 : (cell (t := i32) (p + 8#64) _ ⋆ _) _)
  obtain ⟨s3, h3⟩ := vkCad3d_store_cell32 w3 (fperm% h2 : (cell (t := i32) (p + 12#64) _ ⋆ _) _)
  obtain ⟨s4, h4⟩ := vkCad3d_store_cell32 w4 (fperm% h3 : (cell (t := i32) (p + 16#64) _ ⋆ _) _)
  obtain ⟨s5, h5⟩ := vkCad3d_store_cell32 w5 (fperm% h4 : (cell (t := i32) (p + 20#64) _ ⋆ _) _)
  obtain ⟨s6, h6⟩ := vkCad3d_store_cell32 w6 (fperm% h5 : (cell (t := i32) (p + 24#64) _ ⋆ _) _)
  obtain ⟨s7, h7⟩ := vkCad3d_store_cell32 w7 (fperm% h6 : (cell (t := i32) (p + 28#64) _ ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩,
    ⟨_, by fperm h3⟩, ⟨_, by fperm h4⟩, ⟨_, by fperm h5⟩, ?_⟩
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h7 :
    ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆ cell (t := i32) (p + 8#64) _ ⋆
      cell (t := i32) (p + 12#64) _ ⋆ cell (t := i32) (p + 16#64) _ ⋆
      cell (t := i32) (p + 20#64) _ ⋆ cell (t := i32) (p + 24#64) _ ⋆
      cell (t := i32) (p + 28#64) _) ⋆ _) _)
  rw [← ar_arr32_8_eq] at hCa
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hCa, hRb⟩; fperm hOut

private theorem ar_sheet_write_at {sPtr nsBv : BitVec 64} {acc : List AtotalSheetModel}
    {cap : Nat} (sh : AtotalSheetModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hNs : nsBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : sh.sheetId < 2 ^ 32 ∧ sh.cellId < 2 ^ 32 ∧ sh.surfId < 2 ^ 32 ∧
           sh.cellBelow < 2 ^ 32 ∧ sh.cellAbove < 2 ^ 32 ∧ sh.uvLoopId < 2 ^ 32 ∧ sh.pad < 2 ^ 32)
    (hm : (VkCad3dSheetArrayAt sPtr acc ⋆
      VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := sPtr + nsBv * 32#64
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 sh.sheetId)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 sh.cellId)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 sh.surfId)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 sh.cellBelow)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofNat 32 sh.cellAbove)
    let m5 := storeMem m4 i32 (p + 20#64) (BitVec.ofNat 32 sh.uvLoopId)
    let m6 := storeMem m5 i32 (p + 24#64) sh.flags
    let m7 := storeMem m6 i32 (p + 28#64) (BitVec.ofNat 32 sh.pad)
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧
    (∃ P, (P ⋆ R) m3) ∧ (∃ P, (P ⋆ R) m4) ∧ (∃ P, (P ⋆ R) m5) ∧
    (VkCad3dSheetArrayAt sPtr (acc ++ [sh]) ⋆
     VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m7 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨P0, h0⟩, ⟨P1, h1⟩, ⟨P2, h2⟩, ⟨P3, h3⟩, ⟨P4, h4⟩,
    ⟨P5, h5⟩, hEnd⟩ :=
    ar_u32x8_write_at (base := sPtr) (idxBv := nsBv) (idx := acc.length) (cap := cap)
      (BitVec.ofNat 32 sh.sheetId) (BitVec.ofNat 32 sh.cellId) (BitVec.ofNat 32 sh.surfId)
      (BitVec.ofNat 32 sh.cellBelow) (BitVec.ofNat 32 sh.cellAbove)
      (BitVec.ofNat 32 sh.uvLoopId) sh.flags (BitVec.ofNat 32 sh.pad) hNs hLt
      (fperm% hm : (VkCad3dU32x8Slots _ _ ⋆ (VkCad3dSheetArrayAt sPtr acc ⋆ R)) m)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7,
    ⟨P0 ⋆ VkCad3dSheetArrayAt sPtr acc, by fperm h0⟩,
    ⟨P1 ⋆ VkCad3dSheetArrayAt sPtr acc, by fperm h1⟩,
    ⟨P2 ⋆ VkCad3dSheetArrayAt sPtr acc, by fperm h2⟩,
    ⟨P3 ⋆ VkCad3dSheetArrayAt sPtr acc, by fperm h3⟩,
    ⟨P4 ⋆ VkCad3dSheetArrayAt sPtr acc, by fperm h4⟩,
    ⟨P5 ⋆ VkCad3dSheetArrayAt sPtr acc, by fperm h5⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dSheetAt) (F := VkCad3dSheetArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl)]
  have hP : sPtr + nsBv * 32#64 = sPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hNs]
  obtain ⟨ma, mb, hu, hdj, hCa, hRb⟩ := sep_iff.mp (fperm% hEnd :
    (array (t := i32) (sPtr + nsBv * 32#64) _ ⋆
     (VkCad3dSheetArrayAt sPtr acc ⋆
      VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
        (cap - (acc.length + 1)) ⋆ R)) _)
  rw [hP] at hCa
  have hAt : VkCad3dSheetAt (sPtr + BitVec.ofNat 64 (32 * acc.length)) sh ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1, hRg.2.2.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRb⟩; fperm hOut

private theorem ar_bndFace_write_at {bfPtr idxBv : BitVec 64} {acc : List AtotalBndFaceModel}
    {cap : Nat} (bf : AtotalBndFaceModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : bf.outId < 2 ^ 32 ∧ bf.sheetId < 2 ^ 32 ∧ bf.surfId < 2 ^ 32 ∧
           bf.cellIn < 2 ^ 32 ∧ bf.cellOut < 2 ^ 32 ∧ vkCad3dInI32 bf.orient ∧
           bf.uvLoopId < 2 ^ 32)
    (hm : (VkCad3dBndFaceArrayAt bfPtr acc ⋆
      VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := bfPtr + idxBv * 32#64
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 bf.outId)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 bf.sheetId)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 bf.surfId)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 bf.cellIn)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofNat 32 bf.cellOut)
    let m5 := storeMem m4 i32 (p + 20#64) (BitVec.ofInt 32 bf.orient)
    let m6 := storeMem m5 i32 (p + 24#64) (BitVec.ofNat 32 bf.uvLoopId)
    let m7 := storeMem m6 i32 (p + 28#64) bf.flags
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m5) ∧
    (VkCad3dBndFaceArrayAt bfPtr (acc ++ [bf]) ⋆
     VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m7 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨P0, h0⟩, ⟨P1, h1⟩, _, _, _, ⟨P5, h5⟩, hEnd⟩ :=
    ar_u32x8_write_at (base := bfPtr) (idxBv := idxBv) (idx := acc.length) (cap := cap)
      (BitVec.ofNat 32 bf.outId) (BitVec.ofNat 32 bf.sheetId) (BitVec.ofNat 32 bf.surfId)
      (BitVec.ofNat 32 bf.cellIn) (BitVec.ofNat 32 bf.cellOut) (BitVec.ofInt 32 bf.orient)
      (BitVec.ofNat 32 bf.uvLoopId) bf.flags hIdx hLt
      (fperm% hm : (VkCad3dU32x8Slots _ _ ⋆ (VkCad3dBndFaceArrayAt bfPtr acc ⋆ R)) m)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7,
    ⟨P0 ⋆ VkCad3dBndFaceArrayAt bfPtr acc, by fperm h0⟩,
    ⟨P1 ⋆ VkCad3dBndFaceArrayAt bfPtr acc, by fperm h1⟩,
    ⟨P5 ⋆ VkCad3dBndFaceArrayAt bfPtr acc, by fperm h5⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dBndFaceAt) (F := VkCad3dBndFaceArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl)]
  have hP : bfPtr + idxBv * 32#64 = bfPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨ma, mb, hu, hdj, hCa, hRb⟩ := sep_iff.mp (fperm% hEnd :
    (array (t := i32) (bfPtr + idxBv * 32#64) _ ⋆
     (VkCad3dBndFaceArrayAt bfPtr acc ⋆
      VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
        (cap - (acc.length + 1)) ⋆ R)) _)
  rw [hP] at hCa
  have hAt : VkCad3dBndFaceAt (bfPtr + BitVec.ofNat 64 (32 * acc.length)) bf ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1, hRg.2.2.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRb⟩; fperm hOut

private theorem ar_cell3_load {c3Ptr : BitVec 64} {cells : List AtotalCadCell3Model}
    {i : Nat} (hi : i < cells.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dCell3ArrayAt c3Ptr cells ⋆ R) m) :
    VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) m := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dCell3At (c3Ptr + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) ⋆ _) m)
  let p := c3Ptr + BitVec.ofNat 64 (64 * i)
  rw [ar_arr32_8_eq, ar_arr32_4_eq] at hC
  have hP52 : p + 48#64 + 4#64 = p + 52#64 := by rw [BitVec.add_assoc]; rfl
  have hP56 : p + 48#64 + 8#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hP60 : p + 48#64 + 12#64 = p + 60#64 := by rw [BitVec.add_assoc]; rfl
  rw [hP52, hP56, hP60] at hC
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hRg,
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) p _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 4#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 8#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 12#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 16#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 20#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 24#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 28#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 40#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 48#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 52#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 56#64) _ ⋆ _) m),
    vkCad3d_loadVal_cell32 (fperm% hF : (cell (t := i32) (p + 60#64) _ ⋆ _) m)⟩

private theorem ar_cell3_store_keep_clos {c3Ptr idxBv : BitVec 64}
    {cells : List AtotalCadCell3Model} {idx kp cl : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hi : idx < cells.length) (hkp : kp < 2 ^ 32) (hcl : cl < 2 ^ 32)
    (hm : (VkCad3dCell3ArrayAt c3Ptr cells ⋆ R) m) :
    let p := c3Ptr + idxBv * 64#64
    let m0 := storeMem m i32 (p + 52#64) (BitVec.ofNat 32 kp)
    let m1 := storeMem m0 i32 (p + 56#64) (BitVec.ofNat 32 cl)
    storeOk m i32 (p + 52#64) ∧ storeOk m0 i32 (p + 56#64) ∧
    (VkCad3dCell3ArrayAt c3Ptr
      (cells.set idx { cells[idx]'hi with keep3d := kp, inClosure := cl }) ⋆ R) m1 := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi] at hm
  have hP : c3Ptr + idxBv * 64#64 = c3Ptr + BitVec.ofNat 64 (64 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dCell3At (c3Ptr + BitVec.ofNat 64 (64 * idx)) (cells[idx]'hi) ⋆ _) m)
  rw [← hP] at hC
  let p := c3Ptr + idxBv * 64#64
  rw [ar_arr32_4_eq] at hC
  have hP52 : p + 48#64 + 4#64 = p + 52#64 := by rw [BitVec.add_assoc]; rfl
  have hP56 : p + 48#64 + 8#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hP60 : p + 48#64 + 12#64 = p + 60#64 := by rw [BitVec.add_assoc]; rfl
  rw [hP52, hP56, hP60] at hC
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 kp)
    (fperm% hF : (cell (t := i32) (p + 52#64) _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 cl)
    (fperm% h0 : (cell (t := i32) (p + 56#64) _ ⋆ _) _)
  refine ⟨s0, s1, ?_⟩
  rw [vkCad3d_gen_arr_set (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi, ← hP]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h1 :
    ((array (t := i32) p _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      (cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) _ ⋆
       cell (t := i32) (p + 56#64) _ ⋆ cell (t := i32) (p + 60#64) _)) ⋆ _) _)
  rw [← hP52, ← hP56, ← hP60, ← ar_arr32_4_eq] at hCa
  have hRg' : VkCad3dCell3InRange { cells[idx]'hi with keep3d := kp, inClosure := cl } :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.2.1, hkp, hcl⟩
  have hAt : VkCad3dCell3At p { cells[idx]'hi with keep3d := kp, inClosure := cl } ma := ⟨hRg', hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem ar_cell3_store_clos {c3Ptr idxBv : BitVec 64}
    {cells : List AtotalCadCell3Model} {idx cl : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hi : idx < cells.length) (hcl : cl < 2 ^ 32)
    (hm : (VkCad3dCell3ArrayAt c3Ptr cells ⋆ R) m) :
    let p := c3Ptr + idxBv * 64#64
    storeOk m i32 (p + 56#64) ∧
    (VkCad3dCell3ArrayAt c3Ptr (cells.set idx { cells[idx]'hi with inClosure := cl }) ⋆ R)
      (storeMem m i32 (p + 56#64) (BitVec.ofNat 32 cl)) := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi] at hm
  have hP : c3Ptr + idxBv * 64#64 = c3Ptr + BitVec.ofNat 64 (64 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dCell3At (c3Ptr + BitVec.ofNat 64 (64 * idx)) (cells[idx]'hi) ⋆ _) m)
  rw [← hP] at hC
  let p := c3Ptr + idxBv * 64#64
  rw [ar_arr32_4_eq] at hC
  have hP52 : p + 48#64 + 4#64 = p + 52#64 := by rw [BitVec.add_assoc]; rfl
  have hP56 : p + 48#64 + 8#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hP60 : p + 48#64 + 12#64 = p + 60#64 := by rw [BitVec.add_assoc]; rfl
  rw [hP52, hP56, hP60] at hC
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 cl)
    (fperm% hF : (cell (t := i32) (p + 56#64) _ ⋆ _) m)
  refine ⟨s0, ?_⟩
  rw [vkCad3d_gen_arr_set (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi, ← hP]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h0 :
    ((array (t := i32) p _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      (cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) _ ⋆
       cell (t := i32) (p + 56#64) _ ⋆ cell (t := i32) (p + 60#64) _)) ⋆ _) _)
  rw [← hP52, ← hP56, ← hP60, ← ar_arr32_4_eq] at hCa
  have hRg' : VkCad3dCell3InRange { cells[idx]'hi with inClosure := cl } :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.2.2.1, hcl⟩
  have hAt : VkCad3dCell3At p { cells[idx]'hi with inClosure := cl } ma := ⟨hRg', hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem ar_getD_eq {α : Type} [Inhabited α] {xs : List α} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem ar_prefix_sum_step (base : List AtotalBaseCell2DModel) (b : Nat)
    (hb : b < base.length) :
    atotalStackPrefixSum base (b + 1) = atotalStackPrefixSum base b + (base[b]'hb).stackLen := by
  conv => lhs; unfold atotalStackPrefixSum
  rw [List.getElem?_eq_getElem hb]

private theorem ar_mod32_64 {n : Nat} (h : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem ar_flatMap_pair_len {α : Type} (f : Nat → List α)
    (h2 : ∀ i, (f i).length = 2) (n : Nat) :
    ((List.range n).flatMap f).length = 2 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h2]; omega

private theorem ar_secSheetsAux_append (cells : List AtotalCadCell3Model)
    (bs1 bs2 : List AtotalBaseCell2DModel) (s0 : Nat) :
    vkCad3dBuildSecSheetsAux cells (bs1 ++ bs2) s0 =
      vkCad3dBuildSecSheetsAux cells bs1 s0 ++
        vkCad3dBuildSecSheetsAux cells bs2
          (s0 + (vkCad3dBuildSecSheetsAux cells bs1 s0).length) := by
  induction bs1 generalizing s0 with
  | nil => simp [vkCad3dBuildSecSheetsAux]
  | cons b rest ih =>
      simp only [List.cons_append, vkCad3dBuildSecSheetsAux, List.length_append]
      rw [ih (s0 + (vkCad3dSecSheetsForBase cells b s0).length), Nat.add_assoc, List.append_assoc]

private theorem ar_secSheets_len (cells : List AtotalCadCell3Model)
    (bs : List AtotalBaseCell2DModel) (s0 : Nat) :
    (vkCad3dBuildSecSheetsAux cells bs s0).length =
      bs.foldl (fun a bc => a + if bc.dim2 = 2 then bc.stackLen / 2 else 0) 0 ∧
    (bs.flatMap vkCad3dSecAdjsForBase).length =
      2 * (vkCad3dBuildSecSheetsAux cells bs s0).length := by
  have hFoldAdd : ∀ (ls : List AtotalBaseCell2DModel) (init : Nat),
      ls.foldl (fun a bc => a + if bc.dim2 = 2 then bc.stackLen / 2 else 0) init =
        init + ls.foldl (fun a bc => a + if bc.dim2 = 2 then bc.stackLen / 2 else 0) 0 := by
    intro ls; induction ls with
    | nil => intro init; simp
    | cons x r ih =>
        intro init; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + _), ih (if x.dim2 = 2 then x.stackLen / 2 else 0), Nat.add_assoc]
  induction bs generalizing s0 with
  | nil => simp [vkCad3dBuildSecSheetsAux]
  | cons bc rest ih =>
      have hR := ih (s0 + (vkCad3dSecSheetsForBase cells bc s0).length)
      simp only [vkCad3dBuildSecSheetsAux, List.length_append, List.flatMap_cons,
        List.foldl_cons, Nat.zero_add]
      rw [hFoldAdd rest, hR.1, hR.2]
      have hSh : (vkCad3dSecSheetsForBase cells bc s0).length =
          if bc.dim2 = 2 then bc.stackLen / 2 else 0 := by
        unfold vkCad3dSecSheetsForBase; split <;> simp
      have hAd : (vkCad3dSecAdjsForBase bc).length =
          2 * (vkCad3dSecSheetsForBase cells bc s0).length := by
        unfold vkCad3dSecAdjsForBase vkCad3dSecSheetsForBase
        split
        · rw [ar_flatMap_pair_len _ (fun _ => rfl), List.length_map, List.length_range]
        · simp
      by_cases hD2 : bc.dim2 = 2
      · simp only [hD2, ↓reduceIte] at hSh hAd ⊢; omega
      · simp only [hD2, ↓reduceIte] at hSh hAd ⊢; omega

private theorem ar_adjSheetHdr_loads {p aP sP eaP esP : BitVec 64}
    {aC nA sC nS nEa nEs p0 p1 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dAdjSheetOutHdrAt p aP sP eaP esP aC nA sC nS nEa nEs p0 p1 ⋆ R) m) :
    aC < 2 ^ 64 ∧ sC < 2 ^ 64 ∧ nEa < 2 ^ 64 ∧ nEs < 2 ^ 64 ∧
    loadVal m i64 p = some aP ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 aC) ∧
    loadVal m i64 (p + 24#64) = some sP ∧ loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 sC) ∧
    loadVal m i64 (p + 48#64) = some eaP ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 nEa) ∧
    loadVal m i64 (p + 64#64) = some esP ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 nEs) := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, _, a3, _, a5, a6, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨a1, a3, a5, a6,
    loadVal_cell64 (fperm% hF : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 56#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 64#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 72#64) _ ⋆ _) m)⟩

private theorem ar_adjSheetHdr_store_counts {p aP sP eaP esP : BitVec 64}
    {aC nA sC nS nEa nEs p0 p1 newNa newNs : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hNa : newNa < 2 ^ 64) (hNs : newNs < 2 ^ 64)
    (hm : (VkCad3dAdjSheetOutHdrAt p aP sP eaP esP aC nA sC nS nEa nEs p0 p1 ⋆ R) m) :
    let m0 := storeMem m i64 (p + 16#64) (BitVec.ofNat 64 newNa)
    let m1 := storeMem m0 i64 (p + 40#64) (BitVec.ofNat 64 newNs)
    storeOk m i64 (p + 16#64) ∧ storeOk m0 i64 (p + 40#64) ∧
    (VkCad3dAdjSheetOutHdrAt p aP sP eaP esP aC newNa sC newNs nEa nEs p0 p1 ⋆ R) m1 := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, _, a3, _, a5, a6, a7, a8, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨st0, hm0⟩ := store_cell64 (BitVec.ofNat 64 newNa)
    (fperm% hF : (cell64 (p + 16#64) _ ⋆ _) m)
  obtain ⟨st1, hm1⟩ := store_cell64 (BitVec.ofNat 64 newNs)
    (fperm% hm0 : (cell64 (p + 40#64) _ ⋆ _) _)
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 p aP ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) sP ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) eaP ⋆
      cell64 (p + 56#64) _ ⋆ cell64 (p + 64#64) esP ⋆ cell64 (p + 72#64) _ ⋆
      cell64 (p + 80#64) _ ⋆ cell64 (p + 88#64) _) ⋆ R) _)
  exact ⟨st0, st1, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨a1, hNa, a3, hNs, a5, a6, a7, a8, hCa⟩, hRb⟩⟩

private theorem ar_regOutHdr_loads {p bfP twP : BitVec 64}
    {bC nB tC nT nK pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dRegOutHdrAt p bfP twP bC nB tC nT nK pad ⋆ R) m) :
    bC < 2 ^ 64 ∧ tC < 2 ^ 64 ∧
    loadVal m i64 p = some bfP ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 bC) ∧
    loadVal m i64 (p + 24#64) = some twP ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 tC) := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, _, a3, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨a1, a3,
    loadVal_cell64 (fperm% hF : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m)⟩

private theorem ar_regOutHdr_store_bnd {p bfP twP : BitVec 64}
    {bC nB tC nT nK pad newNb newNk : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hNb : newNb < 2 ^ 64) (hNk : newNk < 2 ^ 64)
    (hm : (VkCad3dRegOutHdrAt p bfP twP bC nB tC nT nK pad ⋆ R) m) :
    let m0 := storeMem m i64 (p + 16#64) (BitVec.ofNat 64 newNb)
    let m1 := storeMem m0 i64 (p + 48#64) (BitVec.ofNat 64 newNk)
    storeOk m i64 (p + 16#64) ∧ storeOk m0 i64 (p + 48#64) ∧
    (VkCad3dRegOutHdrAt p bfP twP bC newNb tC nT newNk pad ⋆ R) m1 := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, _, a3, a4, _, a6, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨st0, hm0⟩ := store_cell64 (BitVec.ofNat 64 newNb)
    (fperm% hF : (cell64 (p + 16#64) _ ⋆ _) m)
  obtain ⟨st1, hm1⟩ := store_cell64 (BitVec.ofNat 64 newNk)
    (fperm% hm0 : (cell64 (p + 48#64) _ ⋆ _) _)
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 p bfP ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) twP ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆
      cell64 (p + 56#64) _) ⋆ R) _)
  exact ⟨st0, st1, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨a1, hNb, a3, a4, hNk, a6, hCa⟩, hRb⟩⟩

private theorem ar_open3d_iff (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) {c : Nat} (hc : c < cells.length) :
    atotalIsOpen3DCell base cells c ↔
      ∃ hb : (cells[c]'hc).baseId < base.length,
        (base[(cells[c]'hc).baseId]'hb).dim2 = 2 ∧ (cells[c]'hc).isSection = 0 :=
  ⟨fun ⟨_, hb, hd, hs⟩ => ⟨hb, hd, hs⟩, fun ⟨hb, hd, hs⟩ => ⟨hc, hb, hd, hs⟩⟩

private theorem ar_flag_ok_iff (fl : BitVec 32) :
    ((fl &&& 1#32) ≠ 0#32 ∧ (BitVec.setWidth 64 fl).toNat ≤ 7) ↔
      ((fl &&& 1#32) = 1#32 ∧ fl.toNat ≤ 7) := by
  have hZ : (BitVec.setWidth 64 fl).toNat = fl.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans fl.isLt (by decide))]
  have hAnd : (fl &&& 1#32).toNat = fl.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [hZ]; constructor
  · intro ⟨hne, hle⟩
    refine ⟨BitVec.eq_of_toNat_eq ?_, hle⟩
    have h0 : (fl &&& 1#32).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    rw [hAnd] at h0 ⊢; show fl.toNat % 2 = 1; omega
  · intro ⟨heq, hle⟩; exact ⟨by rw [heq]; decide, hle⟩

/-! ## 2. Function `12a`: `vkCad3d_validate_adjs_sheets_wp` -/

private theorem ar_sl_and1_eq {sl : Nat} (hsl32 : sl < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 sl) &&& 1#64) = BitVec.ofNat 64 (sl % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, vkCad3d_bv32_zext64_toNat sl hsl32,
    show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm

private theorem ar_sub_nc_eq {cur ncBv : BitVec 64} {nc : Nat}
    (hNc : ncBv.toNat = nc) (hLe : cur.toNat ≤ nc) (_hNc64 : nc < 2 ^ 64) :
    (2 ^ 64 - cur.toNat + ncBv.toNat) % 2 ^ 64 = nc - cur.toNat := by
  have h1 : 2 ^ 64 - cur.toNat + ncBv.toNat = 2 ^ 64 + (nc - cur.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem ar_sec_step_len (cells : List AtotalCadCell3Model)
    (base : List AtotalBaseCell2DModel) {b : Nat} (hbLt : b < base.length) :
    (vkCad3dBuildSecSheetsAux cells (base.take (b + 1)) 0).length =
      (vkCad3dBuildSecSheetsAux cells (base.take b) 0).length +
      (if (base[b]'hbLt).dim2 = 2 then (base[b]'hbLt).stackLen / 2 else 0) := by
  rw [List.take_succ_eq_append_getElem hbLt, ar_secSheetsAux_append, List.length_append]
  dsimp only [vkCad3dBuildSecSheetsAux]; rw [List.append_nil]; unfold vkCad3dSecSheetsForBase
  by_cases h2 : (base[b]'hbLt).dim2 = 2 <;>
    simp only [h2, ↓reduceIte, List.length_map, List.length_range, List.length_nil]

private theorem ar_tot_cap_eqs {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {exAdjs : List AtotalCadAdjModel}
    {exSheets : List AtotalSheetModel} {nSec2 : BitVec 64}
    (hNcMax : cells.length ≤ vkCad3dMaxCells) (hEaMax : exAdjs.length ≤ vkCad3dMaxAdjs)
    (hEsMax : exSheets.length ≤ vkCad3dMaxSheets) (hSecLe : nSec2.toNat ≤ cells.length)
    (hSecEq : nSec2.toNat = (vkCad3dBuildSecSheetsAux cells base 0).length) :
    let res := vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets
    ((2 : BitVec 64).toNat * nSec2.toNat + exAdjs.length) % 2 ^ 64 = res.1.length ∧
    (nSec2.toNat + exSheets.length) % 2 ^ 64 = res.2.length := by
  have hAuto := ar_secSheets_len cells base 0
  have h1L : (vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets).1.length =
      (base.flatMap vkCad3dSecAdjsForBase).length + exAdjs.length := by
    unfold vkCad3dBuildAdjsAndSheets; simp
  have h2L : (vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets).2.length =
      (vkCad3dBuildSecSheetsAux cells base 0).length + exSheets.length := by
    unfold vkCad3dBuildAdjsAndSheets; simp
  unfold vkCad3dMaxCells vkCad3dMaxAdjs vkCad3dMaxSheets at *
  exact ⟨by rw [h1L, hAuto.2, ← hSecEq, show (2 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)],
    by rw [h2L, ← hSecEq, Nat.mod_eq_of_lt (by omega)]⟩

private theorem ar_zext32_mul_off (p : BitVec 64) {n stride : Nat} (h32 : n < 2 ^ 32) :
    p + BitVec.setWidth 64 (BitVec.ofNat 32 n) * BitVec.ofNat 64 stride =
      p + BitVec.ofNat 64 (stride * n) := by
  rw [vkCad3d_bv64_mul_off, vkCad3d_bv32_zext64_toNat n h32]

private theorem ar_loop4_step_le (cells : List AtotalCadCell3Model)
    (base : List AtotalBaseCell2DModel) {b2 : Nat} (hb2Lt : b2 < base.length) :
    let preA := (base.take b2).flatMap vkCad3dSecAdjsForBase
    let preS := vkCad3dBuildSecSheetsAux cells (base.take b2) 0
    let bc := base[b2]'hb2Lt
    (base.take (b2 + 1)).flatMap vkCad3dSecAdjsForBase = preA ++ vkCad3dSecAdjsForBase bc ∧
    vkCad3dBuildSecSheetsAux cells (base.take (b2 + 1)) 0 =
      preS ++ vkCad3dSecSheetsForBase cells bc preS.length ∧
    (preA ++ vkCad3dSecAdjsForBase bc).length ≤ (base.flatMap vkCad3dSecAdjsForBase).length ∧
    (preS ++ vkCad3dSecSheetsForBase cells bc preS.length).length ≤
      (vkCad3dBuildSecSheetsAux cells base 0).length := by
  have hSA : (base.take (b2 + 1)).flatMap vkCad3dSecAdjsForBase =
      (base.take b2).flatMap vkCad3dSecAdjsForBase ++ vkCad3dSecAdjsForBase (base[b2]'hb2Lt) := by
    rw [List.take_succ_eq_append_getElem hb2Lt, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  have hSS : vkCad3dBuildSecSheetsAux cells (base.take (b2 + 1)) 0 =
      vkCad3dBuildSecSheetsAux cells (base.take b2) 0 ++
      vkCad3dSecSheetsForBase cells (base[b2]'hb2Lt)
        (vkCad3dBuildSecSheetsAux cells (base.take b2) 0).length := by
    rw [List.take_succ_eq_append_getElem hb2Lt, ar_secSheetsAux_append]
    dsimp only [vkCad3dBuildSecSheetsAux]; rw [List.append_nil, Nat.zero_add]
  have hDrop := List.take_append_drop (b2 + 1) base
  have hA : base.flatMap vkCad3dSecAdjsForBase =
      (base.take (b2 + 1)).flatMap vkCad3dSecAdjsForBase ++
      (base.drop (b2 + 1)).flatMap vkCad3dSecAdjsForBase := by
    rw [← List.flatMap_append, hDrop]
  have hS : vkCad3dBuildSecSheetsAux cells base 0 =
      vkCad3dBuildSecSheetsAux cells (base.take (b2 + 1)) 0 ++
      vkCad3dBuildSecSheetsAux cells (base.drop (b2 + 1))
        (vkCad3dBuildSecSheetsAux cells (base.take (b2 + 1)) 0).length := by
    rw [← Nat.zero_add (vkCad3dBuildSecSheetsAux cells (base.take (b2 + 1)) 0).length,
      ← ar_secSheetsAux_append, hDrop]
  exact ⟨hSA, hSS, by rw [← hSA, hA]; simp, by rw [← hSS, hS]; simp⟩

private theorem ar_loop4_k_step_inv {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {b2 : Nat} {k naK nsK : BitVec 64}
    (hb2Lt : b2 < base.length) (hkOdd : k.toNat % 2 = 1)
    (hkLt : k.toNat < (base[b2]'hb2Lt).stackLen)
    (hSlOdd : (base[b2]'hb2Lt).stackLen % 2 = 1) (hNcMax : cells.length ≤ vkCad3dMaxCells)
    (hFit : (base[b2]'hb2Lt).stackFirst + (base[b2]'hb2Lt).stackLen ≤ cells.length) :
    let preA := (base.take b2).flatMap vkCad3dSecAdjsForBase
    let preS := vkCad3dBuildSecSheetsAux cells (base.take b2) 0
    let bc := base[b2]'hb2Lt; let idx := k.toNat / 2; let cid := bc.stackFirst + 2 * idx + 1
    let mkA (i : Nat) : List AtotalCadAdjModel :=
      let c := bc.stackFirst + 2 * i + 1
      [{ lowCell := c, openCell := c - 1, adjKind := 0,
         flags := atotalFlagActive, pad0 := 0, pad1 := 0 },
       { lowCell := c, openCell := c + 1, adjKind := 1,
         flags := atotalFlagActive, pad0 := 0, pad1 := 0 }]
    let mkS (i : Nat) : AtotalSheetModel :=
      let c := bc.stackFirst + 2 * i + 1
      { sheetId := preS.length + i, cellId := c, surfId := (cells.getD c default).surfId,
        cellBelow := c - 1, cellAbove := c + 1, uvLoopId := preS.length + i + 1,
        flags := atotalFlagActive, pad := 0 }
    let a0 : AtotalCadAdjModel :=
      { lowCell := cid, openCell := cid - 1, adjKind := 0,
        flags := atotalFlagActive, pad0 := 0, pad1 := 0 }
    let a1 : AtotalCadAdjModel :=
      { lowCell := cid, openCell := cid + 1, adjKind := 1,
        flags := atotalFlagActive, pad0 := 0, pad1 := 0 }
    (k + 2).toNat = k.toNat + 2 ∧ (k + 2).toNat % 2 = 1 ∧ (k + 2).toNat ≤ bc.stackLen ∧
    (k + 2).toNat / 2 = idx + 1 ∧
    preA ++ (List.range (idx + 1)).flatMap mkA =
      (preA ++ (List.range idx).flatMap mkA ++ [a0]) ++ [a1] ∧
    preS ++ (List.range (idx + 1)).map mkS = (preS ++ (List.range idx).map mkS) ++ [mkS idx] := by
  have hk2 : (k + 2).toNat = k.toNat + 2 := by
    rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by unfold vkCad3dMaxCells at hNcMax; omega)]
  have _ := (naK, nsK)
  refine ⟨hk2, by omega, by omega, by omega,
    by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
         List.append_nil]; simp,
    by rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]⟩

private theorem ar_loop4_finish_eq {cells : List AtotalCadCell3Model} {bc : AtotalBaseCell2DModel}
    {preSL : Nat} (hd2Eq : bc.dim2 = 2) :
    let mkA (i : Nat) : List AtotalCadAdjModel :=
      let c := bc.stackFirst + 2 * i + 1
      [{ lowCell := c, openCell := c - 1, adjKind := 0,
         flags := atotalFlagActive, pad0 := 0, pad1 := 0 },
       { lowCell := c, openCell := c + 1, adjKind := 1,
         flags := atotalFlagActive, pad0 := 0, pad1 := 0 }]
    let mkS (i : Nat) : AtotalSheetModel :=
      let c := bc.stackFirst + 2 * i + 1
      { sheetId := preSL + i, cellId := c, surfId := (cells.getD c default).surfId,
        cellBelow := c - 1, cellAbove := c + 1, uvLoopId := preSL + i + 1,
        flags := atotalFlagActive, pad := 0 }
    vkCad3dSecAdjsForBase bc = (List.range (bc.stackLen / 2)).flatMap mkA ∧
    vkCad3dSecSheetsForBase cells bc preSL = (List.range (bc.stackLen / 2)).map mkS :=
  ⟨by unfold vkCad3dSecAdjsForBase; simp only [hd2Eq, ↓reduceIte],
   by unfold vkCad3dSecSheetsForBase; simp only [hd2Eq, ↓reduceIte]⟩

private theorem ar_loop4_cid_bvs {sf nc : Nat} {k : BitVec 64}
    (hsf32 : sf < 2 ^ 32) (hkOdd : k.toNat % 2 = 1) (hFit : sf + k.toNat < nc)
    (hNcMax : nc ≤ vkCad3dMaxCells) :
    let cid := sf + 2 * (k.toNat / 2) + 1
    (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k).toNat = cid ∧
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) = BitVec.ofNat 32 cid ∧
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k - 1) =
      BitVec.ofNat 32 (cid - 1) ∧
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k + 1) =
      BitVec.ofNat 32 (cid + 1) ∧
    (k + 2).toNat = k.toNat + 2 := by
  have hsfZ := vkCad3d_bv32_zext64_toNat sf hsf32
  unfold vkCad3dMaxCells at hNcMax
  have hCidN : (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k).toNat =
      sf + 2 * (k.toNat / 2) + 1 := by
    rw [BitVec.toNat_add, hsfZ, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hCidN,
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hCidN, BitVec.toNat_ofNat]),
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [show (1 : BitVec 64).toNat = 1 from rfl, hCidN]; omega)),
        hCidN, show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat]),
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, hCidN,
        show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat]; omega),
    by rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
         Nat.mod_eq_of_lt (by omega)]⟩

private theorem ar_val_entry_bounds {nbBv ncBv : BitVec 64} {nb nc aC sC nEa nEs : Nat}
    (hNb : nbBv.toNat = nb) (hNc : ncBv.toNat = nc)
    (haC64 : aC < 2 ^ 64) (hsC64 : sC < 2 ^ 64) (hEa64 : nEa < 2 ^ 64) (hEs64 : nEs < 2 ^ 64)
    (hNbNe0 : nbBv ≠ 0#64) (hNbM : ¬ (4096 : BitVec 64).toNat < nbBv.toNat)
    (hNcNe0 : ncBv ≠ 0#64) (hNcM : ¬ (16384 : BitVec 64).toNat < ncBv.toNat)
    (haCM : ¬ (16384 : BitVec 64).toNat < aC % 2 ^ 64)
    (hsCM : ¬ (16384 : BitVec 64).toNat < sC % 2 ^ 64)
    (hEaM : ¬ (16384 : BitVec 64).toNat < nEa % 2 ^ 64)
    (hEsM : ¬ (16384 : BitVec 64).toNat < nEs % 2 ^ 64) :
    1 ≤ nb ∧ nb ≤ vkCad3dMaxBase ∧ 1 ≤ nc ∧ nc ≤ vkCad3dMaxCells ∧
    aC ≤ vkCad3dMaxAdjs ∧ sC ≤ vkCad3dMaxSheets ∧
    nEa ≤ vkCad3dMaxAdjs ∧ nEs ≤ vkCad3dMaxSheets := by
  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
  rw [h4k] at hNbM; rw [h16k] at hNcM haCM hsCM hEaM hEsM
  rw [Nat.mod_eq_of_lt haC64] at haCM; rw [Nat.mod_eq_of_lt hsC64] at hsCM
  rw [Nat.mod_eq_of_lt hEa64] at hEaM; rw [Nat.mod_eq_of_lt hEs64] at hEsM
  unfold vkCad3dMaxBase vkCad3dMaxCells vkCad3dMaxAdjs vkCad3dMaxSheets
  exact ⟨Nat.pos_of_ne_zero fun h0 => hNbNe0 (BitVec.eq_of_toNat_eq (by rw [hNb, h0]; rfl)),
    by omega,
    Nat.pos_of_ne_zero fun h0 => hNcNe0 (BitVec.eq_of_toNat_eq (by rw [hNc, h0]; rfl)),
    by omega, by omega, by omega, by omega, by omega⟩

private theorem ar_val_loop1_ok {base : List AtotalBaseCell2DModel} {nc : Nat}
    {cur ncBv b : BitVec 64} (hbLt : b.toNat < base.length) (hNc : ncBv.toNat = nc)
    (hNcMax : nc ≤ vkCad3dMaxCells) (hCurEq : cur.toNat = atotalStackPrefixSum base b.toNat)
    (hCurLe : cur.toNat ≤ nc)
    (hbid32 : (base[b.toNat]'hbLt).baseId < 2 ^ 32)
    (hd232 : (base[b.toNat]'hbLt).dim2 < 2 ^ 32)
    (hsf32 : (base[b.toNat]'hbLt).stackFirst < 2 ^ 32)
    (hsl32 : (base[b.toNat]'hbLt).stackLen < 2 ^ 32)
    (hbidEq : BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).baseId) = b)
    (hd2Le : ¬ (2 : BitVec 64).toNat < (base[b.toNat]'hbLt).dim2 % 2 ^ 32 % 2 ^ 64)
    (hsfEq : BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) = cur)
    (hslNe0 : BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackLen) ≠ 0#64)
    (hslOdd0 : (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackLen) &&& 1) ≠ 0#64)
    (hslFit0 : ¬ (2 ^ 64 - cur.toNat + ncBv.toNat) % 2 ^ 64 <
      (base[b.toNat]'hbLt).stackLen % 2 ^ 32 % 2 ^ 64) :
    let bc := base[b.toNat]'hbLt
    bc.baseId = b.toNat ∧ bc.dim2 ≤ 2 ∧ bc.stackFirst = atotalStackPrefixSum base b.toNat ∧
    1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧ cur.toNat + bc.stackLen ≤ nc := by
  have hbidZ := vkCad3d_bv32_zext64_toNat (base[b.toNat]'hbLt).baseId hbid32
  have hsfZ := vkCad3d_bv32_zext64_toNat (base[b.toNat]'hbLt).stackFirst hsf32
  have hslZ := vkCad3d_bv32_zext64_toNat (base[b.toNat]'hbLt).stackLen hsl32
  have hd2M := ar_mod32_64 hd232; have hslM := ar_mod32_64 hsl32
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h0N : (0 : BitVec 64).toNat = 0 := rfl
  rw [hd2M, h2N] at hd2Le
  rw [show (1 : BitVec 64) = 1#64 from rfl, ar_sl_and1_eq hsl32] at hslOdd0
  rw [hslM, ar_sub_nc_eq hNc hCurLe (by unfold vkCad3dMaxCells at hNcMax; omega)] at hslFit0
  have hslNe : (base[b.toNat]'hbLt).stackLen ≠ 0 :=
    fun h0 => hslNe0 (BitVec.eq_of_toNat_eq (by rw [hslZ, h0]; rfl))
  have hOddNe : (base[b.toNat]'hbLt).stackLen % 2 ≠ 0 := fun h0 => hslOdd0 (by rw [h0])
  exact ⟨by have := congrArg BitVec.toNat hbidEq; rwa [hbidZ] at this, by omega,
    by have := congrArg BitVec.toNat hsfEq; rwa [hsfZ, hCurEq] at this,
    by omega, by omega, by omega⟩

/-- 12a. Internal `brep_vkcad3d_validate_adjs_sheets`: read-only partition/extra/cap validator. -/
public theorem vkCad3d_validate_adjs_sheets_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dValidateAdjsSheetsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_validate_adjs_sheets.body xs m Q X := by
  dsimp only [brep_vkcad3d_validate_adjs_sheets, vkCad3dValidateAdjsSheetsSpec]
  rintro ⟨basePtr, nbBv, c3Ptr, ncBv, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hBaNe, hC3Ne, hOutNe, base, cells, exAdjs, exSheets, aPtr, sPtr, eaPtr, esPtr,
      aCap, initNa, sCap, initNs, p0, p1, R, hNb, hNc, haCap58, hsCap58,
      hEaNe, hEsNe, hAPNe, hSPNe, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_validate_adjs_sheets_body
    rcases hNull with rfl | rfl | rfl <;> (c0_hfast_nogrp <;> first | exact hQ0 | simp_all)
  · dsimp only at hBaNe hC3Ne hOutNe hNb hNc hMem hRo hQ
    let res := vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets
    let ok := VkCad3dBasePartitionOk base cells.length ∧
      VkCad3dExtraAdjsValid base cells exAdjs ∧
      (∀ (a : Nat) (ha : a < exAdjs.length),
        (cells.getD (exAdjs[a]'ha).lowCell default).baseId < base.length) ∧
      VkCad3dExtraSheetsValid cells.length exSheets ∧
      aCap ≤ vkCad3dMaxAdjs ∧ sCap ≤ vkCad3dMaxSheets ∧ res.1.length ≤ aCap ∧ res.2.length ≤ sCap
    have hHold : VkCad3dHold (∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF5 : VkCad3dHold (¬ ok → Q (5#64, ()) m) :=
      ⟨fun hN => hHold.val 5#64 (Or.inr (Or.inl rfl))
        (vkCad3d_fail_iff (k := 5) (by decide) (by decide) hN)⟩
    have hF6 : VkCad3dHold (¬ ok → Q (6#64, ()) m) :=
      ⟨fun hN => hHold.val 6#64 (Or.inr (Or.inr rfl))
        (vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)⟩
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp hMem
    have hMemEq : (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
        exAdjs.length exSheets.length p0 p1 ⋆ Eq mR) m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1
    have hRoR := hRo mR emp (by fperm hRm)
    have hMfr : (Eq mR ⋆
        VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
          exAdjs.length exSheets.length p0 p1) m := by fperm hMemEq
    obtain ⟨haC64, hsC64, hEa64, hEs64, laP, laC, lsP, lsC, leaP, lnEa, lesP, lnEs⟩ :=
      ar_adjSheetHdr_loads
        (fperm% hMemEq : (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
    have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
    unfold Func.wp brep_vkcad3d_validate_adjs_sheets_body
    c0_hfast_nogrp <;> (try exact absurd hc hBaNe) <;> (try exact absurd hc hC3Ne) <;>
      (try exact absurd hc hOutNe)
    · exact hF6.val fun h => by have := h.1.1; rw [← hNb, hc, h0N] at this; omega
    · exact hF6.val fun h => by have := h.1.2.1; unfold vkCad3dMaxBase at this; omega
    · exact hF6.val fun h => by have := h.1.2.2.1; rw [← hNc, hc, h0N] at this; omega
    · exact hF6.val fun h => by have := h.1.2.2.2.1; unfold vkCad3dMaxCells at this; omega
    apply vkCad3d_wp_load64 laC; c0_hfast_nogrp
    · exact hF6.val fun h => by
        have := h.2.2.2.2.1; unfold vkCad3dMaxAdjs at this; rw [Nat.mod_eq_of_lt haC64] at hc; omega
    apply vkCad3d_wp_load64 lsC; c0_hfast_nogrp
    · exact hF6.val fun h => by
        have := h.2.2.2.2.2.1; unfold vkCad3dMaxSheets at this
        rw [Nat.mod_eq_of_lt hsC64] at hc; omega
    apply vkCad3d_wp_load64 lnEa; c0_hfast_nogrp
    · exact hF6.val fun h => by
        have := h.2.1.1; unfold vkCad3dMaxAdjs at this; rw [Nat.mod_eq_of_lt hEa64] at hc; omega
    apply vkCad3d_wp_load64 lnEs; c0_hfast_nogrp
    · exact hF6.val fun h => by
        have := h.2.2.2.1.1; unfold vkCad3dMaxSheets at this
        rw [Nat.mod_eq_of_lt hEs64] at hc; omega
    rename_i _ _ _ hNbNe0 hNbM' hNcNe0 hNcM' haCM' hsCM' hEaM'
    obtain ⟨hNbPos, hNbMax, hNcPos, hNcMax, haCMax, hsCMax, hEaMax, hEsMax⟩ :=
      ar_val_entry_bounds hNb hNc haC64 hsC64 hEa64 hEs64
        hNbNe0 hNbM' hNcNe0 hNcM' haCM' hsCM' hEaM' hc
    apply wp_join_group (ts := []) (P := fun () ml => m = ml)
    · rintro _Jea ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      apply wp_join_group (ts := []) (P := fun () ml => m = ml)
      · rintro _Jes ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        -- Loop 1: validate `base[0..n_base-1]` stack partition & count `n_sec2`
        floop_inv
          (inv := fun (cur, nSec2, b, ()) ml => ml = m ∧ b.toNat ≤ base.length ∧
            cur.toNat = atotalStackPrefixSum base b.toNat ∧ cur.toNat ≤ cells.length ∧
            nSec2.toNat = (vkCad3dBuildSecSheetsAux cells (base.take b.toNat) 0).length ∧
            nSec2.toNat ≤ cur.toNat ∧
            ∀ (k : Nat) (hk : k < b.toNat) (hkL : k < base.length),
              let bc := base[k]'hkL
              bc.baseId = k ∧ bc.dim2 ≤ 2 ∧ bc.flags = atotalFlagActive ∧
              bc.stackFirst = atotalStackPrefixSum base k ∧
              1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧ bc.stackFirst + bc.stackLen ≤ cells.length)
          (μ := fun (_, _, b, ()) => base.length - b.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _, by simp [vkCad3dBuildSecSheetsAux],
            Nat.zero_le _, fun _ hk => by simp at hk⟩
        · rename_i ih1 hbLe hCurEq hCurLe hSecEq hSecLe hBprev; c0_hfast_nogrp
          · have hbLt : b.toNat < base.length := by omega
            have hb1 := vkCad3d_bv64_add1_toNat (x := b) (by unfold vkCad3dMaxBase at hNbMax; omega)
            obtain ⟨hbid32, hd232, hsf32, hsl32, _, _, lbid, ld2, lsf, lsl, _, lfl, _⟩ :=
              hRoR.1 b.toNat hbLt
            have hBaddr := vkCad3d_bv64_mul_off basePtr b 32
            rw [← hBaddr] at lbid ld2 lsf lsl lfl
            let bc := base[b.toNat]'hbLt
            have hbidZ := vkCad3d_bv32_zext64_toNat bc.baseId hbid32
            have hd2Z := vkCad3d_bv32_zext64_toNat bc.dim2 hd232
            have hsfZ := vkCad3d_bv32_zext64_toNat bc.stackFirst hsf32
            have hslZ := vkCad3d_bv32_zext64_toNat bc.stackLen hsl32
            have hd2M : bc.dim2 % 2 ^ 32 % 2 ^ 64 = bc.dim2 := by
              rw [Nat.mod_eq_of_lt hd232, Nat.mod_eq_of_lt (Nat.lt_trans hd232 (by decide))]
            have hslM : bc.stackLen % 2 ^ 32 % 2 ^ 64 = bc.stackLen := by
              rw [Nat.mod_eq_of_lt hsl32, Nat.mod_eq_of_lt (Nat.lt_trans hsl32 (by decide))]
            ar_l32 loadVal_frame hMfr lsf; ar_l32 loadVal_frame hMfr lsl
            ar_l32 loadVal_frame hMfr ld2; ar_l32 loadVal_frame hMfr lbid
            · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                rw [hbidZ]; exact (h.1.2.2.2.2.1 b.toNat hbLt).1))
            · have h2N : (2 : BitVec 64).toNat = 2 := rfl
              exact hF6.val fun h => by
                have := (h.1.2.2.2.2.1 b.toNat hbLt).2.1
                dsimp only [bc] at hd2M; rw [hd2M] at hc; omega
            apply vkCad3d_wp_load32 (loadVal_frame hMfr lfl); c0_hfast_nogrp
            · exact hF6.val fun h => hc (h.1.2.2.2.2.1 b.toNat hbLt).2.2.1
            · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                rw [hsfZ, hCurEq]; exact (h.1.2.2.2.2.1 b.toNat hbLt).2.2.2.1))
            · exact hF6.val fun h => by
                have h0 := congrArg BitVec.toNat hc; rw [hslZ, h0N] at h0
                have := (h.1.2.2.2.2.1 b.toNat hbLt).2.2.2.2.1; dsimp only [bc] at h0; omega
            · exact hF6.val fun h => by
                rw [show (1 : BitVec 64) = 1#64 from rfl, ar_sl_and1_eq hsl32] at hc
                have h0 := congrArg BitVec.toNat hc
                rw [vkCad3d_bv64_ofNat_toNat (by omega), h0N] at h0
                have := (h.1.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1; omega
            · exact hF6.val fun h => by
                have := (h.1.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2
                have hsfEq := (h.1.2.2.2.2.1 b.toNat hbLt).2.2.2.1
                dsimp only [bc] at hslM
                rw [hslM, ar_sub_nc_eq hNc hCurLe
                  (by unfold vkCad3dMaxCells at hNcMax; omega)] at hc
                omega
            rename_i hbidEq hd2Le hflEq hsfEq hslNe0 hslOdd0
            have h2N : (2 : BitVec 64).toNat = 2 := rfl
            obtain ⟨hbidOk, hd2Ok, hsfOk, hslPos, hslOdd, hslFit⟩ :=
              ar_val_loop1_ok hbLt hNc hNcMax hCurEq hCurLe hbid32 hd232 hsf32 hsl32
                hbidEq hd2Le hsfEq hslNe0 hslOdd0 hc
            have hSecStep := ar_sec_step_len cells base hbLt; rw [← hSecEq] at hSecStep
            apply wp_join_group (ts := [i64]) (P := fun (nsN, ()) ml' => m = ml' ∧
              nsN.toNat = nSec2.toNat + (if bc.dim2 = 2 then bc.stackLen / 2 else 0))
            · rintro _Jns ⟨nsN, ⟨⟩⟩ _ ⟨rfl, hNsN⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
              have hCurAdd : (cur + BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen)).toNat =
                  cur.toNat + bc.stackLen := by
                rw [BitVec.toNat_add, hslZ,
                  Nat.mod_eq_of_lt (by unfold vkCad3dMaxCells at hNcMax; omega)]
              have hNsN' : nsN.toNat ≤ cur.toNat + bc.stackLen := by
                rw [hNsN]; dsimp only [bc]; split <;> omega
              apply ih1 _ _ (by dsimp only; omega); dsimp only
              refine ⟨rfl, by omega,
                by rw [hb1, ar_prefix_sum_step base b.toNat hbLt, ← hCurEq]; exact hCurAdd,
                by rw [hCurAdd]; exact hslFit, by rw [hb1, hSecStep]; exact hNsN,
                by rw [hCurAdd]; exact hNsN', fun k hk hkL => ?_⟩
              by_cases hkb : k = b.toNat
              · subst hkb; exact ⟨hbidOk, hd2Ok, hflEq, hsfOk, hslPos, hslOdd,
                  by rw [hsfOk, ← hCurEq]; exact hslFit⟩
              · exact hBprev k (by omega) hkL
            · intro _Jns hJns; c0_hfast_nogrp
              · have hd2Eq : bc.dim2 = 2 := by
                  have := congrArg BitVec.toNat hc; rw [hd2Z, h2N] at this; exact this
                have hShr :
                    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen) >>> (1 : Nat)).toNat =
                      bc.stackLen / 2 := by
                  rw [BitVec.toNat_ushiftRight, hslZ, Nat.shiftRight_eq_div_pow]
                apply hJns; refine ⟨rfl, ?_⟩
                simp only [hd2Eq, ↓reduceIte]
                rw [BitVec.toNat_add, hShr, Nat.mod_eq_of_lt
                  (by unfold vkCad3dMaxCells at hNcMax; dsimp only [bc] at *; omega)]
              · have hd2Ne : bc.dim2 ≠ 2 :=
                  fun h2 => hc (BitVec.eq_of_toNat_eq (by rw [hd2Z, h2, h2N]))
                apply hJns; refine ⟨rfl, ?_⟩; simp only [hd2Ne, ↓reduceIte, Nat.add_zero]
          · rename_i hBdone
            have hbEq : b.toNat = base.length := by omega
            exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
              rw [hCurEq, hbEq, hNc]; exact h.1.2.2.2.2.2))
          · -- End of Loop 1: `cur = n_cells`
            rename_i hBdone
            have hbEq : b.toNat = base.length := by omega
            have hTk : base.take b.toNat = base := List.take_of_length_le (by omega)
            rw [hTk] at hSecEq
            have hCurTot : atotalStackPrefixSum base base.length = cells.length := by
              have := congrArg BitVec.toNat hc; rw [hCurEq, hbEq, hNc] at this; exact this
            have hPartOk : VkCad3dBasePartitionOk base cells.length :=
              ⟨hNbPos, hNbMax, hNcPos, hNcMax, fun k hk => hBprev k (by omega) hk, hCurTot⟩
            have hAutoLen := ar_secSheets_len cells base 0
            have hSecLeC : nSec2.toNat ≤ cells.length := by omega
            clear ih1 hbLe hCurEq hCurLe hSecLe hBprev hBdone hbEq hTk hCurTot hc
            -- Loop 2: validate `extra_adjs`
            floop_inv
              (inv := fun (ea, ()) ml => ml = m ∧ ea.toNat ≤ exAdjs.length ∧
                ∀ (k : Nat) (hk : k < ea.toNat) (hkL : k < exAdjs.length),
                  let ad := exAdjs[k]'hkL
                  ad.lowCell < cells.length ∧ ad.openCell < cells.length ∧ ad.adjKind ≤ 5 ∧
                  ad.flags = atotalFlagActive ∧ atotalIsOpen3DCell base cells ad.openCell ∧
                  ¬ atotalIsOpen3DCell base cells ad.lowCell ∧
                  (cells.getD ad.lowCell default).baseId < base.length)
              (μ := fun (ea, ()) => exAdjs.length - ea.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
            · rename_i ih2 heaLe hEaPrev; c0_hfast_nogrp
              apply vkCad3d_wp_load64 lnEa; c0_hfast_nogrp
              · have heaLt : ea.toNat < exAdjs.length := by
                  have : exAdjs.length % 2 ^ 64 = exAdjs.length := Nat.mod_eq_of_lt hEa64; omega
                have hea1 := vkCad3d_bv64_add1_toNat (x := ea)
                  (by unfold vkCad3dMaxAdjs at hEaMax; omega)
                obtain ⟨hlc32, hoc32, hak32, _, _, llc, loc, lak, lfl, _, _⟩ :=
                  hRoR.2.2.1 ea.toNat heaLt
                have hEaddr := vkCad3d_bv64_mul_off eaPtr ea 32
                rw [← hEaddr] at llc loc lak lfl
                let ad := exAdjs[ea.toNat]'heaLt
                have hlcZ := vkCad3d_bv32_zext64_toNat ad.lowCell hlc32
                have hocZ := vkCad3d_bv32_zext64_toNat ad.openCell hoc32
                have hakZ := vkCad3d_bv32_zext64_toNat ad.adjKind hak32
                have hlcM : ad.lowCell % 2 ^ 32 % 2 ^ 64 = ad.lowCell := ar_mod32_64 hlc32
                have hocM : ad.openCell % 2 ^ 32 % 2 ^ 64 = ad.openCell := ar_mod32_64 hoc32
                have hakM : ad.adjKind % 2 ^ 32 % 2 ^ 64 = ad.adjKind := ar_mod32_64 hak32
                ar_l64 leaP; ar_l32 loadVal_frame hMfr llc; ar_l64 leaP
                ar_l32 loadVal_frame hMfr loc; ar_l64 leaP; ar_l32 loadVal_frame hMfr lak
                · exact hF6.val fun h => by
                    have := (h.2.1.2 ea.toNat heaLt).1
                    dsimp only [ad] at hlcM; rw [hlcM] at hc; omega
                · exact hF6.val fun h => by
                    have := (h.2.1.2 ea.toNat heaLt).2.1
                    dsimp only [ad] at hocM; rw [hocM] at hc; omega
                · have h5N : (5 : BitVec 64).toNat = 5 := rfl
                  exact hF6.val fun h => by
                    have := (h.2.1.2 ea.toNat heaLt).2.2.1
                    dsimp only [ad] at hakM; rw [hakM] at hc; omega
                ar_l64 leaP; ar_l32 loadVal_frame hMfr lfl
                · exact hF6.val fun h => hc (h.2.1.2 ea.toNat heaLt).2.2.2.1
                rename_i hlcLt0 hocLt0 hakLe0
                have hflEq : ad.flags = atotalFlagActive := hc
                have h5N : (5 : BitVec 64).toNat = 5 := rfl
                have hlcLt : ad.lowCell < cells.length := by
                  dsimp only [ad] at hlcM ⊢; rw [hlcM] at hlcLt0; omega
                have hocLt : ad.openCell < cells.length := by
                  dsimp only [ad] at hocM ⊢; rw [hocM] at hocLt0; omega
                have hakLe : ad.adjKind ≤ 5 := by
                  dsimp only [ad] at hakM ⊢; rw [hakM] at hakLe0; omega
                obtain ⟨hRgL, _, lLbid, _, lLsec, _, _, _, _, _, _, _, _, _, _⟩ :=
                  hRoR.2.1 ad.lowCell hlcLt
                obtain ⟨hRgO, _, lObid, _, lOsec, _, _, _, _, _, _, _, _, _, _⟩ :=
                  hRoR.2.1 ad.openCell hocLt
                rw [← ar_zext32_mul_off c3Ptr (stride := 64) hlc32] at lLbid lLsec
                rw [← ar_zext32_mul_off c3Ptr (stride := 64) hoc32] at lObid lOsec
                have hLsecZ := vkCad3d_bv32_zext64_toNat (cells[ad.lowCell]'hlcLt).isSection
                  hRgL.2.2.2.1
                have hOsecZ := vkCad3d_bv32_zext64_toNat (cells[ad.openCell]'hocLt).isSection
                  hRgO.2.2.2.1
                have hLbidM := ar_mod32_64 hRgL.2.1; have hObidM := ar_mod32_64 hRgO.2.1
                apply vkCad3d_wp_load32 (loadVal_frame hMfr lLbid); c0_hfast_nogrp
                apply vkCad3d_wp_load32 (loadVal_frame hMfr lObid); c0_hfast_nogrp
                · exact hF6.val fun h => by
                    have hLb := h.2.2.1 ea.toNat heaLt
                    rw [ar_getD_eq hlcLt] at hLb; rw [hLbidM] at hc; omega
                · exact hF6.val fun h => by
                    obtain ⟨hOb, _, _⟩ := (ar_open3d_iff base cells hocLt).mp
                      (h.2.1.2 ea.toNat heaLt).2.2.2.2.1
                    rw [hObidM] at hc; omega
                rename_i hLbLt0
                have hLbLt : (cells[ad.lowCell]'hlcLt).baseId < base.length := by
                  rw [hLbidM] at hLbLt0; omega
                have hObLt : (cells[ad.openCell]'hocLt).baseId < base.length := by
                  rw [hObidM] at hc; omega
                obtain ⟨_, hObd2, _, _, _, _, _, lObd2, _, _, _, _, _⟩ :=
                  hRoR.1 (cells[ad.openCell]'hocLt).baseId hObLt
                obtain ⟨_, hLbd2, _, _, _, _, _, lLbd2, _, _, _, _, _⟩ :=
                  hRoR.1 (cells[ad.lowCell]'hlcLt).baseId hLbLt
                rw [← ar_zext32_mul_off basePtr (stride := 32) hRgO.2.1] at lObd2
                rw [← ar_zext32_mul_off basePtr (stride := 32) hRgL.2.1] at lLbd2
                have hObd2Z := vkCad3d_bv32_zext64_toNat _ hObd2
                have hLbd2Z := vkCad3d_bv32_zext64_toNat _ hLbd2
                have h2N : (2 : BitVec 64).toNat = 2 := rfl
                apply vkCad3d_wp_load32 (loadVal_frame hMfr lObd2); c0_hfast_nogrp
                · exact hF6.val fun h => by
                    obtain ⟨_, hd2, _⟩ := (ar_open3d_iff base cells hocLt).mp
                      (h.2.1.2 ea.toNat heaLt).2.2.2.2.1
                    exact hc (BitVec.eq_of_toNat_eq (by rw [hObd2Z, hd2, h2N]))
                apply vkCad3d_wp_load32 (loadVal_frame hMfr lOsec); c0_hfast_nogrp
                · exact hF6.val fun h => by
                    obtain ⟨_, _, hs0⟩ := (ar_open3d_iff base cells hocLt).mp
                      (h.2.1.2 ea.toNat heaLt).2.2.2.2.1
                    exact hc (BitVec.eq_of_toNat_eq (by rw [hOsecZ, hs0, h0N]))
                rename_i hObd2Eq
                have hOpenOk : atotalIsOpen3DCell base cells ad.openCell :=
                  (ar_open3d_iff base cells hocLt).mpr ⟨hObLt,
                    by have := congrArg BitVec.toNat hObd2Eq; rw [hObd2Z, h2N] at this; exact this,
                    by have := congrArg BitVec.toNat hc; rw [hOsecZ, h0N] at this; exact this⟩
                apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                  ¬ atotalIsOpen3DCell base cells ad.lowCell)
                · rintro _Jlo ⟨⟩ _ ⟨rfl, hNotOpen⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply ih2 _ _ (by dsimp only; omega); dsimp only
                  refine ⟨rfl, by omega, fun k hk hkL => ?_⟩
                  by_cases hke : k = ea.toNat
                  · subst hke; exact ⟨hlcLt, hocLt, hakLe, hflEq, hOpenOk, hNotOpen,
                      by rw [ar_getD_eq hlcLt]; exact hLbLt⟩
                  · exact hEaPrev k (by omega) hkL
                · intro _Jlo hJlo; c0_hfast_nogrp
                  apply vkCad3d_wp_load32 (loadVal_frame hMfr lLbd2); c0_hfast_nogrp
                  · have hLd2 : (base[(cells[ad.lowCell]'hlcLt).baseId]'hLbLt).dim2 = 2 := by
                      have := congrArg BitVec.toNat hc; rw [hLbd2Z, h2N] at this; exact this
                    apply vkCad3d_wp_load32 (loadVal_frame hMfr lLsec); c0_hfast_nogrp
                    · have hLs0 : (cells[ad.lowCell]'hlcLt).isSection = 0 := by
                        have := congrArg BitVec.toNat hc; rw [hLsecZ, h0N] at this; exact this
                      exact hF6.val fun h =>
                        (h.2.1.2 ea.toNat heaLt).2.2.2.2.2
                          ((ar_open3d_iff base cells hlcLt).mpr ⟨hLbLt, hLd2, hLs0⟩)
                    · apply hJlo; refine ⟨rfl, fun hOp => ?_⟩
                      obtain ⟨_, _, hs0⟩ := (ar_open3d_iff base cells hlcLt).mp hOp
                      exact hc (BitVec.eq_of_toNat_eq (by rw [hLsecZ, hs0, h0N]))
                  · apply hJlo; refine ⟨rfl, fun hOp => ?_⟩
                    obtain ⟨_, hd2, _⟩ := (ar_open3d_iff base cells hlcLt).mp hOp
                    exact hc (BitVec.eq_of_toNat_eq (by rw [hLbd2Z, hd2, h2N]))
              · -- End of Loop 2: all `extra_adjs` valid; enter Loop 3 (`extra_sheets`)
                have heaEq : ea.toNat = exAdjs.length := by
                  have : exAdjs.length % 2 ^ 64 = exAdjs.length := Nat.mod_eq_of_lt hEa64; omega
                have hEaVal : VkCad3dExtraAdjsValid base cells exAdjs :=
                  ⟨hEaMax, fun k hk =>
                    let h := hEaPrev k (by omega) hk
                    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩
                have hEaLbOk : ∀ (a : Nat) (ha : a < exAdjs.length),
                    (cells.getD (exAdjs[a]'ha).lowCell default).baseId < base.length :=
                  fun k hk => (hEaPrev k (by omega) hk).2.2.2.2.2.2
                clear ih2 heaLe hEaPrev heaEq hc
                floop_inv
                  (inv := fun (es, ()) ml => ml = m ∧ es.toNat ≤ exSheets.length ∧
                    ∀ (k : Nat) (hk : k < es.toNat) (hkL : k < exSheets.length),
                      let sh := exSheets[k]'hkL
                      sh.cellId < cells.length ∧ sh.cellBelow < cells.length ∧
                      sh.cellAbove < cells.length ∧ sh.cellBelow ≠ sh.cellAbove ∧
                      sh.uvLoopId ≠ 0 ∧ (sh.flags &&& 1#32) = 1#32 ∧ sh.flags.toNat ≤ 7)
                  (μ := fun (es, ()) => exSheets.length - es.toNat)
                · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
                · rename_i ih3 hesLe hEsPrev; c0_hfast_nogrp
                  apply vkCad3d_wp_load64 lnEs; c0_hfast_nogrp
                  · have hesLt : es.toNat < exSheets.length := by
                      have : exSheets.length % 2 ^ 64 = exSheets.length := Nat.mod_eq_of_lt hEs64
                      omega
                    have hes1 := vkCad3d_bv64_add1_toNat (x := es)
                      (by unfold vkCad3dMaxSheets at hEsMax; omega)
                    obtain ⟨_, hcid32, _, hcb32, hca32, huv32, _,
                      _, lcid, _, lcb, lca, luv, lfl, _⟩ := hRoR.2.2.2 es.toNat hesLt
                    have hSaddr := vkCad3d_bv64_mul_off esPtr es 32
                    rw [← hSaddr] at lcid lcb lca luv lfl
                    let sh := exSheets[es.toNat]'hesLt
                    have hcidZ := vkCad3d_bv32_zext64_toNat sh.cellId hcid32
                    have hcbZ := vkCad3d_bv32_zext64_toNat sh.cellBelow hcb32
                    have hcaZ := vkCad3d_bv32_zext64_toNat sh.cellAbove hca32
                    have hcidM : sh.cellId % 2 ^ 32 % 2 ^ 64 = sh.cellId := ar_mod32_64 hcid32
                    have hcbM : sh.cellBelow % 2 ^ 32 % 2 ^ 64 = sh.cellBelow := ar_mod32_64 hcb32
                    have hcaM : sh.cellAbove % 2 ^ 32 % 2 ^ 64 = sh.cellAbove := ar_mod32_64 hca32
                    ar_l64 lesP; ar_l32 loadVal_frame hMfr lcid; ar_l64 lesP
                    ar_l32 loadVal_frame hMfr lcb; ar_l64 lesP; ar_l32 loadVal_frame hMfr lca
                    ar_l64 lesP; ar_l32 loadVal_frame hMfr lfl
                    · exact hF6.val fun h => by
                        have := (h.2.2.2.1.2 es.toNat hesLt).1
                        dsimp only [sh] at hcidM; rw [hcidM] at hc; omega
                    · exact hF6.val fun h => by
                        have := (h.2.2.2.1.2 es.toNat hesLt).2.1
                        dsimp only [sh] at hcbM; rw [hcbM] at hc; omega
                    · exact hF6.val fun h => by
                        have := (h.2.2.2.1.2 es.toNat hesLt).2.2.1
                        dsimp only [sh] at hcaM; rw [hcaM] at hc; omega
                    · exact hF6.val fun h => by
                        have := congrArg BitVec.toNat hc; rw [hcbZ, hcaZ] at this
                        exact (h.2.2.2.1.2 es.toNat hesLt).2.2.2.1 this
                    ar_l64 lesP; ar_l32 loadVal_frame hMfr luv
                    · exact hF6.val fun h => by
                        have := congrArg BitVec.toNat hc
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huv32] at this
                        exact (h.2.2.2.1.2 es.toNat hesLt).2.2.2.2.1 this
                    · exact hF6.val fun h =>
                        ((ar_flag_ok_iff sh.flags).mpr (h.2.2.2.1.2 es.toNat hesLt).2.2.2.2.2).1 hc
                    · have h7N : (7 : BitVec 64).toNat = 7 := rfl
                      have hFlZ : sh.flags.toNat % 2 ^ 64 = sh.flags.toNat :=
                        Nat.mod_eq_of_lt (Nat.lt_trans sh.flags.isLt (by decide))
                      exact hF6.val fun h => by
                        have ⟨_, hfl7⟩ := (h.2.2.2.1.2 es.toNat hesLt).2.2.2.2.2
                        dsimp only [sh] at hFlZ; rw [hFlZ] at hc; omega
                    rename_i hcidO hcbO hcaO hneO huvO hfl1O
                    have h7N : (7 : BitVec 64).toNat = 7 := rfl
                    have hFlZ : sh.flags.toNat % 2 ^ 64 = sh.flags.toNat :=
                      Nat.mod_eq_of_lt (Nat.lt_trans sh.flags.isLt (by decide))
                    have hFlOk := (ar_flag_ok_iff sh.flags).mp ⟨hfl1O, by
                      rw [BitVec.toNat_setWidth]; dsimp only [sh] at hFlZ; rw [hFlZ] at hc ⊢; omega⟩
                    apply ih3 _ _ (by dsimp only; omega); dsimp only
                    refine ⟨rfl, by omega, fun k hk hkL => ?_⟩
                    by_cases hke : k = es.toNat
                    · subst hke
                      refine ⟨by dsimp only [sh] at hcidM; rw [hcidM] at hcidO; omega,
                        by dsimp only [sh] at hcbM; rw [hcbM] at hcbO; omega,
                        by dsimp only [sh] at hcaM; rw [hcaM] at hcaO; omega,
                        fun hEq => hneO (BitVec.eq_of_toNat_eq (by rw [hcbZ, hcaZ, hEq])),
                        fun h0 => huvO (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)),
                        hFlOk.1, hFlOk.2⟩
                    · exact hEsPrev k (by omega) hkL
                  · have hesEq : es.toNat = exSheets.length := by
                      have := Nat.mod_eq_of_lt hEs64; omega
                    have hEsVal : VkCad3dExtraSheetsValid cells.length exSheets :=
                      ⟨hEsMax, fun k hk => hEsPrev k (by omega) hk⟩
                    clear ih3 hesLe hEsPrev hesEq hc
                    obtain ⟨h2sEq, hsEq⟩ := ar_tot_cap_eqs hNcMax hEaMax hEsMax hSecLeC hSecEq
                    have hRes1L : res.1.length = 2 * nSec2.toNat + exAdjs.length := by
                      dsimp only [res, vkCad3dBuildAdjsAndSheets]
                      rw [List.length_append, List.length_map, hAutoLen.2, hSecEq]
                    have hRes2L : res.2.length = nSec2.toNat + exSheets.length := by
                      dsimp only [res, vkCad3dBuildAdjsAndSheets]
                      rw [List.length_append, List.length_map, List.length_range, hSecEq]
                    ar_l64 lnEa; ar_l64 lnEs; ar_l64 laC
                    · exact hF5.val fun h => by
                        have hA : (vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets).1.length ≤
                            aCap := h.2.2.2.2.2.2.1
                        have := Nat.mod_eq_of_lt haC64; rw [h2sEq] at hc; omega
                    ar_l64 lsC
                    · exact hF5.val fun h => by
                        have hS : (vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets).2.length ≤
                            sCap := h.2.2.2.2.2.2.2
                        have := Nat.mod_eq_of_lt hsC64; rw [hsEq] at hc; omega
                    rename_i haFit0
                    have haFit : res.1.length ≤ aCap := by
                      have := Nat.mod_eq_of_lt haC64; dsimp only [res]
                      rw [h2sEq] at haFit0; omega
                    have hsFit : res.2.length ≤ sCap := by
                      have := Nat.mod_eq_of_lt hsC64; dsimp only [res]
                      rw [hsEq] at hc; omega
                    have hRet1 : Q (1#64, ()) m := hHold.val 1#64 (Or.inl rfl)
                      ⟨fun _ => ⟨hPartOk, hEaVal, hEaLbOk, hEsVal, haCMax, hsCMax, haFit, hsFit⟩,
                       fun _ => rfl⟩
                    clear hF5 hF6 haFit0 hc hSecEq
                    apply wp_join_group (ts := []) (P := fun () ml => m = ml)
                    · rintro _Jta ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      · ar_l64 lsP <;> (try exact absurd hc (hSPNe (by
                          rename_i hGt0; dsimp only [res] at hsFit; rw [hsEq] at hGt0; omega)))
                        exact hRet1
                      · exact hRet1
                    · intro _Jta hJta; c0_hfast_nogrp
                      · ar_l64 laP <;> (try exact absurd hc (hAPNe (by
                          rename_i hGt0; dsimp only [res] at haFit; rw [h2sEq] at hGt0; omega)))
                        exact hJta _ _ rfl
                      · exact hJta _ _ rfl
      · intro _Jes hJes; c0_hfast_nogrp; ar_l64 lnEs
        · ar_l64 lesP <;> (try exact absurd hc (hEsNe (by
            have := Nat.mod_eq_of_lt hEs64; omega))); exact hJes _ _ rfl
        · exact hJes _ _ rfl
    · intro _Jea hJea; c0_hfast_nogrp; ar_l64 lnEa
      · ar_l64 leaP <;> (try exact absurd hc (hEaNe (by
          have := Nat.mod_eq_of_lt hEa64; omega))); exact hJea _ _ rfl
      · exact hJea _ _ rfl

#assert_std3 vkCad3d_validate_adjs_sheets_wp

/-! ## 3. Function `12`: `vkCad3d_build_adjs_and_sheets_wp` -/

private theorem ar_loop6_hdr_step {outPtr aPtr sPtr eaPtr esPtr : BitVec 64}
    {aCap initNa sCap initNs nEa nEs p0 p1 : Nat}
    {adjs : List AtotalCadAdjModel} {P : Mem 64 → Prop} {mR mx : Mem 64}
    (h : (P ⋆ (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs
      p0 p1 ⋆ (VkCad3dAdjArrayAt aPtr adjs ⋆
      (VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * adjs.length)) (aCap - adjs.length) ⋆
       Eq mR)))) mx) :
    loadVal mx i64 (outPtr + 64#64) = some esPtr ∧
    (Eq mR ⋆ (P ⋆ VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
      nEa nEs p0 p1 ⋆ VkCad3dAdjArrayAt aPtr adjs ⋆
      VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * adjs.length)) (aCap - adjs.length))) mx :=
  ⟨(ar_adjSheetHdr_loads (fperm% h :
     (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.1,
   by fperm h⟩

private theorem ar_loop5_hdr_step {outPtr aPtr sPtr eaPtr esPtr : BitVec 64}
    {aCap initNa sCap initNs nEa nEs p0 p1 : Nat}
    {sheets : List AtotalSheetModel} {P : Mem 64 → Prop} {mR mx : Mem 64}
    (h : (P ⋆ (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs
      p0 p1 ⋆ (VkCad3dSheetArrayAt sPtr sheets ⋆
      (VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * sheets.length)) (sCap - sheets.length) ⋆
       Eq mR)))) mx) :
    loadVal mx i64 (outPtr + 48#64) = some eaPtr ∧
    (Eq mR ⋆ (P ⋆ VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
      nEa nEs p0 p1 ⋆ VkCad3dSheetArrayAt sPtr sheets ⋆
      VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * sheets.length)) (sCap - sheets.length))) mx :=
  ⟨(ar_adjSheetHdr_loads (fperm% h :
     (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) _)).2.2.2.2.2.2.2.2.1,
   by fperm h⟩

private theorem ar_loop4_lens {base : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    {b2 idx aCap sCap : Nat} (hb2Lt : b2 < base.length) (hd2Eq : (base[b2]'hb2Lt).dim2 = 2)
    (hALe : ((base.take b2).flatMap vkCad3dSecAdjsForBase ++
      vkCad3dSecAdjsForBase (base[b2]'hb2Lt)).length ≤ aCap)
    (hSLe : (vkCad3dBuildSecSheetsAux cells (base.take b2) 0 ++
      vkCad3dSecSheetsForBase cells (base[b2]'hb2Lt)
        (vkCad3dBuildSecSheetsAux cells (base.take b2) 0).length).length ≤ sCap) :
    let preA := (base.take b2).flatMap vkCad3dSecAdjsForBase
    let preS := vkCad3dBuildSecSheetsAux cells (base.take b2) 0
    let bc := base[b2]'hb2Lt
    let mkA (i : Nat) : List AtotalCadAdjModel :=
      let cid := bc.stackFirst + 2 * i + 1
      [{ lowCell := cid, openCell := cid - 1, adjKind := 0, flags := atotalFlagActive,
         pad0 := 0, pad1 := 0 },
       { lowCell := cid, openCell := cid + 1, adjKind := 1, flags := atotalFlagActive,
         pad0 := 0, pad1 := 0 }]
    let mkS (i : Nat) : AtotalSheetModel :=
      let cid := bc.stackFirst + 2 * i + 1
      { sheetId := preS.length + i, cellId := cid, surfId := (cells.getD cid default).surfId,
        cellBelow := cid - 1, cellAbove := cid + 1, uvLoopId := preS.length + i + 1,
        flags := atotalFlagActive, pad := 0 }
    (preA ++ (List.range idx).flatMap mkA).length = preA.length + 2 * idx ∧
    (preS ++ (List.range idx).map mkS).length = preS.length + idx ∧
    preA.length + 2 * (bc.stackLen / 2) ≤ aCap ∧ preS.length + bc.stackLen / 2 ≤ sCap := by
  have hBcA :
      (vkCad3dSecAdjsForBase (base[b2]'hb2Lt)).length =
        2 * ((base[b2]'hb2Lt).stackLen / 2) := by
    unfold vkCad3dSecAdjsForBase; simp only [hd2Eq, ↓reduceIte]
    exact ar_flatMap_pair_len _ (fun _ => rfl) _
  have hBcS : (vkCad3dSecSheetsForBase cells (base[b2]'hb2Lt)
      (vkCad3dBuildSecSheetsAux cells (base.take b2) 0).length).length =
      (base[b2]'hb2Lt).stackLen / 2 := by
    unfold vkCad3dSecSheetsForBase; simp only [hd2Eq, ↓reduceIte]; simp
  rw [List.length_append, hBcA] at hALe; rw [List.length_append, hBcS] at hSLe
  exact ⟨by rw [List.length_append, ar_flatMap_pair_len _ (fun _ => rfl)], by simp, hALe, hSLe⟩

private theorem ar_loop4_out_perm {outPtr aPtr sPtr eaPtr esPtr : BitVec 64}
    {aCap initNa sCap initNs nEa nEs p0 p1 : Nat}
    {curA : List AtotalCadAdjModel} {a0 a1 : AtotalCadAdjModel}
    {curS : List AtotalSheetModel} {sh : AtotalSheetModel} {mR mx : Mem 64}
    (hOut : (VkCad3dSheetArrayAt sPtr (curS ++ [sh]) ⋆
      VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * (curS.length + 1)))
        (sCap - (curS.length + 1)) ⋆
      (VkCad3dAdjArrayAt aPtr ((curA ++ [a0]) ++ [a1]) ⋆
       (VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * ((curA ++ [a0]).length + 1)))
          (aCap - ((curA ++ [a0]).length + 1)) ⋆
        (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs
           p0 p1 ⋆ Eq mR)))) mx) :
    (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs p0 p1 ⋆
     VkCad3dAdjArrayAt aPtr ((curA ++ [a0]) ++ [a1]) ⋆
     VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * ((curA ++ [a0]) ++ [a1]).length))
       (aCap - ((curA ++ [a0]) ++ [a1]).length) ⋆
     VkCad3dSheetArrayAt sPtr (curS ++ [sh]) ⋆
     VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * (curS ++ [sh]).length))
       (sCap - (curS ++ [sh]).length) ⋆ Eq mR) mx := by
  simp only [List.length_append, List.length_singleton] at hOut ⊢; fperm hOut

private theorem ar_loop5_out_perm {outPtr aPtr sPtr eaPtr esPtr : BitVec 64}
    {aCap initNa sCap initNs nEa nEs p0 p1 : Nat}
    {curA : List AtotalCadAdjModel} {ad : AtotalCadAdjModel}
    {autoS : List AtotalSheetModel} {mR mx : Mem 64}
    (hOut : (VkCad3dAdjArrayAt aPtr (curA ++ [ad]) ⋆
      VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * (curA.length + 1)))
        (aCap - (curA.length + 1)) ⋆
      (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs
         p0 p1 ⋆
       (VkCad3dSheetArrayAt sPtr autoS ⋆
        (VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * autoS.length))
           (sCap - autoS.length) ⋆ Eq mR)))) mx) :
    (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs p0 p1 ⋆
     VkCad3dAdjArrayAt aPtr (curA ++ [ad]) ⋆
     VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * (curA ++ [ad]).length))
       (aCap - (curA ++ [ad]).length) ⋆
     VkCad3dSheetArrayAt sPtr autoS ⋆
     VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * autoS.length))
       (sCap - autoS.length) ⋆ Eq mR) mx := by
  simp only [List.length_append, List.length_singleton] at hOut ⊢; fperm hOut

private theorem ar_loop6_out_perm {outPtr aPtr sPtr eaPtr esPtr : BitVec 64}
    {aCap initNa sCap initNs nEa nEs p0 p1 : Nat}
    {adjs : List AtotalCadAdjModel} {curS : List AtotalSheetModel} {sh : AtotalSheetModel}
    {mR mx : Mem 64}
    (hOut : (VkCad3dSheetArrayAt sPtr (curS ++ [sh]) ⋆
      VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * (curS.length + 1)))
        (sCap - (curS.length + 1)) ⋆
      (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs
         p0 p1 ⋆
       (VkCad3dAdjArrayAt aPtr adjs ⋆
        (VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * adjs.length))
           (aCap - adjs.length) ⋆ Eq mR)))) mx) :
    (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs nEa nEs p0 p1 ⋆
     VkCad3dAdjArrayAt aPtr adjs ⋆
     VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * adjs.length)) (aCap - adjs.length) ⋆
     VkCad3dSheetArrayAt sPtr (curS ++ [sh]) ⋆
     VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * (curS ++ [sh]).length))
       (sCap - (curS ++ [sh]).length) ⋆ Eq mR) mx := by
  simp only [List.length_append, List.length_singleton] at hOut ⊢; fperm hOut

/-- 12. `brep_vkcad3d_build_adjs_and_sheets`: exact lower-dim closure adjs & 2D sheets. -/
public theorem vkCad3d_build_adjs_and_sheets_wp (Γ : Env)
    (hVal : Γ.Has "brep_vkcad3d_validate_adjs_sheets" vkCad3dValidateAdjsSheetsSpec) :
    ∀ xs m Q X, vkCad3dBuildAdjsAndSheetsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_build_adjs_and_sheets.body xs m Q X := by
  dsimp only [brep_vkcad3d_build_adjs_and_sheets, vkCad3dBuildAdjsAndSheetsSpec]
  rintro ⟨basePtr, nbBv, c3Ptr, ncBv, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hBaNe, hC3Ne, hOutNe, base, cells, exAdjs, exSheets, aPtr, sPtr, eaPtr, esPtr,
      aCap, initNa, sCap, initNs, p0, p1, R, hNb, hNc, haCap58, hsCap58,
      hEaNe, hEsNe, hAPNe, hSPNe, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_build_adjs_and_sheets_body
    apply wp_call_of_spec; apply hVal
    dsimp only [vals, Arg.val, vkCad3dValidateAdjsSheetsSpec]
    refine Or.inl ⟨hNull, ?_⟩
    c0_hfast_nogrp
    · exact hQ0
    · exact absurd hc (by decide)
  · dsimp only at hBaNe hC3Ne hOutNe hNb hNc hMem hRo hQ
    let res := vkCad3dBuildAdjsAndSheets base cells exAdjs exSheets
    let ok := VkCad3dBasePartitionOk base cells.length ∧
      VkCad3dExtraAdjsValid base cells exAdjs ∧
      (∀ (a : Nat) (ha : a < exAdjs.length),
        (cells.getD (exAdjs[a]'ha).lowCell default).baseId < base.length) ∧
      VkCad3dExtraSheetsValid cells.length exSheets ∧
      aCap ≤ vkCad3dMaxAdjs ∧ sCap ≤ vkCad3dMaxSheets ∧ res.1.length ≤ aCap ∧ res.2.length ≤ sCap
    have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) →
        (rc = 1#64 →
          (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap res.1.length sCap
             res.2.length exAdjs.length exSheets.length p0 p1 ⋆
           VkCad3dAdjArrayAt aPtr res.1 ⋆
           VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * res.1.length)) (aCap - res.1.length) ⋆
           VkCad3dSheetArrayAt sPtr res.2 ⋆
           VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * res.2.length)) (sCap - res.2.length) ⋆
           R) m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    unfold Func.wp brep_vkcad3d_build_adjs_and_sheets_body
    apply wp_call_of_spec; apply hVal
    dsimp only [vals, Arg.val, vkCad3dValidateAdjsSheetsSpec]
    refine Or.inr ⟨hBaNe, hC3Ne, hOutNe, base, cells, exAdjs, exSheets, aPtr, sPtr, eaPtr, esPtr,
      aCap, initNa, sCap, initNs, p0, p1,
      VkCad3dAdjSlots aPtr aCap ⋆ VkCad3dU32x8Slots sPtr sCap ⋆ R,
      hNb, hNc, haCap58, hsCap58, hEaNe, hEsNe, hAPNe, hSPNe, by fperm hMem,
      fun m1 P hP =>
        hRo m1 (P ⋆ VkCad3dAdjSlots aPtr aCap ⋆ VkCad3dU32x8Slots sPtr sCap) (by fperm hP),
      fun rc hrc hIff => ?_⟩
    c0_hfast_nogrp
    · exact hHold.val rc m hrc hIff (fun h => absurd h hc) (fun _ => rfl)
    have hOkAll : ok := hIff.mp hc
    rcases hOkAll with ⟨hPartOk, hEaVal, hEaLbOk, hEsVal, haCMax, hsCMax, haFit, hsFit⟩
    have hNbMax := hPartOk.2.1; have hNcMax := hPartOk.2.2.2.1
    have hEaMax := hEaVal.1; have hEsMax := hEsVal.1
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
          exAdjs.length exSheets.length p0 p1 ⋆
        VkCad3dAdjSlots aPtr aCap ⋆ VkCad3dU32x8Slots sPtr sCap) ⋆ R) m)
    have hMemEq : (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
        exAdjs.length exSheets.length p0 p1 ⋆
        VkCad3dAdjSlots aPtr aCap ⋆ VkCad3dU32x8Slots sPtr sCap ⋆ Eq mR) m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1
    have hRoR := hRo mR emp (by fperm hRm)
    obtain ⟨haC64, hsC64, hEa64, hEs64, laP, _, lsP, _, _, _, _, _⟩ :=
      ar_adjSheetHdr_loads
        (fperm% hMemEq : (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
    let autoA := base.flatMap vkCad3dSecAdjsForBase
    let autoS := vkCad3dBuildSecSheetsAux cells base 0
    have hRes1L : res.1.length = autoA.length + exAdjs.length := by
      dsimp only [res, vkCad3dBuildAdjsAndSheets, autoA]; simp
    have hRes2L : res.2.length = autoS.length + exSheets.length := by
      dsimp only [res, vkCad3dBuildAdjsAndSheets, autoS]; simp
    have hAutoALe : autoA.length ≤ aCap := by omega
    have hAutoSLe : autoS.length ≤ sCap := by omega
    clear hVal hMem hRo hWm hrc hIff hc
    ar_l64 laP; ar_l64 lsP
    -- Loop 4: emit auto `adjs` & `sheets` for `base[0..n_base-1]`
    floop_inv
      (inv := fun (na, ns, b2, ()) ml4 => b2.toNat ≤ base.length ∧
        let preA := (base.take b2.toNat).flatMap vkCad3dSecAdjsForBase
        let preS := vkCad3dBuildSecSheetsAux cells (base.take b2.toNat) 0
        na.toNat = preA.length ∧ ns.toNat = preS.length ∧
        preA.length ≤ autoA.length ∧ preS.length ≤ autoS.length ∧
        (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
           exAdjs.length exSheets.length p0 p1 ⋆
         VkCad3dAdjArrayAt aPtr preA ⋆
         VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * preA.length)) (aCap - preA.length) ⋆
         VkCad3dSheetArrayAt sPtr preS ⋆
         VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * preS.length))
           (sCap - preS.length) ⋆ Eq mR) ml4)
      (μ := fun (_, _, b2, ()) => base.length - b2.toNat)
    · fjump
      refine ⟨Nat.zero_le _, by simp, by simp [vkCad3dBuildSecSheetsAux],
        Nat.zero_le _, Nat.zero_le _, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.flatMap_nil,
        vkCad3dBuildSecSheetsAux, VkCad3dAdjArrayAt, VkCad3dSheetArrayAt, List.length_nil,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMemEq
    · rename_i ml4 ih4 hb2Le hNa4 hNs4 hPreALe hPreSLe hm4; c0_hfast_nogrp
      · have hb2Lt : b2.toNat < base.length := by omega
        have hb2_1 := vkCad3d_bv64_add1_toNat (x := b2)
          (by unfold vkCad3dMaxBase at hNbMax; omega)
        let bc := base[b2.toNat]'hb2Lt
        have hBcOk := hPartOk.2.2.2.2.1 b2.toNat hb2Lt
        obtain ⟨_, hd232, hsf32, hsl32, _, _, _, ld2, lsf, lsl, _, _, _⟩ := hRoR.1 b2.toNat hb2Lt
        rw [← vkCad3d_bv64_mul_off basePtr b2 32] at ld2 lsf lsl
        have hd2Z := vkCad3d_bv32_zext64_toNat bc.dim2 hd232
        let preA := (base.take b2.toNat).flatMap vkCad3dSecAdjsForBase
        let preS := vkCad3dBuildSecSheetsAux cells (base.take b2.toNat) 0
        have hFr4 := (fperm% hm4 : (Eq mR ⋆ _) ml4)
        obtain ⟨hStepA, hStepS, hStepALe', hStepSLe'⟩ := ar_loop4_step_le cells base hb2Lt
        let nextA := preA ++ vkCad3dSecAdjsForBase bc
        let nextS := preS ++ vkCad3dSecSheetsForBase cells bc preS.length
        apply wp_join_group (ts := [i64, i64])
          (P := fun (naN, nsN, ()) mlN => naN.toNat = nextA.length ∧ nsN.toNat = nextS.length ∧
            (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
               exAdjs.length exSheets.length p0 p1 ⋆
             VkCad3dAdjArrayAt aPtr nextA ⋆
             VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * nextA.length)) (aCap - nextA.length) ⋆
             VkCad3dSheetArrayAt sPtr nextS ⋆
             VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * nextS.length))
               (sCap - nextS.length) ⋆ Eq mR) mlN)
        · rintro _Jb4 ⟨naN, nsN, ⟨⟩⟩ mlN ⟨hNaN, hNsN, hmN⟩
          dsimp only [Blocks.get_here]; c0_hfast_nogrp
          apply ih4 _ _ (by dsimp only; omega); dsimp only; rw [hb2_1, hStepA, hStepS]
          exact ⟨by omega, hNaN, hNsN, hStepALe', hStepSLe', hmN⟩
        · intro _Jb4 hJb4; c0_hfast_nogrp; ar_l32 loadVal_frame hFr4 ld2
          · have h2N : (2 : BitVec 64).toNat = 2 := rfl
            have hd2Eq : bc.dim2 = 2 := by
              have := congrArg BitVec.toNat hc; rw [hd2Z, h2N] at this; exact this
            ar_l32 loadVal_frame hFr4 lsf; ar_l32 loadVal_frame hFr4 lsl
            let mkA (i : Nat) : List AtotalCadAdjModel :=
              let cid := bc.stackFirst + 2 * i + 1
              [{ lowCell := cid, openCell := cid - 1, adjKind := 0,
                 flags := atotalFlagActive, pad0 := 0, pad1 := 0 },
               { lowCell := cid, openCell := cid + 1, adjKind := 1,
                 flags := atotalFlagActive, pad0 := 0, pad1 := 0 }]
            let mkS (i : Nat) : AtotalSheetModel :=
              let cid := bc.stackFirst + 2 * i + 1
              { sheetId := preS.length + i, cellId := cid,
                surfId := (cells.getD cid default).surfId, cellBelow := cid - 1,
                cellAbove := cid + 1, uvLoopId := preS.length + i + 1,
                flags := atotalFlagActive, pad := 0 }
            floop_inv
              (inv := fun (naK, nsK, k, ()) mlK =>
                k.toNat % 2 = 1 ∧ k.toNat ≤ bc.stackLen ∧
                let idx := k.toNat / 2
                let curA := preA ++ (List.range idx).flatMap mkA
                let curS := preS ++ (List.range idx).map mkS
                naK.toNat = curA.length ∧ nsK.toNat = curS.length ∧
                (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
                   exAdjs.length exSheets.length p0 p1 ⋆
                 VkCad3dAdjArrayAt aPtr curA ⋆
                 VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * curA.length))
                   (aCap - curA.length) ⋆
                 VkCad3dSheetArrayAt sPtr curS ⋆
                 VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * curS.length))
                   (sCap - curS.length) ⋆ Eq mR) mlK)
              (μ := fun (_, _, k, ()) => bc.stackLen - k.toNat)
            · fjump
              have h1N : (1 : BitVec 64).toNat = 1 := rfl
              refine ⟨by rw [h1N], by rw [h1N]; exact hBcOk.2.2.2.2.1,
                by simp only [h1N, show (1 : Nat) / 2 = 0 from rfl, List.range_zero,
                  List.flatMap_nil, List.append_nil]; exact hNa4,
                by simp only [h1N, show (1 : Nat) / 2 = 0 from rfl, List.range_zero,
                  List.map_nil, List.append_nil]; exact hNs4, ?_⟩
              simp only [h1N, show (1 : Nat) / 2 = 0 from rfl, List.range_zero,
                List.flatMap_nil, List.map_nil, List.append_nil]; exact hm4
            · rename_i mlK ihK hkOdd hkLe hNaK hNsK hmK; c0_hfast_nogrp
              · have hslM := ar_mod32_64 hsl32
                have hkLt : k.toNat < bc.stackLen := by
                  dsimp only [bc] at hslM ⊢; rw [hslM] at hc; omega
                let idx := k.toNat / 2
                have hIdxLt : idx < bc.stackLen / 2 := by dsimp only [idx]; omega
                have hkEq : k.toNat = 2 * idx + 1 := by dsimp only [idx]; omega
                let curA := preA ++ (List.range idx).flatMap mkA
                let curS := preS ++ (List.range idx).map mkS
                obtain ⟨hCurALen, hCurSLen, hStepALe, hStepSLe⟩ := ar_loop4_lens (idx := idx)
                  (aCap := aCap) (sCap := sCap) hb2Lt hd2Eq
                  (by dsimp only [res, vkCad3dBuildAdjsAndSheets] at haFit
                      simp only [List.length_append] at haFit
                      exact Nat.le_trans hStepALe' (by omega))
                  (by dsimp only [res, vkCad3dBuildAdjsAndSheets] at hsFit
                      simp only [List.length_append] at hsFit
                      exact Nat.le_trans hStepSLe' (by omega))
                let cid := bc.stackFirst + 2 * idx + 1
                have hCidLt : cid < cells.length := by
                  have hFitC := hBcOk.2.2.2.2.2.2
                  dsimp only [cid, idx, bc] at hFitC hIdxLt hkLt hkEq ⊢; omega
                obtain ⟨hCidN, hCid32, hCidM1, hCidP1, hk2⟩ := ar_loop4_cid_bvs hsf32 hkOdd
                  (by have := hBcOk.2.2.2.2.2.2; dsimp only [bc] at this hkLt ⊢; omega) hNcMax
                have hNaK1 : (naK + 1#64).toNat = naK.toNat + 1 := vkCad3d_bv64_add1_toNat
                  (x := naK) (by unfold vkCad3dMaxAdjs at haCMax; rw [hNaK, hCurALen]; omega)
                have hNaK2 : (naK + 1#64 + 1#64).toNat = naK.toNat + 2 := by
                  have h1 := vkCad3d_bv64_add1_toNat (x := naK + 1#64)
                    (by rw [hNaK1, hNaK, hCurALen]; unfold vkCad3dMaxAdjs at haCMax; omega)
                  rw [show (naK + 1#64) + 1#64 = (naK + 1#64) + 1 from rfl, h1, hNaK1]
                have hNsK1 : (nsK + 1#64).toNat = nsK.toNat + 1 := vkCad3d_bv64_add1_toNat
                  (x := nsK) (by unfold vkCad3dMaxSheets at hsCMax; rw [hNsK, hCurSLen]; omega)
                let a0 : AtotalCadAdjModel :=
                  { lowCell := cid, openCell := cid - 1, adjKind := 0,
                    flags := atotalFlagActive, pad0 := 0, pad1 := 0 }
                let a1 : AtotalCadAdjModel :=
                  { lowCell := cid, openCell := cid + 1, adjKind := 1,
                    flags := atotalFlagActive, pad0 := 0, pad1 := 0 }
                have hWA0 := ar_adj_write_at (aPtr := aPtr) (naBv := naK)
                  (acc := curA) (cap := aCap) a0 hNaK
                  (by rw [hCurALen]; dsimp only [preA, bc, idx] at *; omega)
                  (by dsimp only [a0]; unfold vkCad3dMaxCells at hNcMax
                      exact ⟨by omega, by omega, by decide, by decide, by decide⟩)
                  (fperm% hmK : (VkCad3dAdjArrayAt aPtr curA ⋆ VkCad3dAdjSlots _ _ ⋆ _) mlK)
                have hWA1 := ar_adj_write_at (aPtr := aPtr) (naBv := naK + 1#64)
                  (acc := curA ++ [a0]) (cap := aCap) a1
                  (by rw [hNaK1, List.length_append, List.length_singleton, hNaK])
                  (by simp only [List.length_append, List.length_singleton]
                      rw [hCurALen]; dsimp only [preA, bc, idx] at *; omega)
                  (by dsimp only [a1]; unfold vkCad3dMaxCells at hNcMax
                      exact ⟨by omega, by omega, by decide, by decide, by decide⟩)
                  (by have h := hWA0.2.2.2.2.2.2.2.2
                      simp only [List.length_append, List.length_singleton]; fperm h)
                obtain ⟨hRgC, _, _, _, _, _, _, _, _, _, _, lCsid, _, _, _⟩ := hRoR.2.1 cid hCidLt
                have hCaddr : c3Ptr +
                    (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackFirst) + k) * 64#64 =
                    c3Ptr + BitVec.ofNat 64 (64 * cid) := by rw [vkCad3d_bv64_mul_off, hCidN]
                rw [← hCaddr] at lCsid
                have hWS := ar_sheet_write_at (sPtr := sPtr) (nsBv := nsK)
                  (acc := curS) (cap := sCap) (mkS idx) hNsK
                  (by rw [hCurSLen]; dsimp only [preS, bc, idx] at *; omega)
                  (by dsimp only [mkS]; rw [ar_getD_eq hCidLt]
                      unfold vkCad3dMaxCells vkCad3dMaxSheets at *
                      dsimp only [preS, bc, idx] at *
                      exact ⟨by omega, by omega, hRgC.2.2.2.2.2.2.2.2.2.2.1,
                        by omega, by omega, by omega, by decide⟩)
                  (fperm% hWA1.2.2.2.2.2.2.2.2 :
                    (VkCad3dSheetArrayAt sPtr curS ⋆ VkCad3dU32x8Slots _ _ ⋆ _) _)
                have hNs32 : BitVec.setWidth 32 nsK = BitVec.ofNat 32 (preS.length + idx) :=
                  BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_setWidth, hNsK, hCurSLen, BitVec.toNat_ofNat])
                have hUv32 : BitVec.setWidth 32 (nsK + 1) =
                    BitVec.ofNat 32 (preS.length + idx + 1) :=
                  BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_setWidth, show nsK + 1 = nsK + 1#64 from rfl,
                      hNsK1, hNsK, hCurSLen, BitVec.toNat_ofNat])
                rw [hCid32]; ar_s32 hWA0.1; rw [hCidM1]; ar_s32 hWA0.2.1
                ar_s32a hWA0.2.2.1; ar_s32a hWA0.2.2.2.1
                ar_s64a hWA0.2.2.2.2.1; ar_s64a hWA0.2.2.2.2.2.1
                rw [hCid32]; ar_s32 hWA1.1; rw [hCidP1]; ar_s32 hWA1.2.1
                ar_s32a hWA1.2.2.1; ar_s32a hWA1.2.2.2.1
                ar_s64a hWA1.2.2.2.2.1; ar_s64a hWA1.2.2.2.2.2.1
                rw [hNs32]; ar_s32 hWS.1; rw [hCid32]; ar_s32 hWS.2.1
                obtain ⟨Pcs, hPcs⟩ := hWS.2.2.2.2.2.2.2.2.2.1
                apply vkCad3d_wp_load32 (loadVal_frame (fperm% hPcs : (Eq mR ⋆ _) _) lCsid)
                rw [← ar_getD_eq hCidLt]; ar_s32 hWS.2.2.1; rw [hCidM1]; ar_s32 hWS.2.2.2.1
                rw [hCidP1]; ar_s32 hWS.2.2.2.2.1; rw [hUv32]; ar_s32 hWS.2.2.2.2.2.1
                ar_s32a hWS.2.2.2.2.2.2.1; ar_s32a hWS.2.2.2.2.2.2.2.1
                obtain ⟨_, hk2Odd, hk2Le, hNextIdx, hCurANext, hCurSNext⟩ :=
                  ar_loop4_k_step_inv (naK := naK) (nsK := nsK) hb2Lt hkOdd hkLt
                    hBcOk.2.2.2.2.2.1 hNcMax hBcOk.2.2.2.2.2.2
                apply ihK _ _ (by dsimp only; rw [hk2]; dsimp only [bc] at hkLt ⊢; omega)
                dsimp only
                refine ⟨hk2Odd, hk2Le,
                  by rw [hNextIdx, hCurANext, show naK + 1 + 1 = naK + 1#64 + 1#64 from rfl, hNaK2]
                     rw [hNaK]; dsimp only [curA, preA, bc, idx, mkA]
                     simp only [List.length_append, List.length_singleton],
                  by rw [hNextIdx, hCurSNext, show nsK + 1 = nsK + 1#64 from rfl, hNsK1]
                     rw [hNsK]; dsimp only [curS, preS, bc, idx, mkS]
                     simp only [List.length_append, List.length_singleton], ?_⟩
                rw [hNextIdx, hCurANext, hCurSNext]
                exact ar_loop4_out_perm hWS.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              · have hslM := ar_mod32_64 hsl32
                have hkDone : k.toNat / 2 = bc.stackLen / 2 := by
                  dsimp only [bc] at hslM hkLe ⊢; rw [hslM] at hc; have := hBcOk.2.2.2.2.2.1; omega
                obtain ⟨hAEq, hSEq⟩ :=
                  ar_loop4_finish_eq (cells := cells) (preSL := preS.length) hd2Eq
                rw [hkDone, ← hAEq] at hNaK; rw [hkDone, ← hSEq] at hNsK
                rw [hkDone, ← hAEq, ← hSEq] at hmK; exact hJb4 _ _ ⟨hNaK, hNsK, hmK⟩
          · have hd2Ne : bc.dim2 ≠ 2 := fun h2 =>
              hc (BitVec.eq_of_toNat_eq (by rw [hd2Z, h2]; rfl))
            have hA0 : vkCad3dSecAdjsForBase bc = [] := by
              unfold vkCad3dSecAdjsForBase; simp only [hd2Ne, ↓reduceIte]
            have hS0 : vkCad3dSecSheetsForBase cells bc preS.length = [] := by
              unfold vkCad3dSecSheetsForBase; simp only [hd2Ne, ↓reduceIte]
            apply hJb4; dsimp only [nextA, nextS]; rw [hA0, hS0, List.append_nil, List.append_nil]
            exact ⟨hNa4, hNs4, hm4⟩
      · -- End of Loop 4: enter Loop 5 (copy `extra_adjs`)
        have hb2Eq : b2.toNat = base.length := by omega
        rw [hb2Eq, List.take_length] at hNa4 hNs4 hm4
        clear ih4 hb2Le hPreALe hPreSLe hb2Eq hc
        let normA (a : AtotalCadAdjModel) : AtotalCadAdjModel :=
          { a with flags := atotalFlagActive, pad0 := 0, pad1 := 0 }
        floop_inv
          (inv := fun (na5, ea2, ()) ml5 => ea2.toNat ≤ exAdjs.length ∧
            let curA := autoA ++ (exAdjs.take ea2.toNat).map normA
            na5.toNat = curA.length ∧
            (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
               exAdjs.length exSheets.length p0 p1 ⋆
             VkCad3dAdjArrayAt aPtr curA ⋆
             VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * curA.length)) (aCap - curA.length) ⋆
             VkCad3dSheetArrayAt sPtr autoS ⋆
             VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * autoS.length))
               (sCap - autoS.length) ⋆ Eq mR) ml5)
          (μ := fun (_, ea2, ()) => exAdjs.length - ea2.toNat)
        · fjump
          refine ⟨Nat.zero_le _, by simp only [show (0 : BitVec 64).toNat = 0 from rfl,
            List.take_zero, List.map_nil, List.append_nil]; exact hNa4, ?_⟩
          simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
            List.map_nil, List.append_nil]; exact hm4
        · rename_i ml5 ih5 hea2Le hNa5 hm5; c0_hfast_nogrp
          obtain ⟨_, _, _, _, _, _, _, _, leaP5, lnEa5, _, _⟩ := ar_adjSheetHdr_loads
            (fperm% hm5 : (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) ml5)
          ar_l64 lnEa5
          · have hea2Lt : ea2.toNat < exAdjs.length := by have := Nat.mod_eq_of_lt hEa64; omega
            have hea2_1 := vkCad3d_bv64_add1_toNat (x := ea2)
              (by unfold vkCad3dMaxAdjs at hEaMax; omega)
            let curA := autoA ++ (exAdjs.take ea2.toNat).map normA
            have hCurALen : curA.length = autoA.length + ea2.toNat := by
              dsimp only [curA]; rw [List.length_append, List.length_map,
                List.length_take_of_le hea2Le]
            have hNa5_1 := vkCad3d_bv64_add1_toNat (x := na5)
              (by unfold vkCad3dMaxAdjs at haCMax; rw [hNa5, hCurALen]; omega)
            let ad := exAdjs[ea2.toNat]'hea2Lt
            obtain ⟨hlc32, hoc32, hak32, _, _, llc, loc, lak, _, _, _⟩ :=
              hRoR.2.2.1 ea2.toNat hea2Lt
            rw [← vkCad3d_bv64_mul_off eaPtr ea2 32] at llc loc lak
            have hWA := ar_adj_write_at (aPtr := aPtr) (naBv := na5) (acc := curA) (cap := aCap)
              (normA ad) hNa5 (by rw [hCurALen]; omega)
              ⟨hlc32, hoc32, hak32, by dsimp [normA]; decide, by dsimp [normA]; decide⟩
              (fperm% hm5 : (VkCad3dAdjArrayAt aPtr curA ⋆ VkCad3dAdjSlots _ _ ⋆ _) ml5)
            have hFr5 := (fperm% hm5 : (Eq mR ⋆ _) ml5)
            ar_l64 leaP5; apply vkCad3d_wp_load32 (loadVal_frame hFr5 llc); ar_s32 hWA.1
            obtain ⟨leaP5a, hFr5a⟩ := ar_loop5_hdr_step hWA.2.2.2.2.2.2.1.choose_spec
            ar_l64 leaP5a; apply vkCad3d_wp_load32 (loadVal_frame hFr5a loc); ar_s32 hWA.2.1
            obtain ⟨leaP5b, hFr5b⟩ := ar_loop5_hdr_step hWA.2.2.2.2.2.2.2.1.choose_spec
            ar_l64 leaP5b; apply vkCad3d_wp_load32 (loadVal_frame hFr5b lak); ar_s32 hWA.2.2.1
            ar_s32a hWA.2.2.2.1; ar_s64a hWA.2.2.2.2.1; ar_s64a hWA.2.2.2.2.2.1
            apply ih5 _ _ (by dsimp only; omega); dsimp only
            have hStep : autoA ++ (exAdjs.take (ea2.toNat + 1)).map normA = curA ++ [normA ad] := by
              rw [List.take_succ_eq_append_getElem hea2Lt, List.map_append,
                List.map_singleton, ← List.append_assoc]
            rw [hea2_1, hStep]
            refine ⟨by omega, by rw [hNa5_1, hNa5]; simp [curA]; omega,
              ar_loop5_out_perm hWA.2.2.2.2.2.2.2.2⟩
          · -- End of Loop 5: enter Loop 6 (copy `extra_sheets`)
            have hea2Eq : ea2.toNat = exAdjs.length := by have := Nat.mod_eq_of_lt hEa64; omega
            rw [hea2Eq, List.take_length] at hNa5 hm5
            clear ih5 hea2Le hea2Eq hc
            let mkEs (i : Nat) : AtotalSheetModel :=
              { exSheets.getD i default with sheetId := autoS.length + i, pad := 0 }
            floop_inv
              (inv := fun (ns6, es2, ()) ml6 => es2.toNat ≤ exSheets.length ∧
                let curS := autoS ++ (List.range es2.toNat).map mkEs
                ns6.toNat = curS.length ∧
                (VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap initNa sCap initNs
                   exAdjs.length exSheets.length p0 p1 ⋆
                 VkCad3dAdjArrayAt aPtr res.1 ⋆
                 VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * res.1.length))
                   (aCap - res.1.length) ⋆
                 VkCad3dSheetArrayAt sPtr curS ⋆
                 VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * curS.length))
                   (sCap - curS.length) ⋆ Eq mR) ml6)
              (μ := fun (_, es2, ()) => exSheets.length - es2.toNat)
            · fjump
              refine ⟨Nat.zero_le _, by simp only [show (0 : BitVec 64).toNat = 0 from rfl,
                List.range_zero, List.map_nil, List.append_nil]; exact hNs4, ?_⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.range_zero,
                List.map_nil, List.append_nil]; exact hm5
            · rename_i ml6 ih6 hes2Le hNs6 hm6; c0_hfast_nogrp
              obtain ⟨_, _, _, _, _, _, _, _, _, _, lesP6, lnEs6⟩ := ar_adjSheetHdr_loads
                (fperm% hm6 : (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) ml6)
              ar_l64 lnEs6
              · have hes2Lt : es2.toNat < exSheets.length := by
                  have := Nat.mod_eq_of_lt hEs64; omega
                have hes2_1 := vkCad3d_bv64_add1_toNat (x := es2)
                  (by unfold vkCad3dMaxSheets at hEsMax; omega)
                let curS := autoS ++ (List.range es2.toNat).map mkEs
                have hCurSLen : curS.length = autoS.length + es2.toNat := by dsimp only [curS]; simp
                have hNs6_1 := vkCad3d_bv64_add1_toNat (x := ns6)
                  (by unfold vkCad3dMaxSheets at hsCMax; rw [hNs6, hCurSLen]; omega)
                obtain ⟨_, hcid32, hsid32, hcb32, hca32, huv32, _,
                  _, lcid, lsid, lcb, lca, luv, lfl, _⟩ := hRoR.2.2.2 es2.toNat hes2Lt
                rw [← vkCad3d_bv64_mul_off esPtr es2 32] at lcid lsid lcb lca luv lfl
                have hWS := ar_sheet_write_at (sPtr := sPtr) (nsBv := ns6) (acc := curS)
                  (cap := sCap) (mkEs es2.toNat) hNs6 (by rw [hCurSLen]; omega)
                  (by dsimp only [mkEs]; rw [ar_getD_eq hes2Lt]; unfold vkCad3dMaxSheets at hsCMax
                      exact ⟨by omega, hcid32, hsid32, hcb32, hca32, huv32, by decide⟩)
                  (fperm% hm6 : (VkCad3dSheetArrayAt sPtr curS ⋆ VkCad3dU32x8Slots _ _ ⋆ _) ml6)
                have hNs32 : BitVec.setWidth 32 ns6 = BitVec.ofNat 32 (autoS.length + es2.toNat) :=
                  BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_setWidth, hNs6, hCurSLen, BitVec.toNat_ofNat])
                rw [hNs32]; ar_s32 hWS.1
                obtain ⟨lP0, hF0⟩ := ar_loop6_hdr_step hWS.2.2.2.2.2.2.2.2.1.choose_spec
                ar_l64 lP0; apply vkCad3d_wp_load32 (loadVal_frame hF0 lcid)
                rw [← ar_getD_eq hes2Lt]; ar_s32 hWS.2.1
                obtain ⟨lP1, hF1⟩ := ar_loop6_hdr_step hWS.2.2.2.2.2.2.2.2.2.1.choose_spec
                ar_l64 lP1; apply vkCad3d_wp_load32 (loadVal_frame hF1 lsid)
                rw [← ar_getD_eq hes2Lt]; ar_s32 hWS.2.2.1
                obtain ⟨lP2, hF2⟩ := ar_loop6_hdr_step hWS.2.2.2.2.2.2.2.2.2.2.1.choose_spec
                ar_l64 lP2; apply vkCad3d_wp_load32 (loadVal_frame hF2 lcb)
                rw [← ar_getD_eq hes2Lt]; ar_s32 hWS.2.2.2.1
                obtain ⟨lP3, hF3⟩ := ar_loop6_hdr_step hWS.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
                ar_l64 lP3; apply vkCad3d_wp_load32 (loadVal_frame hF3 lca)
                rw [← ar_getD_eq hes2Lt]; ar_s32 hWS.2.2.2.2.1
                obtain ⟨lP4, hF4⟩ := ar_loop6_hdr_step hWS.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
                ar_l64 lP4; apply vkCad3d_wp_load32 (loadVal_frame hF4 luv)
                rw [← ar_getD_eq hes2Lt]; ar_s32 hWS.2.2.2.2.2.1
                obtain ⟨lP5, hF5'⟩ := ar_loop6_hdr_step hWS.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
                ar_l64 lP5; apply vkCad3d_wp_load32 (loadVal_frame hF5' lfl)
                rw [← ar_getD_eq hes2Lt]; ar_s32 hWS.2.2.2.2.2.2.1; ar_s32a hWS.2.2.2.2.2.2.2.1
                apply ih6 _ _ (by dsimp only; omega); dsimp only
                have hStep : autoS ++ (List.range (es2.toNat + 1)).map mkEs =
                    curS ++ [mkEs es2.toNat] := by
                  rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
                rw [hes2_1, hStep]
                refine ⟨by omega, by rw [hNs6_1, hNs6]; simp [curS]; omega,
                  ar_loop6_out_perm hWS.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              · have hes2Eq : es2.toNat = exSheets.length := by
                  have := Nat.mod_eq_of_lt hEs64; omega
                rw [hes2Eq] at hNs6 hm6
                have hNaEq : na5 = BitVec.ofNat 64 res.1.length := BitVec.eq_of_toNat_eq
                  (by rw [hNa5, vkCad3d_bv64_ofNat_toNat (by omega)]; rfl)
                have hNsEq : ns6 = BitVec.ofNat 64 res.2.length := BitVec.eq_of_toNat_eq
                  (by rw [hNs6, vkCad3d_bv64_ofNat_toNat (by omega)]; rfl)
                obtain ⟨stA, stS, hmFin⟩ := ar_adjSheetHdr_store_counts (newNa := res.1.length)
                  (newNs := res.2.length) (by omega) (by omega)
                  (fperm% hm6 : (VkCad3dAdjSheetOutHdrAt outPtr _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) ml6)
                rw [hNaEq]; apply vkCad3d_wp_store64 stA; c0_hfast_nogrp
                rw [hNsEq]; apply vkCad3d_wp_store64 stS; c0_hfast_nogrp
                have hFinR := vkCad3d_sep_eq_weaken (fperm% hmFin :
                  ((VkCad3dAdjSheetOutHdrAt outPtr aPtr sPtr eaPtr esPtr aCap res.1.length sCap
                      res.2.length exAdjs.length exSheets.length p0 p1 ⋆
                    VkCad3dAdjArrayAt aPtr res.1 ⋆
                    VkCad3dAdjSlots (aPtr + BitVec.ofNat 64 (32 * res.1.length))
                      (aCap - res.1.length) ⋆
                    VkCad3dSheetArrayAt sPtr res.2 ⋆
                    VkCad3dU32x8Slots (sPtr + BitVec.ofNat 64 (32 * res.2.length))
                      (sCap - res.2.length)) ⋆ Eq mR) _) hRm
                exact hHold.val 1#64 _ (Or.inl rfl)
                  ⟨fun _ => ⟨hPartOk, hEaVal, hEaLbOk, hEsVal, haCMax, hsCMax, haFit, hsFit⟩,
                   fun _ => rfl⟩ (fun _ => by fperm hFinR) (fun h => absurd rfl h)

#assert_std3 vkCad3d_build_adjs_and_sheets_wp

end LeanQbe.T.Examples.BRep.Proofs
