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
# FrameCalc V2.10 Function `13` (`brep_vkcad3d_regularize_and_extract`) WP Proof (100% Tier-1)
  (`BRep/Proofs/VKernelCad3DRegWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols).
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

local macro "rg_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "rg_s64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store64 $h; c0_hfast_nogrp))
local macro "rg_l32 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load32 $h; c0_hfast_nogrp))
local macro "rg_s32 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store32 $h; c0_hfast_nogrp))
local macro "rg_s32a " h:term : tactic =>
  `(tactic| (apply vkCad3d_wp_store32_arg $h; c0_hfast_nogrp))
local macro "rg_r32 " fr:term:max lp:term:max lf:term:max : tactic =>
  `(tactic| (rg_l64 loadVal_frame $fr $lp; rg_l32 loadVal_frame $fr $lf))

/-! ## 1. Cell3, BndFace, RegOutHdr, & Regularize Model Helpers -/

private theorem rg_list_len4 {α : Type} {ws : List α} (h : ws.length = 4) :
    ∃ w0 w1 w2 w3, ws = [w0, w1, w2, w3] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨w0, w1, w2, w3, rfl⟩

private theorem rg_list_len8 {α : Type} {ws : List α} (h : ws.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  rcases ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    <;> simp at h
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

private theorem rg_arr32_4_eq (p : BitVec 64) (w0 w1 w2 w3 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3) := by
  simp only [array]
  rw [show BitVec.ofNat 64 i32.bytes = 4#64 from rfl,
      show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
      show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem rg_arr32_8_eq (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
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

private theorem rg_mod32_64 {n : Nat} (h : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem rg_getD_eq {α : Type} [Inhabited α] {xs : List α} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem rg_cell3_load {c3Ptr : BitVec 64} {cells : List AtotalCadCell3Model}
    {i : Nat} (hi : i < cells.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dCell3ArrayAt c3Ptr cells ⋆ R) m) :
    VkCad3dCell3RoAt (c3Ptr + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) m := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dCell3At (c3Ptr + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) ⋆ _) m)
  let p := c3Ptr + BitVec.ofNat 64 (64 * i)
  rw [rg_arr32_8_eq, rg_arr32_4_eq] at hC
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

private theorem rg_cell3_store_keep_clos {c3Ptr idxBv : BitVec 64}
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
  rw [rg_arr32_4_eq] at hC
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
    (fun _ => rfl) (fun _ _ _ => rfl) hi]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h1 :
    ((array (t := i32) p _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      (cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) _ ⋆
       cell (t := i32) (p + 56#64) _ ⋆ cell (t := i32) (p + 60#64) _)) ⋆ _) _)
  rw [← hP52, ← hP56, ← hP60, ← rg_arr32_4_eq] at hCa
  dsimp only [p] at hCa; rw [hP] at hCa
  have hRg' : VkCad3dCell3InRange { cells[idx]'hi with keep3d := kp, inClosure := cl } :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.2.1, hkp, hcl⟩
  have hAt : VkCad3dCell3At (c3Ptr + BitVec.ofNat 64 (64 * idx))
      { cells[idx]'hi with keep3d := kp, inClosure := cl } ma := ⟨hRg', hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem rg_cell3_store_clos {c3Ptr idxBv : BitVec 64}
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
  rw [rg_arr32_4_eq] at hC
  have hP52 : p + 48#64 + 4#64 = p + 52#64 := by rw [BitVec.add_assoc]; rfl
  have hP56 : p + 48#64 + 8#64 = p + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hP60 : p + 48#64 + 12#64 = p + 60#64 := by rw [BitVec.add_assoc]; rfl
  rw [hP52, hP56, hP60] at hC
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 cl)
    (fperm% hF : (cell (t := i32) (p + 56#64) _ ⋆ _) m)
  refine ⟨s0, ?_⟩
  rw [vkCad3d_gen_arr_set (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl) hi]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h0 :
    ((array (t := i32) p _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      (cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) _ ⋆
       cell (t := i32) (p + 56#64) _ ⋆ cell (t := i32) (p + 60#64) _)) ⋆ _) _)
  rw [← hP52, ← hP56, ← hP60, ← rg_arr32_4_eq] at hCa
  dsimp only [p] at hCa; rw [hP] at hCa
  have hRg' : VkCad3dCell3InRange { cells[idx]'hi with inClosure := cl } :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2.2.2.2.2.1, hcl⟩
  have hAt : VkCad3dCell3At (c3Ptr + BitVec.ofNat 64 (64 * idx))
      { cells[idx]'hi with inClosure := cl } ma := ⟨hRg', hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem rg_bndFace_write_at {bfPtr idxBv : BitVec 64} {acc : List AtotalBndFaceModel}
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
  have hUn := vkCad3d_gen_slots_uncons (base := bfPtr) (s := 32)
    (Sl := fun q m => ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) q ws m)
    (S := VkCad3dU32x8Slots) (fun _ _ => rfl) hLt
  rw [hUn] at hm
  have hP : bfPtr + idxBv * 32#64 = bfPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨mA, mRest, hu, hdj, ⟨ws, hwL, hwA⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (bfPtr + BitVec.ofNat 64 (32 * acc.length)) ws mx) ⋆ _) m)
  rcases rg_list_len8 hwL with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [← hP, rg_arr32_8_eq] at hwA
  have hF := sep_iff.mpr ⟨mA, mRest, hu, hdj, hwA, hRest⟩
  let p := bfPtr + idxBv * 32#64
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bf.outId)
    (fperm% hF : (cell (t := i32) p _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bf.sheetId)
    (fperm% h0 : (cell (t := i32) (p + 4#64) _ ⋆ _) _)
  obtain ⟨s2, h2⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bf.surfId)
    (fperm% h1 : (cell (t := i32) (p + 8#64) _ ⋆ _) _)
  obtain ⟨s3, h3⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bf.cellIn)
    (fperm% h2 : (cell (t := i32) (p + 12#64) _ ⋆ _) _)
  obtain ⟨s4, h4⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bf.cellOut)
    (fperm% h3 : (cell (t := i32) (p + 16#64) _ ⋆ _) _)
  obtain ⟨s5, h5⟩ := vkCad3d_store_cell32 (BitVec.ofInt 32 bf.orient)
    (fperm% h4 : (cell (t := i32) (p + 20#64) _ ⋆ _) _)
  obtain ⟨s6, h6⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bf.uvLoopId)
    (fperm% h5 : (cell (t := i32) (p + 24#64) _ ⋆ _) _)
  obtain ⟨s7, h7⟩ := vkCad3d_store_cell32 bf.flags
    (fperm% h6 : (cell (t := i32) (p + 28#64) _ ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h5⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dBndFaceAt) (F := VkCad3dBndFaceArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl)]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h7 :
    ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆ cell (t := i32) (p + 8#64) _ ⋆
      cell (t := i32) (p + 12#64) _ ⋆ cell (t := i32) (p + 16#64) _ ⋆
      cell (t := i32) (p + 20#64) _ ⋆ cell (t := i32) (p + 24#64) _ ⋆
      cell (t := i32) (p + 28#64) _) ⋆ _) _)
  rw [← rg_arr32_8_eq] at hCa
  dsimp only [p] at hCa; rw [hP] at hCa
  have hAt : VkCad3dBndFaceAt (bfPtr + BitVec.ofNat 64 (32 * acc.length)) bf ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1, hRg.2.2.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem rg_regOutHdr_loads {p bfP twP : BitVec 64}
    {bC nB tC nT nK pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dRegOutHdrAt p bfP twP bC nB tC nT nK pad ⋆ R) m) :
    bC < 2 ^ 64 ∧ tC < 2 ^ 64 ∧
    loadVal m i64 p = some bfP ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 bC) := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, _, a3, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨a1, a3, loadVal_cell64 (fperm% hF : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m)⟩

private theorem rg_regOutHdr_store_bnd {p bfP twP : BitVec 64}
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

private theorem rg_flag_ok_iff (fl : BitVec 32) :
    ((fl &&& 1#32) ≠ 0#32 ∧ fl.toNat ≤ 7) ↔ ((fl &&& 1#32) = 1#32 ∧ fl.toNat ≤ 7) := by
  have hAnd : (fl &&& 1#32).toNat = fl.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro ⟨hne, hle⟩
    refine ⟨BitVec.eq_of_toNat_eq ?_, hle⟩
    have h0 : (fl &&& 1#32).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    rw [hAnd] at h0 ⊢; show fl.toNat % 2 = 1; omega
  · intro ⟨heq, hle⟩; exact ⟨by rw [heq]; decide, hle⟩

private theorem rg_classify_step (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op c : Nat) (hc : c < cells.length) :
    ((cells.take c).map (atotalClassifyCell base op) ++ cells.drop c).set c
      (atotalClassifyCell base op (cells[c]'hc)) =
    (cells.take (c + 1)).map (atotalClassifyCell base op) ++ cells.drop (c + 1) := by
  have hL : ((cells.take c).map (atotalClassifyCell base op)).length = c := by
    rw [List.length_map, List.length_take_of_le (by omega)]
  rw [List.drop_eq_getElem_cons hc, List.set_append]
  simp only [hL, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero,
    List.take_succ_eq_append_getElem hc, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append]

private theorem rg_prop_len (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) :
    (atotalPropagateClosure cells adjs).length = cells.length := by
  unfold atotalPropagateClosure
  induction adjs generalizing cells with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons]; rw [ih]; unfold atotalPropAdjStep; split <;> simp

private theorem rg_prop_take_succ (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) {a : Nat} (ha : a < adjs.length) :
    atotalPropagateClosure cells (adjs.take (a + 1)) =
      atotalPropAdjStep (atotalPropagateClosure cells (adjs.take a)) (adjs[a]'ha) := by
  unfold atotalPropagateClosure
  rw [List.take_succ_eq_append_getElem ha, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rg_prop_keep_base_sec (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) {i : Nat} (hi : i < cells.length) :
    let cl' := (atotalPropagateClosure cells adjs)[i]'(by rw [rg_prop_len]; exact hi)
    cl'.keep3d = (cells[i]'hi).keep3d ∧ cl'.baseId = (cells[i]'hi).baseId ∧
    cl'.isSection = (cells[i]'hi).isSection := by
  unfold atotalPropagateClosure
  induction adjs generalizing cells with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a rest ih =>
      simp only [List.foldl_cons]
      have hL : (atotalPropAdjStep cells a).length = cells.length := by
        unfold atotalPropAdjStep; split <;> simp
      have hR := ih (atotalPropAdjStep cells a) (by omega)
      refine ⟨hR.1.trans ?_, hR.2.1.trans ?_, hR.2.2.trans ?_⟩ <;>
        (unfold atotalPropAdjStep; split
         · by_cases hEq : a.lowCell = i
           · subst hEq
             rw [List.getElem_set_self (by rw [List.length_set]; exact hi)]; dsimp only
             rw [rg_getD_eq hi]
           · rw [List.getElem_set_ne hEq]
         · rfl)

private theorem rg_classify_keep_le1 (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op : Nat) (hOp : op ≤ 2)
    (hIn : ∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).inA ≤ 1 ∧ (cells[c]'hc).inB ≤ 1) :
    ∀ (c : Nat) (hc : c < (atotalClassifyOpenCells base cells op).length),
      ((atotalClassifyOpenCells base cells op)[c]'hc).keep3d ≤ 1 := by
  intro c hc
  have hc' : c < cells.length := by
    unfold atotalClassifyOpenCells at hc; rw [List.length_map] at hc; exact hc
  simp only [atotalClassifyOpenCells, List.getElem_map, atotalClassifyCell]
  split
  · have ⟨ha, hb⟩ := hIn c hc'
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;>
      rcases (by omega : (cells[c]'hc').inA = 0 ∨ (cells[c]'hc').inA = 1) with hA | hA <;>
      rcases (by omega : (cells[c]'hc').inB = 0 ∨ (cells[c]'hc').inB = 1) with hB | hB <;>
      simp [atotalBoolOpBit, hA, hB]
  · simp

private theorem rg_ite_pos {α : Type} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · exact absurd hp ‹_›

private theorem rg_ite_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by
  split
  · exact absurd ‹_› hp
  · rfl

private theorem rg_killed_take_succ (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) {c : Nat} (hc : c < cells.length) :
    vkCad3dCountKilledLow base (cells.take (c + 1)) =
      vkCad3dCountKilledLow base (cells.take c) +
        if ((base.getD (cells[c]'hc).baseId default).dim2 < 2 ∨
            (cells[c]'hc).isSection ≠ 0) ∧ (cells[c]'hc).inClosure = 0 then 1 else 0 := by
  unfold vkCad3dCountKilledLow
  rw [List.take_succ_eq_append_getElem hc, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : ((base.getD (cells[c]'hc).baseId default).dim2 < 2 ∨
      (cells[c]'hc).isSection ≠ 0) ∧ (cells[c]'hc).inClosure = 0
  · rw [rg_ite_pos (decide_eq_true h), rg_ite_pos h]; rfl
  · rw [rg_ite_neg (by rw [decide_eq_false h]; decide), rg_ite_neg h]; rfl

private theorem rg_extractAux_append (cells : List AtotalCadCell3Model)
    (s1 s2 : List AtotalSheetModel) (k : Nat) :
    atotalExtractRegBoundaryAux cells (s1 ++ s2) k =
      atotalExtractRegBoundaryAux cells s1 k ++
        atotalExtractRegBoundaryAux cells s2
          (k + (atotalExtractRegBoundaryAux cells s1 k).length) := by
  induction s1 generalizing k with
  | nil => simp [atotalExtractRegBoundaryAux]
  | cons sh rest ih =>
      simp only [List.cons_append, atotalExtractRegBoundaryAux]
      split
      · simp only [List.cons_append, List.length_cons]
        rw [ih (k + 1), show k + ((atotalExtractRegBoundaryAux cells rest (k + 1)).length + 1) =
          k + 1 + (atotalExtractRegBoundaryAux cells rest (k + 1)).length by omega]
      · exact ih k

private theorem rg_extract_take_succ (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) {s : Nat} (hs : s < sheets.length) :
    let sh := sheets[s]'hs
    let kb := (cells.getD sh.cellBelow default).keep3d
    let ka := (cells.getD sh.cellAbove default).keep3d
    let pre := atotalExtractRegBoundaryAux cells (sheets.take s) 0
    atotalExtractRegBoundaryAux cells (sheets.take (s + 1)) 0 =
      if kb ≠ ka then
        pre ++ [if kb = 1 then
          { outId := pre.length, sheetId := sh.sheetId, surfId := sh.surfId,
            cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
            uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
        else
          { outId := pre.length, sheetId := sh.sheetId, surfId := sh.surfId,
            cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
            uvLoopId := sh.uvLoopId, flags := atotalFlagActive }]
      else pre := by
  rw [List.take_succ_eq_append_getElem hs, rg_extractAux_append]
  simp only [Nat.zero_add, atotalExtractRegBoundaryAux]
  by_cases hNe : (cells.getD (sheets[s]'hs).cellBelow default).keep3d ≠
      (cells.getD (sheets[s]'hs).cellAbove default).keep3d
  · simp only [hNe, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, beq_iff_eq]
  · simp only [hNe, bne_iff_ne, ↓reduceIte, List.append_nil]

private theorem rg_boolOp_bv_eq (op ia ib : Nat) (ha : ia ≤ 1) (hb : ib ≤ 1) :
    (op = 0 → (BitVec.ofNat 64 ia ||| BitVec.ofNat 64 ib) =
      BitVec.ofNat 64 (atotalBoolOpBit op ia ib)) ∧
    (op = 1 → (BitVec.ofNat 64 ia &&& BitVec.ofNat 64 ib) =
      BitVec.ofNat 64 (atotalBoolOpBit op ia ib)) ∧
    (op = 2 → (BitVec.ofNat 64 ia &&& ((1 : BitVec 64) - BitVec.ofNat 64 ib)) =
      BitVec.ofNat 64 (atotalBoolOpBit op ia ib)) := by
  rcases (by omega : ia = 0 ∨ ia = 1) with rfl | rfl <;>
    rcases (by omega : ib = 0 ∨ ib = 1) with rfl | rfl <;>
    refine ⟨fun h => by subst h; decide, fun h => by subst h; decide,
            fun h => by subst h; decide⟩

private theorem rg_loop1_info (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (op c : Nat) (hcLt : c < cells.length) (hOpLe : op ≤ 2)
    (hInALe : (cells[c]'hcLt).inA ≤ 1) (hInBLe : (cells[c]'hcLt).inB ≤ 1) :
    let cur := (cells.take c).map (atotalClassifyCell base op) ++ cells.drop c
    let cl := cells[c]'hcLt
    let kpN := (atotalClassifyCell base op cl).keep3d
    cur.length = cells.length ∧
    cur[c]'(by dsimp only [cur]; rw [List.length_append, List.length_map,
      List.length_take_of_le (Nat.le_of_lt hcLt), List.length_drop]; omega) = cl ∧
    kpN ≤ 1 ∧ BitVec.setWidth 32 (BitVec.ofNat 64 kpN) = BitVec.ofNat 32 kpN ∧
    cur.set c { cur[c]'(by dsimp only [cur]; rw [List.length_append, List.length_map,
      List.length_take_of_le (Nat.le_of_lt hcLt), List.length_drop]; omega) with
      keep3d := kpN, inClosure := kpN } =
      (cells.take (c + 1)).map (atotalClassifyCell base op) ++ cells.drop (c + 1) := by
  have hLen : ((cells.take c).map (atotalClassifyCell base op) ++ cells.drop c).length =
      cells.length := by
    rw [List.length_append, List.length_map, List.length_take_of_le (Nat.le_of_lt hcLt),
      List.length_drop]; omega
  have hAt : ((cells.take c).map (atotalClassifyCell base op) ++ cells.drop c)[c]'(by omega) =
      cells[c]'hcLt := by
    have hT : ((cells.take c).map (atotalClassifyCell base op)).length = c := by
      rw [List.length_map, List.length_take_of_le (Nat.le_of_lt hcLt)]
    rw [List.getElem_append_right (by omega)]
    simp only [hT, Nat.sub_self, List.getElem_drop, Nat.add_zero]
  have hKp : (atotalClassifyCell base op (cells[c]'hcLt)).keep3d ≤ 1 := by
    dsimp only [atotalClassifyCell]; split
    · rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;>
        rcases (by omega : (cells[c]'hcLt).inA = 0 ∨ (cells[c]'hcLt).inA = 1) with hA | hA <;>
        rcases (by omega : (cells[c]'hcLt).inB = 0 ∨ (cells[c]'hcLt).inB = 1) with hB | hB <;>
        simp [atotalBoolOpBit, hA, hB]
    · simp
  refine ⟨hLen, hAt, hKp, BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega), ?_⟩
  have hClEq : { ((cells.take c).map (atotalClassifyCell base op) ++ cells.drop c)[c]'(by omega)
      with keep3d := (atotalClassifyCell base op (cells[c]'hcLt)).keep3d,
           inClosure := (atotalClassifyCell base op (cells[c]'hcLt)).keep3d } =
      atotalClassifyCell base op (cells[c]'hcLt) := by
    rw [hAt]; dsimp only [atotalClassifyCell]; split <;> rfl
  rw [hClEq]; exact rg_classify_step base cells op c hcLt

private theorem rg_loop3_cells_info (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) (op : Nat)
    (hOpLe : op ≤ 2)
    (hCellsOk : ∀ (k : Nat) (hk : k < cells.length),
      (cells[k]'hk).baseId < base.length ∧ (cells[k]'hk).inA ≤ 1 ∧ (cells[k]'hk).inB ≤ 1) :
    let cells' := atotalRegularizeBool3D base cells adjs op
    cells'.length = cells.length ∧
    (∀ (k : Nat) (hk : k < cells'.length), (cells'[k]'hk).keep3d ≤ 1) ∧
    (∀ (k : Nat) (hk : k < cells'.length), (cells'[k]'hk).baseId < base.length) := by
  let cells1 := atotalClassifyOpenCells base cells op
  have hL1 : cells1.length = cells.length := List.length_map _
  have hL : (atotalRegularizeBool3D base cells adjs op).length = cells.length := by
    dsimp only [atotalRegularizeBool3D]; rw [rg_prop_len, hL1]
  refine ⟨hL, fun k hk => ?_, fun k hk => ?_⟩
  · have hk1 : k < cells1.length := by omega
    have hP := rg_prop_keep_base_sec cells1 adjs hk1
    have hK := rg_classify_keep_le1 base cells op hOpLe
      (fun t ht => ⟨(hCellsOk t ht).2.1, (hCellsOk t ht).2.2⟩) k hk1
    change ((atotalPropagateClosure cells1 adjs)[k]'(by rw [rg_prop_len]; exact hk1)).keep3d ≤ 1
    rw [hP.1]; exact hK
  · have hk1 : k < cells1.length := by omega
    have hk0 : k < cells.length := by omega
    have hP := rg_prop_keep_base_sec cells1 adjs hk1
    have hB1 : (cells1[k]'hk1).baseId = (cells[k]'hk0).baseId := by
      change ((List.map (atotalClassifyCell base op) cells)[k]'(by
        rw [List.length_map]; exact hk0)).baseId = _
      rw [List.getElem_map]; unfold atotalClassifyCell; dsimp only; split <;> rfl
    change ((atotalPropagateClosure cells1 adjs)[k]'(by rw [rg_prop_len]; exact hk1)).baseId < _
    rw [hP.2.1, hB1]; exact (hCellsOk k hk0).1

private theorem rg_loop5_bf_eqs (preLen : Nat) (sh : AtotalSheetModel) (kb : Nat) :
    let bf : AtotalBndFaceModel :=
      if kb = 1 then
        { outId := preLen, sheetId := sh.sheetId, surfId := sh.surfId,
          cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
          uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
      else
        { outId := preLen, sheetId := sh.sheetId, surfId := sh.surfId,
          cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
          uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
    bf.outId = preLen ∧ bf.sheetId = sh.sheetId ∧ bf.surfId = sh.surfId ∧
    bf.uvLoopId = sh.uvLoopId ∧ bf.flags = atotalFlagActive ∧
    (kb = 1 → bf.cellIn = sh.cellBelow ∧ bf.cellOut = sh.cellAbove ∧ bf.orient = 1) ∧
    (kb ≠ 1 → bf.cellIn = sh.cellAbove ∧ bf.cellOut = sh.cellBelow ∧ bf.orient = -1) := by
  dsimp only; split <;> rename_i h <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun h1 => by first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h1 h,
      fun hne => by first | exact absurd h hne | exact ⟨rfl, rfl, rfl⟩⟩

private theorem rg_tr32_zext {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 x)) = BitVec.ofNat 32 x :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, vkCad3d_bv32_zext64_toNat x hx, BitVec.toNat_ofNat])

private theorem rg_loop5_next_le (cells' : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) (s2 : Nat) :
    (atotalExtractRegBoundaryAux cells' (sheets.take (s2 + 1)) 0).length ≤
      (atotalExtractRegBoundary cells' sheets).length := by
  dsimp only [atotalExtractRegBoundary]
  have hD := congrArg (fun l => (atotalExtractRegBoundaryAux cells' l 0).length)
    (List.take_append_drop (s2 + 1) sheets)
  rw [rg_extractAux_append, List.length_append] at hD; omega

/-! ## 2. Function `13`: `vkCad3d_regularize_and_extract_wp` -/

/-- 13. `brep_vkcad3d_regularize_and_extract`: exact Requicha `cl(int(RawOp))` & 2-chain bnd. -/
private theorem rg_fail_of_hold {c3Ptr routPtr bfPtr twPtr : BitVec 64}
    {cells cells' : List AtotalCadCell3Model} {bnd : List AtotalBndFaceModel}
    {bCap initNb tCap initNt initKill pad killed : Nat} {ok : Prop}
    {R : Mem 64 → Prop} {mR : Mem 64} {Q : Post [i64]} (hRm : R mR)
    (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ ok) →
      (rc = 1#64 →
        (VkCad3dCell3ArrayAt c3Ptr cells' ⋆
         VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap bnd.length tCap initNt killed pad ⋆
         VkCad3dBndFaceArrayAt bfPtr bnd ⋆
         VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * bnd.length)) (bCap - bnd.length) ⋆
         R) m') →
      (rc ≠ 1#64 → ∃ cs : List AtotalCadCell3Model, cs.length = cells.length ∧
        (VkCad3dCell3ArrayAt c3Ptr cs ⋆
         VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆
         VkCad3dU32x8Slots bfPtr bCap ⋆ R) m') → Q (rc, ()) m')) :
    VkCad3dHold (∀ (rc : BitVec 64) (cs : List AtotalCadCell3Model) (m' : Mem 64),
      (rc = 5#64 ∨ rc = 6#64) → ¬ ok → cs.length = cells.length →
      (VkCad3dCell3ArrayAt c3Ptr cs ⋆
       VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆
       VkCad3dU32x8Slots bfPtr bCap ⋆ Eq mR) m' → Q (rc, ()) m') :=
  ⟨fun rc cs m' hRc hN hL hm' =>
    have hW := vkCad3d_sep_eq_weaken (fperm% hm' :
      ((VkCad3dCell3ArrayAt c3Ptr cs ⋆
        VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆
        VkCad3dU32x8Slots bfPtr bCap) ⋆ Eq mR) m') hRm
    hHold.val rc m' (Or.inr hRc)
      ⟨fun h1 => by rcases hRc with rfl | rfl <;> exact absurd h1 (by decide),
       fun hOk => absurd hOk hN⟩
      (fun h1 => by rcases hRc with rfl | rfl <;> exact absurd h1 (by decide))
      (fun _ => ⟨cs, hL, by fperm hW⟩)⟩

private theorem rg_loop1_prep {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {op : Nat} {c3Ptr c : BitVec 64}
    {P : Mem 64 → Prop} {ml1 : Mem 64} (hcLt : c.toNat < cells.length)
    (hm1 : (VkCad3dCell3ArrayAt c3Ptr
      ((cells.take c.toNat).map (atotalClassifyCell base op) ++ cells.drop c.toNat) ⋆ P) ml1) :
    let cur := (cells.take c.toNat).map (atotalClassifyCell base op) ++ cells.drop c.toNat
    let cl := cells[c.toNat]'hcLt
    cur.length = cells.length ∧
    VkCad3dCell3RoAt (c3Ptr + c * 64#64) cl ml1 := by
  have hcLe : c.toNat ≤ cells.length := Nat.le_of_lt hcLt
  have hCurLen : ((cells.take c.toNat).map (atotalClassifyCell base op) ++
      cells.drop c.toNat).length = cells.length := by
    rw [List.length_append, List.length_map, List.length_take_of_le hcLe, List.length_drop]; omega
  have hCurAt : ((cells.take c.toNat).map (atotalClassifyCell base op) ++
      cells.drop c.toNat)[c.toNat]'(by omega) = cells[c.toNat]'hcLt := by
    have hT : ((cells.take c.toNat).map (atotalClassifyCell base op)).length = c.toNat := by
      rw [List.length_map, List.length_take_of_le hcLe]
    rw [List.getElem_append_right (by omega)]
    simp only [hT, Nat.sub_self, List.getElem_drop, Nat.add_zero]
  have hCL := rg_cell3_load (i := c.toNat) (by omega) hm1
  rw [hCurAt, ← vkCad3d_bv64_mul_off c3Ptr c 64] at hCL
  exact ⟨hCurLen, hCL⟩

private theorem rg_loop1_bool_prep {base : List AtotalBaseCell2DModel}
    {cl : AtotalCadCell3Model} {op : Nat} {hBidLt : cl.baseId < base.length}
    (hd2Eq : (base[cl.baseId]'hBidLt).dim2 = 2) (hSec0 : cl.isSection = 0)
    (hInALe : cl.inA ≤ 1) (hInBLe : cl.inB ≤ 1)
    (hInAZ : (BitVec.setWidth 64 (BitVec.ofNat 32 cl.inA)).toNat = cl.inA)
    (hInBZ : (BitVec.setWidth 64 (BitVec.ofNat 32 cl.inB)).toNat = cl.inB) :
    (atotalClassifyCell base op cl).keep3d = atotalBoolOpBit op cl.inA cl.inB ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 cl.inA) = BitVec.ofNat 64 cl.inA ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 cl.inB) = BitVec.ofNat 64 cl.inB := by
  refine ⟨by dsimp only [atotalClassifyCell]; rw [rg_getD_eq hBidLt]
             simp only [hd2Eq, hSec0, beq_self_eq_true, Bool.and_self, ↓reduceIte],
    BitVec.eq_of_toNat_eq (by rw [hInAZ, vkCad3d_bv64_ofNat_toNat (by omega)]),
    BitVec.eq_of_toNat_eq (by rw [hInBZ, vkCad3d_bv64_ofNat_toNat (by omega)])⟩

private theorem rg_loop2_prop_eqs {cur : List AtotalCadCell3Model} {ad : AtotalCadAdjModel}
    (hlcLt : ad.lowCell < cur.length) (hocLt : ad.openCell < cur.length) :
    ((cur[ad.openCell]'hocLt).keep3d ≠ 0 →
      atotalPropAdjStep cur ad =
        cur.set ad.lowCell { cur[ad.lowCell]'hlcLt with inClosure := 1 }) ∧
    ((cur[ad.openCell]'hocLt).keep3d = 0 → atotalPropAdjStep cur ad = cur) := by
  refine ⟨fun hNe => by
      unfold atotalPropAdjStep; rw [rg_getD_eq hocLt, rg_getD_eq hlcLt]; simp [hNe],
    fun h0 => by unfold atotalPropAdjStep; rw [rg_getD_eq hocLt]; simp [h0]⟩

private theorem rg_loop4_sheet_wf {cells' : List AtotalCadCell3Model}
    {sh : AtotalSheetModel} {ncBv s : BitVec 64} {nc : Nat} (hLen : cells'.length = nc)
    (hNc : ncBv.toNat = nc)
    (hsid32 : sh.sheetId < 2 ^ 32) (hcid32 : sh.cellId < 2 ^ 32)
    (hcb32 : sh.cellBelow < 2 ^ 32) (hca32 : sh.cellAbove < 2 ^ 32)
    (hSidO : BitVec.setWidth 64 (BitVec.ofNat 32 sh.sheetId) = s)
    (hCidO : ¬ ncBv.toNat ≤ sh.cellId % 2 ^ 32 % 2 ^ 64)
    (hCbO : ¬ ncBv.toNat ≤ sh.cellBelow % 2 ^ 32 % 2 ^ 64)
    (hCaO : ¬ ncBv.toNat ≤ sh.cellAbove % 2 ^ 32 % 2 ^ 64)
    (hNeO : ¬ BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow) =
      BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove))
    (hUvO : ¬ BitVec.ofNat 32 sh.uvLoopId = 0)
    (hFl1O : ¬ (sh.flags &&& 1#32) = 0#32)
    (hFl7O : ¬ (7 : BitVec 64).toNat < sh.flags.toNat % 2 ^ 64) :
    sh.cellBelow < cells'.length ∧ sh.cellAbove < cells'.length ∧
    AtotalSheetWf cells'.length s.toNat sh := by
  have hFlZ : sh.flags.toNat % 2 ^ 64 = sh.flags.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans sh.flags.isLt (by decide))
  have h7N : (7 : BitVec 64).toNat = 7 := rfl
  have hFlOk := (rg_flag_ok_iff sh.flags).mp ⟨hFl1O, by rw [hFlZ, h7N] at hFl7O; omega⟩
  have hsidZ := vkCad3d_bv32_zext64_toNat sh.sheetId hsid32
  have hcbZ := vkCad3d_bv32_zext64_toNat sh.cellBelow hcb32
  have hcaZ := vkCad3d_bv32_zext64_toNat sh.cellAbove hca32
  have hcidM := rg_mod32_64 hcid32; have hcbM := rg_mod32_64 hcb32
  have hcaM := rg_mod32_64 hca32
  have hCbLt : sh.cellBelow < cells'.length := by rw [hcbM, hNc] at hCbO; omega
  have hCaLt : sh.cellAbove < cells'.length := by rw [hcaM, hNc] at hCaO; omega
  exact ⟨hCbLt, hCaLt,
    ⟨by have := congrArg BitVec.toNat hSidO; rw [hsidZ] at this; exact this,
     by rw [hcidM, hNc] at hCidO; omega, hCbLt, hCaLt,
     fun hEq => hNeO (BitVec.eq_of_toNat_eq (by rw [hcbZ, hcaZ, hEq])),
     fun h0 => hUvO (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)), hFlOk.1, hFlOk.2⟩⟩

private theorem rg_cells_pair_load {c3Ptr : BitVec 64} {cells' : List AtotalCadCell3Model}
    {cb ca : Nat} {P : Mem 64 → Prop} {mx : Mem 64}
    (hcb32 : cb < 2 ^ 32) (hca32 : ca < 2 ^ 32)
    (hCbLt : cb < cells'.length) (hCaLt : ca < cells'.length)
    (hm : (VkCad3dCell3ArrayAt c3Ptr cells' ⋆ P) mx) :
    VkCad3dCell3RoAt (c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 cb) * 64#64)
      (cells'[cb]'hCbLt) mx ∧
    VkCad3dCell3RoAt (c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 ca) * 64#64)
      (cells'[ca]'hCaLt) mx := by
  have hLb := rg_cell3_load hCbLt hm; have hLa := rg_cell3_load hCaLt hm
  rw [← show c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 cb) * 64#64 =
      c3Ptr + BitVec.ofNat 64 (64 * cb) by
        rw [vkCad3d_bv64_mul_off, vkCad3d_bv32_zext64_toNat _ hcb32]] at hLb
  rw [← show c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 ca) * 64#64 =
      c3Ptr + BitVec.ofNat 64 (64 * ca) by
        rw [vkCad3d_bv64_mul_off, vkCad3d_bv32_zext64_toNat _ hca32]] at hLa
  exact ⟨hLb, hLa⟩

private abbrev RgBndFace (preLen : Nat) (sh : AtotalSheetModel) (kb : Nat) :
    AtotalBndFaceModel :=
  if kb = 1 then
    { outId := preLen, sheetId := sh.sheetId, surfId := sh.surfId,
      cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
      uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
  else
    { outId := preLen, sheetId := sh.sheetId, surfId := sh.surfId,
      cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
      uvLoopId := sh.uvLoopId, flags := atotalFlagActive }

private theorem rg_loop5_emit_prep {cells' : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {s2 outI : BitVec 64} {bCap : Nat}
    (hs2Lt : s2.toNat < sheets.length)
    (hCbLt : (sheets[s2.toNat]'hs2Lt).cellBelow < cells'.length)
    (hCaLt : (sheets[s2.toNat]'hs2Lt).cellAbove < cells'.length)
    (hNe : (cells'[(sheets[s2.toNat]'hs2Lt).cellBelow]'hCbLt).keep3d ≠
      (cells'[(sheets[s2.toNat]'hs2Lt).cellAbove]'hCaLt).keep3d)
    (hOutI : outI.toNat = (atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0).length)
    (hBndFit : (atotalExtractRegBoundary cells' sheets).length ≤ bCap)
    (hbCMax : bCap ≤ vkCad3dMaxSheets) :
    let sh := sheets[s2.toNat]'hs2Lt
    let pre := atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0
    let preNext := atotalExtractRegBoundaryAux cells' (sheets.take (s2.toNat + 1)) 0
    let kb := (cells'[sh.cellBelow]'hCbLt).keep3d
    preNext = pre ++ [RgBndFace pre.length sh kb] ∧ pre.length < bCap ∧
    (outI + 1#64).toNat = outI.toNat + 1 ∧
    BitVec.setWidth 32 outI = BitVec.ofNat 32 pre.length := by
  have hStep := rg_extract_take_succ cells' sheets hs2Lt; dsimp only at hStep
  rw [rg_getD_eq hCbLt, rg_getD_eq hCaLt, rg_ite_pos hNe] at hStep
  have hL := rg_loop5_next_le cells' sheets s2.toNat
  have hLtCap : (atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0).length < bCap := by
    have hP : (atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0).length + 1 =
        (atotalExtractRegBoundaryAux cells' (sheets.take (s2.toNat + 1)) 0).length := by
      rw [hStep]; simp
    unfold atotalExtractRegBoundary at hL hBndFit; omega
  exact ⟨hStep, hLtCap,
    vkCad3d_bv64_add1_toNat (x := outI) (by unfold vkCad3dMaxSheets at hbCMax; omega),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hOutI, BitVec.toNat_ofNat])⟩

private theorem rg_loop5_skip_eq {cells' : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {s2 : BitVec 64} (hs2Lt : s2.toNat < sheets.length)
    (hCbLt : (sheets[s2.toNat]'hs2Lt).cellBelow < cells'.length)
    (hCaLt : (sheets[s2.toNat]'hs2Lt).cellAbove < cells'.length)
    (hKb32 : (cells'[(sheets[s2.toNat]'hs2Lt).cellBelow]'hCbLt).keep3d < 2 ^ 32)
    (hKa32 : (cells'[(sheets[s2.toNat]'hs2Lt).cellAbove]'hCaLt).keep3d < 2 ^ 32)
    (hc : BitVec.setWidth 64
        (BitVec.ofNat 32 (cells'[(sheets[s2.toNat]'hs2Lt).cellBelow]'hCbLt).keep3d) =
      BitVec.setWidth 64
        (BitVec.ofNat 32 (cells'[(sheets[s2.toNat]'hs2Lt).cellAbove]'hCaLt).keep3d)) :
    atotalExtractRegBoundaryAux cells' (sheets.take (s2.toNat + 1)) 0 =
      atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0 := by
  have hEq : (cells'[(sheets[s2.toNat]'hs2Lt).cellBelow]'hCbLt).keep3d =
      (cells'[(sheets[s2.toNat]'hs2Lt).cellAbove]'hCaLt).keep3d := by
    have := congrArg BitVec.toNat hc
    rw [vkCad3d_bv32_zext64_toNat _ hKb32, vkCad3d_bv32_zext64_toNat _ hKa32] at this
    exact this
  have hStep := rg_extract_take_succ cells' sheets hs2Lt; dsimp only at hStep
  rw [rg_getD_eq hCbLt, rg_getD_eq hCaLt, rg_ite_neg (by omega)] at hStep
  exact hStep

private theorem rg_loop1_cell_finish {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {op : Nat} {basePtr nbBv c : BitVec 64} {mR : Mem 64}
    (hcLt : c.toNat < cells.length) (hOpLe : op ≤ 2) (hNb : nbBv.toNat = base.length)
    (hRg : VkCad3dCell3InRange (cells[c.toNat]'hcLt))
    (hBidO : ¬ nbBv.toNat ≤ (cells[c.toNat]'hcLt).baseId % 2 ^ 32 % 2 ^ 64)
    (hInAO : ¬ (1 : BitVec 64).toNat < (cells[c.toNat]'hcLt).inA % 2 ^ 32 % 2 ^ 64)
    (hInBO : ¬ (1 : BitVec 64).toNat < (cells[c.toNat]'hcLt).inB % 2 ^ 32 % 2 ^ 64)
    (hBaseRo : ∀ (i : Nat) (hi : i < base.length),
      VkCad3dBaseCell2DRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) mR) :
    let cl := cells[c.toNat]'hcLt
    let cur := (cells.take c.toNat).map (atotalClassifyCell base op) ++ cells.drop c.toNat
    let kpN := (atotalClassifyCell base op cl).keep3d
    ∃ (hBidLt : cl.baseId < base.length),
      cl.inA ≤ 1 ∧ cl.inB ≤ 1 ∧
      loadVal mR i32
        (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 cl.baseId) * 32#64 + 4#64) =
        some (BitVec.ofNat 32 (base[cl.baseId]'hBidLt).dim2) ∧
      (BitVec.setWidth 64 (BitVec.ofNat 32 (base[cl.baseId]'hBidLt).dim2)).toNat =
        (base[cl.baseId]'hBidLt).dim2 ∧
      kpN < 2 ^ 32 ∧
      BitVec.setWidth 32 (BitVec.ofNat 64 kpN) = BitVec.ofNat 32 kpN ∧
      cur.set c.toNat { cur[c.toNat]'(by rw [List.length_append, List.length_map,
          List.length_take_of_le (Nat.le_of_lt hcLt), List.length_drop]; omega) with
        keep3d := kpN, inClosure := kpN } =
      (cells.take (c.toNat + 1)).map (atotalClassifyCell base op) ++
        cells.drop (c.toNat + 1) := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have hBidM := rg_mod32_64 hRg.2.1
  have hInAM := rg_mod32_64 hRg.2.2.2.2.2.2.1
  have hInBM := rg_mod32_64 hRg.2.2.2.2.2.2.2.1
  have hBidLt : (cells[c.toNat]'hcLt).baseId < base.length := by rw [hBidM, hNb] at hBidO; omega
  have hInALe : (cells[c.toNat]'hcLt).inA ≤ 1 := by rw [hInAM, h1N] at hInAO; omega
  have hInBLe : (cells[c.toNat]'hcLt).inB ≤ 1 := by rw [hInBM, h1N] at hInBO; omega
  obtain ⟨_, hd232, _, _, _, _, _, ld2, _, _, _, _, _⟩ :=
    hBaseRo (cells[c.toNat]'hcLt).baseId hBidLt
  have hBidZ := vkCad3d_bv32_zext64_toNat _ hRg.2.1
  rw [← show basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 (cells[c.toNat]'hcLt).baseId) * 32#64 =
      basePtr + BitVec.ofNat 64 (32 * (cells[c.toNat]'hcLt).baseId) by
        rw [vkCad3d_bv64_mul_off, hBidZ]] at ld2
  obtain ⟨_, _, hKpLe, hTrKp, hSetEq⟩ :=
    rg_loop1_info base cells op c.toNat hcLt hOpLe hInALe hInBLe
  exact ⟨hBidLt, hInALe, hInBLe, ld2, vkCad3d_bv32_zext64_toNat _ hd232,
    by omega, hTrKp, hSetEq⟩

private theorem rg_loop3_cell_prep {base : List AtotalBaseCell2DModel}
    {cells' : List AtotalCadCell3Model} {basePtr c3Ptr c3 : BitVec 64}
    {P : Mem 64 → Prop} {ml2 mR : Mem 64}
    (hc3Lt : c3.toNat < cells'.length)
    (hBid3Lt : (cells'[c3.toNat]'hc3Lt).baseId < base.length)
    (hm2 : (VkCad3dCell3ArrayAt c3Ptr cells' ⋆ P) ml2)
    (hBaseRo : ∀ (i : Nat) (hi : i < base.length),
      VkCad3dBaseCell2DRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) mR) :
    let cl3 := cells'[c3.toNat]'hc3Lt
    VkCad3dCell3RoAt (c3Ptr + c3 * 64#64) cl3 ml2 ∧
    loadVal mR i32
      (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 cl3.baseId) * 32#64 + 4#64) =
      some (BitVec.ofNat 32 (base[cl3.baseId]'hBid3Lt).dim2) ∧
    (base[cl3.baseId]'hBid3Lt).dim2 % 2 ^ 32 % 2 ^ 64 = (base[cl3.baseId]'hBid3Lt).dim2 ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 cl3.isSection)).toNat = cl3.isSection := by
  have hC3L := rg_cell3_load hc3Lt hm2
  rw [← vkCad3d_bv64_mul_off c3Ptr c3 64] at hC3L
  obtain ⟨_, hd232, _, _, _, _, _, ld2_3, _, _, _, _, _⟩ :=
    hBaseRo (cells'[c3.toNat]'hc3Lt).baseId hBid3Lt
  rw [← show basePtr +
      BitVec.setWidth 64 (BitVec.ofNat 32 (cells'[c3.toNat]'hc3Lt).baseId) * 32#64 =
      basePtr + BitVec.ofNat 64 (32 * (cells'[c3.toNat]'hc3Lt).baseId) by
        rw [vkCad3d_bv64_mul_off, vkCad3d_bv32_zext64_toNat _ hC3L.1.2.1]] at ld2_3
  exact ⟨hC3L, ld2_3, rg_mod32_64 hd232,
    vkCad3d_bv32_zext64_toNat _ hC3L.1.2.2.2.1⟩

private theorem rg_loop5_finish_prep {base : List AtotalBaseCell2DModel}
    {cells' : List AtotalCadCell3Model} {sheets : List AtotalSheetModel}
    {c3Ptr routPtr bfPtr twPtr outI kil : BitVec 64}
    {bCap initNb tCap initNt initKill pad : Nat} {R : Mem 64 → Prop} {mR ml5 : Mem 64}
    (hOutI : outI.toNat = (atotalExtractRegBoundary cells' sheets).length)
    (hKilEq : kil.toNat = vkCad3dCountKilledLow base cells') (hRm : R mR)
    (hm5 : (VkCad3dCell3ArrayAt c3Ptr cells' ⋆
      VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆
      VkCad3dBndFaceArrayAt bfPtr (atotalExtractRegBoundary cells' sheets) ⋆
      VkCad3dU32x8Slots
        (bfPtr + BitVec.ofNat 64 (32 * (atotalExtractRegBoundary cells' sheets).length))
        (bCap - (atotalExtractRegBoundary cells' sheets).length) ⋆ Eq mR) ml5) :
    let bnd := atotalExtractRegBoundary cells' sheets
    let killed := vkCad3dCountKilledLow base cells'
    let m1 := storeMem ml5 i64 (routPtr + 16#64) outI
    let m2 := storeMem m1 i64 (routPtr + 48#64) kil
    storeOk ml5 i64 (routPtr + 16#64) ∧
    storeOk m1 i64 (routPtr + 48#64) ∧
    (VkCad3dCell3ArrayAt c3Ptr cells' ⋆
     VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap bnd.length tCap initNt killed pad ⋆
     VkCad3dBndFaceArrayAt bfPtr bnd ⋆
     VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * bnd.length)) (bCap - bnd.length) ⋆ R) m2 := by
  have hBnd64 : (atotalExtractRegBoundary cells' sheets).length < 2 ^ 64 := by
    have := outI.isLt; omega
  have hKil64 : vkCad3dCountKilledLow base cells' < 2 ^ 64 := by
    have := kil.isLt; omega
  have hOutEq : outI = BitVec.ofNat 64 (atotalExtractRegBoundary cells' sheets).length :=
    BitVec.eq_of_toNat_eq (by rw [hOutI, vkCad3d_bv64_ofNat_toNat hBnd64])
  have hKilBv : kil = BitVec.ofNat 64 (vkCad3dCountKilledLow base cells') :=
    BitVec.eq_of_toNat_eq (by rw [hKilEq, vkCad3d_bv64_ofNat_toNat hKil64])
  obtain ⟨stB, stK, hmFin⟩ := rg_regOutHdr_store_bnd
    (newNb := (atotalExtractRegBoundary cells' sheets).length)
    (newNk := vkCad3dCountKilledLow base cells') hBnd64 hKil64
    (fperm% hm5 : (VkCad3dRegOutHdrAt routPtr _ _ _ _ _ _ _ _ ⋆ _) ml5)
  rw [← hOutEq] at stK hmFin; rw [← hKilBv] at hmFin
  have hFinR := vkCad3d_sep_eq_weaken (fperm% hmFin :
    ((VkCad3dCell3ArrayAt c3Ptr cells' ⋆
      VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap
        (atotalExtractRegBoundary cells' sheets).length tCap initNt
        (vkCad3dCountKilledLow base cells') pad ⋆
      VkCad3dBndFaceArrayAt bfPtr (atotalExtractRegBoundary cells' sheets) ⋆
      VkCad3dU32x8Slots
        (bfPtr + BitVec.ofNat 64 (32 * (atotalExtractRegBoundary cells' sheets).length))
        (bCap - (atotalExtractRegBoundary cells' sheets).length)) ⋆ Eq mR) _) hRm
  exact ⟨stB, stK, by fperm hFinR⟩

private theorem rg_entry_bounds {nbBv ncBv : BitVec 64}
    {nb nc na ns op bCap : Nat} (hNb : nbBv.toNat = nb) (hNc : ncBv.toNat = nc)
    (hop64 : op < 2 ^ 64) (hna64 : na < 2 ^ 64) (hns64 : ns < 2 ^ 64) (hbC64 : bCap < 2 ^ 64)
    (h1 : ¬ (2 : BitVec 64).toNat < op % 2 ^ 64) (h2 : ¬ nbBv = 0)
    (h3 : ¬ (4096 : BitVec 64).toNat < nbBv.toNat) (h4 : ¬ ncBv = 0)
    (h5 : ¬ (16384 : BitVec 64).toNat < ncBv.toNat)
    (h6 : ¬ (16384 : BitVec 64).toNat < na % 2 ^ 64)
    (h7 : ¬ (16384 : BitVec 64).toNat < ns % 2 ^ 64)
    (h8 : ¬ (16384 : BitVec 64).toNat < bCap % 2 ^ 64) :
    op ≤ 2 ∧ 1 ≤ nb ∧ nb ≤ vkCad3dMaxBase ∧ 1 ≤ nc ∧ nc ≤ vkCad3dMaxCells ∧
    na ≤ vkCad3dMaxAdjs ∧ ns ≤ vkCad3dMaxSheets ∧ bCap ≤ vkCad3dMaxSheets := by
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h4kN : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16kN : (16384 : BitVec 64).toNat = 16384 := rfl
  rw [Nat.mod_eq_of_lt hop64, h2N] at h1
  rw [Nat.mod_eq_of_lt hna64, h16kN] at h6
  rw [Nat.mod_eq_of_lt hns64, h16kN] at h7
  rw [Nat.mod_eq_of_lt hbC64, h16kN] at h8
  rw [h4kN, hNb] at h3; rw [h16kN, hNc] at h5
  unfold vkCad3dMaxBase vkCad3dMaxCells vkCad3dMaxAdjs vkCad3dMaxSheets
  exact ⟨by omega,
    Nat.pos_of_ne_zero fun h0 => h2 (BitVec.eq_of_toNat_eq (by rw [hNb, h0]; rfl)), by omega,
    Nat.pos_of_ne_zero fun h0 => h4 (BitVec.eq_of_toNat_eq (by rw [hNc, h0]; rfl)), by omega,
    by omega, by omega, by omega⟩

private abbrev RgOk (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel) (op bCap : Nat) : Prop :=
  let cells' := atotalRegularizeBool3D base cells adjs op
  let bnd := atotalExtractRegBoundary cells' sheets
  op ≤ 2 ∧ 1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧
  1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
  adjs.length ≤ vkCad3dMaxAdjs ∧ sheets.length ≤ vkCad3dMaxSheets ∧ bCap ≤ vkCad3dMaxSheets ∧
  (∀ (c : Nat) (hc : c < cells.length),
    (cells[c]'hc).baseId < base.length ∧ (cells[c]'hc).inA ≤ 1 ∧ (cells[c]'hc).inB ≤ 1) ∧
  (∀ (a : Nat) (ha : a < adjs.length),
    (adjs[a]'ha).lowCell < cells.length ∧ (adjs[a]'ha).openCell < cells.length) ∧
  AtotalSheetsWf cells' sheets ∧ bnd.length ≤ bCap

private theorem rg_loop5_bf_ranges {sh : AtotalSheetModel}
    {preLen bCap kb : Nat} (hLtCap : preLen < bCap) (hbCMax : bCap ≤ vkCad3dMaxSheets)
    (hsid32 : sh.sheetId < 2 ^ 32) (hsfid32 : sh.surfId < 2 ^ 32)
    (hcb32 : sh.cellBelow < 2 ^ 32) (hca32 : sh.cellAbove < 2 ^ 32)
    (huv32 : sh.uvLoopId < 2 ^ 32) :
    let bf := RgBndFace preLen sh kb
    bf.outId < 2 ^ 32 ∧ bf.sheetId < 2 ^ 32 ∧ bf.surfId < 2 ^ 32 ∧
    bf.cellIn < 2 ^ 32 ∧ bf.cellOut < 2 ^ 32 ∧ vkCad3dInI32 bf.orient ∧
    bf.uvLoopId < 2 ^ 32 := by
  dsimp only [RgBndFace]; unfold vkCad3dMaxSheets at hbCMax
  split <;> dsimp only <;>
    exact ⟨by omega, hsid32, hsfid32, by omega, by omega, by unfold vkCad3dInI32; omega, huv32⟩

private theorem rg_loop2_oc_load {c3Ptr ncBv : BitVec 64} {cur : List AtotalCadCell3Model}
    {ad : AtotalCadAdjModel} {P : Mem 64 → Prop} {ml2 : Mem 64} {nc : Nat}
    (hCurLen : cur.length = nc) (hNc : ncBv.toNat = nc)
    (hlc32 : ad.lowCell < 2 ^ 32) (hoc32 : ad.openCell < 2 ^ 32)
    (hlcO : ¬ ncBv.toNat ≤ ad.lowCell % 2 ^ 32 % 2 ^ 64)
    (hocO : ¬ ncBv.toNat ≤ ad.openCell % 2 ^ 32 % 2 ^ 64)
    (hm2 : (VkCad3dCell3ArrayAt c3Ptr cur ⋆ P) ml2) :
    ∃ (hlcLt : ad.lowCell < nc) (hocLt : ad.openCell < nc),
      let hlcC : ad.lowCell < cur.length := by omega
      let hocC : ad.openCell < cur.length := by omega
      (cur[ad.openCell]'hocC).keep3d < 2 ^ 32 ∧
      loadVal ml2 i32
        (c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.openCell) * 64#64 + 52#64) =
        some (BitVec.ofNat 32 (cur[ad.openCell]'hocC).keep3d) ∧
      ((cur[ad.openCell]'hocC).keep3d ≠ 0 →
        atotalPropAdjStep cur ad =
          cur.set ad.lowCell { cur[ad.lowCell]'hlcC with inClosure := 1 }) ∧
      ((cur[ad.openCell]'hocC).keep3d = 0 → atotalPropAdjStep cur ad = cur) := by
  have hlcM := rg_mod32_64 hlc32; have hocM := rg_mod32_64 hoc32
  have hlcLt : ad.lowCell < nc := by rw [hlcM, hNc] at hlcO; omega
  have hocLt : ad.openCell < nc := by rw [hocM, hNc] at hocO; omega
  have hOcL := rg_cell3_load (i := ad.openCell) (by omega) hm2
  rw [← show c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 ad.openCell) * 64#64 =
      c3Ptr + BitVec.ofNat 64 (64 * ad.openCell) by
        rw [vkCad3d_bv64_mul_off, vkCad3d_bv32_zext64_toNat _ hoc32]] at hOcL
  have hPropE := rg_loop2_prop_eqs (by omega : ad.lowCell < cur.length)
    (by omega : ad.openCell < cur.length)
  exact ⟨hlcLt, hocLt, hOcL.1.2.2.2.2.2.2.2.2.2.2.2.1,
    hOcL.2.2.2.2.2.2.2.2.2.2.2.2.1, hPropE.1, hPropE.2⟩

private theorem rg_loop4_fail_not_ok {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    {sheets : List AtotalSheetModel} {op bCap : Nat} {ncBv s : BitVec 64}
    (hNc : ncBv.toNat = cells.length) (hsLt : s.toNat < sheets.length)
    (hsid32 : (sheets[s.toNat]'hsLt).sheetId < 2 ^ 32)
    (hcid32 : (sheets[s.toNat]'hsLt).cellId < 2 ^ 32)
    (hcb32 : (sheets[s.toNat]'hsLt).cellBelow < 2 ^ 32)
    (hca32 : (sheets[s.toNat]'hsLt).cellAbove < 2 ^ 32)
    (huv32 : (sheets[s.toNat]'hsLt).uvLoopId < 2 ^ 32)
    (hCells'Len : (atotalRegularizeBool3D base cells adjs op).length = cells.length) :
    let sh := sheets[s.toNat]'hsLt
    (BitVec.setWidth 64 (BitVec.ofNat 32 sh.sheetId) ≠ s →
      ¬ RgOk base cells adjs sheets op bCap) ∧
    (ncBv.toNat ≤ sh.cellId % 2 ^ 32 % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) ∧
    (ncBv.toNat ≤ sh.cellBelow % 2 ^ 32 % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) ∧
    (ncBv.toNat ≤ sh.cellAbove % 2 ^ 32 % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow) =
      BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove) →
      ¬ RgOk base cells adjs sheets op bCap) ∧
    (BitVec.ofNat 32 sh.uvLoopId = 0 → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((sh.flags &&& 1#32) = 0#32 → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((7 : BitVec 64).toNat < sh.flags.toNat % 2 ^ 64 →
      ¬ RgOk base cells adjs sheets op bCap) := by
  have hsidZ := vkCad3d_bv32_zext64_toNat _ hsid32
  have hcidM := rg_mod32_64 hcid32; have hcbM := rg_mod32_64 hcb32
  have hcaM := rg_mod32_64 hca32
  have hcbZ := vkCad3d_bv32_zext64_toNat _ hcb32
  have hcaZ := vkCad3d_bv32_zext64_toNat _ hca32
  have hFlZ : (sheets[s.toNat]'hsLt).flags.toNat % 2 ^ 64 = (sheets[s.toNat]'hsLt).flags.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans (sheets[s.toNat]'hsLt).flags.isLt (by decide))
  have h7N : (7 : BitVec 64).toNat = 7 := rfl
  refine ⟨fun hc h => hc (BitVec.eq_of_toNat_eq (by
      rw [hsidZ]; exact (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).1)),
    fun hc h => by
      have := (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.1
      rw [hcidM, hNc] at hc; omega,
    fun hc h => by
      have := (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.2.1
      rw [hcbM, hNc] at hc; omega,
    fun hc h => by
      have := (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.2.2.1
      rw [hcaM, hNc] at hc; omega,
    fun hc h => by
      have hne := (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.2.2.2.1
      have := congrArg BitVec.toNat hc; rw [hcbZ, hcaZ] at this; exact hne this,
    fun hc h => by
      have hne := (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.2.2.2.2.1
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huv32] at this; exact hne this,
    fun hc h => ((rg_flag_ok_iff _).mpr
      (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.2.2.2.2.2).1 hc,
    fun hc h => by
      have ⟨_, hfl7⟩ := (h.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2 s.toNat hsLt).2.2.2.2.2.2
      rw [hFlZ, h7N] at hc; omega⟩

private theorem rg_loop4_step_len {cells' : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {s nBnd : BitVec 64} (hsLt : s.toNat < sheets.length)
    (hCbLt : (sheets[s.toNat]'hsLt).cellBelow < cells'.length)
    (hCaLt : (sheets[s.toNat]'hsLt).cellAbove < cells'.length)
    (hNb4 : nBnd.toNat = (atotalExtractRegBoundaryAux cells' (sheets.take s.toNat) 0).length) :
    (atotalExtractRegBoundaryAux cells' (sheets.take (s.toNat + 1)) 0).length =
      nBnd.toNat +
        (if (cells'[(sheets[s.toNat]'hsLt).cellBelow]'hCbLt).keep3d ≠
            (cells'[(sheets[s.toNat]'hsLt).cellAbove]'hCaLt).keep3d then 1 else 0) := by
  rw [rg_extract_take_succ cells' sheets hsLt, rg_getD_eq hCbLt, rg_getD_eq hCaLt]
  split <;> simp [hNb4]

private theorem rg_loop5_ori_vals {preLen kb : Nat} {sh : AtotalSheetModel}
    (hcb32 : sh.cellBelow < 2 ^ 32) (hca32 : sh.cellAbove < 2 ^ 32) (hKb32 : kb < 2 ^ 32) :
    let bf := RgBndFace preLen sh kb
    (BitVec.setWidth 64 (BitVec.ofNat 32 kb) = 1#64 →
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow)) =
        BitVec.ofNat 32 bf.cellIn ∧
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove)) =
        BitVec.ofNat 32 bf.cellOut ∧
      (1 : BitVec 32) = BitVec.ofInt 32 bf.orient) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 kb) ≠ 1#64 →
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove)) =
        BitVec.ofNat 32 bf.cellIn ∧
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow)) =
        BitVec.ofNat 32 bf.cellOut ∧
      BitVec.setWidth 32 ((0 : BitVec 64) - 1) = BitVec.ofInt 32 bf.orient) := by
  obtain ⟨_, _, _, _, _, hBf1, hBfN1⟩ := rg_loop5_bf_eqs preLen sh kb
  have hKbZ := vkCad3d_bv32_zext64_toNat kb hKb32
  have hTrCb := rg_tr32_zext hcb32; have hTrCa := rg_tr32_zext hca32
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have h1 : kb = 1 := by have := congrArg BitVec.toNat hc; rw [hKbZ] at this; exact this
    obtain ⟨hIn, hOut, hOri⟩ := hBf1 h1
    exact ⟨by rw [hTrCb, hIn], by rw [hTrCa, hOut], by rw [hOri]; rfl⟩
  · have hN1 : kb ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [hKbZ, h1]; rfl))
    obtain ⟨hIn, hOut, hOri⟩ := hBfN1 hN1
    exact ⟨by rw [hTrCa, hIn], by rw [hTrCb, hOut], by rw [hOri]; decide⟩

private theorem rg_entry_fail_not_ok {base : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    {sheets : List AtotalSheetModel} {nbBv ncBv : BitVec 64} {op bCap : Nat}
    (hNb : nbBv.toNat = base.length) (hNc : ncBv.toNat = cells.length)
    (hop64 : op < 2 ^ 64) (hna64 : adjs.length < 2 ^ 64)
    (hns64 : sheets.length < 2 ^ 64) (hbC64 : bCap < 2 ^ 64) :
    ((2 : BitVec 64).toNat < op % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) ∧
    (nbBv = 0 → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((4096 : BitVec 64).toNat < nbBv.toNat → ¬ RgOk base cells adjs sheets op bCap) ∧
    (ncBv = 0 → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((16384 : BitVec 64).toNat < ncBv.toNat → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((16384 : BitVec 64).toNat < adjs.length % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((16384 : BitVec 64).toNat < sheets.length % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) ∧
    ((16384 : BitVec 64).toNat < bCap % 2 ^ 64 → ¬ RgOk base cells adjs sheets op bCap) := by
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h4kN : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16kN : (16384 : BitVec 64).toNat = 16384 := rfl
  have hopM := Nat.mod_eq_of_lt hop64; have hnaM := Nat.mod_eq_of_lt hna64
  have hnsM := Nat.mod_eq_of_lt hns64; have hbcM := Nat.mod_eq_of_lt hbC64
  refine ⟨fun hc h => by have := h.1; omega,
    fun hc h => by have := h.2.1; rw [← hNb, hc, h0N] at this; omega,
    fun hc h => by have := h.2.2.1; unfold vkCad3dMaxBase at this; omega,
    fun hc h => by have := h.2.2.2.1; rw [← hNc, hc, h0N] at this; omega,
    fun hc h => by have := h.2.2.2.2.1; unfold vkCad3dMaxCells at this; omega,
    fun hc h => by have := h.2.2.2.2.2.1; unfold vkCad3dMaxAdjs at this; omega,
    fun hc h => by have := h.2.2.2.2.2.2.1; unfold vkCad3dMaxSheets at this; omega,
    fun hc h => by have := h.2.2.2.2.2.2.2.1; unfold vkCad3dMaxSheets at this; omega⟩

private abbrev rgBnd6Mem (ml5 : Mem 64) (bA : BitVec 64) (bf : AtotalBndFaceModel) : Mem 64 :=
  storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
    ml5 i32 bA (BitVec.ofNat 32 bf.outId))
    i32 (bA + 4#64) (BitVec.ofNat 32 bf.sheetId))
    i32 (bA + 8#64) (BitVec.ofNat 32 bf.surfId))
    i32 (bA + 12#64) (BitVec.ofNat 32 bf.cellIn))
    i32 (bA + 16#64) (BitVec.ofNat 32 bf.cellOut))
    i32 (bA + 20#64) (BitVec.ofInt 32 bf.orient)

private theorem rg_loop1_bool_res {base : List AtotalBaseCell2DModel} {cl : AtotalCadCell3Model}
    {op : Nat} {hBidLt : cl.baseId < base.length}
    (hOpLe : op ≤ 2) (hop64 : op < 2 ^ 64) (hd2Eq : (base[cl.baseId]'hBidLt).dim2 = 2)
    (hSec0 : cl.isSection = 0) (hInALe : cl.inA ≤ 1) (hInBLe : cl.inB ≤ 1)
    (hInA32 : cl.inA < 2 ^ 32) (hInB32 : cl.inB < 2 ^ 32) :
    let kpN := (atotalClassifyCell base op cl).keep3d
    let aB := BitVec.setWidth 64 (BitVec.ofNat 32 cl.inA)
    let bB := BitVec.setWidth 64 (BitVec.ofNat 32 cl.inB)
    (BitVec.ofNat 64 op = 0#64 → (aB ||| bB) = BitVec.ofNat 64 kpN) ∧
    (BitVec.ofNat 64 op ≠ 0#64 → BitVec.ofNat 64 op = 1#64 →
      (aB &&& bB) = BitVec.ofNat 64 kpN) ∧
    (BitVec.ofNat 64 op ≠ 0#64 → BitVec.ofNat 64 op ≠ 1#64 →
      (aB &&& (1#64 - bB)) = BitVec.ofNat 64 kpN) := by
  have hInAZ := vkCad3d_bv32_zext64_toNat cl.inA hInA32
  have hInBZ := vkCad3d_bv32_zext64_toNat cl.inB hInB32
  obtain ⟨hKpAt, hInAEq, hInBEq⟩ :=
    rg_loop1_bool_prep hd2Eq hSec0 hInALe hInBLe hInAZ hInBZ
  have hBool := rg_boolOp_bv_eq op cl.inA cl.inB hInALe hInBLe
  have hOpN := vkCad3d_bv64_ofNat_toNat hop64
  refine ⟨fun h0 => by
      rw [hKpAt, hInAEq, hInBEq]
      exact hBool.1 (by have := congrArg BitVec.toNat h0; rw [hOpN] at this; exact this),
    fun _ h1 => by
      rw [hKpAt, hInAEq, hInBEq]
      exact hBool.2.1 (by have := congrArg BitVec.toNat h1; rw [hOpN] at this; exact this),
    fun hN0 hN1 => by
      have h0 : op ≠ 0 := fun h => hN0 (by rw [h])
      have h1 : op ≠ 1 := fun h => hN1 (by rw [h])
      rw [hKpAt, hInAEq, hInBEq]; exact hBool.2.2 (by omega)⟩

private theorem rg_loop5_ro_pair {A1 A2 : Mem 64 → Prop} {mR m : Mem 64}
    {a1 a2 : BitVec 64} {v1 : BitVec 64} {v2 : BitVec 32}
    (hEx : ∃ P, (P ⋆ (A1 ⋆ (A2 ⋆ Eq mR))) m)
    (l1 : loadVal mR i64 a1 = some v1) (l2 : loadVal mR i32 a2 = some v2) :
    loadVal m i64 a1 = some v1 ∧ loadVal m i32 a2 = some v2 := by
  obtain ⟨_, hP⟩ := hEx; have hF := (fperm% hP : (Eq mR ⋆ _) m)
  exact ⟨loadVal_frame hF l1, loadVal_frame hF l2⟩

/-- 13. `brep_vkcad3d_regularize_and_extract`: exact Requicha `cl(int(RawOp))` & 2-chain. -/
public theorem vkCad3d_regularize_and_extract_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dRegularizeAndExtractSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_regularize_and_extract.body xs m Q X := by
  dsimp [brep_vkcad3d_regularize_and_extract, vkCad3dRegularizeAndExtractSpec]
  rintro ⟨basePtr, nbBv, c3Ptr, ncBv, rinPtr, routPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hBaNe, hC3Ne, hRiNe, hRoNe, base, cells, adjs, sheets, branches, sectors, verts, incids,
      bfPtr, twPtr, op, bCap, initNb, tCap, initNt, initKill, pad, R,
      hNb, hNc, hbCap58, hBfNe, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_regularize_and_extract_body
    c0_hfast_nogrp <;> first | exact hQ0 |
      (rcases hNull with h | h | h | h <;> first | exact absurd h ‹_› | omega)
  · dsimp only at hBaNe hC3Ne hRiNe hRoNe hNb hNc hMem hRo hQ
    let cells1 := atotalClassifyOpenCells base cells op
    let cells' := atotalRegularizeBool3D base cells adjs op
    let bnd := atotalExtractRegBoundary cells' sheets; let ok := RgOk base cells adjs sheets op bCap
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dCell3ArrayAt c3Ptr cells ⋆ VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap
        initNt initKill pad ⋆ VkCad3dU32x8Slots bfPtr bCap) ⋆ R) m)
    let wm (cs : List AtotalCadCell3Model) := VkCad3dCell3ArrayAt c3Ptr cs ⋆ VkCad3dRegOutHdrAt
      routPtr bfPtr twPtr bCap initNb tCap initNt initKill pad ⋆ VkCad3dU32x8Slots bfPtr bCap ⋆
      Eq mR
    have hMemEq : wm cells m := by fperm (sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩)
    have hF := rg_fail_of_hold hRm hHold; have hRoR := hRo mR emp (by fperm hRm)
    have hF60 : ¬ ok → Q (6#64, ()) m := fun hN => hF.val 6#64 cells m (Or.inr rfl) hN rfl hMemEq
    rcases hRoR.2 with ⟨aPtr, sPtr, _, _, _, _, haPNe, hsPNe, _, _, _, _, ha58, hs58, _, _, _, _,
      hop64, laP, lNa, lsP, lNs, _, _, _, _, _, _, _, _, lOp, hAdjsR, hShsR, _, _, _, _⟩
    have hMfr := (fperm% hMemEq : (Eq mR ⋆ _) m); have h0N : (0 : BitVec 64).toNat = 0 := rfl
    obtain ⟨hbC64, _, _, lbC⟩ :=
      rg_regOutHdr_loads (fperm% hMemEq : (VkCad3dRegOutHdrAt routPtr _ _ _ _ _ _ _ _ ⋆ _) m)
    have h1N : (1 : BitVec 64).toNat = 1 := rfl; have h2N : (2 : BitVec 64).toNat = 2 := rfl
    have hbcM := Nat.mod_eq_of_lt hbC64; unfold Func.wp brep_vkcad3d_regularize_and_extract_body
    have hEF := rg_entry_fail_not_ok (adjs := adjs) (sheets := sheets) hNb hNc hop64
      (by omega) (by omega) hbC64
    c0_hfast_nogrp <;> (try exact absurd hc hBaNe) <;> (try exact absurd hc hC3Ne)
      <;> (try exact absurd hc hRiNe) <;> (try exact absurd hc hRoNe)
    rg_l64 loadVal_frame hMfr lOp; rg_l64 loadVal_frame hMfr lNa; rg_l64 loadVal_frame hMfr lNs
    rg_l64 lbC
    · exact hF60 (hEF.1 hc)
    · exact hF60 (hEF.2.1 hc)
    · exact hF60 (hEF.2.2.1 hc)
    · exact hF60 (hEF.2.2.2.1 hc)
    · exact hF60 (hEF.2.2.2.2.1 hc)
    · exact hF60 (hEF.2.2.2.2.2.1 hc)
    · exact hF60 (hEF.2.2.2.2.2.2.1 hc)
    · exact hF60 (hEF.2.2.2.2.2.2.2 hc)
    rename_i hOpO hNbNe0 hNbO hNcNe0 hNcO hNaO hNsO
    obtain ⟨hOpLe, hNbPos, hNbMax, hNcPos, hNcMax, hNaMax, hNsMax, hbCMax⟩ := rg_entry_bounds hNb
      hNc hop64 (by omega) (by omega) hbC64 hOpO hNbNe0 hNbO hNcNe0 hNcO hNaO hNsO hc
    apply wp_join_group (ts := []) (P := fun () ml => m = ml)
    · rintro _Jptr1 ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      apply wp_join_group (ts := []) (P := fun () ml => m = ml)
      · rintro _Jptr ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        floop_inv
          (inv := fun (c, ()) ml1 => c.toNat ≤ cells.length ∧
            let cur := (cells.take c.toNat).map (atotalClassifyCell base op) ++ cells.drop c.toNat
            (∀ (k : Nat) (hk : k < c.toNat) (hkL : k < cells.length),
              (cells[k]'hkL).baseId < base.length ∧ (cells[k]'hkL).inA ≤ 1 ∧
              (cells[k]'hkL).inB ≤ 1) ∧ wm cur ml1)
          (μ := fun (c, ()) => cells.length - c.toNat)
        · fjump; refine ⟨Nat.zero_le _, fun _ hk => by simp at hk, ?_⟩
          simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.map_nil,
            List.drop_zero, List.nil_append]; exact hMemEq
        · rename_i ml1 ih1 hcLe hCprev hm1; c0_hfast_nogrp
          · have hcLt : c.toNat < cells.length := by omega
            have hc1 := vkCad3d_bv64_add1_toNat (x := c)
              (by unfold vkCad3dMaxCells at hNcMax; omega)
            let cur := (cells.take c.toNat).map (atotalClassifyCell base op) ++ cells.drop c.toNat
            obtain ⟨hCurLen, hRg, _, lBid, _, lSec, _, _, lInA, lInB, _, _, _, _, _, _⟩ :=
              rg_loop1_prep hcLt (fperm% hm1 : (VkCad3dCell3ArrayAt c3Ptr cur ⋆ _) ml1)
            let cl := cells[c.toNat]'hcLt
            have hBidM := rg_mod32_64 hRg.2.1; have hInAM := rg_mod32_64 hRg.2.2.2.2.2.2.1
            have hInBM := rg_mod32_64 hRg.2.2.2.2.2.2.2.1
            rg_l32 lBid; rg_l32 lInA; rg_l32 lInB
            · exact hF.val 6#64 cur ml1 (Or.inr rfl) (fun h => by
                have := (h.2.2.2.2.2.2.2.2.1 c.toNat hcLt).1; rw [hBidM] at hc; omega) hCurLen hm1
            · exact hF.val 6#64 cur ml1 (Or.inr rfl) (fun h => by
                have := (h.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.1; rw [hInAM] at hc; omega) hCurLen hm1
            · exact hF.val 6#64 cur ml1 (Or.inr rfl) (fun h => by
                have := (h.2.2.2.2.2.2.2.2.1 c.toNat hcLt).2.2; rw [hInBM] at hc; omega) hCurLen hm1
            rename_i hBidO hInAO
            obtain ⟨hBidLt, hInALe, hInBLe, ld2, hd2Z, hKp32, hTrKp, hSetEq⟩ :=
              rg_loop1_cell_finish hcLt hOpLe hNb hRg hBidO hInAO hc hRoR.1
            have hSecZ := vkCad3d_bv32_zext64_toNat cl.isSection hRg.2.2.2.1
            let kpN := (atotalClassifyCell base op cl).keep3d
            apply wp_join_group (ts := [i64]) (P := fun (kpBv, ()) ml' =>
              ml1 = ml' ∧ kpBv = BitVec.ofNat 64 kpN)
            · rintro _Jkp ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
              obtain ⟨stK, stC, hmSet⟩ := rg_cell3_store_keep_clos (idxBv := c) (cells := cur)
                (idx := c.toNat) (kp := kpN) (cl := kpN) rfl (by rw [hCurLen]; exact hcLt)
                hKp32 hKp32 (fperm% hm1 : (VkCad3dCell3ArrayAt c3Ptr cur ⋆ _) ml1)
              c0_hfast_nogrp; rw [hTrKp]; rg_s32 stK; rw [hTrKp]; rg_s32 stC
              apply ih1 _ _ (by dsimp only; omega); dsimp only; rw [hc1]
              refine ⟨by omega, fun k hk hkL => ?_, by rw [hSetEq] at hmSet; fperm hmSet⟩
              by_cases hkc : k = c.toNat; subst hkc; exact ⟨hBidLt, hInALe, hInBLe⟩
              exact hCprev k (by omega) hkL
            · intro _Jkp hJkp; c0_hfast_nogrp
              rg_l32 loadVal_frame (fperm% hm1 : (Eq mR ⋆ _) ml1) ld2
              · have hd2Eq : (base[cl.baseId]'hBidLt).dim2 = 2 := by
                  have := congrArg BitVec.toNat hc; rw [hd2Z, h2N] at this; exact this
                rg_l32 lSec
                · have hSec0 : cl.isSection = 0 := by
                    have := congrArg BitVec.toNat hc; rw [hSecZ, h0N] at this; exact this
                  obtain ⟨hB0, hB1, hB2⟩ := rg_loop1_bool_res hOpLe hop64 hd2Eq hSec0 hInALe
                    hInBLe hRg.2.2.2.2.2.2.1 hRg.2.2.2.2.2.2.2.1
                  apply wp_join_group (ts := [i64]) (P := fun (kpBv, ()) ml' =>
                    ml1 = ml' ∧ kpBv = BitVec.ofNat 64 kpN)
                  · rintro _Jop ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    exact hJkp _ _ ⟨rfl, rfl⟩
                  · intro _Jop hJop; c0_hfast_nogrp
                    · exact hJop _ _ ⟨rfl, hB0 hc⟩
                    · have hOpN0 : BitVec.ofNat 64 op ≠ 0#64 := hc
                      apply wp_join_group (ts := [i64]) (P := fun (kpBv, ()) ml' =>
                        ml1 = ml' ∧ kpBv = BitVec.ofNat 64 kpN)
                      · rintro _Jop1 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                        c0_hfast_nogrp; exact hJop _ _ ⟨rfl, rfl⟩
                      · intro _Jop1 hJop1; c0_hfast_nogrp
                        · exact hJop1 _ _ ⟨rfl, hB1 hOpN0 hc⟩
                        · exact hJop1 _ _ ⟨rfl, hB2 hOpN0 hc⟩
                · apply hJkp; dsimp only [kpN, atotalClassifyCell]; rw [rg_getD_eq hBidLt]
                  simp [show cl.isSection ≠ 0 from fun h0 =>
                    hc (BitVec.eq_of_toNat_eq (by rw [hSecZ, h0, h0N]))]
              · apply hJkp; dsimp only [kpN, atotalClassifyCell, cl]; rw [rg_getD_eq hBidLt]
                have hd2Ne : (base[(cells[c.toNat]'hcLt).baseId]'hBidLt).dim2 ≠ 2 := fun h2 =>
                  hc (BitVec.eq_of_toNat_eq (by rw [hd2Z, h2, h2N]))
                simp [hd2Ne]
          · have hcEq : c.toNat = cells.length := by omega
            rw [hcEq, List.take_length, List.drop_length, List.append_nil] at hm1
            have hCellsOk : ∀ (k : Nat) (hk : k < cells.length),
                (cells[k]'hk).baseId < base.length ∧ (cells[k]'hk).inA ≤ 1 ∧
                (cells[k]'hk).inB ≤ 1 := fun k hk => hCprev k (by omega) hk
            floop_inv
              (inv := fun (a, ()) ml2 => a.toNat ≤ adjs.length ∧
                let cur := atotalPropagateClosure cells1 (adjs.take a.toNat)
                (∀ (k : Nat) (hk : k < a.toNat) (hkL : k < adjs.length),
                  (adjs[k]'hkL).lowCell < cells.length ∧ (adjs[k]'hkL).openCell < cells.length) ∧
                wm cur ml2)
              (μ := fun (a, ()) => adjs.length - a.toNat)
            · fjump; refine ⟨Nat.zero_le _, fun _ hk => by simp at hk, ?_⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                atotalPropagateClosure, List.foldl_nil]; exact hm1
            · rename_i ml2 ih2 haLe hAprev hm2; c0_hfast_nogrp
              · have haLt : a.toNat < adjs.length := by omega
                have ha1 := vkCad3d_bv64_add1_toNat (x := a)
                  (by unfold vkCad3dMaxAdjs at hNaMax; omega)
                let cur := atotalPropagateClosure cells1 (adjs.take a.toNat)
                have hCurLen : cur.length = cells.length := by
                  dsimp only [cur, cells1, atotalClassifyOpenCells]
                  rw [rg_prop_len, List.length_map]
                have hFr2 := (fperm% hm2 : (Eq mR ⋆ _) ml2)
                obtain ⟨hlc32, hoc32, _, _, _, llc, loc, _, _, _, _⟩ := hAdjsR a.toNat haLt
                rw [← vkCad3d_bv64_mul_off aPtr a 32] at llc loc
                let ad := adjs[a.toNat]'haLt
                rg_r32 hFr2 laP llc; rg_r32 hFr2 laP loc
                · exact hF.val 6#64 cur ml2 (Or.inr rfl) (fun h => by
                    have := (h.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).1
                    rw [rg_mod32_64 hlc32] at hc; omega) hCurLen hm2
                · exact hF.val 6#64 cur ml2 (Or.inr rfl) (fun h => by
                    have := (h.2.2.2.2.2.2.2.2.2.1 a.toNat haLt).2
                    rw [rg_mod32_64 hoc32] at hc; omega) hCurLen hm2
                rename_i hlcO
                obtain ⟨hlcLt, hocLt, hKp32O, lOkp, hProp1, hProp2⟩ := rg_loop2_oc_load hCurLen hNc
                  hlc32 hoc32 hlcO hc (fperm% hm2 : (VkCad3dCell3ArrayAt c3Ptr cur ⋆ _) ml2)
                apply wp_join_group (ts := [])
                  (P := fun () mlN => wm (atotalPropAdjStep cur ad) mlN)
                · rintro _Jpr ⟨⟩ mlN hmN; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply ih2 _ _ (by dsimp only; omega); dsimp only
                  rw [ha1, rg_prop_take_succ cells1 adjs haLt]
                  refine ⟨by omega, fun k hk hkL => ?_, hmN⟩
                  by_cases hka : k = a.toNat; subst hka; exact ⟨hlcLt, hocLt⟩
                  exact hAprev k (by omega) hkL
                · intro _Jpr hJpr; c0_hfast_nogrp; rg_l32 lOkp
                  · obtain ⟨stCl, hmCl⟩ := rg_cell3_store_clos
                      (idxBv := BitVec.setWidth 64 (BitVec.ofNat 32 ad.lowCell)) (cells := cur)
                      (idx := ad.lowCell) (cl := 1) (vkCad3d_bv32_zext64_toNat _ hlc32)
                      (by dsimp only [ad]; omega) (by decide)
                      (fperm% hm2 : (VkCad3dCell3ArrayAt c3Ptr cur ⋆ _) ml2)
                    rg_s32a stCl; apply hJpr
                    rw [hProp1 (fun h0 => hc (by rw [h0]; rfl))]; dsimp only [Arg.val]; fperm hmCl
                  · apply hJpr; rw [hProp2 (by
                      have := congrArg BitVec.toNat hc
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKp32O] at this; exact this)]
                    exact hm2
              · have haEq : a.toNat = adjs.length := by omega
                rw [haEq, List.take_length] at hm2
                have hAdjsOk : ∀ (k : Nat) (hk : k < adjs.length),
                    (adjs[k]'hk).lowCell < cells.length ∧ (adjs[k]'hk).openCell < cells.length :=
                  fun k hk => hAprev k (by omega) hk
                obtain ⟨hCells'Len, hCells'Keep, hCells'Bid⟩ :
                    cells'.length = cells.length ∧
                    (∀ (k : Nat) (hk : k < cells'.length), (cells'[k]'hk).keep3d ≤ 1) ∧
                    (∀ (k : Nat) (hk : k < cells'.length), (cells'[k]'hk).baseId < base.length) :=
                  rg_loop3_cells_info base cells adjs op hOpLe hCellsOk
                floop_inv
                  (inv := fun (c3, kil, ()) ml3 => ml3 = ml2 ∧ c3.toNat ≤ cells.length ∧
                    kil.toNat = vkCad3dCountKilledLow base (cells'.take c3.toNat) ∧
                    kil.toNat ≤ c3.toNat)
                  (μ := fun (c3, _, ()) => cells.length - c3.toNat)
                · fjump; exact ⟨rfl, Nat.zero_le _, by simp [vkCad3dCountKilledLow], Nat.zero_le _⟩
                · rename_i ih3 hc3Le hKilEq hKilLe; c0_hfast_nogrp
                  · have hc3Lt : c3.toNat < cells.length := by omega
                    have hc3_1 := vkCad3d_bv64_add1_toNat (x := c3)
                      (by unfold vkCad3dMaxCells at hNcMax; omega)
                    let cl3 := cells'[c3.toNat]'(by omega)
                    have hBid3Lt : cl3.baseId < base.length := hCells'Bid c3.toNat (by omega)
                    obtain ⟨⟨hRg3, _, lBid3, _, lSec3, _, _, _, _, _, _, _, _, lClo3, _⟩,
                      ld2_3, hd2M, hSec3Z⟩ := rg_loop3_cell_prep (by omega) hBid3Lt
                      (fperm% hm2 : (VkCad3dCell3ArrayAt c3Ptr cells' ⋆ _) ml2) hRoR.1
                    let isLow : Prop := (base[cl3.baseId]'hBid3Lt).dim2 < 2 ∨ cl3.isSection ≠ 0
                    let add1 : Nat := if isLow ∧ cl3.inClosure = 0 then 1 else 0
                    rg_l32 lBid3
                    apply wp_join_group (ts := [i64]) (P := fun (kN, ()) ml' =>
                      ml2 = ml' ∧ kN.toNat = kil.toNat + add1)
                    · rintro _Jkl ⟨kN, ⟨⟩⟩ _ ⟨rfl, hKn⟩; dsimp only [Blocks.get_here]
                      c0_hfast_nogrp; apply ih3 _ _ (by dsimp only; omega); dsimp only
                      rw [hc3_1, rg_killed_take_succ base cells' (by omega), rg_getD_eq hBid3Lt]
                      exact ⟨rfl, by omega, by rw [hKn, hKilEq],
                        by rw [hKn]; dsimp only [add1]; split <;> omega⟩
                    · intro _Jkl hJkl
                      apply wp_join_group (ts := []) (P := fun () ml' => ml2 = ml' ∧ isLow)
                      · rintro _Jlw ⟨⟩ _ ⟨rfl, hLow⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                        rg_l32 lClo3
                        · have hCl0 : cl3.inClosure = 0 := by
                            have := congrArg BitVec.toNat hc
                            rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt hRg3.2.2.2.2.2.2.2.2.2.2.2.2] at this; exact this
                          apply hJkl; refine ⟨rfl, ?_⟩; dsimp only [add1]
                          rw [rg_ite_pos ⟨hLow, hCl0⟩]
                          exact vkCad3d_bv64_add1_toNat (x := kil)
                            (by unfold vkCad3dMaxCells at hNcMax; omega)
                        · apply hJkl; refine ⟨rfl, ?_⟩; dsimp only [add1]
                          simp [show cl3.inClosure ≠ 0 from fun h0 => hc (by rw [h0]; rfl)]
                      · intro _Jlw hJlw; c0_hfast_nogrp
                        rg_l32 loadVal_frame (fperm% hm2 : (Eq mR ⋆ _) ml2) ld2_3
                        · exact hJlw _ _ ⟨rfl, Or.inl (by dsimp only [cl3]; rw [hd2M] at hc; omega)⟩
                        · rg_l32 lSec3
                          · exact hJlw _ _ ⟨rfl, Or.inr fun h0 =>
                              hc (BitVec.eq_of_toNat_eq (by rw [hSec3Z, h0, h0N]))⟩
                          · rename_i hD2Ge; apply hJkl; refine ⟨rfl, ?_⟩; dsimp only [add1]
                            have hNotLow : ¬ isLow := by
                              rw [hd2M] at hD2Ge; dsimp only [isLow, cl3]
                              have := congrArg BitVec.toNat hc; rw [hSec3Z, h0N] at this; omega
                            simp [hNotLow]
                  · have hc3Eq : c3.toNat = cells.length := by omega
                    rw [hc3Eq, ← hCells'Len, List.take_length] at hKilEq
                    have hF6s : ¬ ok → Q (6#64, ()) ml2 := fun hN =>
                      hF.val 6#64 cells' ml2 (Or.inr rfl) hN hCells'Len hm2
                    floop_inv
                      (inv := fun (nBnd, s, ()) ml4 => ml4 = ml2 ∧ s.toNat ≤ sheets.length ∧
                        nBnd.toNat =
                          (atotalExtractRegBoundaryAux cells' (sheets.take s.toNat) 0).length ∧
                        nBnd.toNat ≤ s.toNat ∧
                        ∀ (k : Nat) (hk : k < s.toNat) (hkL : k < sheets.length),
                          AtotalSheetWf cells'.length k (sheets[k]'hkL))
                      (μ := fun (_, s, ()) => sheets.length - s.toNat)
                    · fjump; exact ⟨rfl, Nat.zero_le _, by simp [atotalExtractRegBoundaryAux],
                        Nat.zero_le _, fun _ hk => by simp at hk⟩
                    · rename_i ih4 hsLe hNb4 hNbLe hSprev; c0_hfast_nogrp
                      · have hsLt : s.toNat < sheets.length := by omega
                        have hs1 := vkCad3d_bv64_add1_toNat (x := s)
                          (by unfold vkCad3dMaxSheets at hNsMax; omega)
                        have hFr4 := (fperm% hm2 : (Eq mR ⋆ _) ml2)
                        obtain ⟨hsid32, hcid32, _, hcb32, hca32, huv32, _,
                          lsid, lcid, _, lcb, lca, luv, lfl, _⟩ := hShsR s.toNat hsLt
                        rw [← vkCad3d_bv64_mul_off sPtr s 32] at lsid lcid lcb lca luv lfl
                        let sh := sheets[s.toNat]'hsLt
                        have hL4F := rg_loop4_fail_not_ok (base := base) (cells := cells)
                          (adjs := adjs) (op := op) (bCap := bCap) hNc hsLt hsid32 hcid32 hcb32
                          hca32 huv32 hCells'Len
                        rg_r32 hFr4 lsP lcb; rg_r32 hFr4 lsP lca
                        rg_r32 hFr4 lsP lfl; rg_r32 hFr4 lsP lsid
                        · exact hF6s (hL4F.1 hc)
                        rg_r32 hFr4 lsP lcid
                        · exact hF6s (hL4F.2.1 hc)
                        · exact hF6s (hL4F.2.2.1 hc)
                        · exact hF6s (hL4F.2.2.2.1 hc)
                        · exact hF6s (hL4F.2.2.2.2.1 hc)
                        rg_r32 hFr4 lsP luv
                        · exact hF6s (hL4F.2.2.2.2.2.1 hc)
                        · exact hF6s (hL4F.2.2.2.2.2.2.1 hc)
                        · exact hF6s (hL4F.2.2.2.2.2.2.2 hc)
                        rename_i hSidO hCidO hCbO hCaO hNeO hUvO hFl1O
                        obtain ⟨hCbLt, hCaLt, hShWf⟩ := rg_loop4_sheet_wf hCells'Len hNc hsid32
                          hcid32 hcb32 hca32 hSidO hCidO hCbO hCaO hNeO hUvO hFl1O hc
                        obtain ⟨⟨hRgB, _, _, _, _, _, _, _, _, _, _, _, lKb, _, _⟩,
                          ⟨hRgA, _, _, _, _, _, _, _, _, _, _, _, lKa, _, _⟩⟩ :=
                          rg_cells_pair_load hcb32 hca32 hCbLt hCaLt
                            (fperm% hm2 : (VkCad3dCell3ArrayAt c3Ptr cells' ⋆ _) ml2)
                        let kb := (cells'[sh.cellBelow]'hCbLt).keep3d
                        let ka := (cells'[sh.cellAbove]'hCaLt).keep3d
                        let addB : Nat := if kb ≠ ka then 1 else 0
                        apply wp_join_group (ts := [i64]) (P := fun (nbN, ()) ml' =>
                          ml2 = ml' ∧ nbN.toNat = nBnd.toNat + addB)
                        · rintro _Jnb ⟨nbN, ⟨⟩⟩ _ ⟨rfl, hNbN⟩; dsimp only [Blocks.get_here]
                          c0_hfast_nogrp; apply ih4 _ _ (by dsimp only; omega); dsimp only; rw [hs1]
                          refine ⟨rfl, by omega,
                            by rw [rg_loop4_step_len hsLt hCbLt hCaLt hNb4]; exact hNbN,
                            by rw [hNbN]; dsimp only [addB]; split <;> omega, fun k hk hkL => ?_⟩
                          by_cases hks : k = s.toNat; subst hks; exact hShWf
                          exact hSprev k (by omega) hkL
                        · intro _Jnb hJnb; c0_hfast_nogrp; rg_l32 lKb; rg_l32 lKa
                          · apply hJnb; refine ⟨rfl, ?_⟩; dsimp only [addB]
                            rw [rg_ite_pos (show kb ≠ ka from
                              fun hEq => hc (by dsimp only [kb, ka] at hEq; rw [hEq]))]
                            exact vkCad3d_bv64_add1_toNat (x := nBnd)
                              (by unfold vkCad3dMaxSheets at hNsMax; omega)
                          · apply hJnb; refine ⟨rfl, ?_⟩; dsimp only [addB]
                            simp [show kb = ka by
                              have := congrArg BitVec.toNat hc
                              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hRgB.2.2.2.2.2.2.2.2.2.2.2.1,
                                Nat.mod_eq_of_lt hRgA.2.2.2.2.2.2.2.2.2.2.2.1] at this; exact this]
                      · rename_i hSdone; have hsEq : s.toNat = sheets.length := by omega
                        rw [hsEq, List.take_length] at hNb4
                        exact hF.val 5#64 cells' ml2 (Or.inl rfl) (fun h => by
                          have hB := h.2.2.2.2.2.2.2.2.2.2.2
                          change bnd.length ≤ bCap at hB
                          dsimp only [bnd, atotalExtractRegBoundary] at hB
                          rw [hbcM] at hc; omega) hCells'Len hm2
                      · rename_i hSdone; have hsEq : s.toNat = sheets.length := by omega
                        rw [hsEq, List.take_length] at hNb4
                        have hBndFit : bnd.length ≤ bCap := by
                          dsimp only [bnd, atotalExtractRegBoundary]; rw [hbcM] at hc; omega
                        have hShsWf : AtotalSheetsWf cells' sheets :=
                          ⟨by omega, by unfold atotalMaxCells vkCad3dMaxCells at *; omega,
                           by unfold atotalMaxSheets vkCad3dMaxSheets at *; omega,
                           hCells'Keep, fun k hk => hSprev k (by omega) hk⟩
                        let bm (ps : List AtotalBndFaceModel) : Mem 64 → Prop :=
                          VkCad3dCell3ArrayAt c3Ptr cells' ⋆
                          VkCad3dRegOutHdrAt routPtr bfPtr twPtr bCap initNb tCap initNt initKill
                            pad ⋆ VkCad3dBndFaceArrayAt bfPtr ps ⋆
                          VkCad3dU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * ps.length))
                            (bCap - ps.length) ⋆ Eq mR
                        apply wp_join_group (ts := []) (P := fun () ml => ml2 = ml)
                        · rintro _Jbf ⟨⟩ _ rfl; dsimp only [Blocks.get_here]
                          obtain ⟨_, _, lbfP2, _⟩ := rg_regOutHdr_loads (fperm% hm2 :
                            (VkCad3dRegOutHdrAt routPtr _ _ _ _ _ _ _ _ ⋆ _) ml2)
                          rg_l64 lbfP2
                          floop_inv
                            (inv := fun (s2, outI, ()) ml5 => s2.toNat ≤ sheets.length ∧
                              let pre := atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0
                              outI.toNat = pre.length ∧ pre.length ≤ bnd.length ∧ bm pre ml5)
                            (μ := fun (s2, _, ()) => sheets.length - s2.toNat)
                          · fjump; refine ⟨Nat.zero_le _, by simp [atotalExtractRegBoundaryAux],
                              Nat.zero_le _, ?_⟩
                            simp only [bm, show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                              atotalExtractRegBoundaryAux, VkCad3dBndFaceArrayAt, List.length_nil,
                              Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hm2
                          · rename_i ml5 ih5 hs2Le hOutI hPreLe hm5; c0_hfast_nogrp
                            · have hs2Lt : s2.toNat < sheets.length := by omega
                              have hs2_1 := vkCad3d_bv64_add1_toNat (x := s2)
                                (by unfold vkCad3dMaxSheets at hNsMax; omega)
                              let pre :=
                                atotalExtractRegBoundaryAux cells' (sheets.take s2.toNat) 0
                              have hFr5 := (fperm% hm5 : (Eq mR ⋆ _) ml5)
                              obtain ⟨hsid32, _, hsfid32, hcb32, hca32, huv32, _, lsid, _, lsfid,
                                lcb, lca, luv, _, _⟩ := hShsR s2.toNat hs2Lt
                              rw [← vkCad3d_bv64_mul_off sPtr s2 32] at lsid lsfid lcb lca luv
                              let sh := sheets[s2.toNat]'hs2Lt
                              have hShW := hShsWf.2.2.2.2 s2.toNat hs2Lt
                              obtain ⟨⟨hRgB, _, _, _, _, _, _, _, _, _, _, _, lKb, _, _⟩,
                                ⟨hRgA, _, _, _, _, _, _, _, _, _, _, _, lKa, _, _⟩⟩ :=
                                rg_cells_pair_load hcb32 hca32 hShW.2.2.1 hShW.2.2.2.1
                                  (fperm% hm5 : (VkCad3dCell3ArrayAt c3Ptr cells' ⋆ _) ml5)
                              let preNext :=
                                atotalExtractRegBoundaryAux cells' (sheets.take (s2.toNat + 1)) 0
                              rg_r32 hFr5 lsP lcb; rg_r32 hFr5 lsP lca
                              rg_l32 lKb; rg_l32 lKa
                              apply wp_join_group (ts := [i64]) (P := fun (oN, ()) mlN =>
                                oN.toNat = preNext.length ∧ bm preNext mlN)
                              · rintro _Jem ⟨oN, ⟨⟩⟩ mlN ⟨hOn, hmN⟩; dsimp only [Blocks.get_here]
                                c0_hfast_nogrp; apply ih5 _ _ (by dsimp only; omega)
                                dsimp only; rw [hs2_1]
                                exact ⟨by omega, hOn, rg_loop5_next_le cells' sheets s2.toNat, hmN⟩
                              · intro _Jem hJem; c0_hfast_nogrp
                                · have hNe : (cells'[sh.cellBelow]'hShW.2.2.1).keep3d ≠
                                      (cells'[sh.cellAbove]'hShW.2.2.2.1).keep3d := fun hEq =>
                                    hc (BitVec.eq_of_toNat_eq (by
                                      rw [vkCad3d_bv32_zext64_toNat _ hRgB.2.2.2.2.2.2.2.2.2.2.2.1,
                                        vkCad3d_bv32_zext64_toNat _ hRgA.2.2.2.2.2.2.2.2.2.2.2.1,
                                        hEq]))
                                  obtain ⟨hPreN, hLtCap, hOutI1, hTrO⟩ := rg_loop5_emit_prep hs2Lt
                                    hShW.2.2.1 hShW.2.2.2.1 hNe hOutI hBndFit hbCMax
                                  let kb := (cells'[sh.cellBelow]'hShW.2.2.1).keep3d
                                  let bf := RgBndFace pre.length sh kb
                                  have hWB := rg_bndFace_write_at (bfPtr := bfPtr) (idxBv := outI)
                                    (acc := pre) (cap := bCap) bf hOutI hLtCap
                                    (rg_loop5_bf_ranges hLtCap hbCMax hsid32 hsfid32 hcb32
                                      hca32 huv32) (fperm% hm5 :
                                      (VkCad3dBndFaceArrayAt bfPtr pre ⋆ VkCad3dU32x8Slots _ _ ⋆ _)
                                        ml5)
                                  obtain ⟨hBfOut, hBfSh, hBfSf, hBfUv, hBfFl, _, _⟩ :=
                                    rg_loop5_bf_eqs pre.length sh kb
                                  rw [hTrO, ← hBfOut]; rg_s32 hWB.1
                                  obtain ⟨lp1, lf1⟩ := rg_loop5_ro_pair hWB.2.2.2.2.2.2.2.2.1 lsP
                                    lsid; rg_l64 lp1; apply vkCad3d_wp_load32 lf1
                                  rw [← congrArg (BitVec.ofNat 32) hBfSh]; rg_s32 hWB.2.1
                                  obtain ⟨lp2, lf2⟩ := rg_loop5_ro_pair hWB.2.2.2.2.2.2.2.2.2.1 lsP
                                    lsfid; rg_l64 lp2; apply vkCad3d_wp_load32 lf2
                                  rw [← congrArg (BitVec.ofNat 32) hBfSf]; rg_s32 hWB.2.2.1
                                  have hOriV := rg_loop5_ori_vals (preLen := pre.length) hcb32 hca32
                                    hRgB.2.2.2.2.2.2.2.2.2.2.2.1
                                  apply wp_join_group (ts := []) (P := fun () mlO =>
                                    mlO = rgBnd6Mem ml5 (bfPtr + outI * 32#64) bf)
                                  · rintro _Jor ⟨⟩ _ rfl; dsimp only [Blocks.get_here]
                                    c0_hfast_nogrp
                                    obtain ⟨lp3, lf3⟩ := rg_loop5_ro_pair hWB.2.2.2.2.2.2.2.2.2.2.1
                                      lsP luv; rg_l64 lp3; apply vkCad3d_wp_load32 lf3
                                    rw [← congrArg (BitVec.ofNat 32) hBfUv]
                                    rg_s32 hWB.2.2.2.2.2.2.1; rg_s32a hWB.2.2.2.2.2.2.2.1
                                    apply hJem; dsimp only [preNext]
                                    rw [hPreN, show outI + 1 = outI + 1#64 from rfl, hOutI1, hOutI]
                                    have hOut := hWB.2.2.2.2.2.2.2.2.2.2.2
                                    rw [hBfFl] at hOut; dsimp only [Arg.val, bm]
                                    simp only [List.length_append, List.length_singleton] at hOut ⊢
                                    exact ⟨trivial, by fperm hOut⟩
                                  · intro _Jor hJor; c0_hfast_nogrp
                                    · obtain ⟨e1, e2, e3⟩ := hOriV.1 hc
                                      rw [e1]; rg_s32 hWB.2.2.2.1; rw [e2]; rg_s32 hWB.2.2.2.2.1
                                      rw [e3]; rg_s32 hWB.2.2.2.2.2.1; exact hJor _ _ rfl
                                    · obtain ⟨e1, e2, e3⟩ := hOriV.2 hc
                                      rw [e1]; rg_s32 hWB.2.2.2.1; rw [e2]; rg_s32 hWB.2.2.2.2.1
                                      rw [e3]; rg_s32 hWB.2.2.2.2.2.1; exact hJor _ _ rfl
                                · apply hJem; rw [show preNext = pre from rg_loop5_skip_eq hs2Lt
                                    hShW.2.2.1 hShW.2.2.2.1 hRgB.2.2.2.2.2.2.2.2.2.2.2.1
                                    hRgA.2.2.2.2.2.2.2.2.2.2.2.1 hc]; exact ⟨hOutI, hm5⟩
                            · rw [show s2.toNat = sheets.length by omega, List.take_length]
                                at hOutI hm5
                              obtain ⟨stB, stK, hFinR⟩ := rg_loop5_finish_prep hOutI hKilEq hRm hm5
                              rg_s64 stB; rg_s64 stK
                              exact hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hOpLe, hNbPos, hNbMax,
                                hNcPos, hNcMax, hNaMax, hNsMax, hbCMax, hCellsOk, hAdjsOk, hShsWf,
                                hBndFit⟩, fun _ => rfl⟩ (fun _ => hFinR) (fun h => absurd rfl h)
                        · intro _Jbf hJbf; c0_hfast_nogrp
                          · obtain ⟨_, _, lbfP2, _⟩ := rg_regOutHdr_loads (fperm% hm2 :
                              (VkCad3dRegOutHdrAt routPtr _ _ _ _ _ _ _ _ ⋆ _) ml2)
                            rg_l64 lbfP2 <;> (try exact absurd hc (hBfNe (by omega)))
                            exact hJbf _ _ rfl
                          · exact hJbf _ _ rfl
      · intro _Jptr hJptr; c0_hfast_nogrp
        · rg_l64 loadVal_frame hMfr lsP <;> (try exact absurd hc (hsPNe (by omega)))
          exact hJptr _ _ rfl
        · exact hJptr _ _ rfl
    · intro _Jptr1 hJptr1; c0_hfast_nogrp
      · rg_l64 loadVal_frame hMfr laP <;> try exact absurd hc (haPNe (by omega))
        exact hJptr1 _ _ rfl
      · exact hJptr1 _ _ rfl

#assert_std3 vkCad3d_regularize_and_extract_wp

end LeanQbe.T.Examples.BRep.Proofs
