/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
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
# VKernelCad3DStarsWp — Tier-1 Functional WP Proof for Function `15` (`verify_pinch_and_stars`)

Proves 100% Tier-1 full functional `wp` for:
- `15`. `brep_vkcad3d_verify_pinch_and_stars` (`vkCad3d_verify_pinch_and_stars_wp`)

Verifies `2k`-sheet branch rings (calling `brep_vkcad3d_jet_lt`), `d ≥ 3` vertex-star
link-sphere balance, and emits exact canonical manifold pinch-twin involutions
(`<= std3`, `0 sorry`).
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

local macro "st_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "st_l32 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load32 $h; c0_hfast_nogrp))

/-! ## 1. Memory & Combinatorial Helpers for Pinch-Twin Decomposition & Vertex Stars -/

public theorem st_getD_eq {α : Type} [Inhabited α] {xs : List α} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

public theorem st_mod32_64 {n : Nat} (h : n < 2 ^ 32) : n % 2 ^ 32 % 2 ^ 64 = n := by
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem st_flag_ok_iff (fl : BitVec 32) :
    (¬ (fl &&& 1#32) = 0#32 ∧ (BitVec.setWidth 64 fl).toNat ≤ 7) ↔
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

private theorem st_coord_check (v : Int) (hv : vkCad3dInI64 v) :
    (BitVec.toNat (2097152 : BitVec 64) <
      (BitVec.toNat (BitVec.ofInt 64 v) + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) ↔
      ¬ atotalCoordBounded v := by
  have h1 := vkCad3d_bv64_shift_le_iff hv (B := 1048576) (by decide)
  have h2m : BitVec.toNat (2097152 : BitVec 64) = 2 * 1048576 := rfl
  have h1m : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  rw [h2m, h1m]; unfold atotalCoordBounded atotalMaxCoord; constructor
  · intro hGt hIn; exact absurd hGt (by have := h1.mpr hIn; omega)
  · intro hNot; exact Nat.lt_of_not_le fun hLe => hNot (h1.mp hLe)

private theorem st_or_zero_iff (a b : Int) (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b) :
    ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) = 0#64) ↔ (a = 0 ∧ b = 0) := by
  have h0R : vkCad3dInI64 0 := ⟨by decide, by decide⟩
  constructor
  · intro h
    have ha0 : BitVec.ofInt 64 a = 0#64 := BitVec.eq_of_getLsbD_eq fun i hi => by
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.1
    have hb0 : BitVec.ofInt 64 b = 0#64 := BitVec.eq_of_getLsbD_eq fun i hi => by
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.2
    exact ⟨(vkCad3d_bv64_ofInt_eq_iff ha h0R).mp ha0, (vkCad3d_bv64_ofInt_eq_iff hb h0R).mp hb0⟩
  · rintro ⟨rfl, rfl⟩; decide

public theorem st_regOutHdr_loads {p bfPtr twPtr : BitVec 64}
    {bCap nBnd tCap nTw nKill pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dRegOutHdrAt p bfPtr twPtr bCap nBnd tCap nTw nKill pad ⋆ R) m) :
    tCap < 2 ^ 64 ∧
    loadVal m i64 (p + 24#64) = some twPtr ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 tCap) := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hTc, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hTc,
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m)⟩

public theorem st_regOutHdr_store_nTw {p bfPtr twPtr : BitVec 64}
    {bCap nBnd tCap nTw newNTw nKill pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hNew : newNTw < 2 ^ 64)
    (hm : (VkCad3dRegOutHdrAt p bfPtr twPtr bCap nBnd tCap nTw nKill pad ⋆ R) m) :
    storeOk m i64 (p + 40#64) ∧
    (VkCad3dRegOutHdrAt p bfPtr twPtr bCap nBnd tCap newNTw nKill pad ⋆ R)
      (storeMem m i64 (p + 40#64) (BitVec.ofNat 64 newNTw)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hBc, hNb, hTc, _, hNk, hPd, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨st, hM⟩ := store_cell64 (BitVec.ofNat 64 newNTw)
    (fperm% hF : (cell64 (p + 40#64) _ ⋆ _) m)
  refine ⟨st, ?_⟩
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hM :
    ((cell64 p bfPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 bCap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 nBnd) ⋆ cell64 (p + 24#64) twPtr ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 tCap) ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 newNTw) ⋆
      cell64 (p + 48#64) (BitVec.ofNat 64 nKill) ⋆ cell64 (p + 56#64) (BitVec.ofNat 64 pad)) ⋆
     R) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hBc, hNb, hTc, hNew, hNk, hPd, hCa⟩, hRb⟩

private theorem st_array32_eight_eq {p : BitVec 64} (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) :
    array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7] =
      (cell (t := i32) p v0 ⋆ cell (t := i32) (p + 4#64) v1 ⋆
       cell (t := i32) (p + 8#64) v2 ⋆ cell (t := i32) (p + 12#64) v3 ⋆
       cell (t := i32) (p + 16#64) v4 ⋆ cell (t := i32) (p + 20#64) v5 ⋆
       cell (t := i32) (p + 24#64) v6 ⋆ cell (t := i32) (p + 28#64) v7) := by
  simp only [array, cell, show BitVec.ofNat 64 i32.bytes = 4#64 from rfl]
  rw [show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
      show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
      show p + 12#64 + 4#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl,
      show p + 20#64 + 4#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 4#64 = p + 28#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem st_pinchTwin_write {twPtr dstBv : BitVec 64} {baseOut cap : Nat}
    {acc : List AtotalPinchTwinModel} {R : Mem 64 → Prop} {m : Mem 64}
    (tw : AtotalPinchTwinModel) (hDstEq : dstBv.toNat = baseOut + acc.length)
    (hLt : baseOut + acc.length < cap)
    (hRg : tw.branchId < 2 ^ 32 ∧ tw.slotIdx < 2 ^ 32 ∧ tw.sectorIdx < 2 ^ 32 ∧
      tw.faceId < 2 ^ 32 ∧ tw.twinSlot < 2 ^ 32 ∧ tw.twinSec < 2 ^ 32 ∧
      tw.shellPair < 2 ^ 32 ∧ atotalInI32Range tw.orient)
    (hm : (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) acc ⋆
      VkCad3dU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)))
        (cap - (baseOut + acc.length)) ⋆ R) m) :
    let p := twPtr + dstBv * 32#64
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 tw.branchId)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 tw.slotIdx)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 tw.sectorIdx)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 tw.faceId)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofNat 32 tw.twinSlot)
    let m5 := storeMem m4 i32 (p + 20#64) (BitVec.ofNat 32 tw.twinSec)
    let m6 := storeMem m5 i32 (p + 24#64) (BitVec.ofNat 32 tw.shellPair)
    let m7 := storeMem m6 i32 (p + 28#64) (BitVec.ofInt 32 tw.orient)
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧ (∃ P, (P ⋆ R) m2) ∧
    (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) (acc ++ [tw]) ⋆
     VkCad3dU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (baseOut + (acc.length + 1))))
       (cap - (baseOut + (acc.length + 1))) ⋆ R) m7 := by
  have hUn := vkCad3d_gen_slots_uncons (base := twPtr) (s := 32)
    (Sl := fun q mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) q ws mx)
    (S := VkCad3dU32x8Slots) (fun _ _ => rfl) hLt
  rw [hUn] at hm
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hwsL, hwsA⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (twPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length))) ws mx) ⋆ _) m)
  rcases ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hwsL
  have hP : twPtr + dstBv * 32#64 = twPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)) := by
    rw [vkCad3d_bv64_mul_off, hDstEq]
  have hP2 : twPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * acc.length) =
      twPtr + BitVec.ofNat 64 (32 * (baseOut + acc.length)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hSp := sep_iff.mpr ⟨mS, mRest, hu, hdj, hwsA, hRest⟩
  rw [st_array32_eight_eq, ← hP] at hSp
  let p := twPtr + dstBv * 32#64
  obtain ⟨s0, ha0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.branchId)
    (fperm% hSp : (cell (t := i32) p _ ⋆ _) m)
  obtain ⟨s1, ha1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.slotIdx)
    (fperm% ha0 : (cell (t := i32) (p + 4#64) _ ⋆ _) _)
  obtain ⟨s2, ha2⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.sectorIdx)
    (fperm% ha1 : (cell (t := i32) (p + 8#64) _ ⋆ _) _)
  obtain ⟨s3, ha3⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.faceId)
    (fperm% ha2 : (cell (t := i32) (p + 12#64) _ ⋆ _) _)
  obtain ⟨s4, ha4⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.twinSlot)
    (fperm% ha3 : (cell (t := i32) (p + 16#64) _ ⋆ _) _)
  obtain ⟨s5, ha5⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.twinSec)
    (fperm% ha4 : (cell (t := i32) (p + 20#64) _ ⋆ _) _)
  obtain ⟨s6, ha6⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 tw.shellPair)
    (fperm% ha5 : (cell (t := i32) (p + 24#64) _ ⋆ _) _)
  obtain ⟨s7, ha7⟩ := vkCad3d_store_cell32 (BitVec.ofInt 32 tw.orient)
    (fperm% ha6 : (cell (t := i32) (p + 28#64) _ ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, by fperm ha2⟩, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dPinchTwinAt) (F := VkCad3dPinchTwinArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl), hP2, ← hP]
  rw [show baseOut + acc.length + 1 = baseOut + (acc.length + 1) by omega] at ha7
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% ha7 :
    ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆ cell (t := i32) (p + 8#64) _ ⋆
      cell (t := i32) (p + 12#64) _ ⋆ cell (t := i32) (p + 16#64) _ ⋆
      cell (t := i32) (p + 20#64) _ ⋆ cell (t := i32) (p + 24#64) _ ⋆
      cell (t := i32) (p + 28#64) _) ⋆ _) _)
  have hAt : VkCad3dPinchTwinAt p tw ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2.1,
     hRg.2.2.2.2.2.2.1, hRg.2.2.2.2.2.2.2, by rw [st_array32_eight_eq]; exact hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem st_pinchTwin_load_sec {twPtr idxBv : BitVec 64} {baseOut i : Nat}
    {xs : List AtotalPinchTwinModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hIdx : idxBv.toNat = baseOut + i)
    (hm : (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) xs ⋆ R) m) :
    loadVal m i32 (twPtr + idxBv * 32#64 + 8#64) =
      some (BitVec.ofNat 32 (xs[i]'hi).sectorIdx) := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dPinchTwinAt) (F := VkCad3dPinchTwinArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl) hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, _, _, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkCad3dPinchTwinAt _ (xs[i]'hi) ⋆ _) m)
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hR⟩
  have hP : twPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * i) =
      twPtr + idxBv * 32#64 := by
    rw [vkCad3d_bv64_mul_off, hIdx, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  rw [st_array32_eight_eq, hP] at hSp
  exact vkCad3d_loadVal_cell32
    (fperm% hSp : (cell (t := i32) (twPtr + idxBv * 32#64 + 8#64) _ ⋆ _) m)

private theorem st_pinchTwin_set_pair {twPtr idxBv : BitVec 64} {baseOut i : Nat}
    {xs : List AtotalPinchTwinModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hIdx : idxBv.toNat = baseOut + i)
    (twSlot twSec shPair : Nat) (htw : twSlot < 2 ^ 32) (hts : twSec < 2 ^ 32)
    (hsp : shPair < 2 ^ 32)
    (hm : (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) xs ⋆ R) m) :
    let p := twPtr + idxBv * 32#64; let x := xs[i]'hi
    let m1 := storeMem m i32 (p + 16#64) (BitVec.ofNat 32 twSlot)
    let m2 := storeMem m1 i32 (p + 20#64) (BitVec.ofNat 32 twSec)
    let m3 := storeMem m2 i32 (p + 24#64) (BitVec.ofNat 32 shPair)
    storeOk m i32 (p + 16#64) ∧ storeOk m1 i32 (p + 20#64) ∧ storeOk m2 i32 (p + 24#64) ∧
    (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut))
      (xs.set i { x with twinSlot := twSlot, twinSec := twSec, shellPair := shPair }) ⋆ R) m3 := by
  let x := xs[i]'hi
  rw [vkCad3d_gen_arr_focus (A := VkCad3dPinchTwinAt) (F := VkCad3dPinchTwinArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl) hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨h0, h1, h2, h3, _, _, _, h7, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkCad3dPinchTwinAt _ x ⋆ _) m)
  have hP : twPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * i) =
      twPtr + idxBv * 32#64 := by
    rw [vkCad3d_bv64_mul_off, hIdx, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hR⟩; rw [st_array32_eight_eq, hP] at hSp
  obtain ⟨s4, ha4⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 twSlot)
    (fperm% hSp : (cell (t := i32) (twPtr + idxBv * 32#64 + 16#64) _ ⋆ _) m)
  obtain ⟨s5, ha5⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 twSec)
    (fperm% ha4 : (cell (t := i32) (twPtr + idxBv * 32#64 + 20#64) _ ⋆ _) _)
  obtain ⟨s6, ha6⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 shPair)
    (fperm% ha5 : (cell (t := i32) (twPtr + idxBv * 32#64 + 24#64) _ ⋆ _) _)
  refine ⟨s4, s5, s6, ?_⟩
  rw [vkCad3d_gen_arr_set (A := VkCad3dPinchTwinAt) (F := VkCad3dPinchTwinArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl) hi]
  obtain ⟨ma, mb, hua, hdja, hma, hmb⟩ := sep_iff.mp (fperm% ha6 :
    ((cell (t := i32) (twPtr + idxBv * 32#64) (BitVec.ofNat 32 x.branchId) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 4#64) (BitVec.ofNat 32 x.slotIdx) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 8#64) (BitVec.ofNat 32 x.sectorIdx) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 12#64) (BitVec.ofNat 32 x.faceId) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 16#64) (BitVec.ofNat 32 twSlot) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 20#64) (BitVec.ofNat 32 twSec) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 24#64) (BitVec.ofNat 32 shPair) ⋆
      cell (t := i32) (twPtr + idxBv * 32#64 + 28#64) (BitVec.ofInt 32 x.orient)) ⋆
     (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) (xs.take i) ⋆
      VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut) +
        BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) _)
  let xN : AtotalPinchTwinModel :=
    { x with twinSlot := twSlot, twinSec := twSec, shellPair := shPair }
  have hAt : VkCad3dPinchTwinAt
      (twPtr + BitVec.ofNat 64 (32 * baseOut) + BitVec.ofNat 64 (32 * i)) xN ma :=
    ⟨h0, h1, h2, h3, htw, hts, hsp, h7, by rw [st_array32_eight_eq, hP]; exact hma⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hmb⟩; fperm hOut

private def StOneRingSecOk (cells : List AtotalCadCell3Model) (sectors : List AtotalJetSectorModel)
    (sf j : Nat) (hidx : sf + j < sectors.length) : Prop :=
  let s := sectors[sf + j]'hidx
  s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧ s.cellBelow ≠ s.cellAbove ∧
  (cells.getD s.cellBelow default).keep3d ≤ 1 ∧ (cells.getD s.cellAbove default).keep3d ≤ 1 ∧
  atotalJetValid s ∧
  (∀ (_ : 0 < j) (hprv : sf + j - 1 < sectors.length),
    atotalJetLt (sectors[sf + j - 1]'hprv) s ∧ (sectors[sf + j - 1]'hprv).cellAbove = s.cellBelow)

private theorem st_ringWf_of_back {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd : Nat}
    (h1 : 1 ≤ cells.length) (h2 : cells.length ≤ atotalMaxCells)
    (h3 : 2 ≤ sd) (h4 : sf + sd ≤ sectors.length) (h5 : sectors.length ≤ atotalMaxSectors)
    (hPrev : ∀ (j : Nat) (_ : j < sd) (hidx : sf + j < sectors.length),
      StOneRingSecOk cells sectors sf j hidx)
    (hWrap : ∀ (hlast : sf + sd - 1 < sectors.length) (hfirst : sf < sectors.length),
      (sectors[sf + sd - 1]'hlast).cellAbove = (sectors[sf]'hfirst).cellBelow) :
    AtotalBranchRingWf cells sectors sf sd := by
  refine ⟨h1, h2, h3, h4, h5, fun j hj hidx => ?_, hWrap⟩
  have hp := hPrev j hj hidx
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, fun hj1 hidx2 => ?_⟩
  have hsub : sf + (j + 1) - 1 = sf + j := by omega
  have hadd : sf + (j + 1) = sf + j + 1 := by omega
  have hStep := (hPrev (j + 1) hj1 (by omega)).2.2.2.2.2.2 (by omega) (by omega)
  simpa [hsub, hadd] using hStep

public theorem st_pinch_snoc_pts {surv : List (Nat × AtotalJetSectorModel × Nat × Nat)}
    {acc : List AtotalPinchTwinModel} {idx kb ka : Nat} {s : AtotalJetSectorModel}
    (hLen : acc.length = surv.length)
    (hPrev : ∀ (q : Nat) (hq : q < acc.length),
      let (i, sc, k0, _) := surv.getD q (0, default, 0, 0)
      let t := acc[q]'hq
      t.branchId = sc.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
      t.faceId = sc.faceId ∧ t.orient = (if k0 == 1 then 1 else -1)) :
    let tw : AtotalPinchTwinModel :=
      { branchId := s.branchId, slotIdx := acc.length, sectorIdx := idx, faceId := s.faceId,
        twinSlot := 0, twinSec := 0, shellPair := 0, orient := if kb == 1 then 1 else -1 }
    ∀ (q : Nat) (hq : q < (acc ++ [tw]).length),
      let (i, sc, k0, _) := (surv ++ [(idx, s, kb, ka)]).getD q (0, default, 0, 0)
      let t := (acc ++ [tw])[q]'hq
      t.branchId = sc.branchId ∧ t.slotIdx = q ∧ t.sectorIdx = i ∧
      t.faceId = sc.faceId ∧ t.orient = (if k0 == 1 then 1 else -1) := by
  intro tw q hq
  by_cases hqLt : q < acc.length
  · rw [List.getElem_append_left hqLt, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact hPrev q hqLt
  · have hqEq : q = acc.length := by simp at hq; omega
    subst hqEq
    rw [show (acc ++ [tw])[acc.length]'hq = tw from by simp, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hLen, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]; exact ⟨rfl, hLen, rfl, rfl, rfl⟩

private theorem st_pinch_upd_eq_res {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd fk q tw sp secTw : Nat}
    {t : AtotalPinchTwinModel}
    (hq : q < (atotalDecomposeBranchPinch cells sectors sf sd).length)
    (hfk : fk = match (atotalBranchSurviving cells sectors sf sd)[0]? with
      | some (_, _, kb, _) => kb | none => 0)
    (htw : tw = atotalPairSlot (atotalDecomposeBranchPinch cells sectors sf sd).length fk q)
    (hsp : sp = atotalShellPairIdx (atotalDecomposeBranchPinch cells sectors sf sd).length fk q)
    (hsec : secTw = ((atotalBranchSurviving cells sectors sf sd).getD tw (0, default, 0, 0)).1)
    (hf : let r := (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq
      t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
      t.faceId = r.faceId ∧ t.orient = r.orient) :
    { t with twinSlot := tw, twinSec := secTw, shellPair := sp } =
      (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq := by
  have hR := atotalDecomposeBranchPinch_getElem cells sectors sf sd q hq
  have hL := atotalDecomposeBranchPinch_len cells sectors sf sd
  dsimp only at hf; rw [hR] at hf ⊢; rw [hL] at htw hsp
  rcases hopt : (atotalBranchSurviving cells sectors sf sd)[0]? with _ | ⟨_, _, kb, _⟩ <;>
    simp only [hopt] at hfk ⊢ <;> subst hfk htw hsp hsec <;>
    rcases t with ⟨_, _, _, _, _, _, _, _⟩ <;> dsimp only at hf ⊢ <;>
    rcases hf with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> rfl

public theorem st_setWidth32_eq_ofNat32 (x : BitVec 64) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

public theorem st_pinch_pair_step_mem {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf sd fk baseOut : Nat}
    {twPtr aBv bBv pair baseBv : BitVec 64} {cur : List AtotalPinchTwinModel}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hSecMax : sectors.length ≤ atotalMaxSectors) (hSfSdLe : sf + sd ≤ sectors.length)
    (hCurLen : cur.length = (atotalDecomposeBranchPinch cells sectors sf sd).length)
    (hEven : (atotalDecomposeBranchPinch cells sectors sf sd).length % 2 = 0)
    (hPairLt : pair.toNat < (atotalDecomposeBranchPinch cells sectors sf sd).length / 2)
    (hfkEq : fk = match (atotalBranchSurviving cells sectors sf sd)[0]? with
      | some (_, _, kb, _) => kb | none => 0)
    (hBaseN : baseBv.toNat = baseOut) (hFit : baseOut + cur.length < 2 ^ 64)
    (haEq : aBv.toNat = if fk = 0 then pair.toNat * 2 else pair.toNat * 2 + 1)
    (hbEq : bBv.toNat = if fk = 0 then pair.toNat * 2 + 1
      else if pair.toNat * 2 + 2 = (atotalDecomposeBranchPinch cells sectors sf sd).length
      then 0 else pair.toNat * 2 + 2)
    (hCurPts : ∀ (q : Nat) (hq : q < (atotalDecomposeBranchPinch cells sectors sf sd).length),
      let t := cur[q]'(hCurLen ▸ hq)
      let r := (atotalDecomposeBranchPinch cells sectors sf sd)[q]'hq
      t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
      t.faceId = r.faceId ∧ t.orient = r.orient ∧
      (atotalShellPairIdx (atotalDecomposeBranchPinch cells sectors sf sd).length fk q <
        pair.toNat → t = r))
    (hm : (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) cur ⋆ R) ml) :
    let res := atotalDecomposeBranchPinch cells sectors sf sd
    let pa := twPtr + (baseBv + aBv) * 32#64
    let pb := twPtr + (baseBv + bBv) * 32#64
    ∃ secA secB : BitVec 32,
      loadVal ml i32 (pa + 8#64) = some secA ∧ loadVal ml i32 (pb + 8#64) = some secB ∧
      let m1 := storeMem ml i32 (pa + 16#64) (BitVec.setWidth 32 bBv)
      let m2 := storeMem m1 i32 (pa + 20#64) secB
      let m3 := storeMem m2 i32 (pa + 24#64) (BitVec.setWidth 32 pair)
      let m4 := storeMem m3 i32 (pb + 16#64) (BitVec.setWidth 32 aBv)
      let m5 := storeMem m4 i32 (pb + 20#64) secA
      let m6 := storeMem m5 i32 (pb + 24#64) (BitVec.setWidth 32 pair)
      storeOk ml i32 (pa + 16#64) ∧ storeOk m1 i32 (pa + 20#64) ∧ storeOk m2 i32 (pa + 24#64) ∧
      storeOk m3 i32 (pb + 16#64) ∧ storeOk m4 i32 (pb + 20#64) ∧ storeOk m5 i32 (pb + 24#64) ∧
      ∃ (cur2 : List AtotalPinchTwinModel) (hLen2 : cur2.length = res.length),
        (∀ (q : Nat) (hq : q < res.length),
          let t := cur2[q]'(hLen2 ▸ hq); let r := res[q]'hq
          t.branchId = r.branchId ∧ t.slotIdx = r.slotIdx ∧ t.sectorIdx = r.sectorIdx ∧
          t.faceId = r.faceId ∧ t.orient = r.orient ∧
          (atotalShellPairIdx res.length fk q < pair.toNat + 1 → t = r)) ∧
        (VkCad3dPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * baseOut)) cur2 ⋆ R) m6 := by
  let res := atotalDecomposeBranchPinch cells sectors sf sd
  let aN := if fk = 0 then pair.toNat * 2 else pair.toNat * 2 + 1
  let bN := if fk = 0 then pair.toNat * 2 + 1
    else if pair.toNat * 2 + 2 = res.length then 0 else pair.toNat * 2 + 2
  obtain ⟨haR, hbR, habNe, hSlotA, hSlotB, hShA, hShB⟩ :=
    atotalPairSlot_pair (m := res.length) (fk := fk) hEven hPairLt
  have haC : aN < cur.length := hCurLen ▸ haR; have hbC : bN < cur.length := hCurLen ▸ hbR
  have hDa : (baseBv + aBv).toNat = baseOut + aN := by
    rw [BitVec.toNat_add, hBaseN, haEq, Nat.mod_eq_of_lt (by dsimp only [aN] at haC ⊢; omega)]
  have hDb : (baseBv + bBv).toNat = baseOut + bN := by
    rw [BitVec.toNat_add, hBaseN, hbEq, Nat.mod_eq_of_lt (by dsimp only [bN, res] at hbC ⊢; omega)]
  have hResLen : res.length = (atotalBranchSurviving cells sectors sf sd).length :=
    atotalDecomposeBranchPinch_len cells sectors sf sd
  have hResMax : res.length ≤ atotalMaxSectors := by
    have := atotalBranchSurviving_le cells sectors sf sd
    dsimp only [res, atotalMaxSectors] at hSecMax hResLen ⊢; omega
  have hSecAEq : (cur[aN]'haC).sectorIdx =
      ((atotalBranchSurviving cells sectors sf sd).getD aN (0, default, 0, 0)).1 := by
    rw [(hCurPts aN haR).2.2.1, atotalDecomposeBranchPinch_getElem cells sectors sf sd aN haR]; rfl
  have hSecBEq : (cur[bN]'hbC).sectorIdx =
      ((atotalBranchSurviving cells sectors sf sd).getD bN (0, default, 0, 0)).1 := by
    rw [(hCurPts bN hbR).2.2.1, atotalDecomposeBranchPinch_getElem cells sectors sf sd bN hbR]; rfl
  have hSecALt : (cur[aN]'haC).sectorIdx < 2 ^ 32 := by
    rw [hSecAEq]; have := atotalBranchSurviving_idx_lt cells sectors sf sd aN (by omega)
    dsimp only [atotalMaxSectors] at hSecMax; omega
  have hSecBLt : (cur[bN]'hbC).sectorIdx < 2 ^ 32 := by
    rw [hSecBEq]; have := atotalBranchSurviving_idx_lt cells sectors sf sd bN (by omega)
    dsimp only [atotalMaxSectors] at hSecMax; omega
  have hP' : pair.toNat < res.length / 2 := hPairLt
  obtain ⟨sa4, sa5, sa6, hMemA⟩ := st_pinchTwin_set_pair haC hDa bN (cur[bN]'hbC).sectorIdx
    pair.toNat (by dsimp only [atotalMaxSectors] at hResMax; omega) hSecBLt
    (by dsimp only [atotalMaxSectors, res] at hResMax hP' ⊢; omega) hm
  obtain ⟨sb4, sb5, sb6, hMemB⟩ := st_pinchTwin_set_pair
    (by rw [List.length_set]; exact hbC) hDb aN (cur[aN]'haC).sectorIdx pair.toNat
    (by dsimp only [atotalMaxSectors] at hResMax; omega) hSecALt
    (by dsimp only [atotalMaxSectors, res] at hResMax hP' ⊢; omega) hMemA
  have hTrA : BitVec.setWidth 32 aBv = BitVec.ofNat 32 aN := by rw [st_setWidth32_eq_ofNat32, haEq]
  have hTrB : BitVec.setWidth 32 bBv = BitVec.ofNat 32 bN := by rw [st_setWidth32_eq_ofNat32, hbEq]
  simp only [← hTrB, ← st_setWidth32_eq_ofNat32 pair, ← hTrA] at sa4 sa5 sa6 sb4 sb5 sb6 hMemB
  refine ⟨BitVec.ofNat 32 (cur[aN]'haC).sectorIdx, BitVec.ofNat 32 (cur[bN]'hbC).sectorIdx,
    st_pinchTwin_load_sec haC hDa hm, st_pinchTwin_load_sec hbC hDb hm,
    sa4, sa5, sa6, sb4, sb5, sb6, _, by simp [hCurLen], fun q hq => ?_, hMemB⟩
  by_cases hqb : q = bN
  · subst hqb; rw [List.getElem_set_self, List.getElem_set_ne habNe,
      st_pinch_upd_eq_res (tw := aN) (sp := pair.toNat) hbR hfkEq hSlotB.symm hShB.symm hSecAEq
        (let h := hCurPts bN hbR; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [List.getElem_set_ne (Ne.symm hqb)]
    by_cases hqa : q = aN
    · subst hqa; rw [List.getElem_set_self,
        st_pinch_upd_eq_res (tw := bN) (sp := pair.toNat) haR hfkEq hSlotA.symm hShA.symm hSecBEq
          (let h := hCurPts aN haR; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hqa)]; have hOld := hCurPts q hq
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1,
        fun hlt => hOld.2.2.2.2.2 ?_⟩
      have hneP : atotalShellPairIdx res.length fk q ≠ pair.toNat := fun he =>
        (atotalShellPairIdx_eq_pair hEven hPairLt hq he).elim hqa hqb
      dsimp only [res] at hlt hneP; omega

public theorem st_surv_step_ne {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf k : Nat} (hi : sf + k < sectors.length)
    (hb : (sectors[sf + k]'hi).cellBelow < cells.length)
    (ha : (sectors[sf + k]'hi).cellAbove < cells.length)
    (hne : (cells[(sectors[sf + k]'hi).cellBelow]'hb).keep3d ≠
      (cells[(sectors[sf + k]'hi).cellAbove]'ha).keep3d) :
    let s := sectors[sf + k]'hi
    atotalBranchSurviving cells sectors sf (k + 1) = atotalBranchSurviving cells sectors sf k ++
      [(sf + k, s, (cells[s.cellBelow]'hb).keep3d, (cells[s.cellAbove]'ha).keep3d)] := by
  simp only [atotalBranchSurviving, st_getD_eq hi,
    congrArg AtotalCadCell3Model.keep3d (st_getD_eq hb),
    congrArg AtotalCadCell3Model.keep3d (st_getD_eq ha), bne_iff_ne.mpr hne, ↓reduceIte]

public theorem st_surv_step_eq {cells : List AtotalCadCell3Model}
    {sectors : List AtotalJetSectorModel} {sf k : Nat} (hi : sf + k < sectors.length)
    (hb : (sectors[sf + k]'hi).cellBelow < cells.length)
    (ha : (sectors[sf + k]'hi).cellAbove < cells.length)
    (heq : (cells[(sectors[sf + k]'hi).cellBelow]'hb).keep3d =
      (cells[(sectors[sf + k]'hi).cellAbove]'ha).keep3d) :
    atotalBranchSurviving cells sectors sf (k + 1) = atotalBranchSurviving cells sectors sf k := by
  simp only [atotalBranchSurviving, st_getD_eq hi,
    congrArg AtotalCadCell3Model.keep3d (st_getD_eq hb),
    congrArg AtotalCadCell3Model.keep3d (st_getD_eq ha), heq,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private theorem st_loadVal_frame_jetRo {m mR : Mem 64} {P : Mem 64 → Prop} {p : BitVec 64}
    {s : AtotalJetSectorModel} (hFr : (Eq mR ⋆ P) m) (hRo : VkCad3dJetSectorRoAt p s mR) :
    VkCad3dJetSectorRoAt p s m := by
  rcases hRo with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    loadVal_frame hFr l1, loadVal_frame hFr l2, fun k hk => loadVal_frame hFr (l3 k hk),
    loadVal_frame hFr l4, loadVal_frame hFr l5, loadVal_frame hFr l6, loadVal_frame hFr l7,
    loadVal_frame hFr l8, loadVal_frame hFr l9, loadVal_frame hFr l10, loadVal_frame hFr l11,
    loadVal_frame hFr l12, loadVal_frame hFr l13⟩

/-! ## 2. Function `15a`: `vkCad3d_check_branch_rings_wp` -/

private theorem st_rings_finish_ok {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {branches : List AtotalBranchModel}
    {sectors : List AtotalJetSectorModel} {verts : List AtotalVertStarModel}
    {incids : List AtotalVertIncidModel} {tCap : Nat}
    (hNcPos : 1 ≤ cells.length) (hNcMax : cells.length ≤ vkCad3dMaxCells)
    (hShMax : sheets.length ≤ atotalMaxSheets) (hBrMax : branches.length ≤ atotalMaxBranches)
    (hScMax : sectors.length ≤ atotalMaxSectors) (hVtMax : verts.length ≤ atotalMaxVerts)
    (hInMax : incids.length ≤ atotalMaxIncids) (hTcMax : tCap ≤ vkCad3dMaxSectors)
    (hSecTot : atotalBranchSecPrefix branches branches.length = sectors.length)
    (hTwFit : (atotalDecomposeAllPinches cells branches sectors).length ≤ tCap)
    (hBrAll : ∀ (j : Nat) (hj : j < branches.length),
      let br := branches[j]'hj
      br.branchId = j ∧ br.sectorFirst = atotalBranchSecPrefix branches j ∧
      2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
      br.v0 < verts.length ∧ br.v1 < verts.length ∧
      (br.flags &&& 1#32) = 1#32 ∧ br.flags.toNat ≤ 7 ∧
      AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg) :
    1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
    sheets.length ≤ atotalMaxSheets ∧ incids.length ≤ atotalMaxIncids ∧
    AtotalBranchesWf branches sectors.length verts.length ∧
    VkCad3dAllBranchRingsWf cells branches sectors ∧
    tCap ≤ vkCad3dMaxSectors ∧ (atotalDecomposeAllPinches cells branches sectors).length ≤ tCap :=
  ⟨hNcPos, hNcMax, hShMax, hInMax,
   ⟨hBrMax, hScMax, hVtMax, fun j hj => let h := hBrAll j hj
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
       h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩, hSecTot⟩,
   ⟨hNcPos, hNcMax, hBrMax, hScMax, fun j hj => let h := hBrAll j hj
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2⟩, hSecTot⟩,
   hTcMax, hTwFit⟩

private theorem st_rings_wrap_addrs {scPtr : BitVec 64} {sf sd nSc : Nat}
    (hsf32 : sf < 2 ^ 32) (hsd32 : sd < 2 ^ 32) (hsdGe2 : 2 ≤ sd)
    (hFit : sf + sd ≤ nSc) (hScMax : nSc ≤ atotalMaxSectors) :
    scPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) +
      BitVec.setWidth 64 (BitVec.ofNat 32 sd) - 1#64) * 128#64 =
      scPtr + BitVec.ofNat 64 (128 * (sf + sd - 1)) ∧
    scPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sf) * 128#64 =
      scPtr + BitVec.ofNat 64 (128 * sf) := by
  have hsfZ := vkCad3d_bv32_zext64_toNat sf hsf32
  have hsdZ := vkCad3d_bv32_zext64_toNat sd hsd32
  have hAddN : (BitVec.setWidth 64 (BitVec.ofNat 32 sf) +
      BitVec.setWidth 64 (BitVec.ofNat 32 sd)).toNat = sf + sd := by
    rw [BitVec.toNat_add, hsfZ, hsdZ,
      Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hScMax; omega)]
  have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
  have hLastN : (BitVec.setWidth 64 (BitVec.ofNat 32 sf) +
      BitVec.setWidth 64 (BitVec.ofNat 32 sd) - 1#64).toNat = sf + sd - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hAddN, h1Bv]; omega)), hAddN, h1Bv]
  exact ⟨by rw [vkCad3d_bv64_mul_off, hLastN], by rw [vkCad3d_bv64_mul_off, hsfZ]⟩

private theorem st_rings_prv_addr {scPtr k : BitVec 64} {sf nSc : Nat}
    (hsf32 : sf < 2 ^ 32) (hkPos : 0 < k.toNat) (hIdxLt : sf + k.toNat < nSc)
    (hScMax : nSc ≤ atotalMaxSectors) :
    scPtr + ((BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) - 1#64) * 128#64 =
      scPtr + BitVec.ofNat 64 (128 * (sf + k.toNat - 1)) := by
  have hsfZ := vkCad3d_bv32_zext64_toNat sf hsf32
  have hIdxN : (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k).toNat = sf + k.toNat := by
    rw [BitVec.toNat_add, hsfZ,
      Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hScMax; omega)]
  have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
  have hPrvN : ((BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) - 1#64).toNat =
      sf + k.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hIdxN, h1Bv]; omega)), hIdxN, h1Bv]
  rw [vkCad3d_bv64_mul_off, hPrvN]

private theorem st_rings_even_and1 {mCnt : BitVec 64} {n : Nat}
    (hmEq : mCnt.toNat = n) (hEven : n % 2 = 0) : mCnt &&& 1#64 = 0#64 := by
  have hAnd : (mCnt &&& 1#64).toNat = mCnt.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  exact BitVec.eq_of_toNat_eq (by rw [hAnd, hmEq, hEven]; rfl)

private theorem st_rings_sub_sc {curSec : BitVec 64} {nSc : Nat}
    (hLe : curSec.toNat ≤ nSc) (hSc64 : nSc < 2 ^ 64) :
    (2 ^ 64 - curSec.toNat + nSc) % 2 ^ 64 = nSc - curSec.toNat := by
  have h1 : 2 ^ 64 - curSec.toNat + nSc = 2 ^ 64 + (nSc - curSec.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem st_rings_jet_loop_step_addr {scPtr k : BitVec 64} {sf nSc : Nat}
    (hsf32 : sf < 2 ^ 32) (hIdxLt : sf + k.toNat < nSc) (hScMax : nSc ≤ atotalMaxSectors) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k).toNat = sf + k.toNat ∧
    scPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) * 128#64 =
      scPtr + BitVec.ofNat 64 (128 * (sf + k.toNat)) := by
  have hsfZ := vkCad3d_bv32_zext64_toNat sf hsf32
  have hN : (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k).toNat = sf + k.toNat := by
    rw [BitVec.toNat_add, hsfZ, Nat.mod_eq_of_lt (by unfold atotalMaxSectors at hScMax; omega)]
  exact ⟨hN, by rw [vkCad3d_bv64_mul_off, hN]⟩

private theorem st_rings_fail_sec {cells : List AtotalCadCell3Model}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {b k : Nat} (hbLt : b < branches.length) (hkLt : k < (branches[b]'hbLt).sectorDeg)
    (hIdxLt : (branches[b]'hbLt).sectorFirst + k < sectors.length)
    (hRings : VkCad3dAllBranchRingsWf cells branches sectors) :
    let sc := sectors[(branches[b]'hbLt).sectorFirst + k]'hIdxLt
    sc.cellBelow < cells.length ∧ sc.cellAbove < cells.length ∧
    sc.cellBelow ≠ sc.cellAbove ∧ (cells.getD sc.cellBelow default).keep3d ≤ 1 ∧
    (cells.getD sc.cellAbove default).keep3d ≤ 1 ∧ atotalJetValid sc := by
  have hR := (hRings.2.2.2.2.1 b hbLt).2.2.2.2.2.2.2.2.1 k hkLt hIdxLt
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1⟩

private theorem st_rings_sc_hdr_bounds {sc : AtotalJetSectorModel} {ncBv : BitVec 64} {nc : Nat}
    (hNc : ncBv.toNat = nc) (hcb32 : sc.cellBelow < 2 ^ 32) (hca32 : sc.cellAbove < 2 ^ 32)
    (hjo32 : sc.jetOrd < 2 ^ 32)
    (hcbLt' : ¬ ncBv.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sc.cellBelow)).toNat)
    (hcaLt' : ¬ ncBv.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sc.cellAbove)).toNat)
    (hcbNe' : ¬ BitVec.setWidth 64 (BitVec.ofNat 32 sc.cellBelow) =
      BitVec.setWidth 64 (BitVec.ofNat 32 sc.cellAbove))
    (hjoNe0' : ¬ BitVec.setWidth 64 (BitVec.ofNat 32 sc.jetOrd) = 0)
    (hjoMax' : ¬ (8#64 : BitVec 64).toNat <
      (BitVec.setWidth 64 (BitVec.ofNat 32 sc.jetOrd)).toNat) :
    sc.cellBelow < nc ∧ sc.cellAbove < nc ∧ sc.cellBelow ≠ sc.cellAbove ∧
    1 ≤ sc.jetOrd ∧ sc.jetOrd ≤ atotalMaxJetOrd := by
  have hcbZ := vkCad3d_bv32_zext64_toNat sc.cellBelow hcb32
  have hcaZ := vkCad3d_bv32_zext64_toNat sc.cellAbove hca32
  have hjoZ := vkCad3d_bv32_zext64_toNat sc.jetOrd hjo32
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl; have h0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [hcbZ, hNc] at hcbLt'; rw [hcaZ, hNc] at hcaLt'; rw [hjoZ, h8] at hjoMax'
  refine ⟨by omega, by omega,
    fun hEq => hcbNe' (BitVec.eq_of_toNat_eq (by rw [hcbZ, hcaZ, hEq])),
    by have hne : sc.jetOrd ≠ 0 :=
         fun h0' => hjoNe0' (BitVec.eq_of_toNat_eq (by rw [hjoZ, h0', h0]))
       omega,
    by unfold atotalMaxJetOrd; omega⟩

private theorem st_rings_txy_ok {tx ty : Int} (htxR : vkCad3dInI64 tx) (htyR : vkCad3dInI64 ty)
    (htxO : ¬ BitVec.toNat (2097152 : BitVec 64) <
      (BitVec.toNat (BitVec.ofInt 64 tx) + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64)
    (htyO : ¬ BitVec.toNat (2097152 : BitVec 64) <
      (BitVec.toNat (BitVec.ofInt 64 ty) + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64)
    (hnz : ¬ (BitVec.ofInt 64 tx ||| BitVec.ofInt 64 ty) = 0#64) :
    atotalCoordBounded tx ∧ atotalCoordBounded ty ∧ (tx ≠ 0 ∨ ty ≠ 0) :=
  ⟨Classical.byContradiction fun h => htxO ((st_coord_check tx htxR).mpr h),
   Classical.byContradiction fun h => htyO ((st_coord_check ty htyR).mpr h),
   by by_cases hx : tx = 0
      · by_cases hy : ty = 0
        · exact absurd ((st_or_zero_iff tx ty htxR htyR).mpr ⟨hx, hy⟩) hnz
        · exact Or.inr hy
      · exact Or.inl hx⟩

private theorem st_rings_br_hdr_ok {br : AtotalBranchModel} {b curSec : BitVec 64}
    {nSc nVt pref : Nat} (hCurEq : curSec.toNat = pref) (hCurLe : curSec.toNat ≤ nSc)
    (hSc64 : nSc < 2 ^ 64) (hVt64 : nVt < 2 ^ 64)
    (hbid32 : br.branchId < 2 ^ 32) (hsf32 : br.sectorFirst < 2 ^ 32)
    (hsd32 : br.sectorDeg < 2 ^ 32) (hv032 : br.v0 < 2 ^ 32) (hv132 : br.v1 < 2 ^ 32)
    (hbidEq : BitVec.setWidth 64 (BitVec.ofNat 32 br.branchId) = b)
    (hsfEq : BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorFirst) = curSec)
    (hsdGe2' : ¬ (BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorDeg)).toNat <
      (2#64 : BitVec 64).toNat)
    (hsdFit' : ¬ (BitVec.ofNat 64 nSc - curSec).toNat <
      (BitVec.setWidth 64 (BitVec.ofNat 32 br.sectorDeg)).toNat)
    (hv0Lt' : ¬ (BitVec.ofNat 64 nVt).toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 br.v0)).toNat)
    (hv1Lt' : ¬ (BitVec.ofNat 64 nVt).toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 br.v1)).toNat) :
    br.branchId = b.toNat ∧ br.sectorFirst = pref ∧ 2 ≤ br.sectorDeg ∧
    br.sectorFirst + br.sectorDeg ≤ nSc ∧ br.v0 < nVt ∧ br.v1 < nVt := by
  have hbidZ := vkCad3d_bv32_zext64_toNat br.branchId hbid32
  have hsfZ := vkCad3d_bv32_zext64_toNat br.sectorFirst hsf32
  have hsdZ := vkCad3d_bv32_zext64_toNat br.sectorDeg hsd32
  have hv0Z := vkCad3d_bv32_zext64_toNat br.v0 hv032
  have hv1Z := vkCad3d_bv32_zext64_toNat br.v1 hv132
  have hSub : (BitVec.ofNat 64 nSc - curSec).toNat = nSc - curSec.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [vkCad3d_bv64_ofNat_toNat hSc64]; omega)),
      vkCad3d_bv64_ofNat_toNat hSc64]
  have hbidOk : br.branchId = b.toNat := by
    have := congrArg BitVec.toNat hbidEq; rwa [hbidZ] at this
  have hsfOk : br.sectorFirst = pref := by
    have := congrArg BitVec.toNat hsfEq; rw [hsfZ, hCurEq] at this; exact this
  rw [hsdZ, show (2#64 : BitVec 64).toNat = 2 from rfl] at hsdGe2'
  rw [hsdZ, hSub] at hsdFit'
  rw [hv0Z, vkCad3d_bv64_ofNat_toNat hVt64] at hv0Lt'
  rw [hv1Z, vkCad3d_bv64_ofNat_toNat hVt64] at hv1Lt'
  exact ⟨hbidOk, hsfOk, by omega, by omega, by omega, by omega⟩

private theorem st_rings_step_fail {cells : List AtotalCadCell3Model}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {b k : Nat} (hbLt : b < branches.length) (hkLt : k < (branches[b]'hbLt).sectorDeg)
    (hkPos : 0 < k) (hIdxLt : (branches[b]'hbLt).sectorFirst + k < sectors.length)
    (hRings : VkCad3dAllBranchRingsWf cells branches sectors) :
    let sf := (branches[b]'hbLt).sectorFirst
    atotalJetLt (sectors[sf + k - 1]'(by omega)) (sectors[sf + k]'hIdxLt) ∧
    (sectors[sf + k - 1]'(by omega)).cellAbove = (sectors[sf + k]'hIdxLt).cellBelow := by
  have hEqIdx : (branches[b]'hbLt).sectorFirst + (k - 1) =
      (branches[b]'hbLt).sectorFirst + k - 1 := by omega
  have hSubAdd : (branches[b]'hbLt).sectorFirst + k - 1 + 1 =
      (branches[b]'hbLt).sectorFirst + k := by omega
  have hR := (hRings.2.2.2.2.1 b hbLt).2.2.2.2.2.2.2.2.1 (k - 1) (by omega) (by omega)
  have hStep := hR.2.2.2.2.2.2 (by omega) (by omega)
  have h1 := hStep.1; have h2 := hStep.2
  simp only [hEqIdx, hSubAdd] at h1 h2; exact ⟨h1, h2⟩

private theorem st_rings_loop1_step_adds {cells : List AtotalCadCell3Model}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {curSec totTw mCnt : BitVec 64} {b : Nat} (hbLt : b < branches.length)
    (hScMax : sectors.length ≤ atotalMaxSectors)
    (hsd32 : (branches[b]'hbLt).sectorDeg < 2 ^ 32)
    (hCurEq : curSec.toNat = (branches[b]'hbLt).sectorFirst)
    (hFit : (branches[b]'hbLt).sectorFirst + (branches[b]'hbLt).sectorDeg ≤ sectors.length)
    (hTwLe : totTw.toNat ≤ curSec.toNat)
    (hmEq : mCnt.toNat = (atotalBranchSurviving cells sectors
      (branches[b]'hbLt).sectorFirst (branches[b]'hbLt).sectorDeg).length) :
    (curSec + BitVec.setWidth 64 (BitVec.ofNat 32 (branches[b]'hbLt).sectorDeg)).toNat =
      curSec.toNat + (branches[b]'hbLt).sectorDeg ∧
    (totTw + mCnt).toNat = totTw.toNat + mCnt.toNat ∧
    totTw.toNat + mCnt.toNat ≤ curSec.toNat + (branches[b]'hbLt).sectorDeg := by
  have hsdZ := vkCad3d_bv32_zext64_toNat (branches[b]'hbLt).sectorDeg hsd32
  have hSLe := atotalBranchSurviving_le cells sectors
    (branches[b]'hbLt).sectorFirst (branches[b]'hbLt).sectorDeg
  unfold atotalMaxSectors at hScMax
  exact ⟨by rw [BitVec.toNat_add, hsdZ, Nat.mod_eq_of_lt (by omega)],
    by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)], by omega⟩

private theorem st_rings_cell_addr {c3Ptr : BitVec 64} {id : Nat} (h32 : id < 2 ^ 32) :
    c3Ptr + BitVec.setWidth 64 (BitVec.ofNat 32 id) * 64#64 =
      c3Ptr + BitVec.ofNat 64 (64 * id) := by
  rw [vkCad3d_bv64_mul_off, vkCad3d_bv32_zext64_toNat id h32]

private theorem st_rings_flag_ok {fl : BitVec 32}
    (h1 : ¬ (fl &&& 1#32) = 0#32)
    (h2 : ¬ (7#64 : BitVec 64).toNat < (BitVec.setWidth 64 fl).toNat) :
    (fl &&& 1#32) = 1#32 ∧ fl.toNat ≤ 7 :=
  (st_flag_ok_iff fl).mp ⟨h1, by
    rw [BitVec.toNat_setWidth] at h2 ⊢
    have hZ : fl.toNat % 2 ^ 64 = fl.toNat := Nat.mod_eq_of_lt (Nat.lt_trans fl.isLt (by decide))
    rw [hZ] at h2 ⊢; have : (7#64 : BitVec 64).toNat = 7 := rfl; omega⟩

private theorem st_rings_entry_bounds {ncBv tCapBv : BitVec 64}
    {nc nSh nBr nSc nVt nIn : Nat} (hNc : ncBv.toNat = nc)
    (hSh64 : nSh < 2 ^ 64) (hBr64 : nBr < 2 ^ 64) (hSc64 : nSc < 2 ^ 64)
    (hVt64 : nVt < 2 ^ 64) (hIn64 : nIn < 2 ^ 64)
    (h1 : ¬ ncBv = 0) (h2 : ¬ (16384 : BitVec 64).toNat < ncBv.toNat)
    (h3 : ¬ (16384 : BitVec 64).toNat < nSh % 2 ^ 64)
    (h4 : ¬ (4096 : BitVec 64).toNat < nBr % 2 ^ 64)
    (h5 : ¬ (16384 : BitVec 64).toNat < nSc % 2 ^ 64)
    (h6 : ¬ (4096 : BitVec 64).toNat < nVt % 2 ^ 64)
    (h7 : ¬ (16384 : BitVec 64).toNat < nIn % 2 ^ 64)
    (h8 : ¬ (16384 : BitVec 64).toNat < tCapBv.toNat) :
    1 ≤ nc ∧ nc ≤ vkCad3dMaxCells ∧ nSh ≤ atotalMaxSheets ∧ nBr ≤ atotalMaxBranches ∧
    nSc ≤ atotalMaxSectors ∧ nVt ≤ atotalMaxVerts ∧ nIn ≤ atotalMaxIncids ∧
    tCapBv.toNat ≤ vkCad3dMaxSectors := by
  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
  rw [h16k, hNc] at h2; rw [h16k, Nat.mod_eq_of_lt hSh64] at h3
  rw [h4k, Nat.mod_eq_of_lt hBr64] at h4; rw [h16k, Nat.mod_eq_of_lt hSc64] at h5
  rw [h4k, Nat.mod_eq_of_lt hVt64] at h6; rw [h16k, Nat.mod_eq_of_lt hIn64] at h7; rw [h16k] at h8
  unfold vkCad3dMaxCells atotalMaxSheets atotalMaxBranches atotalMaxSectors atotalMaxVerts
    atotalMaxIncids vkCad3dMaxSectors
  exact ⟨Nat.pos_of_ne_zero fun h0 => h1 (BitVec.eq_of_toNat_eq (by rw [hNc, h0]; rfl)),
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem st_rings_br_hdr_ok2 {branches : List AtotalBranchModel}
    {curSec b : BitVec 64} {nSc nVt : Nat} (hbLt : b.toNat < branches.length)
    (hCurEq : curSec.toNat = atotalBranchSecPrefix branches b.toNat)
    (hCurLe : curSec.toNat ≤ nSc) (hSc64 : nSc < 2 ^ 64) (hVt64 : nVt < 2 ^ 64)
    (hbid32 : (branches[b.toNat]'hbLt).branchId < 2 ^ 32)
    (hsf32 : (branches[b.toNat]'hbLt).sectorFirst < 2 ^ 32)
    (hsd32 : (branches[b.toNat]'hbLt).sectorDeg < 2 ^ 32)
    (hv032 : (branches[b.toNat]'hbLt).v0 < 2 ^ 32)
    (hv132 : (branches[b.toNat]'hbLt).v1 < 2 ^ 32)
    (hbidEq : BitVec.setWidth 64 (BitVec.ofNat 32 (branches[b.toNat]'hbLt).branchId) = b)
    (hsfEq : BitVec.setWidth 64 (BitVec.ofNat 32 (branches[b.toNat]'hbLt).sectorFirst) = curSec)
    (hsdGe2' : ¬ (branches[b.toNat]'hbLt).sectorDeg % 2 ^ 32 % 2 ^ 64 < (2 : BitVec 64).toNat)
    (hsdFit' : ¬ (2 ^ 64 - curSec.toNat + nSc) % 2 ^ 64 <
      (branches[b.toNat]'hbLt).sectorDeg % 2 ^ 32 % 2 ^ 64)
    (hv0Lt' : ¬ nVt % 2 ^ 64 ≤ (branches[b.toNat]'hbLt).v0 % 2 ^ 32 % 2 ^ 64)
    (hv1Lt' : ¬ nVt % 2 ^ 64 ≤ (branches[b.toNat]'hbLt).v1 % 2 ^ 32 % 2 ^ 64) :
    let br := branches[b.toNat]'hbLt
    br.branchId = b.toNat ∧ br.sectorFirst = atotalBranchSecPrefix branches b.toNat ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ nSc ∧ br.v0 < nVt ∧ br.v1 < nVt := by
  have hSubSc := st_rings_sub_sc hCurLe hSc64
  exact st_rings_br_hdr_ok hCurEq hCurLe hSc64 hVt64 hbid32 hsf32 hsd32 hv032 hv132 hbidEq hsfEq
    (by rw [vkCad3d_bv32_zext64_toNat _ hsd32, ← st_mod32_64 hsd32]; exact hsdGe2')
    (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [vkCad3d_bv64_ofNat_toNat hSc64]; omega)),
            vkCad3d_bv64_ofNat_toNat hSc64, ← hSubSc,
            vkCad3d_bv32_zext64_toNat _ hsd32, ← st_mod32_64 hsd32]; exact hsdFit')
    (by rw [vkCad3d_bv64_ofNat_toNat hVt64, vkCad3d_bv32_zext64_toNat _ hv032,
            ← st_mod32_64 hv032, ← Nat.mod_eq_of_lt hVt64]; exact hv0Lt')
    (by rw [vkCad3d_bv64_ofNat_toNat hVt64, vkCad3d_bv32_zext64_toNat _ hv132,
            ← st_mod32_64 hv132, ← Nat.mod_eq_of_lt hVt64]; exact hv1Lt')

private theorem st_rings_wrap_loads {sectors : List AtotalJetSectorModel} {scPtr : BitVec 64}
    {m : Mem 64} {sf sd : Nat} (hsf32 : sf < 2 ^ 32) (hsd32 : sd < 2 ^ 32)
    (hsdGe2 : 2 ≤ sd) (hsdFit : sf + sd ≤ sectors.length)
    (hScMax : sectors.length ≤ atotalMaxSectors)
    (hSectorsR : ∀ (i : Nat) (hi : i < sectors.length),
      VkCad3dJetSectorRoAt (scPtr + BitVec.ofNat 64 (128 * i)) (sectors[i]'hi) m) :
    ∃ (hLastLt : sf + sd - 1 < sectors.length) (hFirstLt : sf < sectors.length),
      let aL := scPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) +
        BitVec.setWidth 64 (BitVec.ofNat 32 sd) - 1#64) * 128#64
      let aF := scPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sf) * 128#64
      loadVal m i32 (aL + 96#64) = some (BitVec.ofNat 32 (sectors[sf + sd - 1]'hLastLt).cellAbove) ∧
      loadVal m i32 (aF + 92#64) = some (BitVec.ofNat 32 (sectors[sf]'hFirstLt).cellBelow) ∧
      (BitVec.setWidth 64 (BitVec.ofNat 32 (sectors[sf + sd - 1]'hLastLt).cellAbove)).toNat =
        (sectors[sf + sd - 1]'hLastLt).cellAbove ∧
      (BitVec.setWidth 64 (BitVec.ofNat 32 (sectors[sf]'hFirstLt).cellBelow)).toNat =
        (sectors[sf]'hFirstLt).cellBelow := by
  have hLastLt : sf + sd - 1 < sectors.length := by omega
  have hFirstLt : sf < sectors.length := by omega
  obtain ⟨hLaddr, hFaddr⟩ := st_rings_wrap_addrs (scPtr := scPtr) hsf32 hsd32 hsdGe2 hsdFit hScMax
  obtain ⟨_, _, _, _, _, _, _, _, hLca32, _, _, _, _, _, _, _, _, _, _, _, lLca, _, _, _, _, _⟩ :=
    hSectorsR (sf + sd - 1) hLastLt
  obtain ⟨_, _, _, _, _, _, _, hFcb32, _, _, _, _, _, _, _, _, _, _, _, lFcb, _, _, _, _, _, _⟩ :=
    hSectorsR sf hFirstLt
  rw [← hLaddr] at lLca; rw [← hFaddr] at lFcb
  exact ⟨hLastLt, hFirstLt, lLca, lFcb, vkCad3d_bv32_zext64_toNat _ hLca32,
    vkCad3d_bv32_zext64_toNat _ hFcb32⟩

private theorem st_rings_ret1 {cells : List AtotalCadCell3Model}
    {sheets : List AtotalSheetModel} {branches : List AtotalBranchModel}
    {sectors : List AtotalJetSectorModel} {verts : List AtotalVertStarModel}
    {incids : List AtotalVertIncidModel} {tCap : Nat} {b curSec totTw : BitVec 64}
    (hNcPos : 1 ≤ cells.length) (hNcMax : cells.length ≤ vkCad3dMaxCells)
    (hShMax : sheets.length ≤ atotalMaxSheets) (hBrMax : branches.length ≤ atotalMaxBranches)
    (hScMax : sectors.length ≤ atotalMaxSectors) (hVtMax : verts.length ≤ atotalMaxVerts)
    (hInMax : incids.length ≤ atotalMaxIncids) (hTcMax : tCap ≤ vkCad3dMaxSectors)
    (hBr64 : branches.length < 2 ^ 64) (hSc64 : sectors.length < 2 ^ 64)
    (hbLe : b.toNat ≤ branches.length)
    (hCurEq : curSec.toNat = atotalBranchSecPrefix branches b.toNat)
    (hTwEq : totTw.toNat =
      (atotalDecomposeAllPinches cells (branches.take b.toNat) sectors).length)
    (hBrPrev : ∀ (j : Nat) (_hj : j < b.toNat) (hjL : j < branches.length),
      let br := branches[j]'hjL
      br.branchId = j ∧ br.sectorFirst = atotalBranchSecPrefix branches j ∧
      2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
      br.v0 < verts.length ∧ br.v1 < verts.length ∧
      (br.flags &&& 1#32) = 1#32 ∧ br.flags.toNat ≤ 7 ∧
      AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg)
    (hBdone : ¬ b.toNat < branches.length % 2 ^ 64)
    (hCurScEq : curSec = BitVec.ofNat 64 sectors.length)
    (hTwLeCap : ¬ tCap < totTw.toNat) :
    1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
    sheets.length ≤ atotalMaxSheets ∧ incids.length ≤ atotalMaxIncids ∧
    AtotalBranchesWf branches sectors.length verts.length ∧
    VkCad3dAllBranchRingsWf cells branches sectors ∧
    tCap ≤ vkCad3dMaxSectors ∧
    (atotalDecomposeAllPinches cells branches sectors).length ≤ tCap := by
  have hbEq : b.toNat = branches.length := by rw [Nat.mod_eq_of_lt hBr64] at hBdone; omega
  rw [hbEq] at hCurEq; rw [hbEq, List.take_length] at hTwEq
  exact st_rings_finish_ok hNcPos hNcMax hShMax hBrMax hScMax hVtMax hInMax hTcMax (by
    have := congrArg BitVec.toNat hCurScEq
    rwa [hCurEq, vkCad3d_bv64_ofNat_toNat hSc64] at this)
    (by omega) (fun j hj => hBrPrev j (by omega) hj)

/-- 15a. Internal `brep_vkcad3d_check_branch_rings`: read-only branch ring & cap validator. -/
public theorem vkCad3d_check_branch_rings_wp (Γ : Env)
    (hJet : Γ.Has "brep_vkcad3d_jet_lt" vkCad3dJetLtSpec) :
    ∀ xs m Q X, vkCad3dCheckBranchRingsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_check_branch_rings.body xs m Q X := by
  dsimp only [brep_vkcad3d_check_branch_rings, vkCad3dCheckBranchRingsSpec]
  rintro ⟨c3Ptr, ncBv, rinPtr, tCapBv, twPtrU, ⟨⟩⟩ m Q X
    ⟨cells, adjs, sheets, branches, sectors, verts, incids, op,
     hNc, hTwNe, hCellsR, hRegInR, hQ⟩
  dsimp only at hNc hTwNe hQ
  let twins := atotalDecomposeAllPinches cells branches sectors
  let ok := 1 ≤ cells.length ∧ cells.length ≤ vkCad3dMaxCells ∧
    sheets.length ≤ atotalMaxSheets ∧ incids.length ≤ atotalMaxIncids ∧
    AtotalBranchesWf branches sectors.length verts.length ∧
    VkCad3dAllBranchRingsWf cells branches sectors ∧
    tCapBv.toNat ≤ vkCad3dMaxSectors ∧ twins.length ≤ tCapBv.toNat
  have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
  have hF5 : VkCad3dHold (¬ ok → Q (5#64, ()) m) := ⟨fun hN => hHold.val 5#64
    (Or.inr (Or.inl rfl)) (vkCad3d_fail_iff (k := 5) (by decide) (by decide) hN)⟩
  have hF6 : VkCad3dHold (¬ ok → Q (6#64, ()) m) := ⟨fun hN => hHold.val 6#64
    (Or.inr (Or.inr rfl)) (vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)⟩
  have hMfr : (Eq m ⋆ emp) m := by rw [sep_emp]
  rcases hRegInR with ⟨aPtr, sPtr, bPtr, scPtr, vPtr, iPtr, _, hSPNe, hBPNe, hScPNe, hVPNe, hIPNe,
    _, hSh58, hBr58, hSc56, hVt58, hIn58, _, _, _, lsP, lNsh, lbP, lNbr, lscP, lNsc, lvP, lNvt,
    liP, lNin, _, _, hSheetsR, hBranchesR, hSectorsR, hVertsR, hIncidsR⟩
  have hSh64 : sheets.length < 2 ^ 64 := Nat.lt_trans hSh58 (by decide)
  have hBr64 : branches.length < 2 ^ 64 := Nat.lt_trans hBr58 (by decide)
  have hSc64 : sectors.length < 2 ^ 64 := Nat.lt_trans hSc56 (by decide)
  have hVt64 : verts.length < 2 ^ 64 := Nat.lt_trans hVt58 (by decide)
  have hIn64 : incids.length < 2 ^ 64 := Nat.lt_trans hIn58 (by decide)
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h7N : (7 : BitVec 64).toNat = 7 := rfl
  have h8N : (8 : BitVec 64).toNat = 8 := rfl; have h4kN : (4096 : BitVec 64).toNat = 4096 := rfl
  have h16kN : (16384 : BitVec 64).toNat = 16384 := rfl
  unfold Func.wp brep_vkcad3d_check_branch_rings_body; c0_hfast_nogrp
  st_l64 loadVal_frame hMfr lNsh; st_l64 loadVal_frame hMfr lNbr; st_l64 loadVal_frame hMfr lNsc
  st_l64 loadVal_frame hMfr lNvt; st_l64 loadVal_frame hMfr lNin
  · exact hF6.val fun h => by have := h.1; rw [← hNc, hc, h0N] at this; omega
  · exact hF6.val fun h => by have := h.2.1; unfold vkCad3dMaxCells at this; omega
  · exact hF6.val fun h => by have := h.2.2.1; unfold atotalMaxSheets at this
                              rw [Nat.mod_eq_of_lt hSh64] at hc; omega
  · exact hF6.val fun h => by have := h.2.2.2.2.1.1; unfold atotalMaxBranches at this
                              rw [Nat.mod_eq_of_lt hBr64] at hc; omega
  · exact hF6.val fun h => by have := h.2.2.2.2.1.2.1; unfold atotalMaxSectors at this
                              rw [Nat.mod_eq_of_lt hSc64] at hc; omega
  · exact hF6.val fun h => by have := h.2.2.2.2.1.2.2.1; unfold atotalMaxVerts at this
                              rw [Nat.mod_eq_of_lt hVt64] at hc; omega
  · exact hF6.val fun h => by have := h.2.2.2.1; unfold atotalMaxIncids at this
                              rw [Nat.mod_eq_of_lt hIn64] at hc; omega
  · exact hF6.val fun h => by have := h.2.2.2.2.2.2.1; unfold vkCad3dMaxSectors at this; omega
  rename_i hNcNe0 hNcM' hShM' hBrM' hScM' hVtM' hInM'
  obtain ⟨hNcPos, hNcMax, hShMax, hBrMax, hScMax, hVtMax, hInMax, hTcMax⟩ :=
    st_rings_entry_bounds hNc hSh64 hBr64 hSc64 hVt64 hIn64 hNcNe0 hNcM' hShM' hBrM' hScM'
      hVtM' hInM' hc
  -- 5 sequential null-pointer guard ifs for optional arrays
  apply wp_join_group (ts := []) (P := fun () ml => m = ml)
  · rintro _Jnp1 ⟨⟩ _ rfl; dsimp only [Blocks.get_here]
    apply wp_join_group (ts := []) (P := fun () ml => m = ml)
    · rintro _Jnp2 ⟨⟩ _ rfl; dsimp only [Blocks.get_here]
      apply wp_join_group (ts := []) (P := fun () ml => m = ml)
      · rintro _Jnp3 ⟨⟩ _ rfl; dsimp only [Blocks.get_here]
        apply wp_join_group (ts := []) (P := fun () ml => m = ml)
        · rintro _Jnp4 ⟨⟩ _ rfl; dsimp only [Blocks.get_here]
          apply wp_join_group (ts := []) (P := fun () ml => m = ml)
          · rintro _Jnp5 ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            -- Loop 1: validate `branches[0..nbr-1]` & all `sectors` jet rings + count `tot_tw`
            floop_inv
              (inv := fun (curSec, totTw, b, ()) ml => ml = m ∧ b.toNat ≤ branches.length ∧
                curSec.toNat = atotalBranchSecPrefix branches b.toNat ∧
                curSec.toNat ≤ sectors.length ∧
                totTw.toNat =
                  (atotalDecomposeAllPinches cells (branches.take b.toNat) sectors).length ∧
                totTw.toNat ≤ curSec.toNat ∧
                ∀ (j : Nat) (hj : j < b.toNat) (hjL : j < branches.length),
                  let br := branches[j]'hjL
                  br.branchId = j ∧ br.sectorFirst = atotalBranchSecPrefix branches j ∧
                  2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
                  br.v0 < verts.length ∧ br.v1 < verts.length ∧
                  (br.flags &&& 1#32) = 1#32 ∧ br.flags.toNat ≤ 7 ∧
                  AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg)
              (μ := fun (_, _, b, ()) => branches.length - b.toNat)
            · fjump
              exact ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _, by simp [atotalDecomposeAllPinches],
                Nat.zero_le _, fun _ hj => by simp at hj⟩
            · rename_i ih1 hbLe hCurEq hCurLe hTwEq hTwLe hBrPrev; c0_hfast_nogrp
              · have hbLt : b.toNat < branches.length := by
                  rw [Nat.mod_eq_of_lt hBr64] at hc; omega
                have hb1 := vkCad3d_bv64_add1_toNat (x := b)
                  (by unfold atotalMaxBranches at hBrMax; omega)
                let br := branches[b.toNat]'hbLt
                obtain ⟨hbid32, hsf32, hsd32, hv032, hv132, _, lbid, lsf, lsd, lv0, lv1, lbfl, _⟩ :=
                  hBranchesR b.toNat hbLt
                have hBaddr := vkCad3d_bv64_mul_off bPtr b 32
                rw [← hBaddr] at lbid lsf lsd lv0 lv1 lbfl
                have hbidZ := vkCad3d_bv32_zext64_toNat br.branchId hbid32
                have hsfZ := vkCad3d_bv32_zext64_toNat br.sectorFirst hsf32
                have hsdZ := vkCad3d_bv32_zext64_toNat br.sectorDeg hsd32
                have hv0Z := vkCad3d_bv32_zext64_toNat br.v0 hv032
                have hv1Z := vkCad3d_bv32_zext64_toNat br.v1 hv132
                have hSubSc := st_rings_sub_sc hCurLe hSc64
                st_l64 loadVal_frame hMfr lbP; st_l32 loadVal_frame hMfr lsf
                st_l64 loadVal_frame hMfr lbP; st_l32 loadVal_frame hMfr lsd
                st_l64 loadVal_frame hMfr lbP; st_l32 loadVal_frame hMfr lbfl
                st_l64 loadVal_frame hMfr lbP; st_l32 loadVal_frame hMfr lbid
                · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                    rw [hbidZ]; exact (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).1))
                · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                    rw [hsfZ, hCurEq]; exact (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).2.1))
                · exact hF6.val fun h => by
                    have := (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).2.2.1
                    rw [st_mod32_64 hsd32] at hc; omega
                · exact hF6.val fun h => by
                    have hB := h.2.2.2.2.1.2.2.2.1 b.toNat hbLt
                    have h1 := hB.2.2.2.1; have h2 := hB.2.1
                    rw [st_mod32_64 hsd32, hSubSc] at hc; omega
                st_l64 loadVal_frame hMfr lbP; st_l32 loadVal_frame hMfr lv0
                · exact hF6.val fun h => by
                    have := (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).2.2.2.2.1
                    rw [st_mod32_64 hv032, Nat.mod_eq_of_lt hVt64] at hc; omega
                st_l64 loadVal_frame hMfr lbP; st_l32 loadVal_frame hMfr lv1
                · exact hF6.val fun h => by
                    have := (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1
                    rw [st_mod32_64 hv132, Nat.mod_eq_of_lt hVt64] at hc; omega
                · exact hF6.val fun h => ((st_flag_ok_iff br.flags).mpr
                    (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2).1 hc
                · exact hF6.val fun h => by
                    have ⟨_, hfl7⟩ := (h.2.2.2.2.1.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2
                    have hZ : br.flags.toNat % 2 ^ 64 = br.flags.toNat :=
                      Nat.mod_eq_of_lt (Nat.lt_trans br.flags.isLt (by decide))
                    dsimp only [br] at hZ; rw [hZ, h7N] at hc; omega
                rename_i hbidEq hsfEq hsdGe2' hsdFit' hv0Lt' hv1Lt' hfl1'
                obtain ⟨hbidOk, hsfOk, hsdGe2, hsdFit, hv0Ok, hv1Ok⟩ :=
                  st_rings_br_hdr_ok2 hbLt hCurEq hCurLe hSc64 hVt64 hbid32 hsf32 hsd32 hv032 hv132
                    hbidEq hsfEq hsdGe2' hsdFit' hv0Lt' hv1Lt'
                have hFlOk := st_rings_flag_ok hfl1' (by rw [BitVec.toNat_setWidth]; exact hc)
                -- Inner Loop 1b: validate `sectors[sf + k]` for `k = 0..sd-1` + call `jet_lt`
                floop_inv
                  (inv := fun (mCnt, k, ()) ml => ml = m ∧ k.toNat ≤ br.sectorDeg ∧
                    mCnt.toNat =
                      (atotalBranchSurviving cells sectors br.sectorFirst k.toNat).length ∧
                    ∀ (j : Nat) (hj : j < k.toNat) (hidx : br.sectorFirst + j < sectors.length),
                      StOneRingSecOk cells sectors br.sectorFirst j hidx)
                  (μ := fun (_, k, ()) => br.sectorDeg - k.toNat)
                · fjump; exact ⟨rfl, Nat.zero_le _, by simp [atotalBranchSurviving],
                    fun _ hj => by simp at hj⟩
                · rename_i ihk hkLe hmEq hSecPrev; c0_hfast_nogrp
                  · have hkLt : k.toNat < br.sectorDeg := by
                      dsimp only [br] at hsd32 ⊢; rw [st_mod32_64 hsd32] at hc; omega
                    have hIdxLt : br.sectorFirst + k.toNat < sectors.length := by
                      dsimp only [br] at hsdFit ⊢; omega
                    obtain ⟨hIdxN, hScAddr⟩ := st_rings_jet_loop_step_addr (scPtr := scPtr) hsf32
                      hIdxLt hScMax
                    have hk1 := vkCad3d_bv64_add1_toNat (x := k)
                      (by unfold atotalMaxSectors at hScMax; omega)
                    let sc := sectors[br.sectorFirst + k.toNat]'hIdxLt
                    obtain ⟨htxR, htyR, hjcL, hjcR, hjo32, _, _, hcb32, hca32, _, _, _, _,
                      ltx, lty, ljc, ljo, _, _, lcb, lca, _, _, _, _, _⟩ :=
                      hSectorsR (br.sectorFirst + k.toNat) hIdxLt
                    rw [← hScAddr] at ltx lty ljc ljo lcb lca
                    have hcbZ := vkCad3d_bv32_zext64_toNat sc.cellBelow hcb32
                    have hcaZ := vkCad3d_bv32_zext64_toNat sc.cellAbove hca32
                    have hjoZ := vkCad3d_bv32_zext64_toNat sc.jetOrd hjo32
                    have hScFail : ¬ (sc.cellBelow < cells.length ∧ sc.cellAbove < cells.length ∧
                        sc.cellBelow ≠ sc.cellAbove ∧ atotalJetValid sc) → Q (6#64, ()) m :=
                      fun hBad => hF6.val fun h =>
                        let hR := st_rings_fail_sec hbLt hkLt hIdxLt h.2.2.2.2.2.1
                        hBad ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.2.2⟩
                    st_l64 loadVal_frame hMfr lscP; st_l32 loadVal_frame hMfr lcb
                    st_l32 loadVal_frame hMfr lca; st_l32 loadVal_frame hMfr ljo
                    · exact hScFail fun h => by
                        have := h.1; dsimp only [sc] at hcb32 this
                        rw [st_mod32_64 hcb32, hNc] at hc; omega
                    · exact hScFail fun h => by
                        have := h.2.1; dsimp only [sc] at hca32 this
                        rw [st_mod32_64 hca32, hNc] at hc; omega
                    · exact hScFail fun h => h.2.2.1
                        (by have := congrArg BitVec.toNat hc; rwa [hcbZ, hcaZ] at this)
                    · exact hScFail fun h => by
                        have h0 := congrArg BitVec.toNat hc; rw [hjoZ, h0N] at h0
                        have := h.2.2.2.2.1; omega
                    · exact hScFail fun h => by
                        have := h.2.2.2.2.2.1; unfold atotalMaxJetOrd at this
                        dsimp only [sc] at hjo32 this; rw [st_mod32_64 hjo32, h8N] at hc; omega
                    rename_i hcbLt' hcaLt' hcbNe' hjoNe0'
                    obtain ⟨hcbLt, hcaLt, hcbNe, hjoPos, hjoMax⟩ := st_rings_sc_hdr_bounds hNc
                      hcb32 hca32 hjo32
                      (by rw [vkCad3d_bv32_zext64_toNat _ hcb32, ← st_mod32_64 hcb32]; exact hcbLt')
                      (by rw [vkCad3d_bv32_zext64_toNat _ hca32, ← st_mod32_64 hca32]; exact hcaLt')
                      hcbNe' hjoNe0'
                      (by rw [vkCad3d_bv32_zext64_toNat _ hjo32, ← st_mod32_64 hjo32]; exact hc)
                    st_l64 loadVal_frame hMfr ltx
                    · exact hScFail fun h => (st_coord_check sc.tx htxR).mp hc h.2.2.2.2.2.2.1
                    st_l64 loadVal_frame hMfr lty
                    · exact hScFail fun h => (st_coord_check sc.ty htyR).mp hc h.2.2.2.2.2.2.2.1
                    st_l64 loadVal_frame hMfr ltx; st_l64 loadVal_frame hMfr lty
                    · have ⟨hx0, hy0⟩ := (st_or_zero_iff sc.tx sc.ty htxR htyR).mp hc
                      exact hScFail fun h =>
                        h.2.2.2.2.2.2.2.2.1.elim (fun hx => hx hx0) (fun hy => hy hy0)
                    rename_i htxO htyO
                    obtain ⟨htxB, htyB, hTxyNz⟩ := st_rings_txy_ok htxR htyR htxO htyO hc
                    floop_inv
                      (inv := fun (jk, ()) ml => ml = m ∧ jk.toNat ≤ 8 ∧
                        (∀ t, t < jk.toNat → atotalCoordBounded (sc.jetC.getD t 0)) ∧
                        (∀ t, sc.jetOrd ≤ t → t < jk.toNat → sc.jetC.getD t 0 = 0))
                      (μ := fun (jk, ()) => 8 - jk.toNat)
                    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ ht => by simp at ht,
                        fun _ _ ht => by simp at ht⟩
                    · rename_i ihjk hjkLe hJcB hJcZ; c0_hfast_nogrp
                      · have hjkLt : jk.toNat < 8 := by omega
                        have hjk1 := vkCad3d_bv64_add1_toNat (x := jk) (by omega)
                        have lcv := ljc jk.toNat hjkLt
                        rw [← vkCad3d_bv64_mul_off _ jk 8] at lcv
                        have hcvR := hjcR jk.toNat hjkLt
                        st_l64 loadVal_frame hMfr lcv
                        · exact hScFail fun h =>
                            (st_coord_check _ hcvR).mp hc (h.2.2.2.2.2.2.2.2.2.1 jk.toNat hjkLt)
                        have hcvB : atotalCoordBounded (sc.jetC.getD jk.toNat 0) :=
                          Classical.byContradiction fun h => hc ((st_coord_check _ hcvR).mpr h)
                        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                          (sc.jetOrd ≤ jk.toNat → sc.jetC.getD jk.toNat 0 = 0))
                        · rintro _Jjk ⟨⟩ _ ⟨rfl, hZ⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                          apply ihjk _ _ (by dsimp only; omega); dsimp only; rw [hjk1]
                          refine ⟨rfl, by omega, fun t ht => ?_, fun t hge ht => ?_⟩
                          · by_cases hte : t = jk.toNat; subst hte; exact hcvB
                            exact hJcB t (by omega)
                          · by_cases hte : t = jk.toNat; subst hte; exact hZ hge
                            exact hJcZ t hge (by omega)
                        · intro _Jjk hJjk; c0_hfast_nogrp
                          · rename_i hge'
                            have hge : sc.jetOrd ≤ jk.toNat := by
                              dsimp only [sc] at hjo32 ⊢; rw [st_mod32_64 hjo32] at hge'; omega
                            exact hScFail fun h => hc
                              ((vkCad3d_bv64_ofInt_eq_iff hcvR ⟨by decide, by decide⟩).mpr
                                (h.2.2.2.2.2.2.2.2.2.2 jk.toNat hge hjkLt))
                          · exact hJjk _ _ ⟨rfl, fun _ =>
                              (vkCad3d_bv64_ofInt_eq_iff hcvR ⟨by decide, by decide⟩).mp hc⟩
                          · exact hJjk _ _ ⟨rfl, fun hge => by
                              dsimp only [sc] at hjo32 hge; rw [st_mod32_64 hjo32] at hc; omega⟩
                      · have hjkEq : jk.toNat = 8 := by omega
                        rw [hjkEq] at hJcB hJcZ
                        have hJetV : atotalJetValid sc :=
                          ⟨hjcL, hjoPos, hjoMax, htxB, htyB, hTxyNz, hJcB, hJcZ⟩
                        obtain ⟨hRgCb, _, _, _, _, _, _, _, _, _, _, _, lKb, _, _⟩ :=
                          hCellsR sc.cellBelow hcbLt
                        obtain ⟨hRgCa, _, _, _, _, _, _, _, _, _, _, _, lKa, _, _⟩ :=
                          hCellsR sc.cellAbove hcaLt
                        rw [← st_rings_cell_addr hcb32] at lKb
                        rw [← st_rings_cell_addr hca32] at lKa
                        have hKb32 := hRgCb.2.2.2.2.2.2.2.2.2.2.2.1
                        have hKa32 := hRgCa.2.2.2.2.2.2.2.2.2.2.2.1
                        st_l32 loadVal_frame hMfr lKb
                        · exact hF6.val fun h => by
                            have := (st_rings_fail_sec hbLt hkLt hIdxLt h.2.2.2.2.2.1).2.2.2.1
                            rw [st_getD_eq hcbLt] at this
                            dsimp only [sc] at hKb32 this hc ⊢; rw [st_mod32_64 hKb32, h1N] at hc
                            omega
                        st_l32 loadVal_frame hMfr lKa
                        · exact hF6.val fun h => by
                            have := (st_rings_fail_sec hbLt hkLt hIdxLt h.2.2.2.2.2.1).2.2.2.2.1
                            rw [st_getD_eq hcaLt] at this
                            dsimp only [sc] at hKa32 this hc ⊢; rw [st_mod32_64 hKa32, h1N] at hc
                            omega
                        rename_i hKbLe'
                        have hKbLe : (cells[sc.cellBelow]'hcbLt).keep3d ≤ 1 := by
                          rw [st_mod32_64 hKb32, h1N] at hKbLe'; omega
                        have hKaLe : (cells[sc.cellAbove]'hcaLt).keep3d ≤ 1 := by
                          rw [st_mod32_64 hKa32, h1N] at hc; omega
                        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                          ∀ (_ : 0 < k.toNat)
                            (hprv : br.sectorFirst + k.toNat - 1 < sectors.length),
                            atotalJetLt (sectors[br.sectorFirst + k.toNat - 1]'hprv) sc ∧
                            (sectors[br.sectorFirst + k.toNat - 1]'hprv).cellAbove = sc.cellBelow)
                        · rintro _Jlt ⟨⟩ _ ⟨rfl, hPrvOk⟩; dsimp only [Blocks.get_here]
                          have hOneOk :
                              StOneRingSecOk cells sectors br.sectorFirst k.toNat hIdxLt :=
                            ⟨hcbLt, hcaLt, hcbNe, by rw [st_getD_eq hcbLt]; exact hKbLe,
                             by rw [st_getD_eq hcaLt]; exact hKaLe, hJetV, hPrvOk⟩
                          apply wp_join_group (ts := [i64]) (P := fun (mN, ()) ml => m = ml ∧
                            mN.toNat =
                              (atotalBranchSurviving cells sectors br.sectorFirst
                                (k.toNat + 1)).length)
                          · rintro _Jm ⟨_, ⟨⟩⟩ _ ⟨rfl, hmN⟩; dsimp only [Blocks.get_here]
                            c0_hfast_nogrp; apply ihk _ _ (by dsimp only; omega); dsimp only
                            rw [hk1]; refine ⟨rfl, by omega, hmN, fun j hj hidx => ?_⟩
                            by_cases hje : j = k.toNat; subst hje; exact hOneOk
                            exact hSecPrev j (by omega) hidx
                          · intro _Jm hJm; c0_hfast_nogrp
                            st_l32 loadVal_frame hMfr lKb; st_l32 loadVal_frame hMfr lKa
                            · have hNe : (cells[sc.cellBelow]'hcbLt).keep3d ≠
                                  (cells[sc.cellAbove]'hcaLt).keep3d := fun hEq => hc (by rw [hEq])
                              have hm1 := vkCad3d_bv64_add1_toNat (x := mCnt) (by
                                have :=
                                  atotalBranchSurviving_le cells sectors br.sectorFirst k.toNat
                                unfold atotalMaxSectors at hScMax; omega)
                              exact hJm _ _ ⟨rfl, by
                                rw [st_surv_step_ne hIdxLt hcbLt hcaLt hNe, List.length_append,
                                  List.length_singleton, hm1, hmEq]⟩
                            · have hEq : (cells[sc.cellBelow]'hcbLt).keep3d =
                                  (cells[sc.cellAbove]'hcaLt).keep3d := by
                                have := congrArg BitVec.toNat hc
                                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKb32,
                                  Nat.mod_eq_of_lt hKa32] at this; exact this
                              exact hJm _ _ ⟨rfl, by
                                rw [st_surv_step_eq hIdxLt hcbLt hcaLt hEq]; exact hmEq⟩
                        · intro _Jlt hJlt; c0_hfast_nogrp
                          · have hkPos : 0 < k.toNat := by omega
                            have hPrvLt : br.sectorFirst + k.toNat - 1 < sectors.length := by omega
                            have hPrvAddr := st_rings_prv_addr (scPtr := scPtr) hsf32 hkPos
                              hIdxLt hScMax
                            have hPrvSec := hSecPrev (k.toNat - 1) (by omega) (by omega)
                            have hEqIdx : br.sectorFirst + (k.toNat - 1) =
                                br.sectorFirst + k.toNat - 1 := by omega
                            have hPrvJetV :
                                atotalJetValid (sectors[br.sectorFirst + k.toNat - 1]'hPrvLt) := by
                              have h := hPrvSec.2.2.2.2.2.1; simp only [hEqIdx] at h; exact h
                            st_l64 loadVal_frame hMfr lscP
                            apply wp_call_of_spec; apply hJet
                            dsimp only [vals, Arg.val, vkCad3dJetLtSpec]
                            refine ⟨sectors[br.sectorFirst + k.toNat - 1]'hPrvLt, sc, ?_, ?_,
                              hPrvJetV, hJetV, ?_⟩
                            · rw [show (1 : BitVec 64) = 1#64 from rfl,
                                show (128 : BitVec 64) = 128#64 from rfl]
                              dsimp only [br] at hPrvAddr ⊢; rw [hPrvAddr]
                              exact st_loadVal_frame_jetRo hMfr (hSectorsR _ hPrvLt)
                            · rw [show (128 : BitVec 64) = 128#64 from rfl]
                              rw [hScAddr]
                              exact st_loadVal_frame_jetRo hMfr (hSectorsR _ hIdxLt)
                            · c0_hfast_nogrp
                              · exact hF6.val fun h => by
                                  have hLt := (st_rings_step_fail hbLt hkLt hkPos hIdxLt
                                    h.2.2.2.2.2.1).1
                                  rw [hLt] at hc; exact hc rfl
                              have hJetOk : atotalJetLt
                                  (sectors[br.sectorFirst + k.toNat - 1]'hPrvLt) sc := by
                                cases hB : atotalJetLtBool
                                    (sectors[br.sectorFirst + k.toNat - 1]'hPrvLt) sc
                                · rw [hB] at hc; exact absurd hc (by decide)
                                · exact hB
                              obtain ⟨_, _, _, _, _, _, _, _, hpca32, _, _, _, _, _, _, _, _, _, _,
                                _, lpca, _, _, _, _, _⟩ :=
                                hSectorsR (br.sectorFirst + k.toNat - 1) hPrvLt
                              rw [← hPrvAddr] at lpca
                              have hpcaZ := vkCad3d_bv32_zext64_toNat
                                (sectors[br.sectorFirst + k.toNat - 1]'hPrvLt).cellAbove hpca32
                              st_l64 loadVal_frame hMfr lscP; st_l32 loadVal_frame hMfr lpca
                              · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                                  rw [hpcaZ, hcbZ]
                                  exact (st_rings_step_fail hbLt hkLt hkPos hIdxLt
                                    h.2.2.2.2.2.1).2))
                              exact hJlt _ _ ⟨rfl, fun _ _ => ⟨hJetOk, by
                                have := congrArg BitVec.toNat hc
                                rw [hpcaZ, hcbZ] at this; exact this⟩⟩
                          · exact hJlt _ _ ⟨rfl, fun hPos _ => by omega⟩
                  · -- End of inner Loop 1b: check wrap-around, even parity, & step outer Loop 1
                    have hkEq : k.toNat = br.sectorDeg := by
                      dsimp only [br] at hsd32 hkLe ⊢; rw [st_mod32_64 hsd32] at hc; omega
                    rw [hkEq] at hmEq hSecPrev
                    obtain ⟨hLastLt, hFirstLt, lLca, lFcb, hLcaZ, hFcbZ⟩ :=
                      st_rings_wrap_loads hsf32 hsd32 hsdGe2 hsdFit hScMax hSectorsR
                    st_l64 loadVal_frame hMfr lscP; st_l32 loadVal_frame hMfr lLca
                    st_l64 loadVal_frame hMfr lscP; st_l32 loadVal_frame hMfr lFcb
                    · exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                        rw [hLcaZ, hFcbZ]
                        exact (h.2.2.2.2.2.1.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2
                          hLastLt hFirstLt))
                    · rename_i hWrapEq
                      have hRingWf := st_ringWf_of_back hNcPos hNcMax hsdGe2 hsdFit hScMax hSecPrev
                        fun _ _ => by have := congrArg BitVec.toNat hWrapEq
                                      rwa [hLcaZ, hFcbZ] at this
                      exact absurd (st_rings_even_and1 hmEq (atotal_branch_even_parity hRingWf).1)
                        hc
                    · rename_i hWrapEq
                      have hRingWf := st_ringWf_of_back hNcPos hNcMax hsdGe2 hsdFit hScMax hSecPrev
                        fun _ _ => by have := congrArg BitVec.toNat hWrapEq
                                      rwa [hLcaZ, hFcbZ] at this
                      obtain ⟨hCurNext, hTwNext, hTwLeN⟩ := st_rings_loop1_step_adds hbLt hScMax
                        hsd32 (by rw [hCurEq, ← hsfOk]) hsdFit hTwLe hmEq
                      apply ih1 _ _ (by dsimp only; omega); dsimp only
                      rw [hb1, hCurNext, hTwNext, atotalBranchSecPrefix_step branches b.toNat hbLt,
                        atotalDecomposeAllPinches_take_step cells branches sectors b.toNat hbLt,
                        List.length_append, atotalDecomposeBranchPinch_len]
                      refine ⟨rfl, by omega, by rw [hCurEq],
                        by have : curSec.toNat = br.sectorFirst := by rw [hCurEq, ← hsfOk]
                           dsimp only [br] at this hsdFit ⊢; omega,
                        by rw [hTwEq, hmEq], hTwLeN, fun j hj hjL => ?_⟩
                      by_cases hje : j = b.toNat
                      · subst hje; exact ⟨hbidOk, hsfOk, hsdGe2, hsdFit, hv0Ok, hv1Ok,
                          hFlOk.1, hFlOk.2, hRingWf⟩
                      · exact hBrPrev j (by omega) hjL
              · rename_i hBdone
                have hbEq : b.toNat = branches.length := by
                  rw [Nat.mod_eq_of_lt hBr64] at hBdone; omega
                rw [hbEq] at hCurEq
                exact hF6.val fun h => hc (BitVec.eq_of_toNat_eq (by
                  rw [hCurEq, vkCad3d_bv64_ofNat_toNat hSc64]; exact h.2.2.2.2.1.2.2.2.2))
              · rename_i hBdone _
                have hbEq : b.toNat = branches.length := by
                  rw [Nat.mod_eq_of_lt hBr64] at hBdone; omega
                rw [hbEq, List.take_length] at hTwEq
                exact hF5.val fun h => by
                  have hL := h.2.2.2.2.2.2.2; dsimp only [twins] at hL; rw [hTwEq] at hc; omega
              · exact absurd hc (hTwNe (by omega))
              · rename_i hBdone hCurScEq hTwLeCap _
                exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => st_rings_ret1 hNcPos hNcMax hShMax
                  hBrMax hScMax hVtMax hInMax hTcMax hBr64 hSc64 hbLe hCurEq hTwEq hBrPrev
                  hBdone hCurScEq hTwLeCap, fun _ => rfl⟩
              · rename_i hBdone hCurScEq hTwLeCap
                exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => st_rings_ret1 hNcPos hNcMax hShMax
                  hBrMax hScMax hVtMax hInMax hTcMax hBr64 hSc64 hbLe hCurEq hTwEq hBrPrev
                  hBdone hCurScEq hTwLeCap, fun _ => rfl⟩
          · intro _ hJ; c0_hfast_nogrp
            · st_l64 loadVal_frame hMfr liP <;> (try exact absurd hc (hIPNe (by
                rw [Nat.mod_eq_of_lt hIn64] at *; omega))); exact hJ _ _ rfl
            · exact hJ _ _ rfl
        · intro _ hJ; c0_hfast_nogrp
          · st_l64 loadVal_frame hMfr lvP <;> (try exact absurd hc (hVPNe (by
              rw [Nat.mod_eq_of_lt hVt64] at *; omega))); exact hJ _ _ rfl
          · exact hJ _ _ rfl
      · intro _ hJ; c0_hfast_nogrp
        · st_l64 loadVal_frame hMfr lscP <;> (try exact absurd hc (hScPNe (by
            rw [Nat.mod_eq_of_lt hSc64] at *; omega))); exact hJ _ _ rfl
        · exact hJ _ _ rfl
    · intro _ hJ; c0_hfast_nogrp
      · st_l64 loadVal_frame hMfr lbP <;> (try exact absurd hc (hBPNe (by
          rw [Nat.mod_eq_of_lt hBr64] at *; omega))); exact hJ _ _ rfl
      · exact hJ _ _ rfl
  · intro _ hJ; c0_hfast_nogrp
    · st_l64 loadVal_frame hMfr lsP <;> (try exact absurd hc (hSPNe (by
        rw [Nat.mod_eq_of_lt hSh64] at *; omega))); exact hJ _ _ rfl
    · exact hJ _ _ rfl

#assert_std3 st_getD_eq
#assert_std3 st_mod32_64
#assert_std3 st_regOutHdr_loads
#assert_std3 st_regOutHdr_store_nTw
#assert_std3 st_pinchTwin_write
#assert_std3 st_pinch_snoc_pts
#assert_std3 st_setWidth32_eq_ofNat32
#assert_std3 st_pinch_pair_step_mem
#assert_std3 st_surv_step_ne
#assert_std3 st_surv_step_eq
#assert_std3 vkCad3d_check_branch_rings_wp

end LeanQbe.T.Examples.BRep.Proofs
