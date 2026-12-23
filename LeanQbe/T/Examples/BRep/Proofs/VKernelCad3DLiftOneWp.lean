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
# FrameCalc V2.10 Stage-3 Stack Lifting WP Proof (`11`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DLiftOneWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols):
11. `vkCad3d_lift_one_stack_wp`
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

local macro "l1_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "l1_l64ne " h:term:max hne:term:max : tactic =>
  `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp <;> try exact absurd ‹_› $hne))
local macro "l1_s64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store64 $h; c0_hfast_nogrp))
local macro "l1_s32 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store32 $h; c0_hfast_nogrp))

/-! ## 1. Reusable `LiftCtxHdr`, `Cell3`, `BaseCell2D`, & `RatPt3` Helpers -/

private theorem l1_list_len8 {α : Type} {ws : List α} (h : ws.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  rcases ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    <;> simp at h
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

private theorem l1_list_len4 {α : Type} {ws : List α} (h : ws.length = 4) :
    ∃ w0 w1 w2 w3, ws = [w0, w1, w2, w3] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨w0, w1, w2, w3, rfl⟩

private theorem l1_arr32_8_eq (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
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

private theorem l1_arr32_4_eq (p : BitVec 64) (w0 w1 w2 w3 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3) := by
  simp only [array]
  rw [show BitVec.ofNat 64 i32.bytes = 4#64 from rfl,
      show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
      show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem l1_word2_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 2 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem l1_word2_split (p : BitVec 64) :
    VkCad3dWord64Slots p 2 = (VkCad3dWord64Slots p 1 ⋆ VkCad3dWord64Slots (p + 8#64) 1) := by
  simp only [VkCad3dWord64Slots]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem l1_cell64_to_slot1 {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkCad3dWord64Slots p 1 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hC, hR⟩ := sep_iff.mp hm
  have hS : VkCad3dWord64Slots p 1 m1 := by
    simp only [VkCad3dWord64Slots]; have h1 : (fun mx => ∃ w, cell64 p w mx) m1 := ⟨v, hC⟩; fperm h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, hS, hR⟩

private theorem l1_word4_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 4 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem l1_pt_init_store {p : BitVec 64} (vx vy vq : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dRatPt3Slot p ⋆ R) m) :
    let m0 := storeMem m i64 p vx
    let m1 := storeMem m0 i64 (p + 8#64) vy
    let m2 := storeMem m1 i64 (p + 24#64) vq
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 24#64) ∧
    (∃ P, (P ⋆ R) m0) ∧
    (cell64 p vx ⋆ cell64 (p + 8#64) vy ⋆ VkCad3dWord64Slots (p + 16#64) 1 ⋆
     cell64 (p + 24#64) vq ⋆ R) m2 := by
  rw [show VkCad3dRatPt3Slot p = VkCad3dWord64Slots p 4 from rfl, l1_word4_eq] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, h0⟩, hR0⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 p w mx) ⋆
     ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆
      (fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ R)) m)
  obtain ⟨s0, hm0⟩ := store_cell64 vx (sep_iff.mpr ⟨m1, m2, hu, hdj, h0, hR0⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h1⟩, hR1⟩ := sep_iff.mp (fperm% hm0 :
    ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
     (cell64 p vx ⋆ (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆
      (fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ R)) _)
  obtain ⟨s1, hm1⟩ := store_cell64 vy (sep_iff.mpr ⟨m1, m2, hu, hdj, h1, hR1⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h3⟩, hR3⟩ := sep_iff.mp (fperm% hm1 :
    ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆
     (cell64 p vx ⋆ cell64 (p + 8#64) vy ⋆ (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ R)) _)
  obtain ⟨s2, hm2⟩ := store_cell64 vq (sep_iff.mpr ⟨m1, m2, hu, hdj, h3, hR3⟩)
  refine ⟨s0, s1, s2, ⟨cell64 p vx ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
    (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 24#64) w mx),
    by fperm hm0⟩, ?_⟩
  have hEq1 : (fun mx => ∃ w, cell64 (p + 16#64) w mx) = VkCad3dWord64Slots (p + 16#64) 1 := by
    let Qp : Mem 64 → Prop := fun my => ∃ w, cell64 (p + 16#64) w my
    funext mx; simp only [VkCad3dWord64Slots]
    exact propext ⟨fun h => by have h' : Qp mx := h; fperm h',
      fun h => by have h' : (Qp ⋆ emp) mx := h; exact (fperm% h' : Qp mx)⟩
  rw [hEq1] at hm2; fperm hm2

private theorem l1_pt_to_slot {p vx vy vq : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p vx ⋆ cell64 (p + 8#64) vy ⋆ VkCad3dWord64Slots (p + 16#64) 1 ⋆
           cell64 (p + 24#64) vq ⋆ R) m) : (VkCad3dRatPt3Slot p ⋆ R) m := by
  have h1 := l1_cell64_to_slot1 (fperm% hm : (cell64 p vx ⋆ _) m)
  have h2 := l1_cell64_to_slot1 (fperm% h1 : (cell64 (p + 8#64) vy ⋆ _) m)
  have h3 := l1_cell64_to_slot1 (fperm% h2 : (cell64 (p + 24#64) vq ⋆ _) m)
  rw [show VkCad3dRatPt3Slot p = VkCad3dWord64Slots p 4 from rfl, l1_word4_eq]
  simp only [VkCad3dWord64Slots] at h3; fperm h3

private theorem l1_pt_roAt {p : BitVec 64} {xQ yQ zQ : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hx : vkCad3dInI64 xQ) (hy : vkCad3dInI64 yQ) (hz : vkCad3dInI64 zQ)
    (hm : (cell64 p (BitVec.ofInt 64 xQ) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 yQ) ⋆
           cell64 (p + 16#64) (BitVec.ofInt 64 zQ) ⋆ cell64 (p + 24#64) 2#64 ⋆ R) m) :
    VkCad3dRatPt3RoAt p { xQ := xQ, yQ := yQ, zQ := zQ, q := 2 } m :=
  ⟨hx, hy, hz, show (2 : Nat) < 2 ^ 64 by decide,
   loadVal_cell64 (fperm% hm : (cell64 p _ ⋆ _) m),
   loadVal_cell64 (fperm% hm : (cell64 (p + 8#64) _ ⋆ _) m),
   loadVal_cell64 (fperm% hm : (cell64 (p + 16#64) _ ⋆ _) m),
   loadVal_cell64 (fperm% hm : (cell64 (p + 24#64) _ ⋆ _) m)⟩

private theorem l1_cell3At_to_slot (p : BitVec 64) (c : AtotalCadCell3Model) (m : Mem 64)
    (h : VkCad3dCell3At p c m) :
    (fun mx => ∃ ws1 ws2 : List (BitVec 32), ws1.length = 8 ∧ ws2.length = 4 ∧
      (array (t := i32) p ws1 ⋆ VkCad3dWord64Slots (p + 32#64) 2 ⋆
       array (t := i32) (p + 48#64) ws2) mx) m := by
  rcases h with ⟨_, hC⟩
  have h1 := l1_cell64_to_slot1 (fperm% hC : (cell64 (p + 32#64) _ ⋆ _) m)
  have h2 := l1_cell64_to_slot1 (fperm% h1 : (cell64 (p + 40#64) _ ⋆ _) m)
  let ws1 : List (BitVec 32) :=
    [BitVec.ofNat 32 c.cellId, BitVec.ofNat 32 c.baseId, BitVec.ofNat 32 c.stackPos,
     BitVec.ofNat 32 c.isSection, BitVec.ofInt 32 c.sigmaA, BitVec.ofInt 32 c.sigmaB,
     BitVec.ofNat 32 c.inA, BitVec.ofNat 32 c.inB]
  let ws2 : List (BitVec 32) :=
    [BitVec.ofNat 32 c.surfId, BitVec.ofNat 32 c.keep3d, BitVec.ofNat 32 c.inClosure, c.flags]
  have hW : (VkCad3dWord64Slots (p + 32#64) 2 ⋆
      array (t := i32) p ws1 ⋆ array (t := i32) (p + 48#64) ws2) m := by
    rw [l1_word2_split, show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]; fperm h2
  exact ⟨ws1, ws2, rfl, rfl, by fperm hW⟩

private theorem l1_cell3_slots_join {base : BitVec 64} {xs : List AtotalCadCell3Model} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkCad3dCell3ArrayAt base xs ⋆
          VkCad3dCell3Slots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    (VkCad3dCell3Slots base (xs.length + rem) ⋆ R) m :=
  vkCad3d_gen_arr_slots_join (s := 64) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) l1_cell3At_to_slot h

private theorem l1_cell3_write_at {c3Ptr sfBv kBv : BitVec 64} {acc : List AtotalCadCell3Model}
    {cCap : Nat} (c : AtotalCadCell3Model) {R : Mem 64 → Prop} {m : Mem 64}
    (hk : kBv.toNat = acc.length) (hLt : sfBv.toNat + acc.length < cCap)
    (_hSfC : sfBv.toNat ≤ cCap) (hRg : VkCad3dCell3InRange c)
    (hm : (VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) acc ⋆
      VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + acc.length)))
        (cCap - (sfBv.toNat + acc.length)) ⋆ R) m) :
    let p := c3Ptr + (sfBv + kBv) * 64#64
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 c.cellId)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 c.baseId)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 c.stackPos)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 c.isSection)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofInt 32 c.sigmaA)
    let m5 := storeMem m4 i32 (p + 20#64) (BitVec.ofInt 32 c.sigmaB)
    let m6 := storeMem m5 i32 (p + 24#64) (BitVec.ofNat 32 c.inA)
    let m7 := storeMem m6 i32 (p + 28#64) (BitVec.ofNat 32 c.inB)
    let m8 := storeMem m7 i64 (p + 32#64) (BitVec.ofInt 64 c.zLo)
    let m9 := storeMem m8 i64 (p + 40#64) (BitVec.ofInt 64 c.zHi)
    let mA := storeMem m9 i32 (p + 48#64) (BitVec.ofNat 32 c.surfId)
    let mB := storeMem mA i32 (p + 52#64) (BitVec.ofNat 32 c.keep3d)
    let mC := storeMem mB i32 (p + 56#64) (BitVec.ofNat 32 c.inClosure)
    let mD := storeMem mC i32 (p + 60#64) c.flags
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i32 (p + 24#64) ∧ storeOk m6 i32 (p + 28#64) ∧ storeOk m7 i64 (p + 32#64) ∧
    storeOk m8 i64 (p + 40#64) ∧ storeOk m9 i32 (p + 48#64) ∧ storeOk mA i32 (p + 52#64) ∧
    storeOk mB i32 (p + 56#64) ∧ storeOk mC i32 (p + 60#64) ∧
    (VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) (acc ++ [c]) ⋆
     VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + (acc.length + 1))))
       (cCap - (sfBv.toNat + (acc.length + 1))) ⋆ R) mD := by
  have hBase := c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)
  have hP : c3Ptr + (sfBv + kBv) * 64#64 =
      c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + acc.length)) := by
    rw [vkCad3d_bv64_mul_off]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_add, hk,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hBaseK : (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) +
      BitVec.ofNat 64 (64 * acc.length) = c3Ptr + (sfBv + kBv) * 64#64 := by
    rw [hP, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hUn : VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + acc.length)))
      (cCap - (sfBv.toNat + acc.length)) =
      ((fun mx => ∃ ws1 ws2 : List (BitVec 32), ws1.length = 8 ∧ ws2.length = 4 ∧
        (array (t := i32) (c3Ptr + (sfBv + kBv) * 64#64) ws1 ⋆
         VkCad3dWord64Slots (c3Ptr + (sfBv + kBv) * 64#64 + 32#64) 2 ⋆
         array (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 48#64) ws2) mx) ⋆
       VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + (acc.length + 1))))
         (cCap - (sfBv.toNat + (acc.length + 1)))) := by
    have hSub : cCap - (sfBv.toNat + acc.length) = (cCap - (sfBv.toNat + (acc.length + 1))) + 1 :=
      by omega
    rw [hSub, VkCad3dCell3Slots]
    have hPNext : c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + acc.length)) + 64#64 =
        c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + (acc.length + 1))) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 64 * (sfBv.toNat + acc.length) + 64 = 64 * (sfBv.toNat + (acc.length + 1)) by omega]
    rw [hPNext, ← hP]
  rw [hUn] at hm
  obtain ⟨mS, mRest, hu, hdj, ⟨ws1, ws2, hw1, hw2, hWs⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ ws1 ws2 : List (BitVec 32), ws1.length = 8 ∧ ws2.length = 4 ∧ _) ⋆ _) m)
  rcases l1_list_len8 hw1 with ⟨_, _, _, _, _, _, _, _, rfl⟩
  rcases l1_list_len4 hw2 with ⟨_, _, _, _, rfl⟩
  rw [l1_arr32_8_eq, l1_arr32_4_eq, l1_word2_eq] at hWs
  have hP40 : c3Ptr + (sfBv + kBv) * 64#64 + 32#64 + 8#64 =
      c3Ptr + (sfBv + kBv) * 64#64 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hP52 : c3Ptr + (sfBv + kBv) * 64#64 + 48#64 + 4#64 =
      c3Ptr + (sfBv + kBv) * 64#64 + 52#64 := by rw [BitVec.add_assoc]; rfl
  have hP56 : c3Ptr + (sfBv + kBv) * 64#64 + 48#64 + 8#64 =
      c3Ptr + (sfBv + kBv) * 64#64 + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hP60 : c3Ptr + (sfBv + kBv) * 64#64 + 48#64 + 12#64 =
      c3Ptr + (sfBv + kBv) * 64#64 + 60#64 := by rw [BitVec.add_assoc]; rfl
  rw [hP40, hP52, hP56, hP60] at hWs
  have hF := sep_iff.mpr ⟨mS, mRest, hu, hdj, hWs, hRest⟩
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.cellId)
    (fperm% hF : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64) _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.baseId)
    (fperm% h0 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 4#64) _ ⋆ _) _)
  obtain ⟨s2, h2⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.stackPos)
    (fperm% h1 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 8#64) _ ⋆ _) _)
  obtain ⟨s3, h3⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.isSection)
    (fperm% h2 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 12#64) _ ⋆ _) _)
  obtain ⟨s4, h4⟩ := vkCad3d_store_cell32 (BitVec.ofInt 32 c.sigmaA)
    (fperm% h3 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 16#64) _ ⋆ _) _)
  obtain ⟨s5, h5⟩ := vkCad3d_store_cell32 (BitVec.ofInt 32 c.sigmaB)
    (fperm% h4 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 20#64) _ ⋆ _) _)
  obtain ⟨s6, h6⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.inA)
    (fperm% h5 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 24#64) _ ⋆ _) _)
  obtain ⟨s7, h7⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.inB)
    (fperm% h6 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 28#64) _ ⋆ _) _)
  obtain ⟨ma8, mb8, u8, d8, ⟨_, c8⟩, hr8⟩ := sep_iff.mp (fperm% h7 :
    ((fun mx => ∃ w, cell64 (c3Ptr + (sfBv + kBv) * 64#64 + 32#64) w mx) ⋆ _) _)
  obtain ⟨s8, h8⟩ := store_cell64 (BitVec.ofInt 64 c.zLo) (sep_iff.mpr ⟨ma8, mb8, u8, d8, c8, hr8⟩)
  obtain ⟨ma9, mb9, u9, d9, ⟨_, c9⟩, hr9⟩ := sep_iff.mp (fperm% h8 :
    ((fun mx => ∃ w, cell64 (c3Ptr + (sfBv + kBv) * 64#64 + 40#64) w mx) ⋆ _) _)
  obtain ⟨s9, h9⟩ := store_cell64 (BitVec.ofInt 64 c.zHi) (sep_iff.mpr ⟨ma9, mb9, u9, d9, c9, hr9⟩)
  obtain ⟨sA, hA⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.surfId)
    (fperm% h9 : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 48#64) _ ⋆ _) _)
  obtain ⟨sB, hB⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.keep3d)
    (fperm% hA : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 52#64) _ ⋆ _) _)
  obtain ⟨sC, hC⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 c.inClosure)
    (fperm% hB : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 56#64) _ ⋆ _) _)
  obtain ⟨sD, hD⟩ := vkCad3d_store_cell32 c.flags
    (fperm% hC : (cell (t := i32) (c3Ptr + (sfBv + kBv) * 64#64 + 60#64) _ ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, sA, sB, sC, sD, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dCell3At) (F := VkCad3dCell3ArrayAt) (s := 64)
    (fun _ => rfl) (fun _ _ _ => rfl), hBaseK]
  let p := c3Ptr + (sfBv + kBv) * 64#64
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hD :
    (((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆ cell (t := i32) (p + 8#64) _ ⋆
       cell (t := i32) (p + 12#64) _ ⋆ cell (t := i32) (p + 16#64) _ ⋆
       cell (t := i32) (p + 20#64) _ ⋆ cell (t := i32) (p + 24#64) _ ⋆
       cell (t := i32) (p + 28#64) _) ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
      (cell (t := i32) (p + 48#64) _ ⋆ cell (t := i32) (p + 52#64) _ ⋆
       cell (t := i32) (p + 56#64) _ ⋆ cell (t := i32) (p + 60#64) _)) ⋆ _) _)
  rw [← hP52, ← hP56, ← hP60, ← l1_arr32_8_eq, ← l1_arr32_4_eq] at hCa
  have hAt : VkCad3dCell3At p c ma := ⟨hRg, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem l1_baseCell_update_stack {basePtr idxBv : BitVec 64}
    {base : List AtotalBaseCell2DModel} {sf sl : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat < base.length) (hsf32 : sf < 2 ^ 32) (hsl32 : sl < 2 ^ 32)
    (hm : (VkCad3dBaseCell2DArrayAt basePtr base ⋆ R) m) :
    let p := basePtr + idxBv * 32#64
    let m0 := storeMem m i32 (p + 8#64) (BitVec.ofNat 32 sf)
    let m1 := storeMem m0 i32 (p + 12#64) (BitVec.ofNat 32 sl)
    storeOk m i32 (p + 8#64) ∧ storeOk m0 i32 (p + 12#64) ∧
    (∃ P, (P ⋆ R) m0) ∧
    (VkCad3dBaseCell2DArrayAt basePtr
      (base.set idxBv.toNat { base[idxBv.toNat]'hIdx with stackFirst := sf, stackLen := sl }) ⋆
     R) m1 := by
  rw [vkCad3d_gen_arr_focus (A := VkCad3dBaseCell2DAt) (F := VkCad3dBaseCell2DArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl) hIdx] at hm
  have hP := vkCad3d_bv64_mul_off basePtr idxBv 32
  rw [← hP] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, _, _, a5, a6, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dBaseCell2DAt (basePtr + idxBv * 32#64) (base[idxBv.toNat]'hIdx) ⋆ _) m)
  let p := basePtr + idxBv * 32#64
  have hArr6 : ∀ w0 w1 w2 w3 w4 w5 : BitVec 32,
      array (t := i32) p [w0, w1, w2, w3, w4, w5] =
        (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆ cell (t := i32) (p + 8#64) w2 ⋆
         cell (t := i32) (p + 12#64) w3 ⋆ cell (t := i32) (p + 16#64) w4 ⋆
         cell (t := i32) (p + 20#64) w5) := fun w0 w1 w2 w3 w4 w5 => by
    simp only [array]
    rw [show BitVec.ofNat 64 i32.bytes = 4#64 from rfl,
        show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
        show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
        show p + 12#64 + 4#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hArr6] at hC
  have hFull := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  obtain ⟨s0, hm0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 sf)
    (fperm% hFull : (cell (t := i32) (p + 8#64) _ ⋆ _) m)
  obtain ⟨s1, hm1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 sl)
    (fperm% hm0 : (cell (t := i32) (p + 12#64) _ ⋆ _) _)
  refine ⟨s0, s1, ⟨_, by fperm hm0⟩, ?_⟩
  rw [vkCad3d_gen_arr_set (A := VkCad3dBaseCell2DAt) (F := VkCad3dBaseCell2DArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl) hIdx, ← hP]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm1 :
    (((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆ cell (t := i32) (p + 8#64) _ ⋆
       cell (t := i32) (p + 12#64) _ ⋆ cell (t := i32) (p + 16#64) _ ⋆
       cell (t := i32) (p + 20#64) _) ⋆ cell64 (p + 24#64) _) ⋆ _) _)
  rw [← hArr6] at hCa
  have hAt : VkCad3dBaseCell2DAt p { base[idxBv.toNat]'hIdx with stackFirst := sf, stackLen := sl }
      ma := ⟨a1, a2, hsf32, hsl32, a5, a6, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem l1_ctx_loads {p aP bP baP smP zP c3P scP ptP sgP : BitVec 64}
    {nb cc sc ll pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dLiftCtxHdrAt p aP bP baP smP zP c3P scP ptP sgP nb cc sc ll pad ⋆ R) m) :
    nb < 2 ^ 64 ∧ cc < 2 ^ 64 ∧ sc < 2 ^ 64 ∧
    loadVal m i64 p = some aP ∧ loadVal m i64 (p + 8#64) = some bP ∧
    loadVal m i64 (p + 16#64) = some baP ∧ loadVal m i64 (p + 24#64) = some smP ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nb) ∧ loadVal m i64 (p + 40#64) = some zP ∧
    loadVal m i64 (p + 48#64) = some c3P ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 cc) ∧
    loadVal m i64 (p + 64#64) = some scP ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 sc) ∧
    loadVal m i64 (p + 80#64) = some ptP ∧ loadVal m i64 (p + 88#64) = some sgP := by
  obtain ⟨m1, m2, hu, hdj, ⟨hnb, hcc, hsc, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hnb, hcc, hsc,
    loadVal_cell64 (fperm% hF : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 40#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 56#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 64#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 72#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 80#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hF : (cell64 (p + 88#64) _ ⋆ _) m)⟩

private theorem l1_ctx_store_lastLen {p aP bP baP smP zP c3P scP ptP sgP : BitVec 64}
    {nb cc sc ll newLl pad : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hNew : newLl < 2 ^ 64)
    (hm : (VkCad3dLiftCtxHdrAt p aP bP baP smP zP c3P scP ptP sgP nb cc sc ll pad ⋆ R) m) :
    storeOk m i64 (p + 96#64) ∧
    (VkCad3dLiftCtxHdrAt p aP bP baP smP zP c3P scP ptP sgP nb cc sc newLl pad ⋆ R)
      (storeMem m i64 (p + 96#64) (BitVec.ofNat 64 newLl)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, a3, _, a5, hC⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨st, hm1⟩ := store_cell64 (BitVec.ofNat 64 newLl)
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩) : (cell64 (p + 96#64) _ ⋆ _) m)
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 p aP ⋆ cell64 (p + 8#64) bP ⋆ cell64 (p + 16#64) baP ⋆ cell64 (p + 24#64) smP ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) zP ⋆ cell64 (p + 48#64) c3P ⋆
      cell64 (p + 56#64) _ ⋆ cell64 (p + 64#64) scP ⋆ cell64 (p + 72#64) _ ⋆
      cell64 (p + 80#64) ptP ⋆ cell64 (p + 88#64) sgP ⋆ cell64 (p + 96#64) _ ⋆
      cell64 (p + 104#64) _) ⋆ R) _)
  exact ⟨st, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨a1, a2, a3, hNew, a5, hCa⟩, hRb⟩⟩

private theorem l1_aux_split (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (rts : List VkCad3dZRootModel) (bIdx sf : Nat) :
    ∀ (k n1 n2 : Nat),
      vkCad3dLiftOneStackAux solA solB sm rts bIdx sf k (n1 + n2) =
        match vkCad3dLiftOneStackAux solA solB sm rts bIdx sf k n1,
              vkCad3dLiftOneStackAux solA solB sm rts bIdx sf (k + n1) n2 with
        | some xs, some ys => some (xs ++ ys)
        | _, _ => none := by
  intro k n1; induction n1 generalizing k with
  | zero =>
      intro n2; simp only [Nat.zero_add, Nat.add_zero, vkCad3dLiftOneStackAux]
      cases vkCad3dLiftOneStackAux solA solB sm rts bIdx sf k n2 <;> rfl
  | succ m ih =>
      intro n2; rw [Nat.succ_add]
      have hL : vkCad3dLiftOneStackAux solA solB sm rts bIdx sf k (m + n2).succ =
          match vkCad3dLiftOneCell solA solB sm rts bIdx sf k,
                vkCad3dLiftOneStackAux solA solB sm rts bIdx sf (k + 1) (m + n2) with
          | some c, some rest => some (c :: rest)
          | _, _ => none := rfl
      have hR : vkCad3dLiftOneStackAux solA solB sm rts bIdx sf k (m + 1) =
          match vkCad3dLiftOneCell solA solB sm rts bIdx sf k,
                vkCad3dLiftOneStackAux solA solB sm rts bIdx sf (k + 1) m with
          | some c, some rest => some (c :: rest)
          | _, _ => none := rfl
      rw [hL, hR, ih (k + 1) n2, show k + 1 + m = k + (m + 1) by omega]
      cases vkCad3dLiftOneCell solA solB sm rts bIdx sf k <;>
        cases vkCad3dLiftOneStackAux solA solB sm rts bIdx sf (k + 1) m <;>
        cases vkCad3dLiftOneStackAux solA solB sm rts bIdx sf (k + (m + 1)) n2 <;> rfl

private theorem l1_aux_snoc (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (rts : List VkCad3dZRootModel) (bIdx sf k : Nat)
    {xs : List AtotalCadCell3Model} {c : AtotalCadCell3Model}
    (h1 : vkCad3dLiftOneStackAux solA solB sm rts bIdx sf 0 k = some xs)
    (h2 : vkCad3dLiftOneCell solA solB sm rts bIdx sf k = some c) :
    vkCad3dLiftOneStackAux solA solB sm rts bIdx sf 0 (k + 1) = some (xs ++ [c]) := by
  rw [l1_aux_split, h1, Nat.zero_add]; unfold vkCad3dLiftOneStackAux; rw [h2]; rfl

private theorem l1_aux_none_of_step (solA solB : VkabSolidDescModel)
    (sm : VkCad3dBaseSample2DModel) (rts : List VkCad3dZRootModel) (bIdx sf k sl : Nat)
    (hk : k < sl) (hNone : vkCad3dLiftOneCell solA solB sm rts bIdx sf k = none) :
    vkCad3dLiftOneStackAux solA solB sm rts bIdx sf 0 sl = none := by
  have hEq : sl = k + (1 + (sl - k - 1)) := by omega
  rw [hEq, l1_aux_split, Nat.zero_add]
  cases vkCad3dLiftOneStackAux solA solB sm rts bIdx sf 0 k with
  | none => rfl
  | some _ =>
      rw [show 1 + (sl - k - 1) = (sl - k - 1) + 1 by omega]
      unfold vkCad3dLiftOneStackAux; rw [hNone]

private theorem l1_aux_len (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (rts : List VkCad3dZRootModel) (bIdx sf : Nat) :
    ∀ (k n : Nat) {xs : List AtotalCadCell3Model},
      vkCad3dLiftOneStackAux solA solB sm rts bIdx sf k n = some xs → xs.length = n := by
  intro k n; induction n generalizing k with
  | zero => intro xs h; cases h; rfl
  | succ m ih =>
      intro xs h; unfold vkCad3dLiftOneStackAux at h
      cases h1 : vkCad3dLiftOneCell solA solB sm rts bIdx sf k with
      | none => rw [h1] at h; cases h
      | some c =>
          rw [h1] at h
          cases h2 : vkCad3dLiftOneStackAux solA solB sm rts bIdx sf (k + 1) m with
          | none => rw [h2] at h; cases h
          | some r => rw [h2] at h; cases h; simp [ih (k + 1) h2]

private theorem l1_csg_sign_range (sol : VkabSolidDescModel) (pt : VkCad3dRatPt3Model) :
    -1 ≤ vkCad3dClassifyCsgQ sol pt ∧ vkCad3dClassifyCsgQ sol pt ≤ 1 := by
  have hAux : ∀ (ns : List VkabCsgNodeModel) (acc : List Int),
      (∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) →
      ∀ v ∈ vkCad3dEvalCsgAuxQ sol.surfs pt ns acc, -1 ≤ v ∧ v ≤ 1 := by
    intro ns; induction ns with
    | nil => intro acc h; exact h
    | cons nd rest ih =>
        intro acc hA; apply ih; intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hA v h1
        · rw [List.mem_singleton.mp h2]
          have hGet : ∀ t : Nat, -1 ≤ acc.getD t 1 ∧ acc.getD t 1 ≤ 1 := fun t => by
            simp only [List.getD]
            by_cases ht : t < acc.length
            · rw [List.getElem?_eq_getElem ht]; exact hA _ (List.getElem_mem ht)
            · rw [List.getElem?_eq_none (by omega)]; dsimp; omega
          unfold vkCad3dEvalCsgNodeStepQ
          by_cases h0 : nd.op = vkabCsgLeaf
          · simp only [h0, ↓reduceIte]
            have hB : -1 ≤ vkCad3dSurfEvalSignQ (sol.surfs.getD nd.leftIdx default)
                pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx ∧
                vkCad3dSurfEvalSignQ (sol.surfs.getD nd.leftIdx default)
                pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx ≤ 1 := by
              unfold vkCad3dSurfEvalSignQ vkCad3dIntSign
              by_cases hi : nd.rightIdx = 0 <;> simp only [hi, ↓reduceIte] <;>
                (split <;> (try split) <;> omega)
            by_cases hs : nd.hasSlab = 0
            · simp only [hs, ↓reduceIte]; exact hB
            · simp only [hs, ↓reduceIte]; split <;> (try split) <;> (try split) <;> omega
          · simp only [h0, ↓reduceIte]
            by_cases h1 : nd.op = vkabCsgUnion
            · simp only [h1, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
              split <;> omega
            · simp only [h1, ↓reduceIte]
              by_cases h2 : nd.op = vkabCsgInter
              · simp only [h2, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
                split <;> omega
              · simp only [h2, ↓reduceIte]
                by_cases h3 : nd.op = vkabCsgDiff
                · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
                  split <;> omega
                · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; omega
  unfold vkCad3dClassifyCsgQ; simp only [List.getD]
  by_cases h : sol.nodes.length - 1 < (vkCad3dEvalCsgAuxQ sol.surfs pt sol.nodes []).length
  · rw [List.getElem?_eq_getElem h]; exact hAux sol.nodes [] (fun _ hc => by cases hc) _
      (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; dsimp; omega

private theorem l1_bv64_and1_eq (x : BitVec 64) :
    (x &&& 1#64) = BitVec.ofNat 64 (x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x.toNat (by decide)) (by decide))).symm

private theorem l1_getD_eq {α : Type} [Inhabited α] {xs : List α} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem l1_setWidth32_ofInt (z : Int) :
    BitVec.setWidth 32 (BitVec.ofInt 64 z) = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hMod : (z % (2 ^ 64 : Int)).toNat % 2 ^ 32 = (z % (2 ^ 32 : Int)).toNat := by
    have h1 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
    have h2 : 0 ≤ z % (2 ^ 32 : Int) := Int.emod_nonneg z (by decide)
    have h3 : (z % (2 ^ 64 : Int)) % (2 ^ 32 : Int) = z % (2 ^ 32 : Int) := by
      have hDiv : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := ⟨2 ^ 32, by decide⟩
      exact Int.emod_emod_of_dvd z hDiv
    omega
  exact hMod

private theorem l1_solidRoAt_of_eq {p : BitVec 64} {sol : VkabSolidDescModel}
    {mR m1 : Mem 64} {P : Mem 64 → Prop} (hEq : (Eq mR ⋆ P) m1)
    (hS : VkCad3dSolidDescRoAt p sol mR) : VkCad3dSolidDescRoAt p sol m1 := by
  rcases hS with ⟨sP, nP, h1, h2, h3, h4, l1, l2, l3, l4, hSf, hNd⟩
  refine ⟨sP, nP, h1, h2, h3, h4, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, fun t ht => ⟨(hSf t ht).1, ?_⟩, fun t ht => ?_⟩
  · rcases (hSf t ht).2 with ⟨hr, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      a14, a15, a16⟩
    exact ⟨hr, loadVal_frame hEq a0, loadVal_frame hEq a1, loadVal_frame hEq a2,
      loadVal_frame hEq a3, loadVal_frame hEq a4, loadVal_frame hEq a5, loadVal_frame hEq a6,
      loadVal_frame hEq a7, loadVal_frame hEq a8, loadVal_frame hEq a9, loadVal_frame hEq a10,
      loadVal_frame hEq a11, loadVal_frame hEq a12, loadVal_frame hEq a13, loadVal_frame hEq a14,
      loadVal_frame hEq a15, loadVal_frame hEq a16⟩
  · rcases hNd t ht with ⟨b1, b2, b3, b4, b5, b6, c0, c1, c2, c3, c4, c5⟩
    exact ⟨b1, b2, b3, b4, b5, b6, loadVal_frame hEq c0, loadVal_frame hEq c1,
      loadVal_frame hEq c2, loadVal_frame hEq c3, loadVal_frame hEq c4, loadVal_frame hEq c5⟩

private theorem l1_finish_stack_wp {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {ml mR : Mem 64} {ctxPtr bIdxBv sfBv aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr
      sgnPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel}
    {zs : VkCad3dZStackInModel} {cs : List AtotalCadCell3Model}
    {cCap sCap lastLen pad : Nat} {R : Mem 64 → Prop}
    (hbLt : bIdxBv.toNat < base.length) (hCcMax : cCap ≤ vkCad3dMaxCells)
    (hNrMax : zs.roots.length ≤ vkCad3dMaxZRoots)
    (hSlFit : sfBv.toNat + (2 * zs.roots.length + 1) ≤ cCap)
    (hLiftSome : vkCad3dLiftOneStack solA solB sm zs bIdxBv.toNat sfBv.toNat = some cs)
    (hCsLen : cs.length = 2 * zs.roots.length + 1) (hRm : R mR)
    (hPreAll : 1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧ bIdxBv.toNat < base.length ∧
      cCap ≤ vkCad3dMaxCells ∧ sm.q = 2 ∧
      (-32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
      (-32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
      VkCad3dZStackValid zs ∧ sfBv.toNat + (2 * zs.roots.length + 1) ≤ cCap ∧
      (zs.roots.length > 0 → VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
        solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap))
    (hmL : (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
        base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
      VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) cs ⋆
      VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + cs.length)))
        (cCap - (sfBv.toNat + cs.length)) ⋆
      VkCad3dWord64Slots scrPtr sCap ⋆
      cell64 ptPtr (BitVec.ofInt 64 sm.sxQ) ⋆ cell64 (ptPtr + 8#64) (BitVec.ofInt 64 sm.syQ) ⋆
      VkCad3dWord64Slots (ptPtr + 16#64) 1 ⋆ cell64 (ptPtr + 24#64) 2#64 ⋆
      VkCad3dWord64Slots sgnPtr 2 ⋆ Eq mR) ml)
    (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ (1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧ bIdxBv.toNat < base.length ∧
        cCap ≤ vkCad3dMaxCells ∧ sm.q = 2 ∧
        (-32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧
        (-32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
        VkCad3dZStackValid zs ∧ sfBv.toNat + (2 * zs.roots.length + 1) ≤ cCap ∧
        (zs.roots.length > 0 → VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
          solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap)) ∧
        (vkCad3dLiftOneStack solA solB sm zs bIdxBv.toNat sfBv.toNat).isSome) →
      (rc = 1#64 → ∃ cs' : List AtotalCadCell3Model,
        vkCad3dLiftOneStack solA solB sm zs bIdxBv.toNat sfBv.toNat = some cs' ∧
        cs'.length = 2 * zs.roots.length + 1 ∧
        let bc := base.getD bIdxBv.toNat default
        let base' := base.set bIdxBv.toNat
          { bc with stackFirst := sfBv.toNat, stackLen := 2 * zs.roots.length + 1 }
        (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
           base.length cCap sCap (2 * zs.roots.length + 1) pad ⋆
         VkCad3dBaseCell2DArrayAt basePtr base' ⋆
         VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) cs' ⋆
         VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + (2 * zs.roots.length + 1))))
           (cCap - (sfBv.toNat + (2 * zs.roots.length + 1))) ⋆
         VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
         VkCad3dWord64Slots sgnPtr 2 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
           base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
         VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) (cCap - sfBv.toNat) ⋆
         VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
         VkCad3dWord64Slots sgnPtr 2 ⋆ R) m') → Q (rc, ()) m')) :
    let slBv : BitVec 64 := 2#64 * BitVec.ofNat 64 zs.roots.length + 1#64
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ctxPtr, Arg.imm 16, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun bP1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var bIdxBv, Arg.imm 32, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bP1, Arg.var p2.fst, ()) } fun p3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p3.fst, Arg.imm 8, ()) } fun p4 =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var sfBv, ()) } fun t1 =>
       Expr.store (t := i32) (Arg.var t1.fst) (Arg.var p4.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ctxPtr, Arg.imm 16, ()) } fun p5 =>
          Expr.load i64 (Arg.var p5.fst) fun bP2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var bIdxBv, Arg.imm 32, ()) } fun p6 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var bP2, Arg.var p6.fst, ()) } fun p7 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p7.fst, Arg.imm 12, ()) } fun p8 =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                      args := (Arg.var slBv, ()) } fun t2 =>
          Expr.store (t := i32) (Arg.var t2.fst) (Arg.var p8.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ctxPtr, Arg.imm 96, ()) } fun p9 =>
             Expr.store (t := i64) (Arg.var slBv) (Arg.var p9.fst)
               (Expr.ret (Arg.imm 1, ()))))) ml := by
  let sl := 2 * zs.roots.length + 1
  have hnrN := vkCad3d_bv64_ofNat_toNat
    (by unfold vkCad3dMaxZRoots at hNrMax; omega : zs.roots.length < 2 ^ 64)
  have hCtxF := l1_ctx_loads (fperm% hmL :
    (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) ml)
  obtain ⟨sb0, sb1, ⟨Pb0, hPb0⟩, hmB2⟩ := l1_baseCell_update_stack (basePtr := basePtr)
    (idxBv := bIdxBv) (base := base) (sf := sfBv.toNat) (sl := sl) hbLt
    (by unfold vkCad3dMaxCells at hCcMax; omega)
    (by unfold vkCad3dMaxCells at hCcMax; omega)
    (fperm% hmL : (VkCad3dBaseCell2DArrayAt basePtr base ⋆ _) ml)
  obtain ⟨stLl, hmFin⟩ := l1_ctx_store_lastLen (newLl := sl)
    (by unfold vkCad3dMaxCells at hCcMax; omega)
    (fperm% hmB2 : (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) _)
  have hSlBv : (2#64 * BitVec.ofNat 64 zs.roots.length + 1#64).toNat = sl := by
    dsimp only [sl]; unfold vkCad3dMaxZRoots at hNrMax
    rw [BitVec.toNat_add, BitVec.toNat_mul, hnrN,
      show (2#64 : BitVec 64).toNat = 2 from rfl,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hTrSf : BitVec.setWidth 32 sfBv = BitVec.ofNat 32 sfBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrSl : BitVec.setWidth 32 (2#64 * BitVec.ofNat 64 zs.roots.length + 1#64) =
      BitVec.ofNat 32 sl := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hSlBv, BitVec.toNat_ofNat]
  have hSlEqBv : (2#64 * BitVec.ofNat 64 zs.roots.length + 1#64) = BitVec.ofNat 64 sl := by
    apply BitVec.eq_of_toNat_eq
    rw [hSlBv, vkCad3d_bv64_ofNat_toNat (by unfold vkCad3dMaxCells at hCcMax; omega)]
  have hCtxF2 := l1_ctx_loads (fperm% hPb0 :
    (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr
      sgnPtr base.length cCap sCap lastLen pad ⋆ _) _)
  have hPtFin := l1_pt_to_slot (fperm% hmFin :
    (cell64 ptPtr _ ⋆ cell64 (ptPtr + 8#64) _ ⋆ VkCad3dWord64Slots (ptPtr + 16#64) 1 ⋆
     cell64 (ptPtr + 24#64) _ ⋆ _) _)
  have hFinW := vkCad3d_sep_eq_weaken (fperm% hPtFin :
    ((VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr
        sgnPtr base.length cCap sCap sl pad ⋆
      VkCad3dBaseCell2DArrayAt basePtr
        (base.set bIdxBv.toNat
          { base[bIdxBv.toNat]'hbLt with stackFirst := sfBv.toNat, stackLen := sl }) ⋆
      VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) cs ⋆
      VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sfBv.toNat + cs.length)))
        (cCap - (sfBv.toNat + cs.length)) ⋆
      VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
      VkCad3dWord64Slots sgnPtr 2) ⋆ Eq mR) _) hRm
  c0_hfast_nogrp
  apply vkCad3d_wp_load64 hCtxF.2.2.2.2.2.1; c0_hfast_nogrp
  rw [hTrSf]; apply vkCad3d_wp_store32 sb0; c0_hfast_nogrp
  apply vkCad3d_wp_load64 hCtxF2.2.2.2.2.2.1; c0_hfast_nogrp
  rw [hTrSl]; apply vkCad3d_wp_store32 sb1; c0_hfast_nogrp
  rw [hSlEqBv]; apply vkCad3d_wp_store64 stLl; c0_hfast_nogrp
  exact hHold.val 1#64 _ (Or.inl rfl)
    ⟨fun _ => ⟨hPreAll, by rw [hLiftSome]; rfl⟩, fun _ => rfl⟩
    (fun _ => ⟨cs, hLiftSome, hCsLen, by
      rw [l1_getD_eq hbLt]; rw [hCsLen] at hFinW; dsimp only; fperm hFinW⟩)
    (fun h => absurd rfl h)

private abbrev L1PreOk (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (sm : VkCad3dBaseSample2DModel) (zs : VkCad3dZStackInModel)
    (bIdx sf cCap sCap : Nat) : Prop :=
  let sl := 2 * zs.roots.length + 1
  1 ≤ base.length ∧ base.length ≤ vkCad3dMaxBase ∧ bIdx < base.length ∧
  cCap ≤ vkCad3dMaxCells ∧ sm.q = 2 ∧
  (-32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768 ∧ (-32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768 ∧
  VkCad3dZStackValid zs ∧ sf + sl ≤ cCap ∧
  (zs.roots.length > 0 →
    VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
    solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap)

private abbrev L1BaseMem (ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr :
    BitVec 64) (base : List AtotalBaseCell2DModel) (sf cCap sCap lastLen pad : Nat)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
    base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
  VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sf)) (cCap - sf) ⋆
  VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
  VkCad3dWord64Slots sgnPtr 2 ⋆ Eq mR

private abbrev L1LoopMem (ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr :
    BitVec 64) (base : List AtotalBaseCell2DModel) (sm : VkCad3dBaseSample2DModel)
    (sf cCap sCap lastLen pad : Nat) (mR : Mem 64) (cs : List AtotalCadCell3Model) :
    Mem 64 → Prop :=
  VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
    base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
  VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sf)) cs ⋆
  VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sf + cs.length))) (cCap - (sf + cs.length)) ⋆
  VkCad3dWord64Slots scrPtr sCap ⋆
  cell64 ptPtr (BitVec.ofInt 64 sm.sxQ) ⋆ cell64 (ptPtr + 8#64) (BitVec.ofInt 64 sm.syQ) ⋆
  VkCad3dWord64Slots (ptPtr + 16#64) 1 ⋆ cell64 (ptPtr + 24#64) 2#64 ⋆
  VkCad3dWord64Slots sgnPtr 2 ⋆ Eq mR

private abbrev L1CsgFrame (ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr :
    BitVec 64) (base : List AtotalBaseCell2DModel) (sm : VkCad3dBaseSample2DModel)
    (sf cCap sCap lastLen pad : Nat) (mR : Mem 64) (cs : List AtotalCadCell3Model)
    (zQ : Int) (sgOther : Mem 64 → Prop) : Mem 64 → Prop :=
  VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
    base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
  VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sf)) cs ⋆
  VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sf + cs.length))) (cCap - (sf + cs.length)) ⋆
  cell64 ptPtr (BitVec.ofInt 64 sm.sxQ) ⋆ cell64 (ptPtr + 8#64) (BitVec.ofInt 64 sm.syQ) ⋆
  cell64 (ptPtr + 16#64) (BitVec.ofInt 64 zQ) ⋆ cell64 (ptPtr + 24#64) 2#64 ⋆
  sgOther ⋆ Eq mR

private theorem l1_fail_of_hold
    {ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {base : List AtotalBaseCell2DModel}
    {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap lastLen pad : Nat} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [i64]} (hRm : R mR)
    (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ L1PreOk solA solB base sm zs bIdx sf cCap sCap ∧
        (vkCad3dLiftOneStack solA solB sm zs bIdx sf).isSome) →
      (rc = 1#64 → ∃ cs : List AtotalCadCell3Model,
        vkCad3dLiftOneStack solA solB sm zs bIdx sf = some cs ∧
        cs.length = 2 * zs.roots.length + 1 ∧
        let bc := base.getD bIdx default
        let base' := base.set bIdx { bc with stackFirst := sf, stackLen := 2 * zs.roots.length + 1 }
        (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
           base.length cCap sCap (2 * zs.roots.length + 1) pad ⋆
         VkCad3dBaseCell2DArrayAt basePtr base' ⋆
         VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sf)) cs ⋆
         VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * (sf + (2 * zs.roots.length + 1))))
           (cCap - (sf + (2 * zs.roots.length + 1))) ⋆
         VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
         VkCad3dWord64Slots sgnPtr 2 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
           base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
         VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sf)) (cCap - sf) ⋆
         VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
         VkCad3dWord64Slots sgnPtr 2 ⋆ R) m') → Q (rc, ()) m')) :
    VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      ¬ (L1PreOk solA solB base sm zs bIdx sf cCap sCap ∧
        (vkCad3dLiftOneStack solA solB sm zs bIdx sf).isSome) →
      L1BaseMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
        base sf cCap sCap lastLen pad mR m' → Q (rc, ()) m') :=
  ⟨fun rc m' hrc hN hm' =>
    have hW := vkCad3d_sep_eq_weaken (fperm% hm' :
      ((VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
          base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
        VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sf)) (cCap - sf) ⋆
        VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
        VkCad3dWord64Slots sgnPtr 2) ⋆ Eq mR) m') hRm
    hHold.val rc m' (Or.inr hrc)
      (by rcases hrc with rfl | rfl | rfl
          · exact vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN
          · exact vkCad3d_fail_iff (k := 5) (by decide) (by decide) hN
          · exact vkCad3d_fail_iff (k := 6) (by decide) (by decide) hN)
      (fun h => by rcases hrc with rfl | rfl | rfl <;> exact absurd h (by decide))
      (fun _ => by fperm hW)⟩

private theorem l1_join_fail
    {ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr : BitVec 64}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel}
    {sf cCap sCap lastLen pad : Nat} {mR ml : Mem 64} {cs : List AtotalCadCell3Model}
    (hLe : sf + cs.length ≤ cCap)
    (hLm : L1LoopMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sm sf cCap sCap lastLen pad mR cs ml) :
    L1BaseMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sf cCap sCap lastLen pad mR ml := by
  have hPt := l1_pt_to_slot (fperm% hLm :
    (cell64 ptPtr _ ⋆ cell64 (ptPtr + 8#64) _ ⋆ VkCad3dWord64Slots (ptPtr + 16#64) 1 ⋆
     cell64 (ptPtr + 24#64) _ ⋆ _) ml)
  have hC3 : (VkCad3dCell3ArrayAt (c3Ptr + BitVec.ofNat 64 (64 * sf)) cs ⋆
      VkCad3dCell3Slots ((c3Ptr + BitVec.ofNat 64 (64 * sf)) + BitVec.ofNat 64 (64 * cs.length))
        (cCap - (sf + cs.length)) ⋆
      (VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
         base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
       VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
       VkCad3dWord64Slots sgnPtr 2 ⋆ Eq mR)) ml := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]; fperm hPt
  have hJ := l1_cell3_slots_join hC3
  rw [show cs.length + (cCap - (sf + cs.length)) = cCap - sf by omega] at hJ
  fperm hJ

private theorem l1_sl_bvs {nr sf cCap : Nat} (hNrMax : nr ≤ vkCad3dMaxZRoots)
    (hSfLe : sf ≤ cCap) (hCc64 : cCap < 2 ^ 64) :
    let sl := 2 * nr + 1
    (2 * (nr % 2 ^ 64) + 1) % 2 ^ 64 = sl ∧
    (2 ^ 64 - sf + cCap) % 2 ^ 64 = cCap - sf ∧
    (2#64 * BitVec.ofNat 64 nr + 1#64).toNat = sl ∧
    ((2 : BitVec 64).toNat * (nr % 2 ^ 64) + (1 : BitVec 64).toNat) % 2 ^ 64 = sl := by
  unfold vkCad3dMaxZRoots at hNrMax
  have hnrN := vkCad3d_bv64_ofNat_toNat (by omega : nr < 2 ^ 64)
  have h1 : (2 * (nr % 2 ^ 64) + 1) % 2 ^ 64 = 2 * nr + 1 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 ^ 64 - sf + cCap) % 2 ^ 64 = cCap - sf := by
    have hE : 2 ^ 64 - sf + cCap = 2 ^ 64 + (cCap - sf) := by omega
    rw [hE, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (2#64 * BitVec.ofNat 64 nr + 1#64).toNat = 2 * nr + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hnrN,
      show (2#64 : BitVec 64).toNat = 2 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, h3, h1⟩

private theorem l1_cell_tr_fields {sfBv bIdxBv k : BitVec 64} {c : AtotalCadCell3Model}
    {cCap : Nat} (hCcMax : cCap ≤ vkCad3dMaxCells) (hFit : sfBv.toNat + k.toNat < cCap)
    (hCRg : VkCad3dCell3InRange c) (hCid : c.cellId = sfBv.toNat + k.toNat)
    (hBid : c.baseId = bIdxBv.toNat) (hSp : c.stackPos = k.toNat)
    (hSec : c.isSection = k.toNat % 2) :
    BitVec.setWidth 32 (sfBv + k) = BitVec.ofNat 32 c.cellId ∧
    BitVec.setWidth 32 bIdxBv = BitVec.ofNat 32 c.baseId ∧
    BitVec.setWidth 32 k = BitVec.ofNat 32 c.stackPos ∧
    BitVec.setWidth 32 (k &&& 1#64) = BitVec.ofNat 32 c.isSection ∧
    BitVec.setWidth 32 (BitVec.ofInt 64 c.sigmaA) = BitVec.ofInt 32 c.sigmaA ∧
    BitVec.setWidth 32 (BitVec.ofInt 64 c.sigmaB) = BitVec.ofInt 32 c.sigmaB ∧
    BitVec.setWidth 32 (BitVec.ofNat 64 c.inA) = BitVec.ofNat 32 c.inA ∧
    BitVec.setWidth 32 (BitVec.ofNat 64 c.inB) = BitVec.ofNat 32 c.inB ∧
    BitVec.setWidth 32 (BitVec.ofNat 64 c.surfId) = BitVec.ofNat 32 c.surfId := by
  unfold vkCad3dMaxCells at hCcMax
  refine ⟨by rw [hCid]; apply BitVec.eq_of_toNat_eq
             rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
               Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
               Nat.mod_eq_of_lt (by omega)],
    by rw [hBid]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat],
    by rw [hSp]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat],
    by rw [l1_bv64_and1_eq, hSec]; apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
         Nat.mod_eq_of_lt (by omega : k.toNat % 2 < 2 ^ 64)],
    l1_setWidth32_ofInt c.sigmaA, l1_setWidth32_ofInt c.sigmaB,
    by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
         BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hCRg.2.2.2.2.2.2.1 (by decide))],
    by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
         BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hCRg.2.2.2.2.2.2.2.1 (by decide))],
    by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
         BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hCRg.2.2.2.2.2.2.2.2.2.2.1
           (by decide))]⟩

private theorem l1_pt_val_z2 {sm : VkCad3dBaseSample2DModel} {zVal : Int}
    (hSmX : (-32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768)
    (hSmY : (-32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768) (hZ : vkCad3dInZRoot zVal) :
    vkCad3dInI64 (2 * zVal) ∧
    vkCad3dRatPt3Valid { xQ := sm.sxQ, yQ := sm.syQ, zQ := 2 * zVal, q := 2 } := by
  unfold vkCad3dRatPt3Valid vkCad3dMaxQ vkCad3dInScaledQ vkCad3dCoordBound
    vkCad3dInZRoot vkCad3dZRootBound vkCad3dInI64 at *
  dsimp only; exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩

private theorem l1_pt_val_sum {sm : VkCad3dBaseSample2DModel} {z0 z1 : Int}
    (hSmX : (-32768 : Int) ≤ sm.sxQ ∧ sm.sxQ ≤ 32768)
    (hSmY : (-32768 : Int) ≤ sm.syQ ∧ sm.syQ ≤ 32768)
    (hZ0 : vkCad3dInZRoot z0) (hZ1 : vkCad3dInZRoot z1) :
    vkCad3dInI64 (z0 + z1) ∧
    vkCad3dRatPt3Valid { xQ := sm.sxQ, yQ := sm.syQ, zQ := z0 + z1, q := 2 } := by
  unfold vkCad3dRatPt3Valid vkCad3dMaxQ vkCad3dInScaledQ vkCad3dCoordBound
    vkCad3dInZRoot vkCad3dZRootBound vkCad3dInI64 at *
  dsimp only; exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩

private theorem l1_csg_a_err
    {ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr rcA : BitVec 64}
    {solA solB : VkabSolidDescModel} {base : List AtotalBaseCell2DModel}
    {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap lastLen pad : Nat} {zQ : Int} {cs : List AtotalCadCell3Model}
    {mR mA : Mem 64} (hScN : (BitVec.ofNat 64 sCap).toNat = sCap)
    (hNrPos : 0 < zs.roots.length) (hLe : sf + cs.length ≤ cCap)
    (hPtVal : vkCad3dRatPt3Valid { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 })
    (hrcA : rcA = 1#64 ∨ rcA = 3#64 ∨ rcA = 5#64) (hc : rcA ≠ 1#64)
    (hIffA : rcA = 1#64 ↔ VkCad3dSolidDescValid solA ∧
      vkCad3dRatPt3Valid { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 } ∧
      solA.nodes.length ≤ (BitVec.ofNat 64 sCap).toNat)
    (hmEA : (VkCad3dWord64Slots scrPtr (BitVec.ofNat 64 sCap).toNat ⋆
      VkCad3dWord64Slots (sgnPtr + (0 : BitVec 64) * 8) 1 ⋆
      L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
        base sm sf cCap sCap lastLen pad mR cs zQ (VkCad3dWord64Slots (sgnPtr + 8#64) 1)) mA) :
    (rcA = 3#64 ∨ rcA = 5#64 ∨ rcA = 6#64) ∧
    ¬ (L1PreOk solA solB base sm zs bIdx sf cCap sCap ∧
      (vkCad3dLiftOneStack solA solB sm zs bIdx sf).isSome) ∧
    L1BaseMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sf cCap sCap lastLen pad mR mA := by
  rw [hScN, show sgnPtr + (0 : BitVec 64) * 8 = sgnPtr from by simp] at hmEA
  have hPtSl := l1_cell64_to_slot1 (fperm% hmEA : (cell64 (ptPtr + 16#64) _ ⋆ _) mA)
  have hLm : L1LoopMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sm sf cCap sCap lastLen pad mR cs mA := by
    dsimp only [L1LoopMem]; rw [l1_word2_split]; fperm hPtSl
  refine ⟨by rcases hrcA with rfl | rfl | rfl; exact absurd rfl hc; exact Or.inl rfl
             exact Or.inr (Or.inl rfl),
    fun h => by have hS := h.1.2.2.2.2.2.2.2.2.2.2.2 hNrPos
                exact hc (hIffA.mpr ⟨hS.1, hPtVal, by rw [hScN]; exact hS.2.2.1⟩),
    l1_join_fail hLe hLm⟩

private theorem l1_csg_b_err
    {ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr rcB : BitVec 64}
    {solA solB : VkabSolidDescModel} {base : List AtotalBaseCell2DModel}
    {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap lastLen pad : Nat} {zQ saV : Int} {cs : List AtotalCadCell3Model}
    {mR mB : Mem 64} (hScN : (BitVec.ofNat 64 sCap).toNat = sCap)
    (hNrPos : 0 < zs.roots.length) (hLe : sf + cs.length ≤ cCap)
    (hPtVal : vkCad3dRatPt3Valid { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 })
    (hrcB : rcB = 1#64 ∨ rcB = 3#64 ∨ rcB = 5#64) (hc : rcB ≠ 1#64)
    (hIffB : rcB = 1#64 ↔ VkCad3dSolidDescValid solB ∧
      vkCad3dRatPt3Valid { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 } ∧
      solB.nodes.length ≤ (BitVec.ofNat 64 sCap).toNat)
    (hmEB : (VkCad3dWord64Slots scrPtr (BitVec.ofNat 64 sCap).toNat ⋆
      VkCad3dWord64Slots (sgnPtr + (1 : BitVec 64) * 8) 1 ⋆
      L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
        base sm sf cCap sCap lastLen pad mR cs zQ (cell64 sgnPtr (BitVec.ofInt 64 saV))) mB) :
    (rcB = 3#64 ∨ rcB = 5#64 ∨ rcB = 6#64) ∧
    ¬ (L1PreOk solA solB base sm zs bIdx sf cCap sCap ∧
      (vkCad3dLiftOneStack solA solB sm zs bIdx sf).isSome) ∧
    L1BaseMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sf cCap sCap lastLen pad mR mB := by
  rw [hScN, show sgnPtr + (1 : BitVec 64) * 8 = sgnPtr + 8#64 from by simp] at hmEB
  have hPtSl := l1_cell64_to_slot1 (fperm% hmEB : (cell64 (ptPtr + 16#64) _ ⋆ _) mB)
  have hSg0Sl := l1_cell64_to_slot1 (fperm% hPtSl : (cell64 sgnPtr _ ⋆ _) mB)
  have hLm : L1LoopMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sm sf cCap sCap lastLen pad mR cs mB := by
    dsimp only [L1LoopMem]; rw [l1_word2_split]; fperm hSg0Sl
  refine ⟨by rcases hrcB with rfl | rfl | rfl; exact absurd rfl hc; exact Or.inl rfl
             exact Or.inr (Or.inl rfl),
    fun h => by have hS := h.1.2.2.2.2.2.2.2.2.2.2.2 hNrPos
                exact hc (hIffB.mpr ⟨hS.2.1, hPtVal, by rw [hScN]; exact hS.2.2.2⟩),
    l1_join_fail hLe hLm⟩

private theorem l1_csg_b_done
    {ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {base : List AtotalBaseCell2DModel}
    {sm : VkCad3dBaseSample2DModel} {sf cCap sCap lastLen pad : Nat} {zQ : Int}
    {cs : List AtotalCadCell3Model} {mR mB : Mem 64}
    (hScN : (BitVec.ofNat 64 sCap).toNat = sCap)
    (hmB : (VkCad3dWord64Slots scrPtr (BitVec.ofNat 64 sCap).toNat ⋆
      cell64 (sgnPtr + (1 : BitVec 64) * 8) (BitVec.ofInt 64
        (vkCad3dClassifyCsgQ solB { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 })) ⋆
      L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
        base sm sf cCap sCap lastLen pad mR cs zQ
        (cell64 sgnPtr (BitVec.ofInt 64
          (vkCad3dClassifyCsgQ solA { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 })))) mB) :
    let ptM : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 }
    let saV := vkCad3dClassifyCsgQ solA ptM
    let sbV := vkCad3dClassifyCsgQ solB ptM
    loadVal mB i64 (sgnPtr + (0 : BitVec 64) * 8) = some (BitVec.ofInt 64 saV) ∧
    loadVal mB i64 (sgnPtr + (1 : BitVec 64) * 8) = some (BitVec.ofInt 64 sbV) ∧
    vkCad3dInI64 saV ∧ vkCad3dInI64 sbV ∧ (-1 ≤ saV ∧ saV ≤ 1) ∧ (-1 ≤ sbV ∧ sbV ≤ 1) ∧
    L1LoopMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sm sf cCap sCap lastLen pad mR cs mB := by
  let ptM : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := zQ, q := 2 }
  rw [hScN, show sgnPtr + (1 : BitVec 64) * 8 = sgnPtr + 8#64 from by simp] at hmB
  have lSa := loadVal_cell64 (fperm% hmB : (cell64 sgnPtr _ ⋆ _) mB)
  have lSb := loadVal_cell64 (fperm% hmB : (cell64 (sgnPtr + 8#64) _ ⋆ _) mB)
  rw [← show sgnPtr + (0 : BitVec 64) * 8 = sgnPtr from by simp] at lSa
  rw [← show sgnPtr + (1 : BitVec 64) * 8 = sgnPtr + 8#64 from by simp] at lSb
  have hSaR := l1_csg_sign_range solA ptM; have hSbR := l1_csg_sign_range solB ptM
  have h1 := l1_cell64_to_slot1 (fperm% hmB : (cell64 (ptPtr + 16#64) _ ⋆ _) mB)
  have h2 := l1_cell64_to_slot1 (fperm% h1 : (cell64 sgnPtr _ ⋆ _) mB)
  have h3 := l1_cell64_to_slot1 (fperm% h2 : (cell64 (sgnPtr + 8#64) _ ⋆ _) mB)
  dsimp only [ptM] at hSaR hSbR
  exact ⟨lSa, lSb, by unfold vkCad3dInI64; omega, by unfold vkCad3dInI64; omega, hSaR, hSbR,
    by dsimp only [L1LoopMem]; rw [l1_word2_split]; fperm h3⟩

private theorem l1_sle0_bv {v : Int} (hI : vkCad3dInI64 v) :
    (BitVec.sle (BitVec.ofInt 64 v) 0 = true →
      (1 : BitVec 64) = BitVec.ofNat 64 (if v ≤ 0 then 1 else 0)) ∧
    (BitVec.sle (BitVec.ofInt 64 v) 0 = false →
      (0 : BitVec 64) = BitVec.ofNat 64 (if v ≤ 0 then 1 else 0)) := by
  refine ⟨fun hc => by
      have hLe := (vkCad3d_bv64_sle_iff (b := 0) hI ⟨by decide, by decide⟩).mp hc
      simp only [hLe, ↓reduceIte]; rfl,
    fun hc => by
      have hGt : ¬ v ≤ 0 := fun hLe => Bool.noConfusion
        (((vkCad3d_bv64_sle_iff (b := 0) hI ⟨by decide, by decide⟩).mpr hLe).symm.trans hc)
      simp only [hGt, ↓reduceIte]; rfl⟩

private theorem l1_slt0_bv {v : Int} (hI : vkCad3dInI64 v) :
    (BitVec.slt (BitVec.ofInt 64 v) 0 = true →
      (1 : BitVec 64) = BitVec.ofNat 64 (if v < 0 then 1 else 0)) ∧
    (BitVec.slt (BitVec.ofInt 64 v) 0 = false →
      (0 : BitVec 64) = BitVec.ofNat 64 (if v < 0 then 1 else 0)) := by
  refine ⟨fun hc => by
      have hLt := (vkCad3d_bv64_slt_iff (b := 0) hI ⟨by decide, by decide⟩).mp hc
      simp only [hLt, ↓reduceIte]; rfl,
    fun hc => by
      have hGe := vkCad3d_bv64_slt_false (b := 0) hI ⟨by decide, by decide⟩ hc
      simp only [hGe, ↓reduceIte]; rfl⟩

private theorem l1_int_zero_not_ok {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap k : Nat} (hkNe0 : k ≠ 0) (hkNotEnd : k + 1 ≠ 2 * zs.roots.length + 1)
    (hkLt : k < 2 * zs.roots.length + 1) (hkEv : k % 2 ≠ 1)
    (hRi0 : k / 2 - 1 < zs.roots.length) (hRi1 : k / 2 < zs.roots.length)
    (hZ : let ptM : VkCad3dRatPt3Model :=
        { xQ := sm.sxQ, yQ := sm.syQ,
          zQ := (zs.roots[k / 2 - 1]'hRi0).zVal + (zs.roots[k / 2]'hRi1).zVal, q := 2 }
      vkCad3dClassifyCsgQ solA ptM = 0 ∨ vkCad3dClassifyCsgQ solB ptM = 0) :
    ¬ (L1PreOk solA solB base sm zs bIdx sf cCap sCap ∧
      (vkCad3dLiftOneStack solA solB sm zs bIdx sf).isSome) := fun h => by
  have hNone : vkCad3dLiftOneCell solA solB sm zs.roots bIdx sf k = none := by
    unfold vkCad3dLiftOneCell
    simp only [hkNe0, hkNotEnd, hkEv, ↓reduceIte, l1_getD_eq hRi0, l1_getD_eq hRi1]
    simp only [hZ, ↓reduceIte]
  have hAllN := l1_aux_none_of_step solA solB sm zs.roots bIdx sf k (2 * zs.roots.length + 1)
    hkLt hNone
  unfold vkCad3dLiftOneStack at h; rw [hAllN] at h; exact absurd h.2 (by decide)

private theorem l1_int_shr_addrs {rPtr k : BitVec 64} {nr : Nat}
    (hkNe0 : k.toNat ≠ 0) (hkEv : k.toNat % 2 ≠ 1) (hkLt : k.toNat < 2 * nr + 1)
    (hkNotEnd : k.toNat + 1 ≠ 2 * nr + 1) (hNrMax : nr ≤ vkCad3dMaxZRoots) :
    k.toNat / 2 - 1 < nr ∧ k.toNat / 2 < nr ∧
    rPtr + ((k >>> (1 : Nat)) - 1#64) * 16#64 = rPtr + BitVec.ofNat 64 (16 * (k.toNat / 2 - 1)) ∧
    rPtr + (((k >>> (1 : Nat)) - 1#64) + 1#64) * 16#64 =
      rPtr + BitVec.ofNat 64 (16 * (k.toNat / 2)) := by
  unfold vkCad3dMaxZRoots at hNrMax
  have hShr : (k >>> (1 : Nat)).toNat = k.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hRiN : ((k >>> (1 : Nat)) - 1#64).toNat = k.toNat / 2 - 1 := by
    have h1N : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hShr, h1N]; omega)), hShr, h1N]
  have hRiP1 : (((k >>> (1 : Nat)) - 1#64) + 1#64).toNat = k.toNat / 2 := by
    have hM : k.toNat / 2 - 1 + 1 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, hRiN, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hM]
    omega
  exact ⟨by omega, by omega, by rw [vkCad3d_bv64_mul_off, hRiN],
    by rw [vkCad3d_bv64_mul_off, hRiP1]⟩

private abbrev L1CellOk (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (zs : VkCad3dZStackInModel) (bIdx sf sCap : Nat) (k : BitVec 64)
    (LM : List AtotalCadCell3Model → Mem 64 → Prop) (cs : List AtotalCadCell3Model)
    (zloB zhiB sidB saB sbB inaB inbB : BitVec 64) (flB : BitVec 32) (ml' : Mem 64) : Prop :=
  ∃ c : AtotalCadCell3Model,
    vkCad3dLiftOneCell solA solB sm zs.roots bIdx sf k.toNat = some c ∧ VkCad3dCell3InRange c ∧
    zloB = BitVec.ofInt 64 c.zLo ∧ zhiB = BitVec.ofInt 64 c.zHi ∧
    sidB = BitVec.ofNat 64 c.surfId ∧ saB = BitVec.ofInt 64 c.sigmaA ∧
    sbB = BitVec.ofInt 64 c.sigmaB ∧ inaB = BitVec.ofNat 64 c.inA ∧
    inbB = BitVec.ofNat 64 c.inB ∧ flB = c.flags ∧
    c.cellId = sf + k.toNat ∧ c.baseId = bIdx ∧ c.stackPos = k.toNat ∧
    c.isSection = k.toNat % 2 ∧ c.keep3d = 0 ∧ c.inClosure = 0 ∧
    (k.toNat + 1 > 1 → zs.roots.length > 0 →
      VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
      solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap) ∧ LM cs ml'

private theorem l1_case_k0_ok {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap : Nat} {k : BitVec 64} {LM : List AtotalCadCell3Model → Mem 64 → Prop}
    {cs : List AtotalCadCell3Model} {ml : Mem 64}
    (hk0 : k.toNat = 0) (hNbMax : base.length ≤ vkCad3dMaxBase) (hbLt : bIdx < base.length)
    (hCcMax : cCap ≤ vkCad3dMaxCells) (hSlFit : sf + (2 * zs.roots.length + 1) ≤ cCap)
    (hZsVal : VkCad3dZStackValid zs) (hmL : LM cs ml) :
    L1CellOk solA solB sm zs bIdx sf sCap k LM cs (BitVec.ofInt 64 (-vkCad3dZInf))
      (BitVec.ofInt 64 (if zs.roots.length > 0 then (zs.roots.getD 0 default).zVal
        else vkCad3dZInf)) 0#64 1#64 1#64 0#64 0#64 atotalFlagUnbounded ml := by
  let c0 : AtotalCadCell3Model :=
    { cellId := sf + k.toNat, baseId := bIdx, stackPos := k.toNat, isSection := 0,
      sigmaA := 1, sigmaB := 1, inA := 0, inB := 0, zLo := -vkCad3dZInf,
      zHi := if zs.roots.length > 0 then (zs.roots.getD 0 default).zVal else vkCad3dZInf,
      surfId := 0, keep3d := 0, inClosure := 0, flags := atotalFlagUnbounded }
  refine ⟨c0, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [c0]; rw [hk0], rfl, rfl, fun h _ => by omega, hmL⟩
  · unfold vkCad3dLiftOneCell; dsimp only [c0]; simp only [hk0, ↓reduceIte]
  · unfold VkCad3dCell3InRange; dsimp only [c0]
    refine ⟨by unfold vkCad3dMaxCells at hCcMax; omega,
      by unfold vkCad3dMaxBase at hNbMax; omega, by omega, by decide,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide,
      ⟨by decide, by decide⟩, ?_, by decide, by decide, by decide⟩
    by_cases h0 : zs.roots.length > 0
    · simp only [h0, ↓reduceIte, l1_getD_eq h0]; have := (hZsVal.2 0 h0).1
      unfold vkCad3dInZRoot vkCad3dZRootBound vkCad3dInI64 at *; omega
    · simp only [h0, ↓reduceIte]; exact ⟨by decide, by decide⟩

private theorem l1_case_kend_ok {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap : Nat} {k : BitVec 64} {LM : List AtotalCadCell3Model → Mem 64 → Prop}
    {cs : List AtotalCadCell3Model} {ml : Mem 64}
    (hkNe0 : k.toNat ≠ 0) (hkEnd : k.toNat + 1 = 2 * zs.roots.length + 1)
    (hLast : zs.roots.length - 1 < zs.roots.length)
    (hzL : vkCad3dInI64 (zs.roots[zs.roots.length - 1]'hLast).zVal)
    (hNbMax : base.length ≤ vkCad3dMaxBase) (hbLt : bIdx < base.length)
    (hCcMax : cCap ≤ vkCad3dMaxCells) (hSlFit : sf + (2 * zs.roots.length + 1) ≤ cCap)
    (hSolK : k.toNat > 1 → VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
      solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap) (hmL : LM cs ml) :
    L1CellOk solA solB sm zs bIdx sf sCap k LM cs
      (BitVec.ofInt 64 (zs.roots[zs.roots.length - 1]'hLast).zVal)
      (BitVec.ofInt 64 vkCad3dZInf) 0#64 1#64 1#64 0#64 0#64 atotalFlagUnbounded ml := by
  let cE : AtotalCadCell3Model :=
    { cellId := sf + k.toNat, baseId := bIdx, stackPos := k.toNat, isSection := 0,
      sigmaA := 1, sigmaB := 1, inA := 0, inB := 0,
      zLo := (zs.roots[zs.roots.length - 1]'hLast).zVal, zHi := vkCad3dZInf,
      surfId := 0, keep3d := 0, inClosure := 0, flags := atotalFlagUnbounded }
  refine ⟨cE, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [cE]; omega, rfl, rfl, fun _ _ => hSolK (by omega), hmL⟩
  · unfold vkCad3dLiftOneCell; dsimp only [cE]; have hKe : k.toNat % 2 = 0 := by omega
    simp only [hkNe0, hkEnd, hKe, ↓reduceIte, l1_getD_eq hLast]
  · unfold VkCad3dCell3InRange; dsimp only [cE]
    unfold vkCad3dMaxCells at hCcMax; unfold vkCad3dMaxBase at hNbMax
    exact ⟨by omega, by omega, by omega, by decide,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide,
      hzL, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩

private theorem l1_sec_cell_ok {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap : Nat} {k : BitVec 64} {LM : List AtotalCadCell3Model → Mem 64 → Prop}
    {cs : List AtotalCadCell3Model} {mB : Mem 64}
    (hkNe0 : k.toNat ≠ 0) (hkNotEnd : k.toNat + 1 ≠ 2 * zs.roots.length + 1)
    (hkOdd : k.toNat % 2 = 1) (hRiLt : k.toNat / 2 < zs.roots.length)
    (hzvR : vkCad3dInI64 (zs.roots[k.toNat / 2]'hRiLt).zVal)
    (hsid32 : (zs.roots[k.toNat / 2]'hRiLt).surfId < 2 ^ 32)
    (hNbMax : base.length ≤ vkCad3dMaxBase) (hbLt : bIdx < base.length)
    (hCcMax : cCap ≤ vkCad3dMaxCells) (hSlFit : sf + (2 * zs.roots.length + 1) ≤ cCap)
    (hSolOk : VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
      solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap) (hLmB : LM cs mB) :
    let rt := zs.roots[k.toNat / 2]'hRiLt
    let ptM : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := 2 * rt.zVal, q := 2 }
    let saV := vkCad3dClassifyCsgQ solA ptM
    let sbV := vkCad3dClassifyCsgQ solB ptM
    L1CellOk solA solB sm zs bIdx sf sCap k LM cs (BitVec.ofInt 64 rt.zVal)
      (BitVec.ofInt 64 rt.zVal) (BitVec.ofNat 64 rt.surfId) (BitVec.ofInt 64 saV)
      (BitVec.ofInt 64 sbV) (BitVec.ofNat 64 (if saV ≤ 0 then 1 else 0))
      (BitVec.ofNat 64 (if sbV ≤ 0 then 1 else 0)) atotalFlagActive mB := by
  let rt := zs.roots[k.toNat / 2]'hRiLt
  let ptM : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := 2 * rt.zVal, q := 2 }
  let saV := vkCad3dClassifyCsgQ solA ptM; let sbV := vkCad3dClassifyCsgQ solB ptM
  have hSaR := l1_csg_sign_range solA ptM; have hSbR := l1_csg_sign_range solB ptM
  let cSec : AtotalCadCell3Model :=
    { cellId := sf + k.toNat, baseId := bIdx, stackPos := k.toNat, isSection := 1,
      sigmaA := saV, sigmaB := sbV, inA := if saV ≤ 0 then 1 else 0,
      inB := if sbV ≤ 0 then 1 else 0, zLo := rt.zVal, zHi := rt.zVal, surfId := rt.surfId,
      keep3d := 0, inClosure := 0, flags := atotalFlagActive }
  refine ⟨cSec, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hkOdd.symm,
    rfl, rfl, fun _ _ => hSolOk, hLmB⟩
  · unfold vkCad3dLiftOneCell; dsimp only [cSec]
    simp only [hkNe0, hkNotEnd, hkOdd, ↓reduceIte, l1_getD_eq hRiLt]; rfl
  · unfold VkCad3dCell3InRange; dsimp only [cSec]
    unfold vkCad3dMaxCells at hCcMax; unfold vkCad3dMaxBase at hNbMax
    refine ⟨by omega, by omega, by omega, by decide,
      by unfold vkCad3dInI32; omega, by unfold vkCad3dInI32; omega,
      by split <;> decide, by split <;> decide, hzvR, hzvR, hsid32, by decide, by decide⟩

private theorem l1_int_cell_ok {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf cCap sCap : Nat} {k : BitVec 64} {LM : List AtotalCadCell3Model → Mem 64 → Prop}
    {cs : List AtotalCadCell3Model} {mB : Mem 64}
    (hkNe0 : k.toNat ≠ 0) (hkNotEnd : k.toNat + 1 ≠ 2 * zs.roots.length + 1)
    (hkEv : k.toNat % 2 ≠ 1) (hRi0 : k.toNat / 2 - 1 < zs.roots.length)
    (hRi1 : k.toNat / 2 < zs.roots.length)
    (hz0R : vkCad3dInI64 (zs.roots[k.toNat / 2 - 1]'hRi0).zVal)
    (hz1R : vkCad3dInI64 (zs.roots[k.toNat / 2]'hRi1).zVal)
    (hNbMax : base.length ≤ vkCad3dMaxBase) (hbLt : bIdx < base.length)
    (hCcMax : cCap ≤ vkCad3dMaxCells) (hSlFit : sf + (2 * zs.roots.length + 1) ≤ cCap)
    (hSolOk : VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
      solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap)
    (hNotZ : let ptM : VkCad3dRatPt3Model :=
        { xQ := sm.sxQ, yQ := sm.syQ,
          zQ := (zs.roots[k.toNat / 2 - 1]'hRi0).zVal + (zs.roots[k.toNat / 2]'hRi1).zVal, q := 2 }
      ¬ (vkCad3dClassifyCsgQ solA ptM = 0 ∨ vkCad3dClassifyCsgQ solB ptM = 0))
    (hLmB : LM cs mB) :
    let r0 := zs.roots[k.toNat / 2 - 1]'hRi0; let r1 := zs.roots[k.toNat / 2]'hRi1
    let ptM : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := r0.zVal + r1.zVal, q := 2 }
    let saV := vkCad3dClassifyCsgQ solA ptM; let sbV := vkCad3dClassifyCsgQ solB ptM
    L1CellOk solA solB sm zs bIdx sf sCap k LM cs (BitVec.ofInt 64 r0.zVal)
      (BitVec.ofInt 64 r1.zVal) 0#64 (BitVec.ofInt 64 saV) (BitVec.ofInt 64 sbV)
      (BitVec.ofNat 64 (if saV < 0 then 1 else 0)) (BitVec.ofNat 64 (if sbV < 0 then 1 else 0))
      atotalFlagActive mB := by
  let r0 := zs.roots[k.toNat / 2 - 1]'hRi0; let r1 := zs.roots[k.toNat / 2]'hRi1
  let ptM : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := r0.zVal + r1.zVal, q := 2 }
  let saV := vkCad3dClassifyCsgQ solA ptM; let sbV := vkCad3dClassifyCsgQ solB ptM
  have hSaR := l1_csg_sign_range solA ptM; have hSbR := l1_csg_sign_range solB ptM
  let cInt : AtotalCadCell3Model :=
    { cellId := sf + k.toNat, baseId := bIdx, stackPos := k.toNat, isSection := 0,
      sigmaA := saV, sigmaB := sbV, inA := if saV < 0 then 1 else 0,
      inB := if sbV < 0 then 1 else 0, zLo := r0.zVal, zHi := r1.zVal, surfId := 0,
      keep3d := 0, inClosure := 0, flags := atotalFlagActive }
  refine ⟨cInt, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [cInt]; omega, rfl, rfl, fun _ _ => hSolOk, hLmB⟩
  · unfold vkCad3dLiftOneCell; dsimp only [cInt]; have hKe : k.toNat % 2 = 0 := by omega
    simp only [hkNe0, hkNotEnd, hKe, ↓reduceIte, l1_getD_eq hRi0, l1_getD_eq hRi1]
    change (if saV = 0 ∨ sbV = 0 then none else _) = _
    dsimp only [saV, sbV, ptM, r0, r1]; simp only [hNotZ, ↓reduceIte]
  · unfold VkCad3dCell3InRange; dsimp only [cInt]
    unfold vkCad3dMaxCells at hCcMax; unfold vkCad3dMaxBase at hNbMax
    refine ⟨by omega, by omega, by omega, by decide,
      by unfold vkCad3dInI32; omega, by unfold vkCad3dInI32; omega,
      by split <;> decide, by split <;> decide, hz0R, hz1R, by decide, by decide, by decide⟩

/-! ## 2. Function `11`: `vkCad3d_lift_one_stack_wp` -/

/-- 11. `brep_vkcad3d_lift_one_stack`: exact cylindrical stack lifting & CSG classification. -/
public theorem vkCad3d_lift_one_stack_wp (Γ : Env)
    (hCls : Γ.Has "brep_vkcad3d_classify_csg_q" vkCad3dClassifyCsgQSpec) :
    ∀ xs m Q X, vkCad3dLiftOneStackSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_lift_one_stack.body xs m Q X := by
  dsimp [brep_vkcad3d_lift_one_stack, vkCad3dLiftOneStackSpec]
  rintro ⟨ctxPtr, bIdxBv, sfBv, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ |
     ⟨hCtxNe, aPtr, bPtr, basePtr, sampPtr, zPtr, c3Ptr, scrPtr, ptPtr, sgnPtr,
      solA, solB, base, samps, zStacks, cCap, sCap, lastLen, pad, R,
      hANe, hBNe, hBaNe, hSmNe, hZNe, hC3Ne, hScrNe, hPtNe, hSgNe, hSg8Ne,
      hSmLen, hZLen, hCap57, hSfLe, hMem, hRo, hQ⟩)
  · unfold Func.wp brep_vkcad3d_lift_one_stack_body; c0_hfast_nogrp
    · exact hQ0
    · exact absurd rfl hc
  · dsimp only at hCtxNe hSfLe hMem hRo hQ
    let bIdx := bIdxBv.toNat; let sm := samps.getD bIdx default
    let zs := zStacks.getD bIdx default; let sl := 2 * zs.roots.length + 1
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dLiftCtxHdrAt ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
          base.length cCap sCap lastLen pad ⋆ VkCad3dBaseCell2DArrayAt basePtr base ⋆
        VkCad3dCell3Slots (c3Ptr + BitVec.ofNat 64 (64 * sfBv.toNat)) (cCap - sfBv.toNat) ⋆
        VkCad3dWord64Slots scrPtr sCap ⋆ VkCad3dRatPt3Slot ptPtr ⋆
        VkCad3dWord64Slots sgnPtr 2) ⋆ R) m)
    let BM := L1BaseMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sfBv.toNat cCap sCap lastLen pad mR
    let LM := L1LoopMem ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr ptPtr sgnPtr
      base sm sfBv.toNat cCap sCap lastLen pad mR
    have hMemEq : BM m := by fperm (sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩)
    have hRoR := hRo mR emp (by fperm hRm); have hMfr := (fperm% hMemEq : (Eq mR ⋆ _) m)
    have hFail := l1_fail_of_hold hRm hHold
    obtain ⟨hNb64, hCc64, hSc64, laP, lbP, lbaP, lsmP, lNb, lzP, lc3P, lCc, lscP, lSc, lptP,
      lsgP⟩ := l1_ctx_loads (fperm% hMemEq :
      (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) m)
    have hNbN := vkCad3d_bv64_ofNat_toNat hNb64; have hCcN := vkCad3d_bv64_ofNat_toNat hCc64
    have hScN := vkCad3d_bv64_ofNat_toNat hSc64; have h0N : (0 : BitVec 64).toNat = 0 := rfl
    have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
    have h16k : (16384 : BitVec 64).toNat = 16384 := rfl
    unfold Func.wp brep_vkcad3d_lift_one_stack_body; c0_hfast_nogrp
    · exact absurd hc hCtxNe
    l1_l64ne laP hANe; l1_l64ne lbP hBNe; l1_l64ne lbaP hBaNe
    l1_l64ne lsmP hSmNe; l1_l64ne lzP hZNe; l1_l64ne lc3P hC3Ne
    l1_l64ne lscP hScrNe; l1_l64ne lptP hPtNe; l1_l64ne lsgP hSgNe
    l1_l64 lNb; l1_l64 lCc
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => by
        have := congrArg BitVec.toNat hc; rw [hNbN, h0N] at this; have := h.1.1; omega) hMemEq
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => by
        have := h.1.2.1; unfold vkCad3dMaxBase at this; omega) hMemEq
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => by have := h.1.2.2.1; omega) hMemEq
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => by
        have := h.1.2.2.2.1; unfold vkCad3dMaxCells at this; omega) hMemEq
    rename_i _ _ _ _ _ _ _ _ _ _ hNbNe0 _ _
    have hNbPos : 1 ≤ base.length := Nat.pos_of_ne_zero fun h0 => hNbNe0 (by rw [h0]; rfl)
    have hNbMax : base.length ≤ vkCad3dMaxBase := by unfold vkCad3dMaxBase; omega
    have hbLt : bIdx < base.length := by omega
    have hCcMax : cCap ≤ vkCad3dMaxCells := by unfold vkCad3dMaxCells; omega
    have hSmEq : sm = samps[bIdx]'(by omega) := l1_getD_eq (by omega)
    have hZsEq : zs = zStacks[bIdx]'(by omega) := l1_getD_eq (by omega)
    obtain ⟨hsxR, hsyR, hsq64, _, _, _, lsx, lsy, lsq, _, _, _⟩ := hRoR.2.2.1 bIdx (by omega)
    rw [← hSmEq] at hsxR hsyR hsq64 lsx lsy lsq
    rw [← vkCad3d_bv64_mul_off sampPtr bIdxBv 48] at lsx lsy lsq
    obtain ⟨rPtr, hnr59, hrNe, lrP, lnr, hrAt⟩ := hRoR.2.2.2 bIdx (by omega)
    rw [← hZsEq] at hnr59 hrNe lnr hrAt; rw [← vkCad3d_bv64_mul_off zPtr bIdxBv 16] at lrP lnr
    have hnrN := vkCad3d_bv64_ofNat_toNat (by omega : zs.roots.length < 2 ^ 64)
    l1_l64 lsmP; l1_l64 (loadVal_frame hMfr lsq)
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => hc (by rw [h.1.2.2.2.2.1]; rfl)) hMemEq
    l1_l64 (loadVal_frame hMfr lsx)
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => vkCad3d_bv64_shift_fail hsxR (B := 32768)
        (by decide) hc ⟨h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1⟩) hMemEq
    l1_l64 (loadVal_frame hMfr lsy)
    · exact hFail.val 3#64 m (Or.inl rfl) (fun h => vkCad3d_bv64_shift_fail hsyR (B := 32768)
        (by decide) hc ⟨h.1.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.1⟩) hMemEq
    rename_i hqEq2 hsxO
    have hSmQ : sm.q = 2 := by
      have := congrArg BitVec.toNat hqEq2; rw [vkCad3d_bv64_ofNat_toNat hsq64] at this; exact this
    have hSmX := vkCad3d_bv64_shift_ok hsxR (B := 32768) (by decide) hsxO
    have hSmY := vkCad3d_bv64_shift_ok hsyR (B := 32768) (by decide) hc
    l1_l64 lzP; apply vkCad3d_wp_load64 (loadVal_frame hMfr lnr); l1_l64 (loadVal_frame hMfr lrP)
    · have h256 : (256 : BitVec 64).toNat = 256 := rfl
      exact hFail.val 3#64 m (Or.inl rfl) (fun h => by
        have := h.1.2.2.2.2.2.2.2.2.2.1.1; unfold vkCad3dMaxZRoots at this
        dsimp only [zs, bIdx] at hc hnrN hnr59 ⊢; omega) hMemEq
    have h256 : (256 : BitVec 64).toNat = 256 := rfl
    have hNrMax : zs.roots.length ≤ vkCad3dMaxZRoots := by unfold vkCad3dMaxZRoots; omega
    apply wp_join_group (ts := []) (P := fun () ml => m = ml)
    · rintro _Jnr ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      floop_inv
        (inv := fun (i, ()) ml => ml = m ∧ i.toNat ≤ zs.roots.length ∧
          ∀ (t : Nat) (ht : t < i.toNat) (htL : t < zs.roots.length),
            vkCad3dInZRoot (zs.roots[t]'htL).zVal ∧ (zs.roots[t]'htL).surfId < 2 ^ 32 ∧
            ∀ hp : 0 < t, (zs.roots[t - 1]'(by omega)).zVal < (zs.roots[t]'htL).zVal)
        (μ := fun (i, ()) => zs.roots.length - i.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ ht => by simp at ht⟩
      · rename_i ih1 hiLe hRprev; c0_hfast_nogrp
        · have hiLt : i.toNat < zs.roots.length := by omega
          have hi1 := vkCad3d_bv64_add1_toNat (x := i)
            (by unfold vkCad3dMaxZRoots at hNrMax; omega)
          obtain ⟨hzvR, hsid64, lzv, lsid⟩ := hrAt i.toNat hiLt
          rw [← vkCad3d_bv64_mul_off rPtr i 16] at lzv lsid
          have hsidN := vkCad3d_bv64_ofNat_toNat hsid64
          l1_l64 (loadVal_frame hMfr lzv)
          · exact hFail.val 3#64 m (Or.inl rfl) (fun h => vkCad3d_bv64_shift_fail hzvR (B := 16383)
              (by decide) hc (h.1.2.2.2.2.2.2.2.2.2.1.2 i.toNat hiLt).1) hMemEq
          l1_l64 (loadVal_frame hMfr lsid)
          · have h232 : (4294967296 : BitVec 64).toNat = 2 ^ 32 := rfl
            exact hFail.val 3#64 m (Or.inl rfl) (fun h => by
              have := (h.1.2.2.2.2.2.2.2.2.2.1.2 i.toNat hiLt).2.1
              dsimp only [zs, bIdx] at hc hsidN hsid64 ⊢; omega) hMemEq
          rename_i hzvO
          have h232 : (4294967296 : BitVec 64).toNat = 2 ^ 32 := rfl
          have hzvB := vkCad3d_bv64_shift_ok hzvR (B := 16383) (by decide) hzvO
          have hsid32 : (zs.roots[i.toNat]'hiLt).surfId < 2 ^ 32 := by omega
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
            ∀ hp : 0 < i.toNat,
              (zs.roots[i.toNat - 1]'(by omega)).zVal < (zs.roots[i.toNat]'hiLt).zVal)
          · rintro _Jzi ⟨⟩ _ ⟨rfl, hZInc⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply ih1 _ _ (by dsimp only; omega); dsimp only
            refine ⟨rfl, by omega, fun t ht htL => ?_⟩
            by_cases hti : t = i.toNat; subst hti; exact ⟨hzvB, hsid32, hZInc⟩
            exact hRprev t (by omega) htL
          · intro _Jzi hJzi; c0_hfast_nogrp
            · have hiPos : 0 < i.toNat := by omega
              have himN : (i - 1#64).toNat = i.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ i.toNat; omega))]; rfl
              obtain ⟨hpzvR, _, lpzv, _⟩ := hrAt (i.toNat - 1) (by omega)
              rw [← show rPtr + (i - 1#64) * 16#64 = rPtr + BitVec.ofNat 64 (16 * (i.toNat - 1)) by
                rw [vkCad3d_bv64_mul_off, himN]] at lpzv
              l1_l64 (loadVal_frame hMfr lpzv)
              · have hGe := (vkCad3d_bv64_sle_iff hzvR hpzvR).mp hc
                exact hFail.val 3#64 m (Or.inl rfl) (fun h => by
                  have := (h.1.2.2.2.2.2.2.2.2.2.1.2 i.toNat hiLt).2.2 hiPos
                  dsimp only [zs, bIdx] at hGe ⊢; omega) hMemEq
              · apply hJzi; refine ⟨rfl, fun _ => ?_⟩
                have := mt (vkCad3d_bv64_sle_iff hzvR hpzvR).mpr (by rw [hc]; decide); omega
            · exact hJzi _ _ ⟨rfl, fun hp => by omega⟩
        · omega
        · rename_i hIdone _; obtain ⟨h2nr, hSubC, _, _⟩ := l1_sl_bvs hNrMax hSfLe hCc64
          rw [show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
            h2nr, hSubC] at hc
          exact hFail.val 5#64 m (Or.inr (Or.inl rfl)) (fun h => by
            have := h.1.2.2.2.2.2.2.2.2.2.2.1; dsimp only [sl, zs, bIdx] at hc ⊢; omega) hMemEq
        · rename_i hIdone _
          have hZsVal : VkCad3dZStackValid zs := ⟨hNrMax, fun t ht => hRprev t (by omega) ht⟩
          obtain ⟨h2nr, hSubC, hSlBv, hSlMod⟩ := l1_sl_bvs hNrMax hSfLe hCc64
          rw [show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
            h2nr, hSubC] at hc
          have hSlFit : sfBv.toNat + sl ≤ cCap := by omega
          l1_l64 lc3P; l1_l64 lptP
          apply vkCad3d_wp_load64 lsgP; apply vkCad3d_wp_load64 (loadVal_frame hMfr lsx)
          obtain ⟨sp0, sp1, sp2, ⟨_, hP0⟩, hmPt⟩ := l1_pt_init_store (BitVec.ofInt 64 sm.sxQ)
            (BitVec.ofInt 64 sm.syQ) (2 : BitVec 64)
            (fperm% hMemEq : (VkCad3dRatPt3Slot ptPtr ⋆ _) m)
          l1_s64 sp0; l1_l64 (loadVal_frame (fperm% hP0 : (Eq mR ⋆ _) _) lsy)
          l1_s64 sp1; apply vkCad3d_wp_store64_arg sp2; c0_hfast_nogrp
          clear hMem hRo hCtxNe hBaNe hSmNe hZNe hC3Ne
          floop_inv
            (inv := fun (k, ()) ml => k.toNat ≤ sl ∧ ∃ cs : List AtotalCadCell3Model,
              vkCad3dLiftOneStackAux solA solB sm zs.roots bIdx sfBv.toNat 0 k.toNat = some cs ∧
              cs.length = k.toNat ∧
              (k.toNat > 1 → VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
                solA.nodes.length ≤ sCap ∧ solB.nodes.length ≤ sCap) ∧ LM cs ml)
            (μ := fun (k, ()) => sl - k.toNat)
          · fjump; refine ⟨Nat.zero_le _, [], rfl, rfl, fun h => by simp at h, ?_⟩
            dsimp only [LM, L1LoopMem, Arg.val]
            rw [VkCad3dCell3ArrayAt, List.length_nil, Nat.add_zero,
              show (2#64 : BitVec 64) = (2 : BitVec 64) from rfl]; fperm hmPt
          · rename_i ml ih2 hkLe cs hAuxK hCsLen hSolK hmL; c0_hfast_nogrp
            · have hkLt : k.toNat < sl := by rw [hSlMod] at hc; omega
              have hk1 := vkCad3d_bv64_add1_toNat (x := k)
                (by unfold vkCad3dMaxZRoots at hNrMax; omega)
              have hFrL := (fperm% hmL : (Eq mR ⋆ _) ml)
              let CellOk := L1CellOk solA solB sm zs bIdx sfBv.toNat sCap k LM cs
              apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i32])
                (P := fun (zloB, zhiB, sidB, saB, sbB, inaB, inbB, flB, ()) ml' =>
                  CellOk zloB zhiB sidB saB sbB inaB inbB flB ml')
              · rintro _Jc ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ ml' hCO; dsimp only [Blocks.get_here]
                rcases hCO with ⟨c, hCellEq, hCRg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  hCid, hBid, hSp, hSec, hKp, hCl, hSolNext, hmL'⟩
                have hWC := l1_cell3_write_at (c3Ptr := c3Ptr) (sfBv := sfBv) (kBv := k)
                  (acc := cs) (cCap := cCap) c hCsLen.symm (by omega) hSfLe hCRg
                  (fperm% hmL' : (VkCad3dCell3ArrayAt _ cs ⋆ VkCad3dCell3Slots _ _ ⋆ _) ml')
                obtain ⟨hTrCid, hTrBid, hTrSp, hTrSec, hTrSa, hTrSb, hTrIna, hTrInb, hTrSid⟩ :=
                  l1_cell_tr_fields hCcMax (by omega) hCRg hCid hBid hSp hSec
                rw [hKp, hCl] at hWC; c0_hfast_nogrp
                rw [hTrCid]; l1_s32 hWC.1; rw [hTrBid]; l1_s32 hWC.2.1
                rw [hTrSp]; l1_s32 hWC.2.2.1; rw [show (1 : BitVec 64) = 1#64 from rfl, hTrSec]
                l1_s32 hWC.2.2.2.1; rw [hTrSa]; l1_s32 hWC.2.2.2.2.1
                rw [hTrSb]; l1_s32 hWC.2.2.2.2.2.1; rw [hTrIna]; l1_s32 hWC.2.2.2.2.2.2.1
                rw [hTrInb]; l1_s32 hWC.2.2.2.2.2.2.2.1; l1_s64 hWC.2.2.2.2.2.2.2.2.1
                l1_s64 hWC.2.2.2.2.2.2.2.2.2.1; rw [hTrSid]; l1_s32 hWC.2.2.2.2.2.2.2.2.2.2.1
                apply vkCad3d_wp_store32_arg hWC.2.2.2.2.2.2.2.2.2.2.2.1
                dsimp only [Arg.val]; c0_hfast_nogrp
                apply vkCad3d_wp_store32_arg hWC.2.2.2.2.2.2.2.2.2.2.2.2.1
                dsimp only [Arg.val]; c0_hfast_nogrp
                l1_s32 hWC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hk1' : (k + 1#64).toNat = k.toNat + 1 := hk1
                apply ih2 _ _ (by dsimp only; rw [hk1']; omega); dsimp only; rw [hk1']
                refine ⟨by omega, cs ++ [c], l1_aux_snoc _ _ _ _ _ _ _ hAuxK hCellEq,
                  by simp [hCsLen], fun hgt => hSolNext (by omega) (by omega), ?_⟩
                dsimp only [LM, L1LoopMem]; have hOut := hWC.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                rw [List.length_append, List.length_singleton]; fperm hOut
              · intro _Jc hJc; c0_hfast_nogrp
                · have hk0 : k.toNat = 0 := by rw [hc]; rfl
                  apply wp_join_group (ts := [i64]) (P := fun (zh, ()) ml' => ml = ml' ∧
                    zh = BitVec.ofInt 64 (if zs.roots.length > 0 then
                      (zs.roots.getD 0 default).zVal else vkCad3dZInf))
                  · rintro _J0 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    exact hJc _ _ (l1_case_k0_ok hk0 hNbMax hbLt hCcMax hSlFit hZsVal hmL)
                  · intro _J0 hJ0; c0_hfast_nogrp
                    · have hNrPos : 0 < zs.roots.length := by omega
                      obtain ⟨_, _, lz0, _⟩ := hrAt 0 hNrPos
                      rw [← show rPtr + (0 : BitVec 64) * 16 =
                        rPtr + BitVec.ofNat 64 (16 * 0) from rfl] at lz0
                      l1_l64 (loadVal_frame hFrL lz0); apply hJ0
                      exact ⟨rfl, by simp only [hNrPos, ↓reduceIte, l1_getD_eq hNrPos]⟩
                    · have hN0 : ¬ zs.roots.length > 0 := by omega
                      exact hJ0 _ _ ⟨rfl, by simp only [hN0, ↓reduceIte]; rfl⟩
                · have hkNe0 : k.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by omega))
                  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i32])
                    (P := fun (zloB, zhiB, sidB, saB, sbB, inaB, inbB, flB, ()) ml' =>
                      CellOk zloB zhiB sidB saB sbB inaB inbB flB ml')
                  · rintro _Jc1 ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]
                    c0_hfast_nogrp; exact hJc _ _ hP
                  · intro _Jc1 hJc1; c0_hfast_nogrp
                    · have hkEnd : k.toNat + 1 = sl := by
                        have := congrArg BitVec.toNat hc
                        rw [hk1, show (2 : BitVec 64) * BitVec.ofNat 64 zs.roots.length + 1 =
                          2#64 * BitVec.ofNat 64 zs.roots.length + 1#64 from rfl, hSlBv] at this
                        exact this
                      have hNrPos : 0 < zs.roots.length := by omega
                      have hLast : zs.roots.length - 1 < zs.roots.length := by omega
                      have hSub : (BitVec.ofNat 64 zs.roots.length - 1#64).toNat =
                          zs.roots.length - 1 := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                          (by rw [hnrN]; exact hNrPos)), hnrN]; rfl
                      obtain ⟨hzL, _, lzL, _⟩ := hrAt (zs.roots.length - 1) hLast
                      rw [← show rPtr + (BitVec.ofNat 64 zs.roots.length - 1#64) * 16#64 =
                        rPtr + BitVec.ofNat 64 (16 * (zs.roots.length - 1)) by
                          rw [vkCad3d_bv64_mul_off, hSub]] at lzL
                      l1_l64 (loadVal_frame hFrL lzL)
                      exact hJc1 _ _ (l1_case_kend_ok hkNe0 hkEnd hLast hzL hNbMax hbLt hCcMax
                        hSlFit hSolK hmL)
                    · have hkNotEnd : k.toNat + 1 ≠ sl := fun hE => hc (BitVec.eq_of_toNat_eq (by
                        rw [hk1, show (2 : BitVec 64) * BitVec.ofNat 64 zs.roots.length + 1 =
                          2#64 * BitVec.ofNat 64 zs.roots.length + 1#64 from rfl, hSlBv]; exact hE))
                      have hNrPos : 0 < zs.roots.length := by omega
                      have hSg0E : sgnPtr + (0 : BitVec 64) * 8 = sgnPtr := by simp
                      have hSg1E : sgnPtr + (1 : BitVec 64) * 8 = sgnPtr + 8#64 := by simp
                      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i32])
                        (P := fun (zloB, zhiB, sidB, saB, sbB, inaB, inbB, flB, ()) ml' =>
                          CellOk zloB zhiB sidB saB sbB inaB inbB flB ml')
                      · rintro _Jc2 ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]
                        c0_hfast_nogrp; exact hJc1 _ _ hP
                      · intro _Jc2 hJc2; c0_hfast_nogrp
                        · rw [show (1 : BitVec 64) = 1#64 from rfl, l1_bv64_and1_eq] at hc
                          have hkOdd : k.toNat % 2 = 1 := by
                            have := congrArg BitVec.toNat hc
                            rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this
                          have hRiLt : k.toNat / 2 < zs.roots.length := by omega
                          have hShr : (k >>> (1 : Nat)).toNat = k.toNat / 2 := by
                            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                          obtain ⟨hzvR, hsid64, lzv, lsid⟩ := hrAt (k.toNat / 2) hRiLt
                          rw [← show rPtr + (k >>> (1 : Nat)) * 16#64 =
                            rPtr + BitVec.ofNat 64 (16 * (k.toNat / 2)) by
                              rw [vkCad3d_bv64_mul_off, hShr]] at lzv lsid
                          let rt := zs.roots[k.toNat / 2]'hRiLt
                          have hRtV := hZsVal.2 (k.toNat / 2) hRiLt
                          obtain ⟨hz2I, hPtVal⟩ := l1_pt_val_z2 hSmX hSmY hRtV.1
                          l1_l64 (loadVal_frame hFrL lzv); l1_l64 (loadVal_frame hFrL lsid)
                          obtain ⟨stZ, hmZ⟩ := vkCad3d_word64Slots_one_store
                            (BitVec.ofInt 64 (2 * rt.zVal))
                            (fperm% hmL : (VkCad3dWord64Slots (ptPtr + 16#64) 1 ⋆ _) ml)
                          rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
                            vkCad3d_bv64_ofInt_mul]; apply vkCad3d_wp_store64 stZ
                          have hCtxZ := l1_ctx_loads (fperm% hmZ :
                            (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) _)
                          l1_l64 hCtxZ.2.2.2.1; l1_l64 hCtxZ.2.2.2.2.2.2.2.2.2.2.2.1
                          l1_l64 hCtxZ.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [l1_word2_split sgnPtr] at hmZ
                          apply wp_call_of_spec; apply hCls
                          dsimp only [vals, Arg.val, vkCad3dClassifyCsgQSpec]
                          let ptM : VkCad3dRatPt3Model :=
                            { xQ := sm.sxQ, yQ := sm.syQ, zQ := 2 * rt.zVal, q := 2 }
                          let FA := L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr
                            ptPtr sgnPtr base sm sfBv.toNat cCap sCap lastLen pad mR cs
                            (2 * rt.zVal) (VkCad3dWord64Slots (sgnPtr + 8#64) 1)
                          refine Or.inr ⟨hANe, hPtNe, hScrNe, by rw [hSg0E]; exact hSgNe,
                            solA, ptM, FA, by rw [hScN, hSg0E]; fperm hmZ,
                            fun m1 _ hP => ⟨l1_solidRoAt_of_eq (fperm% hP : (Eq mR ⋆ _) m1) hRoR.1,
                              l1_pt_roAt hsxR hsyR hz2I (fperm% hP : (cell64 ptPtr _ ⋆
                                cell64 (ptPtr + 8#64) _ ⋆ cell64 (ptPtr + 16#64) _ ⋆
                                cell64 (ptPtr + 24#64) _ ⋆ _) m1)⟩,
                            fun rcA mA hrcA hIffA hOkA hErrA => ?_⟩
                          · c0_hfast_nogrp
                            · obtain ⟨hrc35, hNot, hBmA⟩ := l1_csg_a_err hScN hNrPos (by omega)
                                hPtVal hrcA hc hIffA (hErrA hc)
                              exact hFail.val rcA mA hrc35 hNot hBmA
                            have hOkA' := hIffA.mp hc; rw [hScN] at hOkA'; have hmA := hOkA hc
                            rw [hScN, hSg0E] at hmA
                            have hCtxA := l1_ctx_loads (fperm% hmA :
                              (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) mA)
                            l1_l64 hCtxA.2.2.2.2.1; l1_l64 hCtxA.2.2.2.2.2.2.2.2.2.2.2.1
                            l1_l64 hCtxA.2.2.2.2.2.2.2.2.2.2.2.2.1; apply wp_call_of_spec
                            apply hCls; dsimp only [vals, Arg.val, vkCad3dClassifyCsgQSpec]
                            let saV := vkCad3dClassifyCsgQ solA ptM
                            let FB := L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr
                              ptPtr sgnPtr base sm sfBv.toNat cCap sCap lastLen pad mR cs
                              (2 * rt.zVal) (cell64 sgnPtr (BitVec.ofInt 64 saV))
                            refine Or.inr ⟨hBNe, hPtNe, hScrNe, by rw [hSg1E]; exact hSg8Ne,
                              solB, ptM, FB, by rw [hScN, hSg1E]; fperm hmA,
                              fun m1 _ hP => ⟨l1_solidRoAt_of_eq (fperm% hP : (Eq mR ⋆ _) m1)
                                hRoR.2.1, l1_pt_roAt hsxR hsyR hz2I (fperm% hP : (cell64 ptPtr _ ⋆
                                  cell64 (ptPtr + 8#64) _ ⋆ cell64 (ptPtr + 16#64) _ ⋆
                                  cell64 (ptPtr + 24#64) _ ⋆ _) m1)⟩,
                              fun rcB mB hrcB hIffB hOkB hErrB => ?_⟩
                            · c0_hfast_nogrp
                              · obtain ⟨hrc35, hNot, hBmB⟩ := l1_csg_b_err hScN hNrPos (by omega)
                                  hPtVal hrcB hc hIffB (hErrB hc)
                                exact hFail.val rcB mB hrc35 hNot hBmB
                              have hOkB' := hIffB.mp hc; rw [hScN] at hOkB'
                              obtain ⟨lSa, lSb, hSaI, hSbI, _, _, hLmB⟩ :=
                                l1_csg_b_done hScN (hOkB hc)
                              let sbV := vkCad3dClassifyCsgQ solB ptM; l1_l64 lSa; l1_l64 lSb
                              apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' => mB = ml' ∧
                                v = BitVec.ofNat 64 (if saV ≤ 0 then 1 else 0))
                              · rintro _Jia ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                                c0_hfast_nogrp
                                apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' =>
                                  mB = ml' ∧ v = BitVec.ofNat 64 (if sbV ≤ 0 then 1 else 0))
                                · rintro _Jib ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                                  c0_hfast_nogrp
                                  exact hJc2 _ _ (l1_sec_cell_ok hkNe0 hkNotEnd hkOdd hRiLt hzvR
                                    hRtV.2.1 hNbMax hbLt hCcMax hSlFit
                                    ⟨hOkA'.1, hOkB'.1, hOkA'.2.2, hOkB'.2.2⟩ hLmB)
                                · intro _Jib hJib; c0_hfast_nogrp
                                  · exact hJib _ _ ⟨rfl, (l1_sle0_bv hSbI).1 hc⟩
                                  · exact hJib _ _ ⟨rfl, (l1_sle0_bv hSbI).2 hc⟩
                              · intro _Jia hJia; c0_hfast_nogrp
                                · exact hJia _ _ ⟨rfl, (l1_sle0_bv hSaI).1 hc⟩
                                · exact hJia _ _ ⟨rfl, (l1_sle0_bv hSaI).2 hc⟩
                        · rw [show (1 : BitVec 64) = 1#64 from rfl, l1_bv64_and1_eq] at hc
                          have hkEv : k.toNat % 2 ≠ 1 := fun h1 => hc (by rw [h1])
                          obtain ⟨hRi0, hRi1, hAddr0, hAddr1⟩ :=
                            l1_int_shr_addrs hkNe0 hkEv hkLt hkNotEnd hNrMax
                          obtain ⟨hz0R, _, lz0, _⟩ := hrAt (k.toNat / 2 - 1) hRi0
                          obtain ⟨hz1R, _, lz1, _⟩ := hrAt (k.toNat / 2) hRi1
                          rw [← hAddr0] at lz0; rw [← hAddr1] at lz1
                          let r0 := zs.roots[k.toNat / 2 - 1]'hRi0
                          let r1 := zs.roots[k.toNat / 2]'hRi1
                          obtain ⟨hzSumI, hPtVal⟩ := l1_pt_val_sum hSmX hSmY
                            (hZsVal.2 (k.toNat / 2 - 1) hRi0).1 (hZsVal.2 (k.toNat / 2) hRi1).1
                          l1_l64 (loadVal_frame hFrL lz0); l1_l64 (loadVal_frame hFrL lz1)
                          obtain ⟨stZ, hmZ⟩ := vkCad3d_word64Slots_one_store
                            (BitVec.ofInt 64 (r0.zVal + r1.zVal))
                            (fperm% hmL : (VkCad3dWord64Slots (ptPtr + 16#64) 1 ⋆ _) ml)
                          rw [vkCad3d_bv64_ofInt_add]; apply vkCad3d_wp_store64 stZ
                          have hCtxZ := l1_ctx_loads (fperm% hmZ :
                            (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) _)
                          l1_l64 hCtxZ.2.2.2.1; l1_l64 hCtxZ.2.2.2.2.2.2.2.2.2.2.2.1
                          l1_l64 hCtxZ.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [l1_word2_split sgnPtr] at hmZ
                          apply wp_call_of_spec; apply hCls
                          dsimp only [vals, Arg.val, vkCad3dClassifyCsgQSpec]
                          let ptM : VkCad3dRatPt3Model :=
                            { xQ := sm.sxQ, yQ := sm.syQ, zQ := r0.zVal + r1.zVal, q := 2 }
                          let FA := L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr
                            ptPtr sgnPtr base sm sfBv.toNat cCap sCap lastLen pad mR cs
                            (r0.zVal + r1.zVal) (VkCad3dWord64Slots (sgnPtr + 8#64) 1)
                          refine Or.inr ⟨hANe, hPtNe, hScrNe, by rw [hSg0E]; exact hSgNe,
                            solA, ptM, FA, by rw [hScN, hSg0E]; fperm hmZ,
                            fun m1 _ hP => ⟨l1_solidRoAt_of_eq (fperm% hP : (Eq mR ⋆ _) m1) hRoR.1,
                              l1_pt_roAt hsxR hsyR hzSumI (fperm% hP : (cell64 ptPtr _ ⋆
                                cell64 (ptPtr + 8#64) _ ⋆ cell64 (ptPtr + 16#64) _ ⋆
                                cell64 (ptPtr + 24#64) _ ⋆ _) m1)⟩,
                            fun rcA mA hrcA hIffA hOkA hErrA => ?_⟩
                          · c0_hfast_nogrp
                            · obtain ⟨hrc35, hNot, hBmA⟩ := l1_csg_a_err hScN hNrPos (by omega)
                                hPtVal hrcA hc hIffA (hErrA hc)
                              exact hFail.val rcA mA hrc35 hNot hBmA
                            have hOkA' := hIffA.mp hc; rw [hScN] at hOkA'; have hmA := hOkA hc
                            rw [hScN, hSg0E] at hmA
                            have hCtxA := l1_ctx_loads (fperm% hmA :
                              (VkCad3dLiftCtxHdrAt ctxPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⋆ _) mA)
                            l1_l64 hCtxA.2.2.2.2.1; l1_l64 hCtxA.2.2.2.2.2.2.2.2.2.2.2.1
                            l1_l64 hCtxA.2.2.2.2.2.2.2.2.2.2.2.2.1; apply wp_call_of_spec
                            apply hCls; dsimp only [vals, Arg.val, vkCad3dClassifyCsgQSpec]
                            let saV := vkCad3dClassifyCsgQ solA ptM
                            let FB := L1CsgFrame ctxPtr aPtr bPtr basePtr sampPtr zPtr c3Ptr scrPtr
                              ptPtr sgnPtr base sm sfBv.toNat cCap sCap lastLen pad mR cs
                              (r0.zVal + r1.zVal) (cell64 sgnPtr (BitVec.ofInt 64 saV))
                            refine Or.inr ⟨hBNe, hPtNe, hScrNe, by rw [hSg1E]; exact hSg8Ne,
                              solB, ptM, FB, by rw [hScN, hSg1E]; fperm hmA,
                              fun m1 _ hP => ⟨l1_solidRoAt_of_eq (fperm% hP : (Eq mR ⋆ _) m1)
                                hRoR.2.1, l1_pt_roAt hsxR hsyR hzSumI (fperm% hP : (cell64 ptPtr _ ⋆
                                  cell64 (ptPtr + 8#64) _ ⋆ cell64 (ptPtr + 16#64) _ ⋆
                                  cell64 (ptPtr + 24#64) _ ⋆ _) m1)⟩,
                              fun rcB mB hrcB hIffB hOkB hErrB => ?_⟩
                            · c0_hfast_nogrp
                              · obtain ⟨hrc35, hNot, hBmB⟩ := l1_csg_b_err hScN hNrPos (by omega)
                                  hPtVal hrcB hc hIffB (hErrB hc)
                                exact hFail.val rcB mB hrc35 hNot hBmB
                              have hOkB' := hIffB.mp hc; rw [hScN] at hOkB'
                              obtain ⟨lSa, lSb, hSaI, hSbI, _, _, hLmB⟩ :=
                                l1_csg_b_done hScN (hOkB hc)
                              let sbV := vkCad3dClassifyCsgQ solB ptM; l1_l64 lSa; l1_l64 lSb
                              · exact hFail.val 6#64 mB (Or.inr (Or.inr rfl))
                                  (l1_int_zero_not_ok hkNe0 hkNotEnd hkLt hkEv hRi0 hRi1
                                    (Or.inl ((vkCad3d_bv64_ofInt_eq_iff hSaI
                                      ⟨by decide, by decide⟩).mp hc)))
                                  (l1_join_fail (by omega) hLmB)
                              · exact hFail.val 6#64 mB (Or.inr (Or.inr rfl))
                                  (l1_int_zero_not_ok hkNe0 hkNotEnd hkLt hkEv hRi0 hRi1
                                    (Or.inr ((vkCad3d_bv64_ofInt_eq_iff hSbI
                                      ⟨by decide, by decide⟩).mp hc)))
                                  (l1_join_fail (by omega) hLmB)
                              rename_i hSaNe0
                              have hNotZ : ¬ (saV = 0 ∨ sbV = 0) := fun h => h.elim
                                (fun h0 => hSaNe0 ((vkCad3d_bv64_ofInt_eq_iff hSaI
                                  ⟨by decide, by decide⟩).mpr h0))
                                (fun h0 => hc ((vkCad3d_bv64_ofInt_eq_iff hSbI
                                  ⟨by decide, by decide⟩).mpr h0))
                              apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' => mB = ml' ∧
                                v = BitVec.ofNat 64 (if saV < 0 then 1 else 0))
                              · rintro _Jia ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                                c0_hfast_nogrp
                                apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' =>
                                  mB = ml' ∧ v = BitVec.ofNat 64 (if sbV < 0 then 1 else 0))
                                · rintro _Jib ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                                  c0_hfast_nogrp
                                  exact hJc2 _ _ (l1_int_cell_ok hkNe0 hkNotEnd hkEv hRi0 hRi1
                                    hz0R hz1R hNbMax hbLt hCcMax hSlFit
                                    ⟨hOkA'.1, hOkB'.1, hOkA'.2.2, hOkB'.2.2⟩ hNotZ hLmB)
                                · intro _Jib hJib; c0_hfast_nogrp
                                  · exact hJib _ _ ⟨rfl, (l1_slt0_bv hSbI).1 hc⟩
                                  · exact hJib _ _ ⟨rfl, (l1_slt0_bv hSbI).2 hc⟩
                              · intro _Jia hJia; c0_hfast_nogrp
                                · exact hJia _ _ ⟨rfl, (l1_slt0_bv hSaI).1 hc⟩
                                · exact hJia _ _ ⟨rfl, (l1_slt0_bv hSaI).2 hc⟩
            · have hkEq : k.toNat = sl := by rw [hSlMod] at hc; omega
              rw [hkEq] at hAuxK hCsLen hSolK
              exact l1_finish_stack_wp hbLt hCcMax hNrMax hSlFit hAuxK hCsLen hRm
                ⟨hNbPos, hNbMax, hbLt, hCcMax, hSmQ, hSmX.1, hSmX.2, hSmY.1, hSmY.2,
                 hZsVal, hSlFit, fun hPos => hSolK (by dsimp only [sl]; omega)⟩ hmL hHold
    · intro _Jnr hJnr; c0_hfast_nogrp
      · exact absurd hc (hrNe (by omega))
      · exact hJnr _ _ rfl
      · exact hJnr _ _ rfl

#assert_std3 vkCad3d_lift_one_stack_wp

end LeanQbe.T.Examples.BRep.Proofs
