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
# FrameCalc V2.10 Stage-1 Event Collect & 128-Bit Sort/Dedup WP Proofs (`8`–`9`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DCollectSortWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines, `<= 100` cols):
8. `vkCad3d_collect_x_events_wp`
9. `vkCad3d_sort_dedup_events_wp`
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

local macro "cs_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "cs_s64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store64 $h; c0_hfast_nogrp))

/-! ## 1. Local `RatEvent` / `EventBuf` Separation-Logic & Pure-List Helpers -/

private theorem cs_word4_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 4 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem cs_word6_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 6 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem cs_word4_store {p : BitVec 64} (v0 v1 v2 v3 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dWord64Slots p 4 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    let m2 := storeMem m1 i64 (p + 16#64) v2
    let m3 := storeMem m2 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
     cell64 (p + 24#64) v3 ⋆ R) m3 := by
  rw [cs_word4_eq] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, h0⟩, hR0⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨s0, hm0⟩ := store_cell64 v0 (sep_iff.mpr ⟨m1, m2, hu, hdj, h0, hR0⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h1⟩, hR1⟩ := sep_iff.mp (fperm% hm0 :
    ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, hm1⟩ := store_cell64 v1 (sep_iff.mpr ⟨m1, m2, hu, hdj, h1, hR1⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h2⟩, hR2⟩ := sep_iff.mp (fperm% hm1 :
    ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, hm2⟩ := store_cell64 v2 (sep_iff.mpr ⟨m1, m2, hu, hdj, h2, hR2⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h3⟩, hR3⟩ := sep_iff.mp (fperm% hm2 :
    ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) _)
  obtain ⟨s3, hm3⟩ := store_cell64 v3 (sep_iff.mpr ⟨m1, m2, hu, hdj, h3, hR3⟩)
  exact ⟨s0, s1, s2, s3, ⟨_, by fperm hm0⟩, ⟨_, by fperm hm1⟩, ⟨_, by fperm hm2⟩, by fperm hm3⟩

private theorem cs_ev_to_slot (p : BitVec 64) (e : VkCad3dRatEventModel)
    (m : Mem 64) (h : VkCad3dRatEventAt p e m) : VkCad3dWord64Slots p 4 m := by
  rw [cs_word4_eq]; rcases h with ⟨_, _, _, _, hC⟩
  obtain ⟨m0, m123, hu0, hdj0, hc0, h123⟩ := sep_iff.mp (fperm% hC : (cell64 p _ ⋆ _) m)
  obtain ⟨m1, m23, hu1, hdj1, hc1, h23⟩ := sep_iff.mp (fperm% h123 : (cell64 (p + 8#64) _ ⋆ _) m123)
  obtain ⟨m2, m3, hu2, hdj2, hc2, hc3⟩ := sep_iff.mp h23
  have hR : ((fun mx => ∃ w, cell64 p w mx) ⋆ ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
      ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 24#64) w mx)))) m :=
    sep_iff.mpr ⟨m0, m123, hu0, hdj0, ⟨_, hc0⟩,
      sep_iff.mpr ⟨m1, m23, hu1, hdj1, ⟨_, hc1⟩,
        sep_iff.mpr ⟨m2, m3, hu2, hdj2, ⟨_, hc2⟩, ⟨_, hc3⟩⟩⟩⟩
  fperm hR

private theorem cs_proj_to_slot {p : BitVec 64} {pi : VkCad3dProjInfoModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dProjInfoAt p pi ⋆ R) m) :
    (VkCad3dProjInfoSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hS : VkCad3dWord64Slots p 6 m1 := by
    rw [cs_word6_eq]
    obtain ⟨a0, r0, u0, d0, c0, hr0⟩ := sep_iff.mp (fperm% hC : (cell64 p _ ⋆ _) m1)
    obtain ⟨a1, r1, u1, d1, c1, hr1⟩ := sep_iff.mp (fperm% hr0 : (cell64 (p + 8#64) _ ⋆ _) r0)
    obtain ⟨a2, r2, u2, d2, c2, hr2⟩ := sep_iff.mp (fperm% hr1 : (cell64 (p + 16#64) _ ⋆ _) r1)
    obtain ⟨a3, r3, u3, d3, c3, hr3⟩ := sep_iff.mp (fperm% hr2 : (cell64 (p + 24#64) _ ⋆ _) r2)
    obtain ⟨a4, a5, u4, d4, c4, c5⟩ := sep_iff.mp hr3
    have h6 : ((fun mx => ∃ w, cell64 p w mx) ⋆ ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆
         (fun mx => ∃ w, cell64 (p + 40#64) w mx)))))) m1 :=
      sep_iff.mpr ⟨a0, r0, u0, d0, ⟨_, c0⟩,
        sep_iff.mpr ⟨a1, r1, u1, d1, ⟨_, c1⟩,
          sep_iff.mpr ⟨a2, r2, u2, d2, ⟨_, c2⟩,
            sep_iff.mpr ⟨a3, r3, u3, d3, ⟨_, c3⟩,
              sep_iff.mpr ⟨a4, a5, u4, d4, ⟨_, c4⟩, ⟨_, c5⟩⟩⟩⟩⟩⟩
    fperm h6
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, hS, hR⟩

private theorem cs_evArr_append (base : BitVec 64) (xs ys : List VkCad3dRatEventModel) :
    VkCad3dRatEventArrayAt base (xs ++ ys) =
      (VkCad3dRatEventArrayAt base xs ⋆
       VkCad3dRatEventArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) :=
  vkCad3d_gen_arr_append (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) xs ys

private theorem cs_evArr_snoc (base : BitVec 64)
    (xs : List VkCad3dRatEventModel) (e : VkCad3dRatEventModel) :
    VkCad3dRatEventArrayAt base (xs ++ [e]) =
      (VkCad3dRatEventArrayAt base xs ⋆
       VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * xs.length)) e) :=
  vkCad3d_gen_arr_snoc (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) xs e

private theorem cs_evArr_focus {base : BitVec 64} {xs : List VkCad3dRatEventModel}
    {i : Nat} (hi : i < xs.length) :
    VkCad3dRatEventArrayAt base xs =
      (VkCad3dRatEventArrayAt base (xs.take i) ⋆
       VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆
       VkCad3dRatEventArrayAt (base + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) :=
  vkCad3d_gen_arr_focus (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) hi

private theorem cs_evArr_set {base : BitVec 64} {xs : List VkCad3dRatEventModel}
    {i : Nat} (hi : i < xs.length) (e : VkCad3dRatEventModel) :
    VkCad3dRatEventArrayAt base (xs.set i e) =
      (VkCad3dRatEventArrayAt base (xs.take i) ⋆
       VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * i)) e ⋆
       VkCad3dRatEventArrayAt (base + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) :=
  vkCad3d_gen_arr_set (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) hi e

private theorem cs_evSlots_add (base : BitVec 64) (a b : Nat) :
    VkCad3dRatEventSlots base (a + b) =
      (VkCad3dRatEventSlots base a ⋆
       VkCad3dRatEventSlots (base + BitVec.ofNat 64 (32 * a)) b) :=
  vkCad3d_gen_slots_add (s := 32) (fun _ => rfl) (fun _ _ => rfl) a b

private theorem cs_evArr_slots_join {base : BitVec 64} {xs : List VkCad3dRatEventModel} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (VkCad3dRatEventArrayAt base xs ⋆
          VkCad3dRatEventSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    (VkCad3dRatEventSlots base (xs.length + rem) ⋆ R) m :=
  vkCad3d_gen_arr_slots_join (s := 32) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) cs_ev_to_slot h

private theorem cs_ev_write_at {evPtr posBv : BitVec 64} {acc : List VkCad3dRatEventModel}
    {cap : Nat} (e : VkCad3dRatEventModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hPos : posBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : vkCad3dInI64 e.num ∧ e.den < 2 ^ 64 ∧ e.srcMask < 2 ^ 64 ∧ e.kind < 2 ^ 64)
    (hm : (VkCad3dRatEventArrayAt evPtr acc ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := evPtr + posBv * 32#64
    let m0 := storeMem m i64 p (BitVec.ofInt 64 e.num)
    let m1 := storeMem m0 i64 (p + 8#64) (BitVec.ofNat 64 e.den)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 e.srcMask)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 e.kind)
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m3 := by
  rw [vkCad3d_gen_slots_uncons (s := 32) (Sl := fun p => VkCad3dWord64Slots p 4)
    (S := VkCad3dRatEventSlots) (fun _ _ => rfl) hLt] at hm
  have hP : evPtr + posBv * 32#64 = evPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hPos]
  rw [← hP] at hm
  obtain ⟨s0, s1, s2, s3, _, ⟨P1, hP1⟩, ⟨P2, hP2⟩, hm3⟩ := cs_word4_store
    (BitVec.ofInt 64 e.num) (BitVec.ofNat 64 e.den)
    (BitVec.ofNat 64 e.srcMask) (BitVec.ofNat 64 e.kind)
    (fperm% hm : (VkCad3dWord64Slots (evPtr + posBv * 32#64) 4 ⋆ _) m)
  refine ⟨s0, s1, s2, s3, ⟨_, by fperm hP1⟩, ⟨_, by fperm hP2⟩, ?_⟩
  rw [cs_evArr_snoc, ← hP]
  obtain ⟨ma, mb, hu, hdj, hC, hRest⟩ := sep_iff.mp (fperm% hm3 :
    ((cell64 (evPtr + posBv * 32#64) _ ⋆ cell64 (evPtr + posBv * 32#64 + 8#64) _ ⋆
      cell64 (evPtr + posBv * 32#64 + 16#64) _ ⋆ cell64 (evPtr + posBv * 32#64 + 24#64) _) ⋆ _) _)
  have hAt : VkCad3dRatEventAt (evPtr + posBv * 32#64) e ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2, hC⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRest⟩; fperm hOut

private theorem cs_evArr_load {base : BitVec 64} {xs : List VkCad3dRatEventModel}
    {i : Nat} (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dRatEventArrayAt base xs ⋆ R) m) :
    VkCad3dRatEventRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m := by
  rw [cs_evArr_focus hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, a3, a4, hC⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) ⋆ _) m)
  let p := base + BitVec.ofNat 64 (32 * i)
  have hFull := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨a1, a2, a3, a4,
    loadVal_cell64 (fperm% hFull : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 24#64) _ ⋆ _) m)⟩

private theorem cs_evArr_store {base idxBv : BitVec 64} {xs : List VkCad3dRatEventModel}
    {idx : Nat} (e : VkCad3dRatEventModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hi : idx < xs.length)
    (hRg : vkCad3dInI64 e.num ∧ e.den < 2 ^ 64 ∧ e.srcMask < 2 ^ 64 ∧ e.kind < 2 ^ 64)
    (hm : (VkCad3dRatEventArrayAt base xs ⋆ R) m) :
    let p := base + idxBv * 32#64
    let m0 := storeMem m i64 p (BitVec.ofInt 64 e.num)
    let m1 := storeMem m0 i64 (p + 8#64) (BitVec.ofNat 64 e.den)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 e.srcMask)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 e.kind)
    let Tail := VkCad3dRatEventArrayAt base (xs.take idx) ⋆
      VkCad3dRatEventArrayAt (base + BitVec.ofNat 64 (32 * (idx + 1))) (xs.drop (idx + 1)) ⋆ R
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    (∃ P, (P ⋆ Tail) m0) ∧ (∃ P, (P ⋆ Tail) m1) ∧ (∃ P, (P ⋆ Tail) m2) ∧
    (VkCad3dRatEventArrayAt base (xs.set idx e) ⋆ R) m3 := by
  rw [cs_evArr_focus hi] at hm
  have hP : base + idxBv * 32#64 = base + BitVec.ofNat 64 (32 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨m1, m2, hu, hdj, hE, hR⟩ := sep_iff.mp
    (fperm% hm : (VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * idx)) (xs[idx]'hi) ⋆ _) m)
  have hSl : (VkCad3dWord64Slots (base + idxBv * 32#64) 4 ⋆
      (VkCad3dRatEventArrayAt base (xs.take idx) ⋆
       VkCad3dRatEventArrayAt (base + BitVec.ofNat 64 (32 * (idx + 1)))
         (xs.drop (idx + 1)) ⋆ R)) m := by
    rw [hP]; exact sep_iff.mpr ⟨m1, m2, hu, hdj, cs_ev_to_slot _ _ _ hE, by fperm hR⟩
  obtain ⟨s0, s1, s2, s3, hP0, hP1, hP2, hm3⟩ := cs_word4_store
    (BitVec.ofInt 64 e.num) (BitVec.ofNat 64 e.den)
    (BitVec.ofNat 64 e.srcMask) (BitVec.ofNat 64 e.kind) hSl
  refine ⟨s0, s1, s2, s3, hP0, hP1, hP2, ?_⟩
  rw [cs_evArr_set hi e, ← hP]
  obtain ⟨ma, mb, hu', hdj', hC, hRest⟩ := sep_iff.mp (fperm% hm3 :
    ((cell64 (base + idxBv * 32#64) _ ⋆ cell64 (base + idxBv * 32#64 + 8#64) _ ⋆
      cell64 (base + idxBv * 32#64 + 16#64) _ ⋆ cell64 (base + idxBv * 32#64 + 24#64) _) ⋆ _) _)
  have hAt : VkCad3dRatEventAt (base + idxBv * 32#64) e ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2, hC⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu', hdj', hAt, hRest⟩; fperm hOut

private theorem cs_evArr_store_mask {base idxBv : BitVec 64} {xs : List VkCad3dRatEventModel}
    {idx newMask : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hi : idx < xs.length) (hM : newMask < 2 ^ 64)
    (hm : (VkCad3dRatEventArrayAt base xs ⋆ R) m) :
    let p := base + idxBv * 32#64
    storeOk m i64 (p + 16#64) ∧
    (VkCad3dRatEventArrayAt base (xs.set idx { xs[idx]'hi with srcMask := newMask }) ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 newMask)) := by
  rw [cs_evArr_focus hi] at hm
  have hP : base + idxBv * 32#64 = base + BitVec.ofNat 64 (32 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, _, a4, hC⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * idx)) (xs[idx]'hi) ⋆ _) m)
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩; rw [← hP] at hSp
  obtain ⟨st, hm1⟩ := store_cell64 (BitVec.ofNat 64 newMask)
    (fperm% hSp : (cell64 (base + idxBv * 32#64 + 16#64) _ ⋆ _) m)
  refine ⟨st, ?_⟩
  rw [cs_evArr_set hi, ← hP]
  obtain ⟨ma, mb, hu', hdj', hC', hRest⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 (base + idxBv * 32#64) _ ⋆ cell64 (base + idxBv * 32#64 + 8#64) _ ⋆
      cell64 (base + idxBv * 32#64 + 16#64) _ ⋆ cell64 (base + idxBv * 32#64 + 24#64) _) ⋆ _) _)
  have hAt : VkCad3dRatEventAt (base + idxBv * 32#64) { xs[idx]'hi with srcMask := newMask } ma :=
    ⟨a1, a2, hM, a4, hC'⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu', hdj', hAt, hRest⟩; fperm hOut

private theorem cs_evBuf_loads {p evP prP : BitVec 64} {cap cnt p0 p1 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dEventBufAt p evP prP cap cnt p0 p1 ⋆ R) m) :
    cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧
    loadVal m i64 p = some evP ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cnt) ∧
    loadVal m i64 (p + 24#64) = some prP := by
  obtain ⟨m1, m2, hu, hdj, ⟨hc, hcn, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have hFull := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hc, hcn,
    loadVal_cell64 (fperm% hFull : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 24#64) _ ⋆ _) m)⟩

private theorem cs_evBuf_store_cnt {p evP prP : BitVec 64} {cap cnt newCnt p0 p1 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : newCnt < 2 ^ 64)
    (hm : (VkCad3dEventBufAt p evP prP cap cnt p0 p1 ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (VkCad3dEventBufAt p evP prP cap newCnt p0 p1 ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 newCnt)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hc, _, hp0, hp1, hC⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨st, hm1⟩ := store_cell64 (BitVec.ofNat 64 newCnt)
    (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩) : (cell64 (p + 16#64) _ ⋆ _) m)
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 p evP ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) prP ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _) ⋆ R) _)
  exact ⟨st, sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hc, hn, hp0, hp1, hCa⟩, hRb⟩⟩

private theorem cs_pair_flatMap_prefix_le (sa : List VkabSurfModel) (sb : List VkabSurfModel)
    (extra : List VkCad3dRatEventModel) (i j : Nat) (hi : i < sa.length) (hj : j < sb.length) :
    let preI := (sa.take i).flatMap fun a => sb.flatMap fun b => vkCad3dProjectZPairEvents a b
    let preJ := (sb.take j).flatMap fun b => vkCad3dProjectZPairEvents (sa[i]'hi) b
    (preI ++ preJ ++ vkCad3dProjectZPairEvents (sa[i]'hi) (sb[j]'hj)).length ≤
      (vkCad3dCollectXEvents ⟨sa, []⟩ ⟨sb, []⟩ extra).length := by
  have hA : sa = sa.take i ++ (sa[i]'hi :: sa.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hB : sb = sb.take j ++ (sb[j]'hj :: sb.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have h1 : (sa.flatMap fun a => sb.flatMap fun b => vkCad3dProjectZPairEvents a b) =
      ((sa.take i).flatMap fun a => sb.flatMap fun b => vkCad3dProjectZPairEvents a b) ++
      ((sb.take j).flatMap fun b => vkCad3dProjectZPairEvents (sa[i]'hi) b) ++
      vkCad3dProjectZPairEvents (sa[i]'hi) (sb[j]'hj) ++
      ((sb.drop (j + 1)).flatMap fun b => vkCad3dProjectZPairEvents (sa[i]'hi) b) ++
      ((sa.drop (i + 1)).flatMap fun a => sb.flatMap fun b => vkCad3dProjectZPairEvents a b) := by
    have hOuter := congrArg (fun l => l.flatMap fun a => sb.flatMap fun b =>
      vkCad3dProjectZPairEvents a b) hA
    have hInner := congrArg (fun l => l.flatMap fun b =>
      vkCad3dProjectZPairEvents (sa[i]'hi) b) hB
    simp only [List.flatMap_append, List.flatMap_cons] at hOuter hInner
    rw [hOuter, hInner]; simp [List.append_assoc]
  dsimp only [vkCad3dCollectXEvents]; rw [h1]; simp only [List.length_append]; omega

/-! ## 2. Function `8`: `vkCad3d_collect_x_events_wp` -/

private theorem cs_surfRoAt_frame {m1 mR : Mem 64} {P : Mem 64 → Prop} {p : BitVec 64}
    {s : VkabSurfModel} (hFr : (Eq mR ⋆ P) m1) (hS : VkCad3dSurfRoAt p s mR) :
    VkCad3dSurfRoAt p s m1 := by
  rcases hS with ⟨hR0, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  exact ⟨hR0, loadVal_frame hFr l0, loadVal_frame hFr l1, loadVal_frame hFr l2,
    loadVal_frame hFr l3, loadVal_frame hFr l4, loadVal_frame hFr l5, loadVal_frame hFr l6,
    loadVal_frame hFr l7, loadVal_frame hFr l8, loadVal_frame hFr l9, loadVal_frame hFr l10,
    loadVal_frame hFr l11, loadVal_frame hFr l12, loadVal_frame hFr l13, loadVal_frame hFr l14,
    loadVal_frame hFr l15, loadVal_frame hFr l16⟩

private theorem cs_proj_commit {bufPtr evPtr projPtr cntJ : BitVec 64} {cap initCnt p0 p1 : Nat}
    {accJ : List VkCad3dRatEventModel} {sA sB : VkabSurfModel} {mR mP : Mem 64}
    (hCntJ : cntJ.toNat = accJ.length) (hAccLe : accJ.length ≤ cap)
    (hCap64 : cap < 2 ^ 64) (_hFitP : (vkCad3dProjectZPairEvents sA sB).length ≤ cap - accJ.length)
    (hmP : (VkCad3dRatEventArrayAt (evPtr + cntJ * 32) (vkCad3dProjectZPairEvents sA sB) ⋆
      VkCad3dRatEventSlots ((evPtr + cntJ * 32) +
        BitVec.ofNat 64 (32 * (vkCad3dProjectZPairEvents sA sB).length))
        ((BitVec.ofNat 64 cap - cntJ).toNat - (vkCad3dProjectZPairEvents sA sB).length) ⋆
      VkCad3dProjInfoAt projPtr (vkCad3dProjectZPairInfo sA sB) ⋆
      (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
       VkCad3dRatEventArrayAt evPtr accJ ⋆ Eq mR)) mP) :
    let evP := vkCad3dProjectZPairEvents sA sB
    loadVal mP i64 (projPtr + 16#64) = some (BitVec.ofNat 64 evP.length) ∧
    (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
     VkCad3dRatEventArrayAt evPtr (accJ ++ evP) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (accJ ++ evP).length))
       (cap - (accJ ++ evP).length) ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) mP := by
  let evP := vkCad3dProjectZPairEvents sA sB; let infoP := vkCad3dProjectZPairInfo sA sB
  have hInfoN : infoP.nEmitted = evP.length := by
    dsimp only [infoP, vkCad3dProjectZPairInfo, evP]; cases vkCad3dPairRadPlane _ _ <;> rfl
  have lEmit : loadVal mP i64 (projPtr + 16#64) = some (BitVec.ofNat 64 evP.length) := by
    obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, hC⟩, hR1⟩ :=
      sep_iff.mp (fperm% hmP : (VkCad3dProjInfoAt projPtr infoP ⋆ _) mP)
    have hL := loadVal_cell64 (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR1⟩) :
      (cell64 (projPtr + 16#64) _ ⋆ _) mP)
    rwa [hInfoN] at hL
  have hmP' := cs_proj_to_slot (fperm% hmP : (VkCad3dProjInfoAt projPtr infoP ⋆ _) mP)
  have hCapN := vkCad3d_bv64_ofNat_toNat hCap64
  have hRemBv : (BitVec.ofNat 64 cap - cntJ).toNat = cap - accJ.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hCapN]; omega)), hCapN, hCntJ]
  have hAddrE : evPtr + cntJ * 32#64 = evPtr + BitVec.ofNat 64 (32 * accJ.length) := by
    rw [vkCad3d_bv64_mul_off, hCntJ]
  have hPtr : evPtr + BitVec.ofNat 64 (32 * accJ.length) + BitVec.ofNat 64 (32 * evP.length) =
      evPtr + BitVec.ofNat 64 (32 * (accJ.length + evP.length)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  refine ⟨lEmit, ?_⟩
  rw [cs_evArr_append, List.length_append]
  rw [show evPtr + cntJ * 32 = evPtr + cntJ * 32#64 from rfl, hAddrE, hRemBv] at hmP'
  dsimp only [evP] at hPtr ⊢
  rw [hPtr, show cap - accJ.length - (vkCad3dProjectZPairEvents sA sB).length =
    cap - (accJ.length + (vkCad3dProjectZPairEvents sA sB).length) by omega] at hmP'
  fperm hmP'

private theorem cs_ev_sub_cap {cnt : BitVec 64} {n cap : Nat}
    (hCnt : cnt.toNat = n) (hLe : n ≤ cap) (hCap64 : cap < 2 ^ 64) :
    (2 ^ 64 - cnt.toNat + cap) % 2 ^ 64 = cap - n := by
  rw [hCnt]; have h1 : 2 ^ 64 - n + cap = 2 ^ 64 + (cap - n) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem cs_ev_ptr_ne0 {evPtr cntJ : BitVec 64} {n cap : Nat}
    (hEvNe : evPtr ≠ 0#64) (hCntJ : cntJ.toNat = n) (hLe : n ≤ cap)
    (hNoWrap : evPtr.toNat + 32 * cap < 2 ^ 64) : evPtr + cntJ * 32#64 ≠ 0#64 := by
  rw [vkCad3d_bv64_mul_off, hCntJ]; intro h0
  have hTo := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (by omega : evPtr.toNat + 32 * n < 2 ^ 64),
    show (0#64 : BitVec 64).toNat = 0 from rfl] at hTo
  have hEvPos : 0 < evPtr.toNat := Nat.pos_of_ne_zero fun hz => hEvNe (BitVec.eq_of_toNat_eq hz)
  omega

private theorem cs_evArr_join_cap {bufPtr evPtr projPtr : BitVec 64}
    {cap initCnt p0 p1 : Nat} {xs : List VkCad3dRatEventModel} {mR m : Mem 64}
    (hLe : xs.length ≤ cap)
    (hm : (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
      VkCad3dRatEventArrayAt evPtr xs ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length)) (cap - xs.length) ⋆
      VkCad3dProjInfoSlot projPtr ⋆ Eq mR) m) :
    (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
     VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) m := by
  have h1 := cs_evArr_slots_join (base := evPtr) (xs := xs) (rem := cap - xs.length) (fperm% hm)
  rw [show xs.length + (cap - xs.length) = cap by omega] at h1; fperm h1

private theorem cs_num_shift_eq :
    (2 : BitVec 64).toNat * (1099511627776 : BitVec 64).toNat % 2 ^ 64 =
      (BitVec.ofNat 64 (2 * 1099511627776)).toNat := by
  have h1 : (1099511627776 : BitVec 64).toNat = 1099511627776 :=
    vkCad3d_bv64_ofNat_toNat (by decide)
  rw [show (2 : BitVec 64).toNat = 2 from rfl, h1,
    vkCad3d_bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt (by decide)]

private theorem cs_num_shift_fail {v : Int} (hv : vkCad3dInI64 v)
    (h : (2 : BitVec 64).toNat * (1099511627776 : BitVec 64).toNat % 2 ^ 64 <
      ((BitVec.ofInt 64 v).toNat + (1099511627776 : BitVec 64).toNat) % 2 ^ 64) :
    ¬ (-(1099511627776 : Int) ≤ v ∧ v ≤ 1099511627776) := by
  rw [cs_num_shift_eq] at h
  exact vkCad3d_bv64_shift_fail hv (B := 1099511627776) (by decide) h

private theorem cs_num_shift_ok {v : Int} (hv : vkCad3dInI64 v)
    (h : ¬ (2 : BitVec 64).toNat * (1099511627776 : BitVec 64).toNat % 2 ^ 64 <
      ((BitVec.ofInt 64 v).toNat + (1099511627776 : BitVec 64).toNat) % 2 ^ 64) :
    -(1099511627776 : Int) ≤ v ∧ v ≤ 1099511627776 := by
  rw [cs_num_shift_eq] at h
  exact vkCad3d_bv64_shift_ok hv (B := 1099511627776) (by decide) h

/-- 8. `brep_vkcad3d_collect_x_events`: exact full solid-pair x-event collector. -/
public theorem vkCad3d_collect_x_events_wp (Γ : Env)
    (hProj : Γ.Has "brep_vkcad3d_project_z_pair" vkCad3dProjectZPairSpec) :
    ∀ xs m Q X, vkCad3dCollectXEventsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_collect_x_events.body xs m Q X := by
  dsimp [brep_vkcad3d_collect_x_events, vkCad3dCollectXEventsSpec]
  rintro ⟨aPtr, bPtr, exPtr, nExBv, bufPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ |
     ⟨hANe, hBNe, hBufNe, solA, solB, extra, evPtr, projPtr, cap, initCnt, p0, p1, R,
      hEvNe, hPrNe, hExNe, hNEx, hCap58, hEvNoWrap, hMem, hRo, hQ⟩)
  · dsimp only at hNull
    unfold Func.wp brep_vkcad3d_collect_x_events_body
    sym => fsteps_nogrp
  · dsimp only at hANe hBNe hBufNe hExNe hNEx hMem hRo hQ
    let res := vkCad3dCollectXEvents solA solB extra
    let ok := 1 ≤ solA.surfs.length ∧ solA.surfs.length ≤ vkCad3dMaxSurfsProj ∧
      1 ≤ solB.surfs.length ∧ solB.surfs.length ≤ vkCad3dMaxSurfsProj ∧
      extra.length ≤ vkCad3dMaxEvents ∧ cap ≤ vkCad3dMaxEvents ∧
      (∀ s ∈ solA.surfs, VkabSurfValid s) ∧ (∀ s ∈ solB.surfs, VkabSurfValid s) ∧
      (∀ e ∈ extra, vkCad3dRatEventValid e) ∧ res.length ≤ cap
    have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) → (rc = 1#64 ↔ ok) →
        (rc = 1#64 →
          (VkCad3dEventBufAt bufPtr evPtr projPtr cap res.length p0 p1 ⋆
           VkCad3dRatEventArrayAt evPtr res ⋆
           VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * res.length)) (cap - res.length) ⋆
           VkCad3dProjInfoSlot projPtr ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
           VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
        VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr) ⋆ R) m)
    have hMemEq : (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
        VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1
    have hRoR := hRo mR emp (by fperm hRm)
    rcases hRoR.1 with ⟨saPtr, _, hsaPNe, _, hNsa56, _, lsaP, lNsa, _, _, hSurfsA, _⟩
    rcases hRoR.2.1 with ⟨sbPtr, _, hsbPNe, _, hNsb56, _, lsbP, lNsb, _, _, hSurfsB, _⟩
    have hExRoR := hRoR.2.2
    have hF35 : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 3#64 ∨ rc = 5#64) → ¬ ok →
        (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
         VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) m' →
        Q (rc, ()) m') :=
      ⟨fun rc m' hrc hN hm' =>
        have hW := vkCad3d_sep_eq_weaken (fperm% hm' :
          ((VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
            VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr) ⋆ Eq mR) m') hRm
        hHold.val rc m' (hrc.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
          (by rcases hrc with rfl | rfl
              · exact vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN
              · exact vkCad3d_fail_iff (k := 5) (by decide) (by decide) hN)
          (fun h => by rcases hrc with rfl | rfl <;> exact absurd h (by decide))
          (fun _ => by fperm hW)⟩
    obtain ⟨hCap64, _, lEvP, lCap, _, lPrP⟩ :=
      cs_evBuf_loads
        (fperm% hMemEq : (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆ _) m)
    have hMfr : (Eq mR ⋆ (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
        VkCad3dRatEventSlots evPtr cap ⋆ VkCad3dProjInfoSlot projPtr)) m := by fperm hMemEq
    have lsaPm := loadVal_frame hMfr lsaP; have lNsam := loadVal_frame hMfr lNsa
    have lsbPm := loadVal_frame hMfr lsbP; have lNsbm := loadVal_frame hMfr lNsb
    have hNsaN := vkCad3d_bv64_ofNat_toNat (by omega : solA.surfs.length < 2 ^ 64)
    have hNsbN := vkCad3d_bv64_ofNat_toNat (by omega : solB.surfs.length < 2 ^ 64)
    have hCapN := vkCad3d_bv64_ofNat_toNat hCap64
    have h64N : (64 : BitVec 64).toNat = 64 := rfl
    have h2kN : (2048 : BitVec 64).toNat = 2048 := rfl
    have hNsaM : solA.surfs.length % 2 ^ 64 = solA.surfs.length :=
      Nat.mod_eq_of_lt (by omega)
    have hNsbM : solB.surfs.length % 2 ^ 64 = solB.surfs.length :=
      Nat.mod_eq_of_lt (by omega)
    have hCapM : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt hCap64
    unfold Func.wp brep_vkcad3d_collect_x_events_body; c0_hfast_nogrp
    · exact absurd hc hANe
    · exact absurd hc hBNe
    · exact absurd hc hBufNe
    cs_l64 lsaPm; (· exact absurd hc hsaPNe)
    cs_l64 lsbPm; (· exact absurd hc hsbPNe)
    cs_l64 lEvP; (· exact absurd hc hEvNe)
    cs_l64 lPrP; (· exact absurd hc hPrNe)
    apply wp_join_group (ts := []) (P := fun () ml => m = ml)
    · rintro _Jex ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      cs_l64 lNsam; cs_l64 lNsbm; cs_l64 lCap
      · have h0 : solA.surfs.length = 0 := by
          have := congrArg BitVec.toNat hc; rw [hNsaN] at this; exact this
        exact hF35.val 3#64 m (Or.inl rfl) (fun h => by omega) hMemEq
      · exact hF35.val 3#64 m (Or.inl rfl) (fun h => by
          have := h.2.1; unfold vkCad3dMaxSurfsProj at this; omega) hMemEq
      · have h0 : solB.surfs.length = 0 := by
          have := congrArg BitVec.toNat hc; rw [hNsbN] at this; exact this
        exact hF35.val 3#64 m (Or.inl rfl) (fun h => by have := h.2.2.1; omega) hMemEq
      · exact hF35.val 3#64 m (Or.inl rfl) (fun h => by
          have := h.2.2.2.1; unfold vkCad3dMaxSurfsProj at this; omega) hMemEq
      · exact hF35.val 3#64 m (Or.inl rfl) (fun h => by
          have := h.2.2.2.2.1; unfold vkCad3dMaxEvents at this; omega) hMemEq
      · exact hF35.val 3#64 m (Or.inl rfl) (fun h => by
          have := h.2.2.2.2.2.1; unfold vkCad3dMaxEvents at this; omega) hMemEq
      rename_i _ _ _ _ _ _ _ hNsaNe0 _ hNsbNe0 _ _
      have hNsaLo : 1 ≤ solA.surfs.length :=
        Nat.pos_of_ne_zero fun h0 => hNsaNe0 (by rw [h0]; rfl)
      have hNsaHi : solA.surfs.length ≤ vkCad3dMaxSurfsProj := by unfold vkCad3dMaxSurfsProj; omega
      have hNsbLo : 1 ≤ solB.surfs.length :=
        Nat.pos_of_ne_zero fun h0 => hNsbNe0 (by rw [h0]; rfl)
      have hNsbHi : solB.surfs.length ≤ vkCad3dMaxSurfsProj := by unfold vkCad3dMaxSurfsProj; omega
      have hExHi : extra.length ≤ vkCad3dMaxEvents := by unfold vkCad3dMaxEvents; omega
      have hCapHi : cap ≤ vkCad3dMaxEvents := by unfold vkCad3dMaxEvents; omega
      cs_l64 lEvP; apply vkCad3d_wp_load64 lPrP; apply vkCad3d_wp_load64 lsaPm; cs_l64 lsbPm
      let pairFn (a : VkabSurfModel) := solB.surfs.flatMap fun b => vkCad3dProjectZPairEvents a b
      floop_inv
        (inv := fun (cnt, i, ()) ml =>
          i.toNat ≤ solA.surfs.length ∧
          let acc := (solA.surfs.take i.toNat).flatMap pairFn
          cnt.toNat = acc.length ∧ acc.length ≤ cap ∧
          (∀ k (hk : k < i.toNat) (hkL : k < solA.surfs.length),
            VkabSurfValid (solA.surfs[k]'hkL)) ∧
          (0 < i.toNat → ∀ s ∈ solB.surfs, VkabSurfValid s) ∧
          (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
           VkCad3dRatEventArrayAt evPtr acc ⋆
           VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * acc.length))
             (cap - acc.length) ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) ml)
        (μ := fun (_, i, ()) => solA.surfs.length - i.toNat)
      · fjump
        refine ⟨Nat.zero_le _, rfl, Nat.zero_le _, fun _ hk => by simp at hk,
          fun h0 => by simp at h0, ?_⟩
        rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.flatMap_nil,
          VkCad3dRatEventArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        fperm hMemEq
      · rename_i ml ihI hiLe hCntI hAccLe hAprev hBprev hmI; c0_hfast_nogrp
        · have hiLt : i.toNat < solA.surfs.length := by omega
          have hi1 := vkCad3d_bv64_add1_toNat (x := i) (by omega)
          let accI := (solA.surfs.take i.toNat).flatMap pairFn
          floop_inv
            (inv := fun (cntJ, j, ()) mlJ =>
              j.toNat ≤ solB.surfs.length ∧
              let accJ := accI ++ (solB.surfs.take j.toNat).flatMap
                (vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt))
              cntJ.toNat = accJ.length ∧ accJ.length ≤ cap ∧
              (0 < j.toNat → VkabSurfValid (solA.surfs[i.toNat]'hiLt)) ∧
              (∀ l (hl : l < j.toNat) (hlL : l < solB.surfs.length),
                VkabSurfValid (solB.surfs[l]'hlL)) ∧
              (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
               VkCad3dRatEventArrayAt evPtr accJ ⋆
               VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * accJ.length))
                 (cap - accJ.length) ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) mlJ)
            (μ := fun (_, j, ()) => solB.surfs.length - j.toNat)
          · fjump
            refine ⟨Nat.zero_le _,
              by rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                   List.flatMap_nil, List.append_nil]; exact hCntI,
              by rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                   List.flatMap_nil, List.append_nil]; exact hAccLe,
              fun h0 => by simp at h0, fun _ hl => by simp at hl, ?_⟩
            rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
              List.flatMap_nil, List.append_nil]; exact hmI
          · rename_i mlJ ihJ hjLe hCntJ hAccJLe hAiOk hBprevJ hmJ; c0_hfast_nogrp
            · have hjLt : j.toNat < solB.surfs.length := by omega
              have hj1 := vkCad3d_bv64_add1_toNat (x := j) (by omega)
              let accJ := accI ++ (solB.surfs.take j.toNat).flatMap
                (vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt))
              have hAddrA := vkCad3d_bv64_mul_off saPtr i 128
              have hAddrB := vkCad3d_bv64_mul_off sbPtr j 128
              have hAddrE : evPtr + cntJ * 32#64 = evPtr + BitVec.ofNat 64 (32 * accJ.length) := by
                rw [vkCad3d_bv64_mul_off, hCntJ]
              have hRemBv : (BitVec.ofNat 64 cap - cntJ).toNat = cap - accJ.length := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hCapN]; omega)), hCapN, hCntJ]
              have hSaInfo := hSurfsA i.toNat hiLt; have hSbInfo := hSurfsB j.toNat hjLt
              have hEvPNe := cs_ev_ptr_ne0 hEvNe hCntJ hAccJLe hEvNoWrap
              have hAccJLe' : accJ.length ≤ cap := hAccJLe
              have hJoinJ := cs_evArr_join_cap hAccJLe hmJ
              apply wp_call_of_spec; apply hProj
              dsimp only [vals, Arg.val, vkCad3dProjectZPairSpec]
              refine Or.inr ⟨
                by rw [show saPtr + i * 128 = saPtr + i * 128#64 from rfl, hAddrA]; exact hSaInfo.1,
                by rw [show sbPtr + j * 128 = sbPtr + j * 128#64 from rfl, hAddrB]; exact hSbInfo.1,
                hEvPNe, hPrNe, solA.surfs[i.toNat]'hiLt, solB.surfs[j.toNat]'hjLt,
                VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
                  VkCad3dRatEventArrayAt evPtr accJ ⋆ Eq mR,
                by rw [hRemBv]; omega,
                by rw [show evPtr + cntJ * 32 = evPtr + cntJ * 32#64 from rfl, hRemBv, hAddrE]
                   fperm hmJ,
                fun m1 P hP1 => by
                  have hF1 := (fperm% hP1 : (Eq mR ⋆ _) m1)
                  exact ⟨by rw [show saPtr + i * 128 = saPtr + i * 128#64 from rfl, hAddrA]
                            exact cs_surfRoAt_frame hF1 hSaInfo.2,
                         by rw [show sbPtr + j * 128 = sbPtr + j * 128#64 from rfl, hAddrB]
                            exact cs_surfRoAt_frame hF1 hSbInfo.2⟩,
                fun rcP mP hrcP hIffP hOkP hErrP => ?_⟩
              c0_hfast_nogrp
              · have hRc35 : rcP = 3#64 ∨ rcP = 5#64 := by
                  rcases hrcP with h1 | h3 | h5
                  · exact absurd h1 hc
                  · exact Or.inl h3
                  · exact Or.inr h5
                have hNotOk : ¬ ok := by
                  intro hO
                  have hAOk := hO.2.2.2.2.2.2.1 _ (List.getElem_mem hiLt)
                  have hBOk := hO.2.2.2.2.2.2.2.1 _ (List.getElem_mem hjLt)
                  have hPre := cs_pair_flatMap_prefix_le solA.surfs solB.surfs extra
                    i.toNat j.toNat hiLt hjLt
                  have hLenAll := hO.2.2.2.2.2.2.2.2.2
                  have hFitP : (vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt)
                      (solB.surfs[j.toNat]'hjLt)).length ≤ (BitVec.ofNat 64 cap - cntJ).toNat := by
                    rw [hRemBv]
                    dsimp only [res, vkCad3dCollectXEvents] at hLenAll hPre
                    simp only [List.length_append] at hPre hLenAll
                    dsimp only [accJ, accI, pairFn] at hAccJLe' ⊢
                    simp only [List.length_append] at hAccJLe' ⊢
                    have hRT : (List.flatMap (fun b =>
                        vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt) b)
                        (List.take j.toNat solB.surfs)) = List.flatMap
                          (vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt))
                          (List.take j.toNat solB.surfs) := rfl
                    rw [hRT] at hPre; omega
                  exact hc (hIffP.mpr ⟨hAOk, hBOk, hFitP⟩)
                rw [hErrP hc]; exact hF35.val rcP mlJ hRc35 hNotOk hJoinJ
              · obtain ⟨hAiV, hBjV, hFitP⟩ := hIffP.mp hc
                rw [hRemBv] at hFitP
                let evP := vkCad3dProjectZPairEvents
                  (solA.surfs[i.toNat]'hiLt) (solB.surfs[j.toNat]'hjLt)
                obtain ⟨lEmit, hNewM⟩ := cs_proj_commit hCntJ hAccJLe hCap64 hFitP (hOkP hc)
                have hAccStep : accI ++ (solB.surfs.take (j.toNat + 1)).flatMap
                    (vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt)) = accJ ++ evP := by
                  rw [List.take_succ_eq_append_getElem hjLt, List.flatMap_append,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc]
                cs_l64 lEmit
                apply ihJ _ _ (by dsimp only; omega); dsimp only
                have hLapp : (accJ ++ evP).length = accJ.length + evP.length := List.length_append
                rw [hj1, hAccStep]
                refine ⟨by omega, ?_, by rw [hLapp]; dsimp only [evP] at *; omega,
                  fun _ => hAiV, fun l hl hlL => ?_, hNewM⟩
                · rw [BitVec.toNat_add, hCntJ, vkCad3d_bv64_ofNat_toNat (by omega),
                    Nat.mod_eq_of_lt (by omega), hLapp]
                · by_cases hlj : l = j.toNat; subst hlj; exact hBjV; exact hBprevJ l (by omega) hlL
            · have hjEq : j.toNat = solB.surfs.length := by omega
              have hAiV : VkabSurfValid (solA.surfs[i.toNat]'hiLt) := hAiOk (by omega)
              have hAllB : ∀ s ∈ solB.surfs, VkabSurfValid s := fun s hs => by
                obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hs; exact hBprevJ l (by omega) hl
              have hStepAcc : (solA.surfs.take (i.toNat + 1)).flatMap pairFn =
                  accI ++ (solB.surfs.take j.toNat).flatMap
                    (vkCad3dProjectZPairEvents (solA.surfs[i.toNat]'hiLt)) := by
                rw [hjEq, List.take_length, List.take_succ_eq_append_getElem hiLt,
                  List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              apply ihI _ _ (by dsimp only; omega); dsimp only; rw [hi1, hStepAcc]
              refine ⟨by omega, hCntJ, hAccJLe, fun k hk hkL => ?_, fun _ => hAllB, hmJ⟩
              by_cases hki : k = i.toNat; subst hki; exact hAiV; exact hAprev k (by omega) hkL
        · have hiEq : i.toNat = solA.surfs.length := by omega
          rw [hiEq, List.take_length] at hCntI hAccLe hmI
          let pairEvs := solA.surfs.flatMap pairFn
          exact hF35.val 5#64 ml (Or.inr rfl) (fun h => by
            have hL := h.2.2.2.2.2.2.2.2.2
            have hSub := cs_ev_sub_cap hCntI hAccLe hCap64
            have hC64 : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt hCap64
            dsimp only [res, vkCad3dCollectXEvents, pairEvs, pairFn] at hL hSub ⊢
            rw [List.length_append] at hL; omega) (cs_evArr_join_cap hAccLe hmI)
        · rename_i hIdone
          have hiEq : i.toNat = solA.surfs.length := by omega
          have hAllA : ∀ s ∈ solA.surfs, VkabSurfValid s := fun s hs => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs; exact hAprev k (by omega) hk
          have hAllB : ∀ s ∈ solB.surfs, VkabSurfValid s := hBprev (by omega)
          rw [hiEq, List.take_length] at hCntI hAccLe hmI
          let pairEvs := solA.surfs.flatMap pairFn
          have hSub := cs_ev_sub_cap hCntI hAccLe hCap64
          have hC64 : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt hCap64
          have hFitAll : pairEvs.length + extra.length ≤ cap := by
            dsimp only [pairEvs]; rw [hSub] at hc; omega
          floop_inv
            (inv := fun (cntK, k, ()) mlK =>
              k.toNat ≤ extra.length ∧ cntK.toNat = pairEvs.length + k.toNat ∧
              (∀ t (ht : t < k.toNat) (htL : t < extra.length),
                vkCad3dRatEventValid (extra[t]'htL)) ∧
              (VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
               VkCad3dRatEventArrayAt evPtr (pairEvs ++ extra.take k.toNat) ⋆
               VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (pairEvs.length + k.toNat)))
                 (cap - (pairEvs.length + k.toNat)) ⋆ VkCad3dProjInfoSlot projPtr ⋆ Eq mR) mlK)
            (μ := fun (_, k, ()) => extra.length - k.toNat)
          · fjump
            refine ⟨Nat.zero_le _, by rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                                      exact hCntI,
              fun _ ht => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at ht; omega, ?_⟩
            rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.append_nil,
              Nat.add_zero]; exact hmI
          · rename_i mlK ihK hkLe hCntK hExPrev hmK; c0_hfast_nogrp
            · have hkLt : k.toNat < extra.length := by omega
              have hk1 := vkCad3d_bv64_add1_toNat (x := k) (by omega)
              have hc1 := vkCad3d_bv64_add1_toNat (x := cntK) (by omega)
              have hAccLen : (pairEvs ++ extra.take k.toNat).length = pairEvs.length + k.toNat := by
                rw [List.length_append, List.length_take_of_le (by omega)]
              have hJoinK := cs_evArr_join_cap (cap := cap) (by rw [hAccLen]; omega)
                (by rw [hAccLen]; exact hmK)
              rcases hExRoR k.toNat hkLt with
                ⟨hNumR, hDen64, hMsk64, hKnd64, lNum, lDen, lMsk, lKnd⟩
              have hFrK := (fperm% hmK : (Eq mR ⋆ _) mlK)
              have hDenN := vkCad3d_bv64_ofNat_toNat hDen64
              have hDenMaxN : (1048576 : BitVec 64).toNat = 1048576 :=
                vkCad3d_bv64_ofNat_toNat (by decide)
              have hDenM : (extra[k.toNat]'hkLt).den % 2 ^ 64 = (extra[k.toNat]'hkLt).den :=
                Nat.mod_eq_of_lt hDen64
              rw [← vkCad3d_bv64_mul_off exPtr k 32] at lNum lDen lMsk lKnd
              let ek := extra[k.toNat]'hkLt
              cs_l64 loadVal_frame hFrK lNum
              apply vkCad3d_wp_load64 (loadVal_frame hFrK lDen)
              sym =>
              fsteps_nogrp
              · ftactic =>
                  have h0 : ek.den = 0 := by
                    have := congrArg BitVec.toNat hc; rw [hDenN] at this; exact this
                  exact hF35.val 3#64 mlK (Or.inl rfl) (fun h => by
                    have := (h.2.2.2.2.2.2.2.2.1 ek (List.getElem_mem hkLt)).1; omega) hJoinK
              · ftactic =>
                  exact hF35.val 3#64 mlK (Or.inl rfl) (fun h => by
                    have := (h.2.2.2.2.2.2.2.2.1 ek (List.getElem_mem hkLt)).2.1
                    dsimp only [ek] at this; unfold vkCad3dMaxDen at this; omega) hJoinK
              · ftactic =>
                  exact hF35.val 3#64 mlK (Or.inl rfl) (fun h => by
                    exact cs_num_shift_fail hNumR hc
                      (h.2.2.2.2.2.2.2.2.1 ek (List.getElem_mem hkLt)).2.2) hJoinK
              ftactic =>
              rename_i hDenNe0 hDenLe0
              have hDenLo : 1 ≤ ek.den := Nat.pos_of_ne_zero fun h0 => hDenNe0 (by rw [h0]; rfl)
              have hDenHi : ek.den ≤ vkCad3dMaxDen := by
                dsimp only [ek]; unfold vkCad3dMaxDen; omega
              have hNumB := cs_num_shift_ok hNumR hc
              clear hc hDenLe0 hDenNe0 hDenMaxN hDenM
              have hEkVal : vkCad3dRatEventValid ek := ⟨hDenLo, hDenHi, hNumB.1, hNumB.2⟩
              obtain ⟨s0, s1, s2, s3, ⟨P1, hP1⟩, ⟨P2, hP2⟩, hm3⟩ := cs_ev_write_at (evPtr := evPtr)
                (posBv := cntK) (acc := pairEvs ++ extra.take k.toNat) (cap := cap) ek
                (by rw [hAccLen]; exact hCntK) (by rw [hAccLen]; omega)
                ⟨hNumR, hDen64, hMsk64, hKnd64⟩
                (R := VkCad3dEventBufAt bufPtr evPtr projPtr cap initCnt p0 p1 ⋆
                  VkCad3dProjInfoSlot projPtr ⋆ Eq mR) (by rw [hAccLen]; fperm hmK)
              cs_s64 s0; cs_s64 s1
              cs_l64 loadVal_frame (fperm% hP1 : (Eq mR ⋆ _) _) lMsk; cs_s64 s2
              cs_l64 loadVal_frame (fperm% hP2 : (Eq mR ⋆ _) _) lKnd; cs_s64 s3
              apply ihK _ _ (by dsimp only; omega); dsimp only; rw [hk1, hc1]
              refine ⟨by omega, by omega, fun t ht htL => ?_, ?_⟩
              · by_cases htk : t = k.toNat; subst htk; exact hEkVal; exact hExPrev t (by omega) htL
              · have hTk : pairEvs ++ extra.take (k.toNat + 1) =
                    (pairEvs ++ extra.take k.toNat) ++ [ek] := by
                  rw [List.take_succ_eq_append_getElem hkLt, List.append_assoc]
                rw [← hTk, hAccLen] at hm3
                rw [show pairEvs.length + (k.toNat + 1) = pairEvs.length + k.toNat + 1 by omega]
                fperm hm3
            · have hkEq : k.toNat = extra.length := by omega
              rw [hkEq] at hCntK; rw [hkEq, List.take_length] at hmK
              have hAllEx : ∀ e ∈ extra, vkCad3dRatEventValid e := fun e he => by
                obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he; exact hExPrev t (by omega) ht
              have hResLen : res.length = pairEvs.length + extra.length := List.length_append
              have hCntEq : cntK = BitVec.ofNat 64 res.length := BitVec.eq_of_toNat_eq
                (by rw [hCntK, ← hResLen, vkCad3d_bv64_ofNat_toNat (by omega)])
              obtain ⟨stCnt, hmCnt⟩ := cs_evBuf_store_cnt (newCnt := res.length) (by omega)
                (fperm% hmK : (VkCad3dEventBufAt bufPtr _ _ _ _ _ _ ⋆ _) mlK)
              rw [hCntEq]; cs_s64 stCnt
              rw [← hResLen] at hmCnt
              have hmW := vkCad3d_sep_eq_weaken (fperm% hmCnt :
                ((VkCad3dEventBufAt bufPtr evPtr projPtr cap res.length p0 p1 ⋆
                  VkCad3dRatEventArrayAt evPtr res ⋆
                  VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * res.length))
                    (cap - res.length) ⋆ VkCad3dProjInfoSlot projPtr) ⋆ Eq mR) _) hRm
              exact hHold.val 1#64 _ (Or.inl rfl)
                ⟨fun _ => ⟨hNsaLo, hNsaHi, hNsbLo, hNsbHi, hExHi, hCapHi,
                   hAllA, hAllB, hAllEx, by omega⟩, fun _ => rfl⟩
                (fun _ => by fperm hmW) (fun h => absurd rfl h)
    · intro _Jex hJex; c0_hfast_nogrp
      · exact absurd hc (hExNe (by omega))
      · exact hJex _ _ rfl
      · exact hJex _ _ rfl

#assert_std3 vkCad3d_collect_x_events_wp

/-! ## 3. Function `9`: `vkCad3d_sort_dedup_events_wp` (Exact 128-Bit In-Place Sort & Dedup) -/

private theorem cs_ratEventValid_inRange {e : VkCad3dRatEventModel} (h : vkCad3dRatEventValid e) :
    vkCad3dInI64 e.num ∧ vkCad3dInI64 (e.den : Int) ∧ e.den < 2 ^ 64 ∧
    (BitVec.ofNat 64 e.den).toInt = (e.den : Int) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  unfold vkCad3dMaxDen vkCad3dMaxNum at *
  refine ⟨by unfold vkCad3dInI64; omega, by unfold vkCad3dInI64; omega, by omega, ?_⟩
  rw [show BitVec.ofNat 64 e.den = BitVec.ofInt 64 (e.den : Int) from rfl]
  exact vkCad3d_bv64_ofInt_toInt (by unfold vkCad3dInI64; omega)

private theorem cs_swapEv_len (xs : List VkCad3dRatEventModel) (i j : Nat) :
    (vkCad3dSwapEv xs i j).length = xs.length := by
  unfold vkCad3dSwapEv; simp

private theorem cs_swapEv_mem (xs : List VkCad3dRatEventModel) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length)
    (hV : ∀ e ∈ xs, vkCad3dRatEventValid e) :
    ∀ e ∈ vkCad3dSwapEv xs i j, vkCad3dRatEventValid e := by
  intro e he
  unfold vkCad3dSwapEv at he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  simp only [List.length_set] at hk
  by_cases hkj : k = j
  · subst hkj; rw [List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hV _ (List.getElem_mem hi)
  · rw [List.getElem_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact hV _ (List.getElem_mem hj)
    · rw [List.getElem_set_ne (Ne.symm hki)]; exact hV _ (List.getElem_mem hk)

private theorem cs_insertDown_len (xs : List VkCad3dRatEventModel) (j : Nat) :
    (vkCad3dInsertDownEv xs j).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ k ih =>
      unfold vkCad3dInsertDownEv; dsimp only; split
      · rw [ih, cs_swapEv_len]
      · rfl

private theorem cs_insertDown_val (xs : List VkCad3dRatEventModel) (j : Nat)
    (hj : j < xs.length) (hV : ∀ e ∈ xs, vkCad3dRatEventValid e) :
    ∀ e ∈ vkCad3dInsertDownEv xs j, vkCad3dRatEventValid e := by
  induction j generalizing xs with
  | zero => exact hV
  | succ k ih =>
      unfold vkCad3dInsertDownEv; dsimp only; split
      · exact ih _ (by rw [cs_swapEv_len]; omega) (cs_swapEv_mem xs k (k + 1) (by omega) hj hV)
      · exact hV

private theorem cs_sortAux_len (xs : List VkCad3dRatEventModel) (i rem : Nat) :
    (vkCad3dSortEventsAux xs i rem).length = xs.length := by
  induction rem generalizing xs i with
  | zero => rfl
  | succ r ih => unfold vkCad3dSortEventsAux; rw [ih, cs_insertDown_len]

private theorem cs_sortAux_step (xs : List VkCad3dRatEventModel) (i rem : Nat) :
    vkCad3dSortEventsAux (vkCad3dInsertDownEv xs i) (i + 1) rem =
      vkCad3dSortEventsAux xs i (rem + 1) := rfl

private theorem cs_dedup_append (acc xs ys : List VkCad3dRatEventModel) :
    vkCad3dDedupEventsAux acc (xs ++ ys) =
      vkCad3dDedupEventsAux (vkCad3dDedupEventsAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x r ih =>
      simp only [List.cons_append, vkCad3dDedupEventsAux]
      cases hL : acc.getLast? with
      | none => exact ih [x]
      | some last =>
          dsimp only; split
          · exact ih _
          · exact ih _

private theorem cs_dedup_nonempty (a ys : List VkCad3dRatEventModel)
    (h : 0 < a.length ∨ 0 < ys.length) : 0 < (vkCad3dDedupEventsAux a ys).length := by
  induction ys generalizing a with
  | nil => rcases h with h | h; exact h; simp at h
  | cons y r ih =>
      unfold vkCad3dDedupEventsAux
      cases a.getLast? with
      | none => exact ih [y] (Or.inl (by simp))
      | some last =>
          dsimp only; split
          · exact ih _ (Or.inl (by simp))
          · exact ih _ (Or.inl (by simp))

private theorem cs_dedup_take_succ {xs : List VkCad3dRatEventModel} {i : Nat}
    (hi : i < xs.length) (hPos : 0 < i) :
    let acc := vkCad3dDedupEventsAux [] (xs.take i)
    let e := xs[i]'hi
    0 < acc.length ∧
    vkCad3dDedupEventsAux [] (xs.take (i + 1)) =
      let last := acc[acc.length - 1]'(by
        have hP : 0 < acc.length := cs_dedup_nonempty [] (xs.take i)
          (Or.inr (by rw [List.length_take_of_le (by omega)]; exact hPos))
        omega)
      if vkCad3dRatEventCmp last e = 0 then
        acc.set (acc.length - 1) { last with srcMask := last.srcMask ||| e.srcMask }
      else acc ++ [e] := by
  have hAccPos : 0 < (vkCad3dDedupEventsAux [] (xs.take i)).length :=
    cs_dedup_nonempty [] (xs.take i)
      (Or.inr (by rw [List.length_take_of_le (by omega)]; exact hPos))
  refine ⟨hAccPos, ?_⟩
  rw [List.take_succ_eq_append_getElem hi, cs_dedup_append]
  let acc := vkCad3dDedupEventsAux [] (xs.take i)
  have hAccPos' : 0 < acc.length := hAccPos
  have hLastEq : acc.getLast? = some (acc[acc.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hStep : vkCad3dDedupEventsAux acc [xs[i]'hi] =
      if vkCad3dRatEventCmp (acc[acc.length - 1]'(by omega)) (xs[i]'hi) = 0 then
        acc.dropLast ++ [{ acc[acc.length - 1]'(by omega) with
          srcMask := (acc[acc.length - 1]'(by omega)).srcMask ||| (xs[i]'hi).srcMask }]
      else acc ++ [xs[i]'hi] := by
    unfold vkCad3dDedupEventsAux; rw [hLastEq]; dsimp only
    split <;> rfl
  rw [hStep]; dsimp only
  split
  · have hLenEq : (acc.dropLast ++ [{ acc[acc.length - 1]'(by omega) with
        srcMask := (acc[acc.length - 1]'(by omega)).srcMask ||| (xs[i]'hi).srcMask }]).length =
        (acc.set (acc.length - 1) { acc[acc.length - 1]'(by omega) with
          srcMask := (acc[acc.length - 1]'(by omega)).srcMask ||| (xs[i]'hi).srcMask }).length := by
      rw [List.length_append, List.length_dropLast, List.length_singleton, List.length_set]; omega
    apply List.ext_getElem hLenEq
    intro k hk1 hk2
    by_cases hkl : k < acc.length - 1
    · rw [List.getElem_append_left (by rw [List.length_dropLast]; omega), List.getElem_dropLast,
        List.getElem_set_ne (by omega)]
    · have hke : k = acc.length - 1 := by simp only [List.length_set] at hk2; omega
      subst hke
      rw [List.getElem_append_right (by rw [List.length_dropLast]; omega), List.getElem_set_self]
      simp [List.length_dropLast]
  · rfl

private theorem cs_bv64_or_toNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (a ||| b) ∧
    (a ||| b) < 2 ^ 64 := by
  have hlt : (a ||| b) < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  refine ⟨BitVec.eq_of_toNat_eq ?_, hlt⟩
  rw [BitVec.toNat_or, vkCad3d_bv64_ofNat_toNat ha, vkCad3d_bv64_ofNat_toNat hb,
    vkCad3d_bv64_ofNat_toNat hlt]

/-- 9. `brep_vkcad3d_sort_dedup_events`: exact 128-bit in-place sort & deduplication. -/
private theorem cs_insert_swap_step {cur : List VkCad3dRatEventModel} {j : Nat}
    (hjPos : 0 < j) (hjLt : j < cur.length) :
    let eP := cur[j - 1]'(by omega); let eC := cur[j]'hjLt
    (cur.set (j - 1) eC).set j eP = vkCad3dSwapEv cur (j - 1) j ∧
    (0 < vkCad3dRatEventCmp eP eC →
      vkCad3dInsertDownEv (vkCad3dSwapEv cur (j - 1) j) (j - 1) = vkCad3dInsertDownEv cur j) ∧
    (¬ 0 < vkCad3dRatEventCmp eP eC →
      vkCad3dInsertDownEv cur 0 = vkCad3dInsertDownEv cur j) := by
  have hjmLt : j - 1 < cur.length := by omega
  have hjS : j = (j - 1).succ := by omega
  have hStep : vkCad3dInsertDownEv cur j =
      if vkCad3dRatEventCmp (cur[j - 1]'hjmLt) (cur[j]'hjLt) > 0 then
        vkCad3dInsertDownEv (vkCad3dSwapEv cur (j - 1) j) (j - 1)
      else cur := by
    have hRhs : vkCad3dInsertDownEv cur j = vkCad3dInsertDownEv cur (j - 1).succ :=
      congrArg (vkCad3dInsertDownEv cur) hjS
    rw [hRhs]; dsimp only [vkCad3dInsertDownEv]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjmLt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j - 1 + 1 < cur.length),
      show cur[j - 1 + 1]'(by omega) = cur[j]'hjLt by congr 1; omega,
      show j - 1 + 1 = j by omega]; rfl
  refine ⟨by unfold vkCad3dSwapEv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjmLt,
               List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl,
    fun hGt => by rw [hStep]; simp [hGt],
    fun hLe => by rw [hStep]; simp [hLe, vkCad3dInsertDownEv]⟩

private theorem cs_load_eC_from_drop {evPtr j : BitVec 64} {cur : List VkCad3dRatEventModel}
    {PX RX : Mem 64 → Prop} {mX : Mem 64} (hjPos : 0 < j.toNat) (hjLt : j.toNat < cur.length)
    (hX : (PX ⋆ (VkCad3dRatEventArrayAt evPtr (cur.take (j.toNat - 1)) ⋆
      VkCad3dRatEventArrayAt (evPtr + BitVec.ofNat 64 (32 * (j.toNat - 1 + 1)))
        (cur.drop (j.toNat - 1 + 1)) ⋆ RX)) mX) :
    let eC := cur[j.toNat]'hjLt
    loadVal mX i64 (evPtr + j * 32#64 + 8#64) = some (BitVec.ofNat 64 eC.den) ∧
    loadVal mX i64 (evPtr + j * 32#64 + 16#64) = some (BitVec.ofNat 64 eC.srcMask) ∧
    loadVal mX i64 (evPtr + j * 32#64 + 24#64) = some (BitVec.ofNat 64 eC.kind) := by
  have hDropJ : cur.drop (j.toNat - 1 + 1) = (cur[j.toNat]'hjLt) :: cur.drop (j.toNat + 1) := by
    rw [show j.toNat - 1 + 1 = j.toNat by omega]; exact List.drop_eq_getElem_cons hjLt
  rw [hDropJ, show j.toNat - 1 + 1 = j.toNat by omega] at hX
  dsimp only [VkCad3dRatEventArrayAt] at hX
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hC⟩, hR1⟩ :=
    sep_iff.mp (fperm% hX : (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * j.toNat)) _ ⋆ _) mX)
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR1⟩
  let pJ := evPtr + BitVec.ofNat 64 (32 * j.toNat); rw [vkCad3d_bv64_mul_off]
  exact ⟨loadVal_cell64 (fperm% hF : (cell64 (pJ + 8#64) _ ⋆ _) mX),
    loadVal_cell64 (fperm% hF : (cell64 (pJ + 16#64) _ ⋆ _) mX),
    loadVal_cell64 (fperm% hF : (cell64 (pJ + 24#64) _ ⋆ _) mX)⟩

private theorem cs_evAt_to_ro {evPtr i3 : BitVec 64} {eCur : VkCad3dRatEventModel}
    {P : Mem 64 → Prop} {ml3 : Mem 64}
    (hm : (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆ P) ml3) :
    VkCad3dRatEventRoAt (evPtr + i3 * 32#64) eCur ml3 := by
  rw [vkCad3d_bv64_mul_off]
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, a3, a4, hC⟩, hR1⟩ := sep_iff.mp hm
  have hF := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR1⟩
  let pC := evPtr + BitVec.ofNat 64 (32 * i3.toNat)
  exact ⟨a1, a2, a3, a4,
    loadVal_cell64 (fperm% hF : (cell64 pC _ ⋆ _) ml3),
    loadVal_cell64 (fperm% hF : (cell64 (pC + 8#64) _ ⋆ _) ml3),
    loadVal_cell64 (fperm% hF : (cell64 (pC + 16#64) _ ⋆ _) ml3),
    loadVal_cell64 (fperm% hF : (cell64 (pC + 24#64) _ ⋆ _) ml3)⟩

private theorem cs_dedup_copy_mem {bufPtr evPtr projPtr w i3 : BitVec 64}
    {cap nEvs p0 p1 : Nat} {acc xs : List VkCad3dRatEventModel} {R : Mem 64 → Prop} {ml3 : Mem 64}
    (hwLo : 1 ≤ w.toNat) (hwiLe : w.toNat ≤ i3.toNat) (hi3Lt : i3.toNat < xs.length)
    (hAccLen : acc.length = w.toNat)
    (hCurRo : VkCad3dRatEventRoAt (evPtr + i3 * 32#64) (xs[i3.toNat]'hi3Lt) ml3)
    (hm3 : (VkCad3dEventBufAt bufPtr evPtr projPtr cap nEvs p0 p1 ⋆
      VkCad3dRatEventArrayAt evPtr acc ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * w.toNat)) (i3.toNat - w.toNat) ⋆
      (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) (xs[i3.toNat]'hi3Lt) ⋆
       VkCad3dRatEventArrayAt (evPtr + BitVec.ofNat 64 (32 * (i3.toNat + 1)))
         (xs.drop (i3.toNat + 1))) ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length)) (cap - xs.length) ⋆ R) ml3) :
    let eCur := xs[i3.toNat]'hi3Lt; let p := evPtr + w * 32#64
    let m0 := storeMem ml3 i64 p (BitVec.ofInt 64 eCur.num)
    let m1 := storeMem m0 i64 (p + 8#64) (BitVec.ofNat 64 eCur.den)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 eCur.srcMask)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 eCur.kind)
    storeOk ml3 i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    loadVal m0 i64 (evPtr + i3 * 32#64 + 8#64) = some (BitVec.ofNat 64 eCur.den) ∧
    loadVal m1 i64 (evPtr + i3 * 32#64 + 16#64) = some (BitVec.ofNat 64 eCur.srcMask) ∧
    loadVal m2 i64 (evPtr + i3 * 32#64 + 24#64) = some (BitVec.ofNat 64 eCur.kind) ∧
    (VkCad3dEventBufAt bufPtr evPtr projPtr cap nEvs p0 p1 ⋆
     VkCad3dRatEventArrayAt evPtr (acc ++ [eCur]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (w.toNat + 1)))
       (i3.toNat + 1 - (w.toNat + 1)) ⋆
     VkCad3dRatEventArrayAt (evPtr + BitVec.ofNat 64 (32 * (i3.toNat + 1)))
       (xs.drop (i3.toNat + 1)) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length)) (cap - xs.length) ⋆ R) m3 := by
  let eCur := xs[i3.toNat]'hi3Lt; have _ := hwLo
  by_cases hwi : w.toNat = i3.toNat
  · have hWptr : evPtr + w * 32#64 = evPtr + BitVec.ofNat 64 (32 * i3.toNat) := by
      rw [vkCad3d_bv64_mul_off, hwi]
    have hIptr : evPtr + i3 * 32#64 = evPtr + w * 32#64 := by rw [vkCad3d_bv64_mul_off, hWptr]
    obtain ⟨mE, mRest, hu, hdj, ⟨a1, a2, a3, a4, hC⟩, hRest⟩ := sep_iff.mp
      (fperm% hm3 : (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆ _) ml3)
    have hSp := sep_iff.mpr ⟨mE, mRest, hu, hdj, hC, hRest⟩; rw [← hWptr] at hSp
    obtain ⟨s0, hm0⟩ := store_cell64 (BitVec.ofInt 64 eCur.num)
      (fperm% hSp : (cell64 (evPtr + w * 32#64) _ ⋆ _) ml3)
    obtain ⟨s1, hm1⟩ := store_cell64 (BitVec.ofNat 64 eCur.den)
      (fperm% hm0 : (cell64 (evPtr + w * 32#64 + 8#64) _ ⋆ _) _)
    obtain ⟨s2, hm2'⟩ := store_cell64 (BitVec.ofNat 64 eCur.srcMask)
      (fperm% hm1 : (cell64 (evPtr + w * 32#64 + 16#64) _ ⋆ _) _)
    obtain ⟨s3, hm3'⟩ := store_cell64 (BitVec.ofNat 64 eCur.kind)
      (fperm% hm2' : (cell64 (evPtr + w * 32#64 + 24#64) _ ⋆ _) _)
    refine ⟨s0, s1, s2, s3,
      by rw [hIptr]; exact loadVal_cell64 (fperm% hm0 : (cell64 (_ + 8#64) _ ⋆ _) _),
      by rw [hIptr]; exact loadVal_cell64 (fperm% hm1 : (cell64 (_ + 16#64) _ ⋆ _) _),
      by rw [hIptr]; exact loadVal_cell64 (fperm% hm2' : (cell64 (_ + 24#64) _ ⋆ _) _), ?_⟩
    obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm3' :
      ((cell64 (evPtr + w * 32#64) _ ⋆ cell64 (evPtr + w * 32#64 + 8#64) _ ⋆
        cell64 (evPtr + w * 32#64 + 16#64) _ ⋆ cell64 (evPtr + w * 32#64 + 24#64) _) ⋆ _) _)
    have hAt : VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * acc.length)) eCur ma := by
      rw [hAccLen, ← vkCad3d_bv64_mul_off]; exact ⟨a1, a2, a3, a4, hCa⟩
    have hBack := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩
    rw [show i3.toNat - w.toNat = 0 by omega] at hBack
    rw [cs_evArr_snoc, show i3.toNat + 1 - (w.toNat + 1) = 0 by omega]
    dsimp only [VkCad3dRatEventSlots] at hBack ⊢; fperm hBack
  · have hwiLt : w.toNat < i3.toNat := by omega
    have hmU := hm3
    rw [vkCad3d_gen_slots_uncons (base := evPtr) (s := 32) (Sl := fun p => VkCad3dWord64Slots p 4)
      (S := VkCad3dRatEventSlots) (fun _ _ => rfl) (k := w.toNat) (cap := i3.toNat) hwiLt] at hmU
    have hWptr : evPtr + w * 32#64 = evPtr + BitVec.ofNat 64 (32 * w.toNat) :=
      vkCad3d_bv64_mul_off evPtr w 32
    rw [← hWptr] at hmU
    obtain ⟨s0, s1, s2, s3, ⟨P0, hP0⟩, ⟨P1, hP1⟩, ⟨P2, hP2⟩, hm3'⟩ := cs_word4_store
      (BitVec.ofInt 64 eCur.num) (BitVec.ofNat 64 eCur.den) (BitVec.ofNat 64 eCur.srcMask)
      (BitVec.ofNat 64 eCur.kind)
      (R := VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆
        (VkCad3dEventBufAt bufPtr evPtr projPtr cap nEvs p0 p1 ⋆
         VkCad3dRatEventArrayAt evPtr acc ⋆
         VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (w.toNat + 1)))
           (i3.toNat - (w.toNat + 1)) ⋆
         VkCad3dRatEventArrayAt (evPtr + BitVec.ofNat 64 (32 * (i3.toNat + 1)))
           (xs.drop (i3.toNat + 1)) ⋆
         VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length)) (cap - xs.length) ⋆ R))
      (fperm% hmU)
    have hL : ∀ {mX} {FX : Mem 64 → Prop},
        (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆ FX) mX →
        loadVal mX i64 (evPtr + i3 * 32#64 + 8#64) = some (BitVec.ofNat 64 eCur.den) ∧
        loadVal mX i64 (evPtr + i3 * 32#64 + 16#64) = some (BitVec.ofNat 64 eCur.srcMask) ∧
        loadVal mX i64 (evPtr + i3 * 32#64 + 24#64) = some (BitVec.ofNat 64 eCur.kind) := fun hX =>
      let r := cs_evAt_to_ro hX; ⟨r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩
    refine ⟨s0, s1, s2, s3, (hL (fperm% hP0)).1, (hL (fperm% hP1)).2.1, (hL (fperm% hP2)).2.2, ?_⟩
    obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm3' :
      ((cell64 (evPtr + w * 32#64) _ ⋆ cell64 (evPtr + w * 32#64 + 8#64) _ ⋆
        cell64 (evPtr + w * 32#64 + 16#64) _ ⋆ cell64 (evPtr + w * 32#64 + 24#64) _) ⋆ _) _)
    have hAt : VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * acc.length)) eCur ma := by
      rw [hAccLen, ← hWptr]; exact ⟨hCurRo.1, hCurRo.2.1, hCurRo.2.2.1, hCurRo.2.2.2.1, hCa⟩
    have hM1 := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩
    obtain ⟨mC, mRest, huC, hdjC, hEC, hRestC⟩ := sep_iff.mp
      (fperm% hM1 : (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆ _) _)
    have hSl1 : VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) 1 mC := by
      simp only [VkCad3dRatEventSlots]; have h0 := cs_ev_to_slot _ _ _ hEC; fperm h0
    have hM2 := sep_iff.mpr ⟨mC, mRest, huC, hdjC, hSl1, hRestC⟩
    have hPtrM : evPtr + BitVec.ofNat 64 (32 * (w.toNat + 1)) +
        BitVec.ofNat 64 (32 * (i3.toNat - (w.toNat + 1))) =
        evPtr + BitVec.ofNat 64 (32 * i3.toNat) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add,
        show w.toNat + 1 + (i3.toNat - (w.toNat + 1)) = i3.toNat by omega]
    rw [cs_evArr_snoc, show i3.toNat + 1 - (w.toNat + 1) = (i3.toNat - (w.toNat + 1)) + 1 by omega,
      cs_evSlots_add, hPtrM]; fperm hM2

private theorem cs_dedup_merge_slot {evPtr : BitVec 64} {w i3 : BitVec 64}
    {eCur : VkCad3dRatEventModel} {P : Mem 64 → Prop} {m : Mem 64} (hwiLe : w.toNat ≤ i3.toNat)
    (hm : (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * w.toNat)) (i3.toNat - w.toNat) ⋆ P) m) :
    (VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * w.toNat))
      (i3.toNat + 1 - w.toNat) ⋆ P) m := by
  obtain ⟨mC, mRest, hu, hdj, hEC, hRest⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆
      (VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * w.toNat)) (i3.toNat - w.toNat) ⋆ P)) m)
  have hSl1 : VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) 1 mC := by
    simp only [VkCad3dRatEventSlots]; have h0 := cs_ev_to_slot _ _ _ hEC; fperm h0
  have hM1 := sep_iff.mpr ⟨mC, mRest, hu, hdj, hSl1, hRest⟩
  have hPtrM : evPtr + BitVec.ofNat 64 (32 * w.toNat) +
      BitVec.ofNat 64 (32 * (i3.toNat - w.toNat)) = evPtr + BitVec.ofNat 64 (32 * i3.toNat) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add,
      show w.toNat + (i3.toNat - w.toNat) = i3.toNat by omega]
  rw [show i3.toNat + 1 - w.toNat = (i3.toNat - w.toNat) + 1 by omega, cs_evSlots_add, hPtrM]
  fperm hM1

public theorem vkCad3d_sort_dedup_events_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkcad3d_cmp_mul128" vkCad3dCmpMul128Spec) :
    ∀ xs m Q X, vkCad3dSortDedupEventsSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_sort_dedup_events.body xs m Q X := by
  dsimp [brep_vkcad3d_sort_dedup_events, vkCad3dSortDedupEventsSpec]
  rintro ⟨bufPtr, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ | ⟨hBufNe, evPtr, projPtr, evs, cap, p0, p1, R, hEvNe, hLeCap, hCap58, hMem, hQ⟩)
  · unfold Func.wp brep_vkcad3d_sort_dedup_events_body; sym => fsteps_nogrp
  · let res := vkCad3dSortDedupEvents evs
    let ok := 1 ≤ evs.length ∧ cap ≤ vkCad3dMaxEvents ∧ ∀ e ∈ evs, vkCad3dRatEventValid e
    have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64) → (rc = 1#64 ↔ ok) →
        (rc = 1#64 →
          (VkCad3dEventBufAt bufPtr evPtr projPtr cap res.length p0 p1 ⋆
           VkCad3dRatEventArrayAt evPtr res ⋆
           VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * res.length))
             (cap - res.length) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : VkCad3dHold (¬ ok → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (Or.inr rfl)
        (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)
        (fun h => absurd h (by decide)) (fun _ => rfl)⟩
    obtain ⟨hCap64, hCnt64, lEvP, lCap, lCnt, _⟩ :=
      cs_evBuf_loads
        (fperm% hMem : (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆ _) m)
    have hCapN := vkCad3d_bv64_ofNat_toNat hCap64
    have hCntN := vkCad3d_bv64_ofNat_toNat hCnt64
    unfold Func.wp brep_vkcad3d_sort_dedup_events_body; c0_hfast_nogrp
    · exact absurd hc hBufNe
    cs_l64 lEvP; (· exact absurd hc hEvNe)
    cs_l64 lCnt; cs_l64 lCap
    · have h0 : evs.length = 0 := by
        have := congrArg BitVec.toNat hc; rw [hCntN] at this; exact this
      exact hF3.val fun h => by omega
    · rw [Nat.mod_eq_of_lt hCap64, Nat.mod_eq_of_lt hCnt64] at hc; omega
    · rw [show (2048 : BitVec 64).toNat = 2048 from rfl, Nat.mod_eq_of_lt hCap64] at hc
      exact hF3.val fun h => by have := h.2.1; unfold vkCad3dMaxEvents at this; omega
    rename_i _ hNe0 _
    rw [show (2048 : BitVec 64).toNat = 2048 from rfl, Nat.mod_eq_of_lt hCap64] at hc
    have hEvsPos : 1 ≤ evs.length := Nat.pos_of_ne_zero fun h0 => hNe0 (by rw [h0]; rfl)
    have hCapMax : cap ≤ vkCad3dMaxEvents := by unfold vkCad3dMaxEvents; omega
    cs_l64 lEvP
    -- Loop 1: validate all `evs[0..n-1]`
    floop_inv
      (inv := fun (i, ()) ml => ml = m ∧ i.toNat ≤ evs.length ∧
        ∀ k (hk : k < i.toNat) (hkL : k < evs.length), vkCad3dRatEventValid (evs[k]'hkL))
      (μ := fun (i, ()) => evs.length - i.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk => by simp at hk⟩
    · rename_i ih1 hiLe hPrev1; c0_hfast_nogrp
      · have hiLt : i.toNat < evs.length := by omega
        have hi1 := vkCad3d_bv64_add1_toNat (x := i) (by omega)
        rcases cs_evArr_load hiLt (fperm% hMem : (VkCad3dRatEventArrayAt evPtr evs ⋆ _) m)
          with ⟨hNumR, hDen64, _, _, lNum, lDen, _, _⟩
        have hDenN := vkCad3d_bv64_ofNat_toNat hDen64
        have hDenMaxN : (1048576 : BitVec 64).toNat = 1048576 :=
          vkCad3d_bv64_ofNat_toNat (by decide)
        have hDenM : (evs[i.toNat]'hiLt).den % 2 ^ 64 = (evs[i.toNat]'hiLt).den :=
          Nat.mod_eq_of_lt hDen64
        rw [← vkCad3d_bv64_mul_off evPtr i 32] at lNum lDen
        cs_l64 lNum
        apply vkCad3d_wp_load64 lDen
        sym =>
        fsteps_nogrp
        · ftactic =>
            have h0 : (evs[i.toNat]'hiLt).den = 0 := by
              have := congrArg BitVec.toNat hc; rw [hDenN] at this; exact this
            exact hF3.val fun h => by have := (h.2.2 _ (List.getElem_mem hiLt)).1; omega
        · ftactic =>
            exact hF3.val fun h => by
              have := (h.2.2 _ (List.getElem_mem hiLt)).2.1; unfold vkCad3dMaxDen at this; omega
        · ftactic =>
            exact hF3.val fun h => cs_num_shift_fail hNumR hc
              (h.2.2 _ (List.getElem_mem hiLt)).2.2
        · ftactic => rw [hi1]; omega
        · ftactic =>
            rename_i hDenNe0 hDenLe0
            have hDenLo : 1 ≤ (evs[i.toNat]'hiLt).den :=
              Nat.pos_of_ne_zero fun h0 => hDenNe0 (by rw [h0]; rfl)
            have hDenHi : (evs[i.toNat]'hiLt).den ≤ vkCad3dMaxDen := by unfold vkCad3dMaxDen; omega
            have hNumB := cs_num_shift_ok hNumR hc
            clear hc hDenLe0 hDenNe0 hDenMaxN hDenM
            rw [hi1]
            refine ⟨rfl, by omega, fun k hk hkL => ?_⟩
            by_cases hki : k = i.toNat; subst hki; exact ⟨hDenLo, hDenHi, hNumB.1, hNumB.2⟩
            exact hPrev1 k (by omega) hkL
      · have hiEq : i.toNat = evs.length := by omega
        have hAllVal : ∀ e ∈ evs, vkCad3dRatEventValid e := fun e he => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he; exact hPrev1 k (by omega) hk
        have hOkAll : ok := ⟨hEvsPos, hCapMax, hAllVal⟩
        clear ih1 hiLe hPrev1 hiEq hc hF3 lEvP lCnt lCap hCapN hCntN
        -- Loop 2: insertion sort (`i = 1..n`)
        floop_inv
          (inv := fun (i2, ()) ml2 =>
            1 ≤ i2.toNat ∧ i2.toNat ≤ evs.length ∧
            ∃ xs : List VkCad3dRatEventModel,
              xs.length = evs.length ∧ (∀ e ∈ xs, vkCad3dRatEventValid e) ∧
              vkCad3dSortEventsAux xs i2.toNat (evs.length - i2.toNat) = vkCad3dSortEvents evs ∧
              (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆
               VkCad3dRatEventArrayAt evPtr xs ⋆
               VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * evs.length))
                 (cap - evs.length) ⋆ R) ml2)
          (μ := fun (i2, ()) => evs.length - i2.toNat)
        · fjump
          refine ⟨by change 1 ≤ (1 : BitVec 64).toNat; decide, hEvsPos, evs, rfl, hAllVal, ?_, hMem⟩
          unfold vkCad3dSortEvents
          by_cases h1 : evs.length ≤ 1
          · have : evs.length = 1 := by omega
            simp [this, vkCad3dSortEventsAux]
          · simp [h1]
        · rename_i ml2 ih2 hi2Lo hi2Le xs hXsLen hXsVal hXsSort hm2; c0_hfast_nogrp
          · have hi2Lt : i2.toNat < evs.length := by omega
            have hi2_1 := vkCad3d_bv64_add1_toNat (x := i2) (by omega)
            floop_inv
              (inv := fun (j, ()) mlJ =>
                j.toNat ≤ i2.toNat ∧
                ∃ cur : List VkCad3dRatEventModel,
                  cur.length = evs.length ∧ (∀ e ∈ cur, vkCad3dRatEventValid e) ∧
                  vkCad3dInsertDownEv cur j.toNat = vkCad3dInsertDownEv xs i2.toNat ∧
                  (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆
                   VkCad3dRatEventArrayAt evPtr cur ⋆
                   VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * evs.length))
                     (cap - evs.length) ⋆ R) mlJ)
              (μ := fun (j, ()) => j.toNat)
            · fjump; exact ⟨Nat.le_refl _, xs, hXsLen, hXsVal, rfl, hm2⟩
            · rename_i mlJ ihJ hjLe cur hCurLen hCurVal hCurIns hmJ; c0_hfast_nogrp
              · have hjPos : 0 < j.toNat := by
                  have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                have hjLt : j.toNat < cur.length := by omega
                have hjmLt : j.toNat - 1 < cur.length := by omega
                have hjmN : (j - 1#64).toNat = j.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by change 1 ≤ j.toNat; omega))]; rfl
                have hCurPrv := cs_evArr_load hjmLt
                  (fperm% hmJ : (VkCad3dRatEventArrayAt evPtr cur ⋆ _) mlJ)
                have hCurAt := cs_evArr_load hjLt
                  (fperm% hmJ : (VkCad3dRatEventArrayAt evPtr cur ⋆ _) mlJ)
                have hAddrP : evPtr + (j - 1#64) * 32#64 =
                    evPtr + BitVec.ofNat 64 (32 * (j.toNat - 1)) := by
                  rw [vkCad3d_bv64_mul_off, hjmN]
                rw [← hAddrP] at hCurPrv; rw [← vkCad3d_bv64_mul_off evPtr j 32] at hCurAt
                let eP := cur[j.toNat - 1]'hjmLt; let eC := cur[j.toNat]'hjLt
                have hPR := cs_ratEventValid_inRange (hCurVal _ (List.getElem_mem hjmLt))
                have hCR := cs_ratEventValid_inRange (hCurVal _ (List.getElem_mem hjLt))
                cs_l64 hCurPrv.2.2.2.2.1; cs_l64 hCurAt.2.2.2.2.2.1
                cs_l64 hCurAt.2.2.2.2.1; cs_l64 hCurPrv.2.2.2.2.2.1
                apply wp_call_of_spec; apply hCmp
                dsimp only [vals, Arg.val, vkCad3dCmpMul128Spec]
                rw [vkCad3d_bv64_ofInt_toInt hPR.1, hCR.2.2.2,
                  vkCad3d_bv64_ofInt_toInt hCR.1, hPR.2.2.2]
                have hCmpI : vkCad3dInI64 (vkCad3dRatEventCmp eP eC) := by
                  unfold vkCad3dRatEventCmp vkCad3dCmpMul128 vkCad3dIntSign vkCad3dInI64
                  split <;> (try split) <;> omega
                apply wp_join_group (ts := [i64]) (P := fun (jn, ()) mlN =>
                  jn.toNat < j.toNat ∧ jn.toNat ≤ i2.toNat ∧
                  ∃ cur' : List VkCad3dRatEventModel,
                    cur'.length = evs.length ∧ (∀ e ∈ cur', vkCad3dRatEventValid e) ∧
                    vkCad3dInsertDownEv cur' jn.toNat = vkCad3dInsertDownEv xs i2.toNat ∧
                    (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆
                     VkCad3dRatEventArrayAt evPtr cur' ⋆
                     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * evs.length))
                       (cap - evs.length) ⋆ R) mlN)
                · rintro _Jsw ⟨jn, ⟨⟩⟩ mlN ⟨hDec, hRest⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  exact ihJ (jn, ()) mlN hDec hRest
                · intro _Jsw hJsw; clear hc; c0_hfast_nogrp
                  · have hGt0 : 0 < vkCad3dRatEventCmp eP eC :=
                      (vkCad3d_bv64_slt_iff ⟨by decide, by decide⟩ hCmpI).mp hc
                    obtain ⟨s10, s11, s12, s13, ⟨P0, hP0⟩, ⟨P1, hP1⟩, ⟨P2, hP2⟩, hmS1⟩ :=
                      cs_evArr_store eC hjmN hjmLt
                        ⟨hCurAt.1, hCurAt.2.1, hCurAt.2.2.1, hCurAt.2.2.2.1⟩
                        (fperm% hmJ : (VkCad3dRatEventArrayAt evPtr cur ⋆ _) mlJ)
                    obtain ⟨hSwapEq, hInsImp, _⟩ := cs_insert_swap_step hjPos hjLt
                    cs_l64 hCurPrv.2.2.2.2.1; cs_l64 hCurPrv.2.2.2.2.2.1
                    cs_l64 hCurPrv.2.2.2.2.2.2.1; cs_l64 hCurPrv.2.2.2.2.2.2.2
                    apply vkCad3d_wp_load64 hCurAt.2.2.2.2.1; cs_s64 s10
                    cs_l64 (cs_load_eC_from_drop hjPos hjLt hP0).1; cs_s64 s11
                    cs_l64 (cs_load_eC_from_drop hjPos hjLt hP1).2.1; cs_s64 s12
                    cs_l64 (cs_load_eC_from_drop hjPos hjLt hP2).2.2; cs_s64 s13
                    generalize hmMid : storeMem (storeMem (storeMem (storeMem mlJ
                      i64 (evPtr + (j - 1#64) * 32#64) (BitVec.ofInt 64 eC.num))
                      i64 (evPtr + (j - 1#64) * 32#64 + 8#64) (BitVec.ofNat 64 eC.den))
                      i64 (evPtr + (j - 1#64) * 32#64 + 16#64) (BitVec.ofNat 64 eC.srcMask))
                      i64 (evPtr + (j - 1#64) * 32#64 + 24#64) (BitVec.ofNat 64 eC.kind) = mMid
                      at hmS1 ⊢
                    clear hmMid s10 s11 s12 s13 P0 hP0 P1 hP1 P2 hP2 hmJ
                    obtain ⟨s20, s21, s22, s23, _, _, _, hmS2⟩ :=
                      cs_evArr_store eP rfl (by rw [List.length_set]; exact hjLt)
                        ⟨hCurPrv.1, hCurPrv.2.1, hCurPrv.2.2.1, hCurPrv.2.2.2.1⟩ hmS1
                    cs_s64 s20; cs_s64 s21; cs_s64 s22; cs_s64 s23
                    apply hJsw; dsimp only
                    rw [show (j - 1 : BitVec 64) = j - 1#64 from rfl, hjmN]; rw [hSwapEq] at hmS2
                    exact ⟨by omega, by omega, vkCad3dSwapEv cur (j.toNat - 1) j.toNat,
                      by rw [cs_swapEv_len, hCurLen],
                      cs_swapEv_mem cur (j.toNat - 1) j.toNat hjmLt hjLt hCurVal,
                      (hInsImp hGt0).trans hCurIns, by fperm hmS2⟩
                  · have hLe0 : ¬ 0 < vkCad3dRatEventCmp eP eC :=
                      vkCad3d_bv64_slt_false ⟨by decide, by decide⟩ hCmpI hc
                    apply hJsw; dsimp only
                    exact ⟨hjPos, Nat.zero_le _, cur, hCurLen, hCurVal,
                      ((cs_insert_swap_step hjPos hjLt).2.2 hLe0).trans hCurIns, hmJ⟩
              · have hj0 : j.toNat = 0 := by
                  have h0N : (0 : BitVec 64).toNat = 0 := rfl; omega
                rw [hj0] at hCurIns; dsimp only [vkCad3dInsertDownEv] at hCurIns
                apply ih2 _ _ (by dsimp only; omega); dsimp only; rw [hi2_1]
                refine ⟨by omega, by omega, cur, hCurLen, hCurVal, ?_, hmJ⟩
                rw [hCurIns, cs_sortAux_step,
                  show evs.length - (i2.toNat + 1) + 1 = evs.length - i2.toNat by omega]
                exact hXsSort
          · have hi2Eq : i2.toNat = evs.length := by omega
            rw [hi2Eq, Nat.sub_self] at hXsSort; dsimp only [vkCad3dSortEventsAux] at hXsSort
            clear ih2 hi2Lo hi2Le hi2Eq hc hAllVal hMem
            -- Loop 3: in-place deduplication (`w = 1, i = 1..n`)
            floop_inv
              (inv := fun (i3, w, ()) ml3 =>
                1 ≤ w.toNat ∧ w.toNat ≤ i3.toNat ∧ i3.toNat ≤ xs.length ∧
                let acc := vkCad3dDedupEventsAux [] (xs.take i3.toNat)
                acc.length = w.toNat ∧ (∀ e ∈ acc, vkCad3dRatEventValid e) ∧
                (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆
                 VkCad3dRatEventArrayAt evPtr acc ⋆
                 VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * w.toNat))
                   (i3.toNat - w.toNat) ⋆
                 VkCad3dRatEventArrayAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat))
                   (xs.drop i3.toNat) ⋆
                 VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length))
                   (cap - xs.length) ⋆ R) ml3)
              (μ := fun (i3, _, ()) => xs.length - i3.toNat)
            · fjump
              have hTk1 : xs.take 1 = [xs[0]'(by omega)] := by
                rw [List.take_succ_eq_append_getElem (by omega)]; simp
              have hDrop1 : xs = [xs[0]'(by omega)] ++ xs.drop 1 := by
                rw [← hTk1, List.take_append_drop]
              have h1N : (1 : BitVec 64).toNat = 1 := rfl
              refine ⟨by omega, by omega, by omega, by simp [hTk1, vkCad3dDedupEventsAux],
                fun e he => by simp [hTk1, vkCad3dDedupEventsAux] at he; subst he
                               exact hXsVal _ (List.getElem_mem (by omega)), ?_⟩
              rw [h1N, hTk1, show vkCad3dDedupEventsAux [] [xs[0]'(by omega)] = [xs[0]'(by omega)]
                from rfl, Nat.sub_self]
              rw [hDrop1, cs_evArr_append] at hm2
              simp only [List.length_singleton, Nat.mul_one, VkCad3dRatEventSlots] at hm2 ⊢
              rw [show VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length))
                  (cap - xs.length) = VkCad3dRatEventSlots
                  (evPtr + BitVec.ofNat 64 (32 * evs.length)) (cap - evs.length) by rw [hXsLen]]
              fperm hm2
            · rename_i ml3 ih3 hwLo hwiLe hi3Le hAccLen hAccVal hm3; c0_hfast_nogrp
              · have hi3Lt : i3.toNat < xs.length := by omega
                have hi3_1 := vkCad3d_bv64_add1_toNat (x := i3) (by omega)
                have hw1 := vkCad3d_bv64_add1_toNat (x := w) (by omega)
                have hwmN : (w - 1#64).toNat = w.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by change 1 ≤ w.toNat; omega))]; rfl
                let acc := vkCad3dDedupEventsAux [] (xs.take i3.toNat)
                have hAccLen' : acc.length = w.toNat := hAccLen
                let eLast := acc[w.toNat - 1]'(by omega); let eCur := xs[i3.toNat]'hi3Lt
                rw [List.drop_eq_getElem_cons hi3Lt] at hm3
                dsimp only [VkCad3dRatEventArrayAt] at hm3
                rw [vkCad3d_ptr_stride_succ evPtr 32 i3.toNat] at hm3
                have hLastRo := cs_evArr_load (i := w.toNat - 1) (by omega)
                  (fperm% hm3 : (VkCad3dRatEventArrayAt evPtr acc ⋆ _) ml3)
                have hAddrW : evPtr + (w - 1#64) * 32#64 =
                    evPtr + BitVec.ofNat 64 (32 * (w.toNat - 1)) := by
                  rw [vkCad3d_bv64_mul_off, hwmN]
                rw [← hAddrW] at hLastRo
                have hCurRo := cs_evAt_to_ro (i3 := i3) (fperm% hm3 :
                  (VkCad3dRatEventAt (evPtr + BitVec.ofNat 64 (32 * i3.toNat)) eCur ⋆ _) ml3)
                have hLR := cs_ratEventValid_inRange
                  (hAccVal (acc[w.toNat - 1]'(by rw [hAccLen]; omega))
                  (List.getElem_mem (by rw [hAccLen]; omega)))
                have hCR := cs_ratEventValid_inRange (hXsVal _ (List.getElem_mem hi3Lt))
                have hStepD := cs_dedup_take_succ hi3Lt (by omega)
                cs_l64 hLastRo.2.2.2.2.1; cs_l64 hCurRo.2.2.2.2.2.1
                cs_l64 hCurRo.2.2.2.2.1; cs_l64 hLastRo.2.2.2.2.2.1
                apply wp_call_of_spec; apply hCmp
                dsimp only [vals, Arg.val, vkCad3dCmpMul128Spec]
                rw [vkCad3d_bv64_ofInt_toInt hLR.1, hCR.2.2.2,
                  vkCad3d_bv64_ofInt_toInt hCR.1, hLR.2.2.2]
                have hCmpI : vkCad3dInI64 (vkCad3dRatEventCmp eLast eCur) := by
                  unfold vkCad3dRatEventCmp vkCad3dCmpMul128 vkCad3dIntSign vkCad3dInI64
                  split <;> (try split) <;> omega
                apply wp_join_group (ts := [i64]) (P := fun (nw, ()) mlN =>
                  1 ≤ nw.toNat ∧ nw.toNat ≤ i3.toNat + 1 ∧
                  let accN := vkCad3dDedupEventsAux [] (xs.take (i3.toNat + 1))
                  accN.length = nw.toNat ∧ (∀ e ∈ accN, vkCad3dRatEventValid e) ∧
                  (VkCad3dEventBufAt bufPtr evPtr projPtr cap evs.length p0 p1 ⋆
                   VkCad3dRatEventArrayAt evPtr accN ⋆
                   VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * nw.toNat))
                     (i3.toNat + 1 - nw.toNat) ⋆
                   VkCad3dRatEventArrayAt (evPtr + BitVec.ofNat 64 (32 * (i3.toNat + 1)))
                     (xs.drop (i3.toNat + 1)) ⋆
                   VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length))
                     (cap - xs.length) ⋆ R) mlN)
                · rintro _Jd ⟨nw, ⟨⟩⟩ mlN ⟨h1, h2, h3, h4, hmN⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply ih3 _ _ (by dsimp only; omega); dsimp only; rw [hi3_1]
                  exact ⟨h1, h2, by omega, h3, h4, hmN⟩
                · intro _Jd hJd; c0_hfast_nogrp
                  · have hEq0 : vkCad3dRatEventCmp eLast eCur = 0 :=
                      (vkCad3d_bv64_ofInt_eq_iff hCmpI ⟨by decide, by decide⟩).mp hc
                    obtain ⟨hOrEq, hOrLt⟩ := cs_bv64_or_toNat
                      eLast.srcMask eCur.srcMask hLastRo.2.2.1 hCurRo.2.2.1
                    obtain ⟨stM, hmM⟩ := cs_evArr_store_mask hwmN
                      (by omega : w.toNat - 1 < acc.length) hOrLt
                      (fperm% hm3 : (VkCad3dRatEventArrayAt evPtr acc ⋆ _) ml3)
                    cs_l64 hLastRo.2.2.2.2.2.2.1; cs_l64 hCurRo.2.2.2.2.2.2.1
                    rw [hOrEq]; cs_s64 stM; apply hJd; dsimp only
                    have hAccN : vkCad3dDedupEventsAux [] (xs.take (i3.toNat + 1)) =
                        acc.set (w.toNat - 1)
                          { eLast with srcMask := eLast.srcMask ||| eCur.srcMask } := by
                      rw [hStepD.2]
                      have hEqL : acc[acc.length - 1]'(by omega) = eLast := by congr 1; omega
                      dsimp only; rw [hEqL, hEq0]; simp [hAccLen]; rfl
                    refine ⟨hwLo, by omega, by rw [hAccN, List.length_set, hAccLen],
                      fun e he => by
                        rw [hAccN] at he; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
                        by_cases hkw : k = w.toNat - 1
                        · subst hkw; rw [List.getElem_set_self]
                          exact hAccVal eLast (List.getElem_mem (by rw [hAccLen]; omega))
                        · rw [List.getElem_set_ne (Ne.symm hkw)]
                          have hkA : k < acc.length := by rw [List.length_set] at hk; exact hk
                          exact hAccVal (acc[k]'hkA) (List.getElem_mem hkA), ?_⟩
                    rw [hAccN]; exact fperm% (cs_dedup_merge_slot hwiLe (fperm% hmM))
                  · have hNe0 : vkCad3dRatEventCmp eLast eCur ≠ 0 := fun h0 =>
                      hc ((vkCad3d_bv64_ofInt_eq_iff hCmpI ⟨by decide, by decide⟩).mpr h0)
                    have hAccN : vkCad3dDedupEventsAux [] (xs.take (i3.toNat + 1)) =
                        acc ++ [eCur] := by
                      rw [hStepD.2]
                      have hEqL : acc[acc.length - 1]'(by omega) = eLast := by congr 1; omega
                      dsimp only; rw [hEqL]
                      change (if vkCad3dRatEventCmp eLast eCur = 0 then _ else _) = _
                      split; exact absurd ‹_› hNe0; rfl
                    have hCopyM := cs_dedup_copy_mem hwLo hwiLe hi3Lt hAccLen hCurRo hm3
                    apply vkCad3d_wp_load64 hCurRo.2.2.2.2.1; cs_s64 hCopyM.1
                    cs_l64 hCopyM.2.2.2.2.1; cs_s64 hCopyM.2.1
                    cs_l64 hCopyM.2.2.2.2.2.1; cs_s64 hCopyM.2.2.1
                    cs_l64 hCopyM.2.2.2.2.2.2.1; cs_s64 hCopyM.2.2.2.1
                    apply hJd; dsimp only; rw [hw1, hAccN]
                    exact ⟨by omega, by omega,
                      by rw [List.length_append, List.length_singleton, hAccLen],
                      fun e he => by
                        rcases List.mem_append.mp he with h1 | h2
                        · exact hAccVal e h1
                        · simp at h2; subst h2; exact hXsVal _ (List.getElem_mem hi3Lt),
                      hCopyM.2.2.2.2.2.2.2⟩
              · have hi3Eq : i3.toNat = xs.length := by omega
                rw [hi3Eq, List.take_length] at hAccLen
                rw [hi3Eq, List.take_length, List.drop_length] at hm3
                have hResEq : vkCad3dDedupEventsAux [] xs = res := by
                  dsimp only [res, vkCad3dSortDedupEvents]; rw [hXsSort]
                rw [hResEq] at hAccLen hm3
                have hWEq : w = BitVec.ofNat 64 res.length := BitVec.eq_of_toNat_eq
                  (by rw [hAccLen, vkCad3d_bv64_ofNat_toNat (by omega)])
                obtain ⟨stCnt, hmCnt⟩ := cs_evBuf_store_cnt (newCnt := res.length) (by omega)
                  (fperm% hm3 : (VkCad3dEventBufAt bufPtr _ _ _ _ _ _ ⋆ _) ml3)
                rw [hWEq]; cs_s64 stCnt
                have hResLeXs : res.length ≤ xs.length := by rw [hAccLen]; omega
                have hXsLeCap : xs.length ≤ cap := by rw [hXsLen]; exact hLeCap
                have hPtrT : evPtr + BitVec.ofNat 64 (32 * res.length) +
                    BitVec.ofNat 64 (32 * (xs.length - res.length)) =
                    evPtr + BitVec.ofNat 64 (32 * xs.length) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add,
                    show res.length + (xs.length - res.length) = xs.length by omega]
                rw [← hAccLen] at hmCnt; dsimp only [VkCad3dRatEventArrayAt] at hmCnt
                exact hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => hOkAll, fun _ => rfl⟩
                  (fun _ => by
                    rw [show cap - res.length = (xs.length - res.length) + (cap - xs.length)
                      by omega, cs_evSlots_add, hPtrT]
                    fperm hmCnt) (fun h => absurd rfl h)

#assert_std3 vkCad3d_sort_dedup_events_wp

end LeanQbe.T.Examples.BRep.Proofs
