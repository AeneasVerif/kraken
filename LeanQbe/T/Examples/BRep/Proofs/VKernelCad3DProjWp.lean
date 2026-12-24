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
# FrameCalc V2.10 Function `7` (`brep_vkcad3d_project_z_pair`) WP Proof (100% Tier-1)
  (`BRep/Proofs/VKernelCad3DProjWp.lean`)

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

local macro "pj_l64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_load64 $h; c0_hfast_nogrp))
local macro "pj_s64 " h:term : tactic => `(tactic| (apply vkCad3d_wp_store64 $h; c0_hfast_nogrp))
local macro "pj_s64a " h:term : tactic =>
  `(tactic| (apply vkCad3d_wp_store64_arg $h; c0_hfast_nogrp))

/-! ## 1. Reusable `RatEvent` & `ProjInfo` Separation-Logic Helpers -/

public theorem vkCad3d_word64Slots_four_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 4 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkCad3d_word64Slots_six_eq (p : BitVec 64) :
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

public theorem vkCad3d_word64Slots_four_store {p : BitVec 64} (v0 v1 v2 v3 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dWord64Slots p 4 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    let m2 := storeMem m1 i64 (p + 16#64) v2
    let m3 := storeMem m2 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
     cell64 (p + 24#64) v3 ⋆ R) m3 := by
  rw [vkCad3d_word64Slots_four_eq] at hm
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
  exact ⟨s0, s1, s2, s3, by fperm hm3⟩

public theorem vkCad3d_word64Slots_six_store {p : BitVec 64} (v0 v1 v2 v3 v4 v5 : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dWord64Slots p 6 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    let m2 := storeMem m1 i64 (p + 16#64) v2
    let m3 := storeMem m2 i64 (p + 24#64) v3
    let m4 := storeMem m3 i64 (p + 32#64) v4
    let m5 := storeMem m4 i64 (p + 40#64) v5
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    storeOk m2 i64 (p + 24#64) ∧ storeOk m3 i64 (p + 32#64) ∧ storeOk m4 i64 (p + 40#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
     cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆ R) m5 := by
  rw [vkCad3d_word64Slots_six_eq] at hm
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
  obtain ⟨m1, m2, hu, hdj, ⟨_, h4⟩, hR4⟩ := sep_iff.mp (fperm% hm3 :
    ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) _)
  obtain ⟨s4, hm4⟩ := store_cell64 v4 (sep_iff.mpr ⟨m1, m2, hu, hdj, h4, hR4⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h5⟩, hR5⟩ := sep_iff.mp (fperm% hm4 :
    ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) _)
  obtain ⟨s5, hm5⟩ := store_cell64 v5 (sep_iff.mpr ⟨m1, m2, hu, hdj, h5, hR5⟩)
  exact ⟨s0, s1, s2, s3, s4, s5, by fperm hm5⟩

private theorem vkCad3d_ratEventArrayAt_snoc (base : BitVec 64)
    (xs : List VkCad3dRatEventModel) (e : VkCad3dRatEventModel) :
    VkCad3dRatEventArrayAt base (xs ++ [e]) =
      (VkCad3dRatEventArrayAt base xs ⋆
       VkCad3dRatEventAt (base + BitVec.ofNat 64 (32 * xs.length)) e) :=
  vkCad3d_gen_arr_snoc (s := 32) (fun _ => rfl) (fun _ _ _ => rfl) xs e

private theorem vkCad3d_ratEvent_write_at {evPtr posBv : BitVec 64}
    {acc : List VkCad3dRatEventModel} {cap : Nat} (e : VkCad3dRatEventModel)
    {R : Mem 64 → Prop} {m : Mem 64}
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
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m3 := by
  rw [vkCad3d_gen_slots_uncons (s := 32) (Sl := fun p => VkCad3dWord64Slots p 4)
    (S := VkCad3dRatEventSlots) (fun _ _ => rfl) hLt] at hm
  have hP : evPtr + posBv * 32#64 = evPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hPos]
  rw [← hP] at hm
  obtain ⟨s0, s1, s2, s3, hm3⟩ := vkCad3d_word64Slots_four_store
    (BitVec.ofInt 64 e.num) (BitVec.ofNat 64 e.den)
    (BitVec.ofNat 64 e.srcMask) (BitVec.ofNat 64 e.kind)
    (fperm% hm : (VkCad3dWord64Slots (evPtr + posBv * 32#64) 4 ⋆ _) m)
  refine ⟨s0, s1, s2, s3, ?_⟩
  rw [vkCad3d_ratEventArrayAt_snoc, ← hP]
  obtain ⟨ma, mb, hu, hdj, hC, hRest⟩ := sep_iff.mp (fperm% hm3 :
    ((cell64 (evPtr + posBv * 32#64) _ ⋆ cell64 (evPtr + posBv * 32#64 + 8#64) _ ⋆
      cell64 (evPtr + posBv * 32#64 + 16#64) _ ⋆ cell64 (evPtr + posBv * 32#64 + 24#64) _) ⋆ _) _)
  have hAt : VkCad3dRatEventAt (evPtr + posBv * 32#64) e ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2, hC⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRest⟩; fperm hOut

private theorem vkCad3d_proj_write_cs2 {evPtr posBv : BitVec 64}
    {acc : List VkCad3dRatEventModel} {cap mask : Nat} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPos : posBv.toNat = acc.length) (hCap : acc.length + 2 ≤ cap) (hCap64 : cap < 2 ^ 58)
    (hMask : mask < 2 ^ 64) (hEv : vkCad3dInI64 (s.cx - s.r1) ∧ vkCad3dInI64 (s.cx + s.r1))
    (hm : (VkCad3dRatEventArrayAt evPtr acc ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let e1 : VkCad3dRatEventModel := { num := s.cx - s.r1, den := 1, srcMask := mask, kind := 1 }
    let e2 : VkCad3dRatEventModel := { num := s.cx + s.r1, den := 1, srcMask := mask, kind := 1 }
    let p1 := evPtr + posBv * 32#64
    let m1 := storeMem (storeMem (storeMem (storeMem m
      i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) 1#64)
      i64 (p1 + 16#64) (BitVec.ofNat 64 mask)) i64 (p1 + 24#64) 1#64
    let p2 := evPtr + (posBv + 1#64) * 32#64
    let m2 := storeMem (storeMem (storeMem (storeMem m1
      i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) 1#64)
      i64 (p2 + 16#64) (BitVec.ofNat 64 mask)) i64 (p2 + 24#64) 1#64
    storeOk m i64 p1 ∧ storeOk (storeMem m i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) 1#64)
      i64 (p1 + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) 1#64)
      i64 (p1 + 16#64) (BitVec.ofNat 64 mask)) i64 (p1 + 24#64) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e1]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m1 ∧
    storeOk m1 i64 p2 ∧ storeOk (storeMem m1 i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) ∧
    storeOk (storeMem (storeMem m1 i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) 1#64)
      i64 (p2 + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m1 i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) 1#64)
      i64 (p2 + 16#64) (BitVec.ofNat 64 mask)) i64 (p2 + 24#64) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e1, e2]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 2)))
       (cap - (acc.length + 2)) ⋆ R) m2 := by
  let e1 : VkCad3dRatEventModel := { num := s.cx - s.r1, den := 1, srcMask := mask, kind := 1 }
  let e2 : VkCad3dRatEventModel := { num := s.cx + s.r1, den := 1, srcMask := mask, kind := 1 }
  have h1lt : (1 : Nat) < 2 ^ 64 := by decide
  have h1 := vkCad3d_ratEvent_write_at (posBv := posBv) (acc := acc) (cap := cap)
    e1 hPos (by omega) ⟨hEv.1, h1lt, hMask, h1lt⟩ hm
  have hPos1 : (posBv + 1#64).toNat = (acc ++ [e1]).length := by
    rw [show posBv + 1#64 = posBv + (1 : BitVec 64) from rfl,
      vkCad3d_bv64_add1_toNat (by omega), hPos]; simp
  have h2 := vkCad3d_ratEvent_write_at (posBv := posBv + 1#64) (acc := acc ++ [e1]) (cap := cap)
    e2 hPos1 (by simp; omega) ⟨hEv.2, h1lt, hMask, h1lt⟩
    (by simpa [List.length_append] using h1.2.2.2.2)
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_⟩
  simpa [List.append_assoc, List.length_append, Nat.add_assoc] using h2.2.2.2.2

private theorem vkCad3d_proj_write_tor4 {evPtr posBv : BitVec 64}
    {acc : List VkCad3dRatEventModel} {cap mask : Nat} {s : VkabSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPos : posBv.toNat = acc.length) (hCap : acc.length + 4 ≤ cap) (hCap64 : cap < 2 ^ 58)
    (hMask : mask < 2 ^ 64)
    (hEv : vkCad3dInI64 (s.cx - (s.r1 + s.r2)) ∧ vkCad3dInI64 (s.cx - (s.r1 - s.r2)) ∧
           vkCad3dInI64 (s.cx + (s.r1 - s.r2)) ∧ vkCad3dInI64 (s.cx + (s.r1 + s.r2)))
    (hm : (VkCad3dRatEventArrayAt evPtr acc ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let e1 : VkCad3dRatEventModel :=
      { num := s.cx - (s.r1 + s.r2), den := 1, srcMask := mask, kind := 1 }
    let e2 : VkCad3dRatEventModel :=
      { num := s.cx - (s.r1 - s.r2), den := 1, srcMask := mask, kind := 1 }
    let e3 : VkCad3dRatEventModel :=
      { num := s.cx + (s.r1 - s.r2), den := 1, srcMask := mask, kind := 1 }
    let e4 : VkCad3dRatEventModel :=
      { num := s.cx + (s.r1 + s.r2), den := 1, srcMask := mask, kind := 1 }
    let p1 := evPtr + posBv * 32#64
    let m1 := storeMem (storeMem (storeMem (storeMem m
      i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) 1#64)
      i64 (p1 + 16#64) (BitVec.ofNat 64 mask)) i64 (p1 + 24#64) 1#64
    let p2 := evPtr + (posBv + 1#64) * 32#64
    let m2 := storeMem (storeMem (storeMem (storeMem m1
      i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) 1#64)
      i64 (p2 + 16#64) (BitVec.ofNat 64 mask)) i64 (p2 + 24#64) 1#64
    let p3 := evPtr + (posBv + 1#64 + 1#64) * 32#64
    let m3 := storeMem (storeMem (storeMem (storeMem m2
      i64 p3 (BitVec.ofInt 64 e3.num)) i64 (p3 + 8#64) 1#64)
      i64 (p3 + 16#64) (BitVec.ofNat 64 mask)) i64 (p3 + 24#64) 1#64
    let p4 := evPtr + (posBv + 1#64 + 1#64 + 1#64) * 32#64
    let m4 := storeMem (storeMem (storeMem (storeMem m3
      i64 p4 (BitVec.ofInt 64 e4.num)) i64 (p4 + 8#64) 1#64)
      i64 (p4 + 16#64) (BitVec.ofNat 64 mask)) i64 (p4 + 24#64) 1#64
    storeOk m i64 p1 ∧ storeOk (storeMem m i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) 1#64)
      i64 (p1 + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 p1 (BitVec.ofInt 64 e1.num)) i64 (p1 + 8#64) 1#64)
      i64 (p1 + 16#64) (BitVec.ofNat 64 mask)) i64 (p1 + 24#64) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e1]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m1 ∧
    storeOk m1 i64 p2 ∧ storeOk (storeMem m1 i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) ∧
    storeOk (storeMem (storeMem m1 i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) 1#64)
      i64 (p2 + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m1 i64 p2 (BitVec.ofInt 64 e2.num)) i64 (p2 + 8#64) 1#64)
      i64 (p2 + 16#64) (BitVec.ofNat 64 mask)) i64 (p2 + 24#64) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e1, e2]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 2)))
       (cap - (acc.length + 2)) ⋆ R) m2 ∧
    storeOk m2 i64 p3 ∧ storeOk (storeMem m2 i64 p3 (BitVec.ofInt 64 e3.num)) i64 (p3 + 8#64) ∧
    storeOk (storeMem (storeMem m2 i64 p3 (BitVec.ofInt 64 e3.num)) i64 (p3 + 8#64) 1#64)
      i64 (p3 + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m2 i64 p3 (BitVec.ofInt 64 e3.num)) i64 (p3 + 8#64) 1#64)
      i64 (p3 + 16#64) (BitVec.ofNat 64 mask)) i64 (p3 + 24#64) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e1, e2, e3]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 3)))
       (cap - (acc.length + 3)) ⋆ R) m3 ∧
    storeOk m3 i64 p4 ∧ storeOk (storeMem m3 i64 p4 (BitVec.ofInt 64 e4.num)) i64 (p4 + 8#64) ∧
    storeOk (storeMem (storeMem m3 i64 p4 (BitVec.ofInt 64 e4.num)) i64 (p4 + 8#64) 1#64)
      i64 (p4 + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m3 i64 p4 (BitVec.ofInt 64 e4.num)) i64 (p4 + 8#64) 1#64)
      i64 (p4 + 16#64) (BitVec.ofNat 64 mask)) i64 (p4 + 24#64) ∧
    (VkCad3dRatEventArrayAt evPtr (acc ++ [e1, e2, e3, e4]) ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (acc.length + 4)))
       (cap - (acc.length + 4)) ⋆ R) m4 := by
  let e1 : VkCad3dRatEventModel :=
    { num := s.cx - (s.r1 + s.r2), den := 1, srcMask := mask, kind := 1 }
  let e2 : VkCad3dRatEventModel :=
    { num := s.cx - (s.r1 - s.r2), den := 1, srcMask := mask, kind := 1 }
  let e3 : VkCad3dRatEventModel :=
    { num := s.cx + (s.r1 - s.r2), den := 1, srcMask := mask, kind := 1 }
  let e4 : VkCad3dRatEventModel :=
    { num := s.cx + (s.r1 + s.r2), den := 1, srcMask := mask, kind := 1 }
  have h1lt : (1 : Nat) < 2 ^ 64 := by decide
  have h1 := vkCad3d_ratEvent_write_at (posBv := posBv) (acc := acc) (cap := cap)
    e1 hPos (by omega) ⟨hEv.1, h1lt, hMask, h1lt⟩ hm
  have hp1 : (posBv + 1#64).toNat = acc.length + 1 := by
    rw [show posBv + 1#64 = posBv + (1 : BitVec 64) from rfl,
      vkCad3d_bv64_add1_toNat (by omega), hPos]
  have h2 := vkCad3d_ratEvent_write_at (posBv := posBv + 1#64) (acc := acc ++ [e1]) (cap := cap)
    e2 (by simp [hp1]) (by simp; omega) ⟨hEv.2.1, h1lt, hMask, h1lt⟩
    (by simpa [List.length_append] using h1.2.2.2.2)
  have hp2 : (posBv + 1#64 + 1#64).toNat = acc.length + 2 := by
    rw [show posBv + 1#64 + 1#64 = (posBv + 1#64) + (1 : BitVec 64) from rfl,
      vkCad3d_bv64_add1_toNat (by omega), hp1]
  have h3 := vkCad3d_ratEvent_write_at (posBv := posBv + 1#64 + 1#64)
    (acc := (acc ++ [e1]) ++ [e2]) (cap := cap)
    e3 (by simp [hp2]) (by simp; omega) ⟨hEv.2.2.1, h1lt, hMask, h1lt⟩
    (by simpa [List.length_append, Nat.add_assoc] using h2.2.2.2.2)
  have hp3 : (posBv + 1#64 + 1#64 + 1#64).toNat = acc.length + 3 := by
    rw [show posBv + 1#64 + 1#64 + 1#64 = (posBv + 1#64 + 1#64) + (1 : BitVec 64) from rfl,
      vkCad3d_bv64_add1_toNat (by omega), hp2]
  have h4 := vkCad3d_ratEvent_write_at (posBv := posBv + 1#64 + 1#64 + 1#64)
    (acc := ((acc ++ [e1]) ++ [e2]) ++ [e3]) (cap := cap)
    e4 (by simp [hp3]) (by simp; omega) ⟨hEv.2.2.2, h1lt, hMask, h1lt⟩
    (by simpa [List.length_append, Nat.add_assoc] using h3.2.2.2.2)
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
    by simpa [List.append_assoc, List.length_append, Nat.add_assoc] using h2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
    by simpa [List.append_assoc, List.length_append, Nat.add_assoc] using h3.2.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1,
    by simpa [List.append_assoc, List.length_append, Nat.add_assoc] using h4.2.2.2.2⟩

/-! ## 2. Projection Arithmetic & Bound Helpers -/

private theorem vkCad3d_surfZLead_bounds {s : VkabSurfModel} (hV : VkabSurfValid s) :
    vkCad3dInI64 (vkCad3dSurfZLead s) := by
  have hsc := hV.2.2.2.1
  have huz := hV.2.2.2.2.2.2.2.2.2.1
  have hvz := hV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwz := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr1 := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr2 := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkabInFrame vkabFrameScaleMax vkabFrameScaleMaxI vkabInCoord vkabCoordBound at *
  have h1 := vkCad3d_surf_prod_bound huz huz
  have h2 := vkCad3d_surf_prod_bound hvz hvz
  have h3 := vkCad3d_surf_prod_bound hwz hwz
  have h4 := vkCad3d_surf_prod_bound hr1 hr1
  have h5 := vkCad3d_surf_prod_bound hr2 hr2
  have h6 := vkCad3d_surf_prod_bound (a := s.r2 * s.r2) (b := s.uz * s.uz + s.vz * s.vz)
    (A := 16384 * 16384) (B := 2 * 1024 * 1024) (by omega) (by omega)
  have h7 := vkCad3d_surf_prod_bound (a := s.r1 * s.r1) (b := s.wz * s.wz)
    (A := 16384 * 16384) (B := 1024 * 1024) (by omega) (by omega)
  have hs := vkCad3d_surf_prod_bound (a := (s.frameScale : Int)) (b := (s.frameScale : Int))
    (A := 1024) (B := 1024) (by omega) (by omega)
  unfold vkCad3dSurfZLead vkCad3dInI64
  split
  · omega
  · split
    · omega
    · split
      · omega
      · dsimp only; omega

private theorem vkCad3d_surf_events_inI64 {s : VkabSurfModel} (hV : VkabSurfValid s) :
    vkCad3dInI64 s.cx ∧ vkCad3dInI64 (s.cx - s.r1) ∧ vkCad3dInI64 (s.cx + s.r1) ∧
    vkCad3dInI64 (s.r1 + s.r2) ∧ vkCad3dInI64 (s.r1 - s.r2) ∧
    vkCad3dInI64 (s.cx - (s.r1 + s.r2)) ∧ vkCad3dInI64 (s.cx - (s.r1 - s.r2)) ∧
    vkCad3dInI64 (s.cx + (s.r1 - s.r2)) ∧ vkCad3dInI64 (s.cx + (s.r1 + s.r2)) := by
  have hcx := hV.2.2.2.2.1
  have hr1 := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr2 := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkabInCoord vkabCoordBound vkCad3dInI64 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem vkCad3d_radPlane_bounds {sa sb : VkabSurfModel}
    (hA : VkabSurfValid sa) (hB : VkabSurfValid sb) :
    let dx := sb.cx - sa.cx
    let rawN := sb.cx * sb.cx - sa.cx * sa.cx + sa.r1 * sa.r1 - sb.r1 * sb.r1
    vkCad3dInI64 dx ∧ vkCad3dInI64 rawN ∧ vkCad3dInI64 (-rawN) ∧
    (0 < dx → 2 * dx < 2 ^ 64 ∧ (2 * dx).toNat < 2 ^ 64) ∧
    (dx < 0 → 2 * (-dx) < 2 ^ 64 ∧ (2 * (-dx)).toNat < 2 ^ 64) := by
  have hca := hA.2.2.2.2.1; have hcb := hB.2.2.2.2.1
  have hra := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkabInCoord vkabCoordBound vkCad3dInI64 at *
  have h1 := vkCad3d_surf_prod_bound hca hca; have h2 := vkCad3d_surf_prod_bound hcb hcb
  have h3 := vkCad3d_surf_prod_bound hra hra; have h4 := vkCad3d_surf_prod_bound hrb hrb
  exact ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩

private theorem vkCad3d_surf_events_len (s : VkabSurfModel) (m : Nat) :
    (vkCad3dProjectSurfEvents s m).length =
      if s.kind = vkabSurfTorus then 5
      else if s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere then 3 else 1 := by
  unfold vkCad3dProjectSurfEvents
  by_cases h1 : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere
  · have hnt : s.kind ≠ vkabSurfTorus := h1.elim (fun h => by rw [h]; decide)
      (fun h => by rw [h]; decide)
    simp only [h1, hnt, ↓reduceIte]; rfl
  · by_cases h2 : s.kind = vkabSurfTorus
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h1, h2, ↓reduceIte]; rfl

private theorem vkCad3d_zlead_bv_eq {s : VkabSurfModel} (hV : VkabSurfValid s) :
    (if s.kind = vkabSurfCylinder then
       BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz + BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz
     else if s.kind = vkabSurfCone then
       BitVec.ofInt 64 s.r2 * BitVec.ofInt 64 s.r2 *
         (BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz +
          BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz) -
       BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 s.r1 *
         (BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.wz)
     else if s.kind = vkabSurfSphere ∨ s.kind = vkabSurfTorus then
       BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale
     else 0#64) = BitVec.ofInt 64 (vkCad3dSurfZLead s) := by
  have hkLe := hV.2.1
  unfold vkCad3dSurfZLead
  have hsc : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
  by_cases h0 : s.kind = vkabSurfPlane
  · simp [h0, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere, vkabSurfTorus]
  · by_cases h1 : s.kind = vkabSurfCylinder
    · have hne : vkabSurfCylinder ≠ vkabSurfPlane := by decide
      simp only [h1, hne, ↓reduceIte, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
    · by_cases h2 : s.kind = vkabSurfCone
      · have hne0 : vkabSurfCone ≠ vkabSurfPlane := by decide
        have hne1 : vkabSurfCone ≠ vkabSurfCylinder := by decide
        simp only [h2, hne0, hne1, ↓reduceIte, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
          vkCad3d_bv64_ofInt_sub]
      · have h34 : s.kind = vkabSurfSphere ∨ s.kind = vkabSurfTorus := by
          unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere vkabSurfTorus at *
          omega
        simp only [h0, h1, h2, h34, ↓reduceIte, hsc, vkCad3d_bv64_ofInt_mul]

private theorem vkCad3d_proj_radRg {sa sb : VkabSurfModel}
    (hValA : VkabSurfValid sa) (hValB : VkabSurfValid sb) :
    let hasRadM : Nat := match vkCad3dPairRadPlane sa sb with | none => 0 | some _ => 1
    let radNumM : Int := match vkCad3dPairRadPlane sa sb with | none => 0 | some (rn, _) => rn
    let radDenM : Nat := match vkCad3dPairRadPlane sa sb with | none => 1 | some (_, rd) => rd
    vkCad3dInI64 radNumM ∧ radDenM < 2 ^ 64 ∧ hasRadM < 2 ^ 64 := by
  have hRadB := vkCad3d_radPlane_bounds hValA hValB
  dsimp only
  cases hP : vkCad3dPairRadPlane sa sb with
  | none => exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  | some pr =>
      unfold vkCad3dPairRadPlane at hP
      split at hP
      · dsimp only at hP; split at hP
        · rename_i hdx; cases hP
          exact ⟨hRadB.2.1, (hRadB.2.2.2.1 hdx).2, by dsimp only; omega⟩
        · rename_i hCond hdx; cases hP
          have hNeg : sb.cx - sa.cx < 0 := by have := hCond.2.2; omega
          exact ⟨hRadB.2.2.1, (hRadB.2.2.2.2 hNeg).2, by dsimp only; omega⟩
      · cases hP

private theorem vkCad3d_proj_bv64_ofInt_eq_ofNat {z : Int} (h0 : 0 ≤ z) (hlt : z < 2 ^ 64) :
    BitVec.ofInt 64 z = BitVec.ofNat 64 z.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have h1 : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt h0 (by exact_mod_cast hlt)
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem vkCad3d_proj_rad_den_pos (cxA cxB : Int) (hPos : 0 < cxB - cxA)
    (hlt : 2 * (cxB - cxA) < 2 ^ 64) :
    (BitVec.ofInt 64 cxB - BitVec.ofInt 64 cxA) * 2#64 =
      BitVec.ofNat 64 (2 * (cxB - cxA)).toNat := by
  rw [vkCad3d_bv64_ofInt_sub, show (2#64 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
    vkCad3d_bv64_ofInt_mul, Int.mul_comm]
  exact vkCad3d_proj_bv64_ofInt_eq_ofNat (by omega) hlt

private theorem vkCad3d_proj_rad_den_neg (cxA cxB : Int) (hNeg : cxB - cxA < 0)
    (hlt : 2 * (-(cxB - cxA)) < 2 ^ 64) :
    (0#64 - (BitVec.ofInt 64 cxB - BitVec.ofInt 64 cxA)) * 2#64 =
      BitVec.ofNat 64 (2 * (-(cxB - cxA))).toNat := by
  rw [vkCad3d_bv64_ofInt_sub, show (0#64 : BitVec 64) = 0 from rfl, vkCad3d_bv64_neg_ofInt,
    show (2#64 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
    vkCad3d_bv64_ofInt_mul, Int.mul_comm]
  exact vkCad3d_proj_bv64_ofInt_eq_ofNat (by omega) hlt

private theorem vkCad3d_proj_rad_pos_eq (sa sb : VkabSurfModel)
    (hAok : sa.kind = vkabSurfSphere ∨ sa.kind = vkabSurfCylinder)
    (hBok : sb.kind = vkabSurfSphere ∨ sb.kind = vkabSurfCylinder)
    (hNe : sa.cx ≠ sb.cx) (hPos : 0 < sb.cx - sa.cx)
    (hlt : 2 * (sb.cx - sa.cx) < 2 ^ 64) :
    let hasRadM : Nat := match vkCad3dPairRadPlane sa sb with | none => 0 | some _ => 1
    let radNumM : Int := match vkCad3dPairRadPlane sa sb with | none => 0 | some (rn, _) => rn
    let radDenM : Nat := match vkCad3dPairRadPlane sa sb with | none => 1 | some (_, rd) => rd
    1#64 = BitVec.ofNat 64 hasRadM ∧
    BitVec.ofInt 64 sb.cx * BitVec.ofInt 64 sb.cx - BitVec.ofInt 64 sa.cx * BitVec.ofInt 64 sa.cx +
      BitVec.ofInt 64 sa.r1 * BitVec.ofInt 64 sa.r1 -
      BitVec.ofInt 64 sb.r1 * BitVec.ofInt 64 sb.r1 = BitVec.ofInt 64 radNumM ∧
    2 * (BitVec.ofInt 64 sb.cx - BitVec.ofInt 64 sa.cx) = BitVec.ofNat 64 radDenM := by
  have hP : vkCad3dPairRadPlane sa sb =
      some (sb.cx * sb.cx - sa.cx * sa.cx + sa.r1 * sa.r1 - sb.r1 * sb.r1,
        (2 * (sb.cx - sa.cx)).toNat) := by
    unfold vkCad3dPairRadPlane
    simp only [hAok, hBok, hNe, hPos, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  dsimp only; rw [hP]; dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add]
  · rw [show (2 : BitVec 64) = 2#64 from rfl, BitVec.mul_comm]
    exact vkCad3d_proj_rad_den_pos sa.cx sb.cx hPos hlt

private theorem vkCad3d_proj_rad_neg_eq (sa sb : VkabSurfModel)
    (hAok : sa.kind = vkabSurfSphere ∨ sa.kind = vkabSurfCylinder)
    (hBok : sb.kind = vkabSurfSphere ∨ sb.kind = vkabSurfCylinder)
    (hNe : sa.cx ≠ sb.cx) (hNeg : sb.cx - sa.cx < 0)
    (hlt : 2 * (-(sb.cx - sa.cx)) < 2 ^ 64) :
    let hasRadM : Nat := match vkCad3dPairRadPlane sa sb with | none => 0 | some _ => 1
    let radNumM : Int := match vkCad3dPairRadPlane sa sb with | none => 0 | some (rn, _) => rn
    let radDenM : Nat := match vkCad3dPairRadPlane sa sb with | none => 1 | some (_, rd) => rd
    1#64 = BitVec.ofNat 64 hasRadM ∧
    0 - (BitVec.ofInt 64 sb.cx * BitVec.ofInt 64 sb.cx -
      BitVec.ofInt 64 sa.cx * BitVec.ofInt 64 sa.cx +
      BitVec.ofInt 64 sa.r1 * BitVec.ofInt 64 sa.r1 -
      BitVec.ofInt 64 sb.r1 * BitVec.ofInt 64 sb.r1) = BitVec.ofInt 64 radNumM ∧
    2 * (0 - (BitVec.ofInt 64 sb.cx - BitVec.ofInt 64 sa.cx)) = BitVec.ofNat 64 radDenM := by
  have hP : vkCad3dPairRadPlane sa sb =
      some (-(sb.cx * sb.cx - sa.cx * sa.cx + sa.r1 * sa.r1 - sb.r1 * sb.r1),
        (2 * (-(sb.cx - sa.cx))).toNat) := by
    unfold vkCad3dPairRadPlane
    have hNotPos : ¬ (0 < sb.cx - sa.cx) := by omega
    simp only [hAok, hBok, hNe, hNotPos, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  dsimp only; rw [hP]; dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · simp only [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add,
      vkCad3d_bv64_neg_ofInt]
  · rw [show (2 : BitVec 64) = 2#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl, BitVec.mul_comm]
    exact vkCad3d_proj_rad_den_neg sa.cx sb.cx hNeg hlt

private theorem vkCad3d_proj_finish_wp {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m mF mR : Mem 64} {evPtr evCapBv infoPtr : BitVec 64} {sa sb : VkabSurfModel}
    {R : Mem 64 → Prop} (hValA : VkabSurfValid sa) (hValB : VkabSurfValid sb)
    (hCapFit : (vkCad3dProjectZPairEvents sa sb).length ≤ evCapBv.toNat)
    (hCap58 : evCapBv.toNat < 2 ^ 58)
    (hRm : R mR)
    (hmF : (VkCad3dRatEventArrayAt evPtr (vkCad3dProjectZPairEvents sa sb) ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * (vkCad3dProjectZPairEvents sa sb).length))
        (evCapBv.toNat - (vkCad3dProjectZPairEvents sa sb).length) ⋆
      VkCad3dProjInfoSlot infoPtr ⋆ Eq mR) mF)
    (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
      (rc = 1#64 ↔ VkabSurfValid sa ∧ VkabSurfValid sb ∧
        (vkCad3dProjectZPairEvents sa sb).length ≤ evCapBv.toNat) →
      (rc = 1#64 →
        (VkCad3dRatEventArrayAt evPtr (vkCad3dProjectZPairEvents sa sb) ⋆
         VkCad3dRatEventSlots
           (evPtr + BitVec.ofNat 64 (32 * (vkCad3dProjectZPairEvents sa sb).length))
           (evCapBv.toNat - (vkCad3dProjectZPairEvents sa sb).length) ⋆
         VkCad3dProjInfoAt infoPtr (vkCad3dProjectZPairInfo sa sb) ⋆ R) m') →
      (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    let hasRadM : Nat := match vkCad3dPairRadPlane sa sb with | none => 0 | some _ => 1
    let radNumM : Int := match vkCad3dPairRadPlane sa sb with | none => 0 | some (rn, _) => rn
    let radDenM : Nat := match vkCad3dPairRadPlane sa sb with | none => 1 | some (_, rd) => rd
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 (vkCad3dSurfZLead sa))) (Arg.var infoPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var infoPtr, Arg.imm 8, ()) } fun p1 =>
         Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 (vkCad3dSurfZLead sb))) (Arg.var p1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var infoPtr, Arg.imm 16, ()) } fun p2 =>
            Expr.store (t := i64)
              (Arg.var (BitVec.ofNat 64 (vkCad3dProjectZPairEvents sa sb).length)) (Arg.var p2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var infoPtr, Arg.imm 24, ()) } fun p3 =>
               Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 hasRadM)) (Arg.var p3.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var infoPtr, Arg.imm 32, ()) } fun p4 =>
                  Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 radNumM)) (Arg.var p4.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var infoPtr, Arg.imm 40, ()) } fun p5 =>
                     Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 radDenM)) (Arg.var p5.fst)
                       (Expr.ret (Arg.imm 1, ())))))))) mF := by
  let evs := vkCad3dProjectZPairEvents sa sb
  let info := vkCad3dProjectZPairInfo sa sb
  let hasRadM : Nat := match vkCad3dPairRadPlane sa sb with | none => 0 | some _ => 1
  let radNumM : Int := match vkCad3dPairRadPlane sa sb with | none => 0 | some (rn, _) => rn
  let radDenM : Nat := match vkCad3dPairRadPlane sa sb with | none => 1 | some (_, rd) => rd
  obtain ⟨s0, s1, s2, s3, s4, s5, hmI⟩ := vkCad3d_word64Slots_six_store
    (BitVec.ofInt 64 (vkCad3dSurfZLead sa)) (BitVec.ofInt 64 (vkCad3dSurfZLead sb))
    (BitVec.ofNat 64 evs.length) (BitVec.ofNat 64 hasRadM)
    (BitVec.ofInt 64 radNumM) (BitVec.ofNat 64 radDenM)
    (fperm% hmF : (VkCad3dProjInfoSlot infoPtr ⋆ _) mF)
  have hInfoEq : info =
      { a2 := vkCad3dSurfZLead sa, b2 := vkCad3dSurfZLead sb, nEmitted := evs.length,
        hasRadPlane := hasRadM, radNum := radNumM, radDen := radDenM } := by
    dsimp only [info, vkCad3dProjectZPairInfo, evs, hasRadM, radNumM, radDenM]
    cases vkCad3dPairRadPlane sa sb <;> rfl
  have hRadRg := vkCad3d_proj_radRg hValA hValB
  obtain ⟨ma, mb, hua, hdja, hCa, hRest⟩ := sep_iff.mp (fperm% hmI :
    ((cell64 infoPtr _ ⋆ cell64 (infoPtr + 8#64) _ ⋆ cell64 (infoPtr + 16#64) _ ⋆
      cell64 (infoPtr + 24#64) _ ⋆ cell64 (infoPtr + 32#64) _ ⋆
      cell64 (infoPtr + 40#64) _) ⋆ _) _)
  have hPiAt : VkCad3dProjInfoAt infoPtr info ma := by
    rw [hInfoEq]
    exact ⟨vkCad3d_surfZLead_bounds hValA, vkCad3d_surfZLead_bounds hValB,
      by dsimp only [evs]; omega, hRadRg.2.2, hRadRg.1, hRadRg.2.1, hCa⟩
  have hFinM := vkCad3d_sep_eq_weaken (fperm% (sep_iff.mpr ⟨ma, mb, hua, hdja, hPiAt, hRest⟩) :
    ((VkCad3dRatEventArrayAt evPtr evs ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * evs.length))
        (evCapBv.toNat - evs.length) ⋆ VkCad3dProjInfoAt infoPtr info) ⋆ Eq mR) _) hRm
  clear hmF hmI hInfoEq hRadRg hCa hRest hPiAt hRm
  apply vkCad3d_wp_store64 s0; c0_hfast_nogrp
  apply vkCad3d_wp_store64 s1; c0_hfast_nogrp
  apply vkCad3d_wp_store64 s2; c0_hfast_nogrp
  apply vkCad3d_wp_store64 s3; c0_hfast_nogrp
  apply vkCad3d_wp_store64 s4; c0_hfast_nogrp
  apply vkCad3d_wp_store64 s5; c0_hfast_nogrp
  exact hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hValA, hValB, hCapFit⟩, fun _ => rfl⟩
    (fun _ => by fperm hFinM) (fun h => absurd rfl h)

/-! ## 3. Function `7`: `vkCad3d_project_z_pair_wp` -/

private theorem vkCad3d_proj_ke {k : Nat} (hk32 : k < 2 ^ 32) {c : Nat} (hc64 : c < 2 ^ 64) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 c ↔ k = c := by
  have hkZ := vkCad3d_bv32_zext64_toNat k hk32
  exact ⟨fun h => by
    have := congrArg BitVec.toNat h
    rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at this; exact this,
   fun h => BitVec.eq_of_toNat_eq (by
    rw [hkZ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]; exact h)⟩

private theorem vkCad3d_proj_mfr {saPtr sbPtr : BitVec 64} {sa sb : VkabSurfModel}
    {mR : Mem 64} (hRoR : VkCad3dSurfRoAt saPtr sa mR ∧ VkCad3dSurfRoAt sbPtr sb mR)
    {P : Mem 64 → Prop} {ml : Mem 64} (hEqR : (Eq mR ⋆ P) ml) :
    loadVal ml i64 (saPtr + 16#64) = some (BitVec.ofInt 64 sa.cx) ∧
    loadVal ml i64 (saPtr + 112#64) = some (BitVec.ofInt 64 sa.r1) ∧
    loadVal ml i64 (saPtr + 120#64) = some (BitVec.ofInt 64 sa.r2) ∧
    loadVal ml i64 (sbPtr + 16#64) = some (BitVec.ofInt 64 sb.cx) ∧
    loadVal ml i64 (sbPtr + 112#64) = some (BitVec.ofInt 64 sb.r1) ∧
    loadVal ml i64 (sbPtr + 120#64) = some (BitVec.ofInt 64 sb.r2) := by
  rcases hRoR.1 with ⟨_, _, _, _, lcaR, _, _, _, _, _, _, _, _, _, _, _, lra1R, lra2R⟩
  rcases hRoR.2 with ⟨_, _, _, _, lcbR, _, _, _, _, _, _, _, _, _, _, _, lrb1R, lrb2R⟩
  exact ⟨loadVal_frame hEqR lcaR, loadVal_frame hEqR lra1R, loadVal_frame hEqR lra2R,
    loadVal_frame hEqR lcbR, loadVal_frame hEqR lrb1R, loadVal_frame hEqR lrb2R⟩

private theorem vkCad3d_proj_rad_none {sa sb : VkabSurfModel}
    (hF : ¬ ((sa.kind = vkabSurfSphere ∨ sa.kind = vkabSurfCylinder) ∧
      (sb.kind = vkabSurfSphere ∨ sb.kind = vkabSurfCylinder))) :
    vkCad3dPairRadPlane sa sb = none := by
  unfold vkCad3dPairRadPlane; split
  · rename_i hC; exact absurd ⟨hC.1, hC.2.1⟩ hF
  · rfl

private theorem vkCad3d_proj_cs2_eq (s : VkabSurfModel) (mask : Nat)
    (hCS : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) :
    vkCad3dProjectSurfEvents s mask =
      [{ num := s.cx, den := 1, srcMask := mask, kind := 0 },
       { num := s.cx - s.r1, den := 1, srcMask := mask, kind := 1 },
       { num := s.cx + s.r1, den := 1, srcMask := mask, kind := 1 }] := by
  unfold vkCad3dProjectSurfEvents; simp only [hCS, ↓reduceIte]

private theorem vkCad3d_proj_tor4_eq (s : VkabSurfModel) (mask : Nat)
    (hNCS : ¬ (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere))
    (hTor : s.kind = vkabSurfTorus) :
    vkCad3dProjectSurfEvents s mask =
      [{ num := s.cx, den := 1, srcMask := mask, kind := 0 },
       { num := s.cx - (s.r1 + s.r2), den := 1, srcMask := mask, kind := 1 },
       { num := s.cx - (s.r1 - s.r2), den := 1, srcMask := mask, kind := 1 },
       { num := s.cx + (s.r1 - s.r2), den := 1, srcMask := mask, kind := 1 },
       { num := s.cx + (s.r1 + s.r2), den := 1, srcMask := mask, kind := 1 }] := by
  unfold vkCad3dProjectSurfEvents; simp only [hNCS, ↓reduceIte]; simp only [hTor, ↓reduceIte]

private theorem vkCad3d_proj_cs2_join {evPtr infoPtr : BitVec 64} {cap : Nat}
    {pre tail dst : List VkCad3dRatEventModel} {e0 : VkCad3dRatEventModel} {mR mx : Mem 64}
    (hEq : (pre ++ [e0]) ++ tail = dst) (hTLen : tail.length = 2)
    (hOut : (VkCad3dRatEventArrayAt evPtr ((pre ++ [e0]) ++ tail) ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * ((pre ++ [e0]) ++ tail).length))
        (cap - ((pre ++ [e0]) ++ tail).length) ⋆ (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) mx) :
    (BitVec.ofNat 64 pre.length + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 dst.length) ∧
    (VkCad3dRatEventArrayAt evPtr dst ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * dst.length)) (cap - dst.length) ⋆
     VkCad3dProjInfoSlot infoPtr ⋆ Eq mR) mx := by
  rw [← hEq]; refine ⟨BitVec.eq_of_toNat_eq (by
    simp [BitVec.toNat_add, List.length_append, hTLen]), by fperm hOut⟩

private theorem vkCad3d_proj_tor4_join {evPtr infoPtr : BitVec 64} {cap : Nat}
    {pre tail dst : List VkCad3dRatEventModel} {e0 : VkCad3dRatEventModel} {mR mx : Mem 64}
    (hEq : (pre ++ [e0]) ++ tail = dst) (hTLen : tail.length = 4)
    (hOut : (VkCad3dRatEventArrayAt evPtr ((pre ++ [e0]) ++ tail) ⋆
      VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * ((pre ++ [e0]) ++ tail).length))
        (cap - ((pre ++ [e0]) ++ tail).length) ⋆ (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) mx) :
    (BitVec.ofNat 64 pre.length + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 dst.length) ∧
    (VkCad3dRatEventArrayAt evPtr dst ⋆
     VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * dst.length)) (cap - dst.length) ⋆
     VkCad3dProjInfoSlot infoPtr ⋆ Eq mR) mx := by
  rw [← hEq]; refine ⟨BitVec.eq_of_toNat_eq (by
    simp [BitVec.toNat_add, List.length_append, hTLen]), by fperm hOut⟩

private abbrev PjEvMem (evPtr infoPtr : BitVec 64) (cap : Nat) (mR : Mem 64)
    (xs : List VkCad3dRatEventModel) : Mem 64 → Prop :=
  VkCad3dRatEventArrayAt evPtr xs ⋆
  VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * xs.length)) (cap - xs.length) ⋆
  VkCad3dProjInfoSlot infoPtr ⋆ Eq mR

private def pjDefVal : (t : Ty) → Val t
  | .bool => false | .bits n => BitVec.zero n | .float f => BitVec.zero f.width
  | .pair a b => (pjDefVal a, pjDefVal b)

private def pjDefTup : (ts : List Ty) → Tup Val ts
  | [] => () | t :: ts => (pjDefVal t, pjDefTup ts)

private def pjDefConts : (ss : List (List Ty)) → Tup (fun ts => Cont ts) ss
  | [] => () | _ :: ss => (fun _ _ => True, pjDefConts ss)

private def pjPeelLJ {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :=
  match e with | .let_ _ k => (match k (pjDefTup _) with | .jnz _ _ e2 => e2 | o => o) | o => o

private def pjPeelCallLJ {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :=
  match e with | .call _ _ k => pjPeelLJ (k (pjDefTup _)) | o => o

private def pjPeelLet {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :=
  match e with | .let_ _ k => k (pjDefTup _) | o => o

private def pjPeelLoad {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :=
  match e with | .load _ _ k => k (pjDefVal _) | o => o

private def pjPeelGrpB0 {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) :=
  match e with
  | .group bs _ => (match bs (pjDefConts _) with | .cons b _ => b (pjDefTup _) | .nil => e)
  | o => o

private def pjPeelGrpK {rs : List Ty} (e : Expr Val (fun ts => Cont ts) rs) (J : Cont [i64]) :=
  match e with | .group (sig := [[.bits 64]]) _ k => k (J, ()) | o => o

private def pjZLeadExpr (sPtr kBv : Val i64) (J : Cont [i64]) :
    Expr Val (fun ts => Cont ts) [i64] :=
  let e0 := brep_vkcad3d_project_z_pair_body Val (fun ts => Cont ts)
    (sPtr, 0#64, 0#64, 0#64, 0#64, ())
  let e1 := pjPeelCallLJ (pjPeelCallLJ (pjPeelLJ (pjPeelLJ (pjPeelLJ (pjPeelLJ e0)))))
  match e1 with
  | .let_ _ k9 => match k9 (pjDefTup _) with
    | .load _ _ kl => match kl (pjDefVal _) with
      | .let_ { code := .zext 32 64, .. } k10 =>
          let e2 := pjPeelLet (pjPeelLoad (pjPeelLet (k10 (kBv, ()))))
          let e3 := pjPeelGrpB0 (pjPeelGrpB0 (pjPeelGrpB0 (pjPeelGrpB0 (pjPeelGrpB0 e2))))
          let e4 := pjPeelLJ (pjPeelLet (pjPeelLet e3))
          pjPeelGrpK e4 J
      | _ => e1
    | _ => e1
  | _ => e1

private theorem pj_zlead_wp {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {sPtr : BitVec 64} {s : VkabSurfModel} {J : Cont [i64]}
    (hVal : VkabSurfValid s) (hk32 : s.kind < 2 ^ 32)
    (lsc : loadVal m i64 (sPtr + 8#64) = some (BitVec.ofNat 64 s.frameScale))
    (luz : loadVal m i64 (sPtr + 56#64) = some (BitVec.ofInt 64 s.uz))
    (lvz : loadVal m i64 (sPtr + 80#64) = some (BitVec.ofInt 64 s.vz))
    (lwz : loadVal m i64 (sPtr + 104#64) = some (BitVec.ofInt 64 s.wz))
    (lr1 : loadVal m i64 (sPtr + 112#64) = some (BitVec.ofInt 64 s.r1))
    (lr2 : loadVal m i64 (sPtr + 120#64) = some (BitVec.ofInt 64 s.r2))
    (hJ : ∀ vs ml, (m = ml ∧ vs.1 = BitVec.ofInt 64 (vkCad3dSurfZLead s)) → J vs ml) :
    wp Γ Q X (pjZLeadExpr sPtr (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind)) J) m := by
  dsimp only [pjZLeadExpr, pjPeelGrpK, pjPeelGrpB0, pjPeelCallLJ, pjPeelLet, pjPeelLoad,
    pjPeelLJ, pjDefConts, pjDefTup, pjDefVal, brep_vkcad3d_project_z_pair_body]
  have hKe := fun k hk64 => vkCad3d_proj_ke hk32 (c := k) hk64
  have hZ := vkCad3d_zlead_bv_eq hVal; c0_hfast_nogrp
  · pj_l64 luz; pj_l64 luz; pj_l64 lvz; pj_l64 lvz
    simp only [(hKe 1 (by decide)).mp hc, ↓reduceIte] at hZ; exact hJ _ _ ⟨rfl, hZ⟩
  · have hN1 : s.kind ≠ vkabSurfCylinder := fun h => hc ((hKe 1 (by decide)).mpr h)
    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
      m = ml ∧ v = BitVec.ofInt 64 (vkCad3dSurfZLead s))
    · rintro _ ⟨_, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp; exact hJ _ _ hP
    · intro _ hJ'; c0_hfast_nogrp
      · pj_l64 lr2; pj_l64 lr2; pj_l64 luz; pj_l64 luz; pj_l64 lvz
        pj_l64 lvz; pj_l64 lr1; pj_l64 lr1; pj_l64 lwz; pj_l64 lwz
        simp only [(hKe 2 (by decide)).mp hc, ↓reduceIte] at hZ; exact hJ' _ _ ⟨rfl, hZ⟩
      · have hN2 : s.kind ≠ vkabSurfCone := fun h => hc ((hKe 2 (by decide)).mpr h)
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
          m = ml ∧ v = BitVec.ofInt 64 (vkCad3dSurfZLead s))
        · rintro _ ⟨_, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp; exact hJ' _ _ hP
        · intro _ hJ''
          apply wp_join_group (ts := []) (P := fun () ml =>
            m = ml ∧ (s.kind = vkabSurfSphere ∨ s.kind = vkabSurfTorus))
          · rintro _ ⟨⟩ _ ⟨rfl, h34⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            pj_l64 lsc; pj_l64 lsc; simp only [hN1, hN2, h34, ↓reduceIte] at hZ
            exact hJ'' _ _ ⟨rfl, hZ⟩
          · intro _ hJm; c0_hfast_nogrp
            · exact hJm _ _ ⟨rfl, Or.inl ((hKe 3 (by decide)).mp hc)⟩
            · exact hJm _ _ ⟨rfl, Or.inr ((hKe 4 (by decide)).mp hc)⟩
            · rename_i hN3
              simp only [hN1, hN2,
                show ¬ (s.kind = vkabSurfSphere ∨ s.kind = vkabSurfTorus) from
                  fun h => h.elim (fun h3 => hN3 ((hKe 3 (by decide)).mpr h3))
                    (fun h4 => hc ((hKe 4 (by decide)).mpr h4)), ↓reduceIte] at hZ
              exact hJ'' _ _ ⟨rfl, hZ⟩

local macro "pj_ev4s " s0:term:max s1:term:max s2:term:max s3:term:max : tactic =>
  `(tactic| (pj_s64 $s0; pj_s64a $s1; pj_s64a $s2; pj_s64a $s3))

/-- 7. `brep_vkcad3d_project_z_pair`: exact pairwise z-projection & critical x-events. -/
public theorem vkCad3d_project_z_pair_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcad3d_check_surf" vkCad3dCheckSurfSpec) :
    ∀ xs m Q X, vkCad3dProjectZPairSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_project_z_pair.body xs m Q X := by
  dsimp [brep_vkcad3d_project_z_pair, vkCad3dProjectZPairSpec]
  rintro ⟨saPtr, sbPtr, evPtr, evCapBv, infoPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSaNe, hSbNe, hEvNe, hInfoNe, sa, sb, R, hCap58, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_project_z_pair_body
    c0_hfast_nogrp <;> first | exact hQ0 |
      (rcases hNull with h | h | h | h <;> first | exact absurd h ‹_› | omega)
  · dsimp only at hSaNe hSbNe hEvNe hInfoNe hMem hRo hQ
    let evs := vkCad3dProjectZPairEvents sa sb; let info := vkCad3dProjectZPairInfo sa sb
    let ok := VkabSurfValid sa ∧ VkabSurfValid sb ∧ evs.length ≤ evCapBv.toNat
    have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
    have hF3 : VkCad3dHold (¬ ok → Q (3#64, ()) m) := ⟨fun hN => hHold.val 3#64 m
      (Or.inr (Or.inl rfl)) (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)⟩
    have hF5 : VkCad3dHold (¬ ok → Q (5#64, ()) m) := ⟨fun hN => hHold.val 5#64 m
      (Or.inr (Or.inr rfl)) (vkCad3d_fail_iff (k := 5) (by decide) (by decide) hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)⟩
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dRatEventSlots evPtr evCapBv.toNat ⋆ VkCad3dProjInfoSlot infoPtr) ⋆ R) m)
    have hMemEq : (VkCad3dRatEventSlots evPtr evCapBv.toNat ⋆
        VkCad3dProjInfoSlot infoPtr ⋆ Eq mR) m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1
    have ⟨hSa0, hSb0⟩ := hRo m (VkCad3dRatEventSlots evPtr evCapBv.toNat ⋆
      VkCad3dProjInfoSlot infoPtr) (by fperm hMem)
    unfold Func.wp brep_vkcad3d_project_z_pair_body
    c0_hfast_nogrp <;> (try exact absurd hc hSaNe) <;> (try exact absurd hc hSbNe) <;>
      (try exact absurd hc hEvNe) <;> (try exact absurd hc hInfoNe)
    apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, vkCad3dCheckSurfSpec]
    refine Or.inr ⟨hSaNe, sa, hSa0, fun rcA _ hIffA => ?_⟩; c0_hfast_nogrp
    · exact hF3.val fun h => hc (hIffA.mpr h.1)
    have hValA : VkabSurfValid sa := hIffA.mp hc
    apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, vkCad3dCheckSurfSpec]
    refine Or.inr ⟨hSbNe, sb, hSb0, fun rcB _ hIffB => ?_⟩; c0_hfast_nogrp
    · exact hF3.val fun h => hc (hIffB.mpr h.2.1)
    have hValB : VkabSurfValid sb := hIffB.mp hc
    rcases hSa0 with ⟨⟨_, hka32, _, hcaR, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      _, lka, lsca, lcxa, _, _, _, _, luza, _, _, lvza, _, _, lwza, lra1, lra2⟩
    rcases hSb0 with ⟨⟨_, hkb32, _, hcbR, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      _, lkb, lscb, lcxb, _, _, _, _, luzb, _, _, lvzb, _, _, lwzb, lrb1, lrb2⟩
    have hKeA := fun k hk64 => vkCad3d_proj_ke hka32 (c := k) hk64
    have hKeB := fun k hk64 => vkCad3d_proj_ke hkb32 (c := k) hk64
    let na1M : Nat := if sa.kind = vkabSurfCylinder ∨ sa.kind = vkabSurfSphere then 3 else 1
    let nb1M : Nat := if sb.kind = vkabSurfCylinder ∨ sb.kind = vkabSurfSphere then 3 else 1
    let naM := (vkCad3dProjectSurfEvents sa 1).length
    let nbM := (vkCad3dProjectSurfEvents sb 2).length
    have hNaL := vkCad3d_surf_events_len sa 1; have hNbL := vkCad3d_surf_events_len sb 2
    let hasRadM : Nat := match vkCad3dPairRadPlane sa sb with | none => 0 | some _ => 1
    let radNumM : Int := match vkCad3dPairRadPlane sa sb with | none => 0 | some (rn, _) => rn
    let radDenM : Nat := match vkCad3dPairRadPlane sa sb with | none => 1 | some (_, rd) => rd
    have hEvsLen : evs.length = naM + nbM + hasRadM := by
      dsimp only [evs, vkCad3dProjectZPairEvents, naM, nbM, hasRadM]
      cases vkCad3dPairRadPlane sa sb <;> simp [List.length_append, Nat.add_assoc]
    have hRadB := vkCad3d_radPlane_bounds hValA hValB
    have hEvA := vkCad3d_surf_events_inI64 hValA; have hEvB := vkCad3d_surf_events_inI64 hValB
    apply vkCad3d_wp_load32 lka; c0_hfast_nogrp; apply vkCad3d_wp_load32 lkb; c0_hfast_nogrp
    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofNat 64 na1M)
    · rintro _J1 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
      apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofNat 64 naM)
      · rintro _J2 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofNat 64 nb1M)
        · rintro _J3 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
          apply wp_join_group (ts := [i64])
            (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofNat 64 nbM)
          · rintro _J4 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            apply wp_join_group (ts := [i64, i64, i64])
              (P := fun (hr, rn, rd, ()) ml => m = ml ∧ hr = BitVec.ofNat 64 hasRadM ∧
                rn = BitVec.ofInt 64 radNumM ∧ rd = BitVec.ofNat 64 radDenM)
            · rintro _Jrad ⟨_, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩; dsimp only [Blocks.get_here]
              have hNaLe5 : naM ≤ 5 := by
                dsimp only [naM]; rw [hNaL]; split <;> (try split) <;> omega
              have hNbLe5 : nbM ≤ 5 := by
                dsimp only [nbM]; rw [hNbL]; split <;> (try split) <;> omega
              have hHrLe1 : hasRadM ≤ 1 := by
                dsimp only [hasRadM]; cases vkCad3dPairRadPlane sa sb <;> (dsimp only; omega)
              have hEvsLt12 : evs.length ≤ 11 := by omega
              c0_hfast_nogrp
              · exact hF5.val fun h => by omega
              have hCapFit : evs.length ≤ evCapBv.toNat := by omega
              apply wp_join_group (ts := [i64])
                (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 (vkCad3dSurfZLead sa))
              · rintro _Ja2 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                apply wp_join_group (ts := [i64])
                  (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 (vkCad3dSurfZLead sb))
                · rintro _Jb2 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                  have hRoR := hRo mR emp (by fperm hRm)
                  have hMfr := fun (P : Mem 64 → Prop) (ml : Mem 64) (h : (Eq mR ⋆ P) ml) =>
                    vkCad3d_proj_mfr hRoR h
                  let ea0 : VkCad3dRatEventModel :=
                    { num := sa.cx, den := 1, srcMask := 1, kind := 0 }
                  let eaList := vkCad3dProjectSurfEvents sa 1
                  let ebList := vkCad3dProjectSurfEvents sb 2
                  let EM := PjEvMem evPtr infoPtr evCapBv.toNat mR
                  have hStartM' : (VkCad3dRatEventArrayAt evPtr [] ⋆
                      VkCad3dRatEventSlots
                        (evPtr + BitVec.ofNat 64 (32 * ([] : List VkCad3dRatEventModel).length))
                        (evCapBv.toNat - ([] : List VkCad3dRatEventModel).length) ⋆
                      (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) m := by
                    rw [VkCad3dRatEventArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
                      Nat.sub_zero]; fperm hMemEq
                  have hEa0 := vkCad3d_ratEvent_write_at (posBv := 0#64) (acc := [])
                    (cap := evCapBv.toNat) ea0 rfl
                    (by have hNaPos : 1 ≤ naM := by
                          dsimp only [naM]; rw [hNaL]; split <;> (try split) <;> omega
                        simp only [List.length_nil]; omega)
                    ⟨hEvA.1, by dsimp [ea0]; decide, by dsimp [ea0]; decide,
                      by dsimp [ea0]; decide⟩ hStartM'
                  c0_hfast_nogrp; apply vkCad3d_wp_load64 lcxa; pj_s64 hEa0.1
                  pj_s64a hEa0.2.1; pj_s64a hEa0.2.2.1; pj_s64a hEa0.2.2.2.1
                  apply wp_join_group (ts := [i64]) (P := fun (posA, ()) mA =>
                    posA = BitVec.ofNat 64 eaList.length ∧ EM eaList mA)
                  · rintro _Jpa ⟨_, ⟨⟩⟩ mA ⟨rfl, hmA⟩; dsimp only [Blocks.get_here]
                    let eb0 : VkCad3dRatEventModel :=
                      { num := sb.cx, den := 1, srcMask := 2, kind := 0 }
                    have hLaA := hMfr _ mA (fperm% hmA)
                    have hEb0 := vkCad3d_ratEvent_write_at (posBv := BitVec.ofNat 64 eaList.length)
                      (acc := eaList) (cap := evCapBv.toNat) eb0
                      (vkCad3d_bv64_ofNat_toNat (by
                        dsimp only [eaList]; rw [hNaL]; split <;> (try split) <;> decide))
                      (by rw [hEvsLen] at hCapFit; dsimp only [eaList, naM, nbM] at *
                          rw [hNbL] at hCapFit
                          split at hCapFit <;> (try split at hCapFit) <;> omega)
                      ⟨hEvB.1, by dsimp [eb0]; decide, by dsimp [eb0]; decide,
                        by dsimp [eb0]; decide⟩ (fperm% hmA)
                    c0_hfast_nogrp; apply vkCad3d_wp_load64 hLaA.2.2.2.1; pj_s64 hEb0.1
                    pj_s64a hEb0.2.1; pj_s64a hEb0.2.2.1; pj_s64a hEb0.2.2.2.1
                    apply wp_join_group (ts := [i64]) (P := fun (posB, ()) mB =>
                      posB = BitVec.ofNat 64 (eaList ++ ebList).length ∧ EM (eaList ++ ebList) mB)
                    · rintro _Jpb ⟨_, ⟨⟩⟩ mB ⟨rfl, hmB⟩
                      dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      apply wp_join_group (ts := [i64]) (P := fun (posF, ()) mF =>
                        posF = BitVec.ofNat 64 evs.length ∧ EM evs mF)
                      · rintro _Jpf ⟨_, ⟨⟩⟩ mF ⟨rfl, hmF⟩; dsimp only [Blocks.get_here]
                        exact vkCad3d_proj_finish_wp hValA hValB hCapFit hCap58 hRm hmF hHold
                      · intro _Jpf hJpf; c0_hfast_nogrp
                        · have hSome : vkCad3dPairRadPlane sa sb = some (radNumM, radDenM) := by
                            dsimp only [hasRadM, radNumM, radDenM] at hc ⊢
                            cases hP : vkCad3dPairRadPlane sa sb with
                            | none => rw [hP] at hc; exact absurd rfl hc
                            | some _ => rfl
                          have hEvsEq : evs = (eaList ++ ebList) ++
                              [{ num := radNumM, den := radDenM, srcMask := 3, kind := 2 }] := by
                            dsimp only [evs, vkCad3dProjectZPairEvents, eaList, ebList]; rw [hSome]
                          have hRadRg := vkCad3d_proj_radRg hValA hValB
                          have hEvLenB : (eaList ++ ebList).length = naM + nbM := List.length_append
                          have hWr := vkCad3d_ratEvent_write_at
                            (posBv := BitVec.ofNat 64 (eaList ++ ebList).length)
                            (acc := eaList ++ ebList) (cap := evCapBv.toNat)
                            { num := radNumM, den := radDenM, srcMask := 3, kind := 2 }
                            (vkCad3d_bv64_ofNat_toNat (by rw [hEvLenB]; omega))
                            (by rw [hEvsEq, List.length_append, List.length_singleton] at hCapFit
                                omega)
                            ⟨hRadRg.1, hRadRg.2.1, by dsimp; decide, by dsimp; decide⟩ (fperm% hmB)
                          pj_s64 hWr.1; pj_s64 hWr.2.1; pj_s64a hWr.2.2.1; pj_s64a hWr.2.2.2.1
                          apply hJpf; rw [hEvsEq]; refine ⟨BitVec.eq_of_toNat_eq (by
                            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append,
                              List.length_singleton, show (1 : BitVec 64).toNat = 1 from rfl]
                            have : eaList.length + ebList.length = naM + nbM := rfl; omega), ?_⟩
                          dsimp only [Arg.val, EM, PjEvMem]
                          simpa [List.length_append, Nat.add_assoc] using (fperm% hWr.2.2.2.2 :
                            (VkCad3dRatEventArrayAt evPtr _ ⋆ VkCad3dRatEventSlots _ _ ⋆
                             VkCad3dProjInfoSlot infoPtr ⋆ Eq mR) _)
                        · have hNone : vkCad3dPairRadPlane sa sb = none := by
                            dsimp only [hasRadM] at hc
                            cases hP : vkCad3dPairRadPlane sa sb with
                            | none => rfl
                            | some _ => rw [hP] at hc; exact absurd hc (by dsimp; decide)
                          have hEvsEq : evs = eaList ++ ebList := by
                            dsimp only [evs, vkCad3dProjectZPairEvents, eaList, ebList]; rw [hNone]
                          apply hJpf; rw [hEvsEq]; exact ⟨rfl, hmB⟩
                    · intro _Jpb hJpb
                      have hEb0M := by
                        simpa only [List.length_append, List.length_singleton] using hEb0.2.2.2.2
                      have hLaB := hMfr _ _ (fperm% hEb0M)
                      have hLenB1 : (eaList ++ [eb0]).length = eaList.length + 1 := by simp
                      have hBPos1 : BitVec.ofNat 64 eaList.length + 1#64 =
                          BitVec.ofNat 64 (eaList ++ [eb0]).length := by
                        rw [hLenB1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
                      apply wp_join_group (ts := []) (P := fun () ml =>
                        (VkCad3dRatEventArrayAt evPtr (eaList ++ [eb0]) ⋆
                          VkCad3dRatEventSlots
                            (evPtr + BitVec.ofNat 64 (32 * (eaList.length + 1)))
                            (evCapBv.toNat - (eaList.length + 1)) ⋆
                          (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) ml ∧
                        (sb.kind = vkabSurfCylinder ∨ sb.kind = vkabSurfSphere))
                      · rintro _JbOr ⟨⟩ ml ⟨hEb0M', hCS⟩; dsimp only [Blocks.get_here]
                        have hEb0M'2 : (VkCad3dRatEventArrayAt evPtr (eaList ++ [eb0]) ⋆
                            VkCad3dRatEventSlots
                              (evPtr + BitVec.ofNat 64 (32 * (eaList ++ [eb0]).length))
                              (evCapBv.toNat - (eaList ++ [eb0]).length) ⋆
                            (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) ml := by
                          simpa only [List.length_append, List.length_singleton] using hEb0M'
                        have hLaB := hMfr _ ml (fperm% hEb0M'2)
                        have hEbEq := vkCad3d_proj_cs2_eq sb 2 hCS
                        have hW := vkCad3d_proj_write_cs2
                          (posBv := BitVec.ofNat 64 eaList.length + 1#64) (acc := eaList ++ [eb0])
                          (cap := evCapBv.toNat) (mask := 2) (s := sb)
                          (by rw [hBPos1, vkCad3d_bv64_ofNat_toNat (by
                                dsimp only [eaList] at *; omega)])
                          (by rw [hEvsLen] at hCapFit; dsimp only [naM, nbM, eaList] at hCapFit ⊢
                              rw [hEbEq] at hCapFit; simp at hCapFit ⊢; omega)
                          hCap58 (by decide) ⟨hEvB.2.1, hEvB.2.2.1⟩ hEb0M'2
                        have hL1 := hMfr _ _ (fperm% hW.2.2.2.2.1)
                        c0_hfast_nogrp; pj_l64 hLaB.2.2.2.1; pj_l64 hLaB.2.2.2.2.1
                        rw [vkCad3d_bv64_ofInt_sub]; pj_ev4s hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
                        pj_l64 hL1.2.2.2.1; pj_l64 hL1.2.2.2.2.1; rw [vkCad3d_bv64_ofInt_add]
                        have hW1 := hW.2.2.2.2.2; pj_ev4s hW1.1 hW1.2.1 hW1.2.2.1 hW1.2.2.2.1
                        apply hJpb; dsimp only [Arg.val, EM, PjEvMem]
                        exact vkCad3d_proj_cs2_join (pre := eaList) (e0 := eb0)
                          (tail := [{ num := sb.cx - sb.r1, den := 1, srcMask := 2, kind := 1 },
                            { num := sb.cx + sb.r1, den := 1, srcMask := 2, kind := 1 }])
                          (by dsimp only [ebList, eb0]; rw [hEbEq]; simp [List.append_assoc])
                          rfl (by simpa [List.length_append] using hW1.2.2.2.2)
                      · intro _JbOr hJbOr; c0_hfast_nogrp
                        · exact hJbOr _ _ ⟨hEb0M, Or.inl ((hKeB 1 (by decide)).mp hc)⟩
                        · exact hJbOr _ _ ⟨hEb0M, Or.inr ((hKeB 3 (by decide)).mp hc)⟩
                        · rename_i hN1
                          have hNCS : ¬ (sb.kind = vkabSurfCylinder ∨ sb.kind = vkabSurfSphere) :=
                            fun h => h.elim (fun h1 => hN1 ((hKeB 1 (by decide)).mpr h1))
                              (fun h3 => hc ((hKeB 3 (by decide)).mpr h3))
                          apply wp_join_group (ts := [i64]) (P := fun (posB, ()) mB =>
                            posB = BitVec.ofNat 64 (eaList ++ ebList).length ∧
                            EM (eaList ++ ebList) mB)
                          · rintro _Jpb2 ⟨_, ⟨⟩⟩ mB hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                            exact hJpb _ _ hP
                          · intro _Jpb2 hJpb2; c0_hfast_nogrp
                            · have hEbEq :=
                                vkCad3d_proj_tor4_eq sb 2 hNCS ((hKeB 4 (by decide)).mp hc)
                              have hEb0M2 := hEb0M
                              rw [show eaList.length + 1 = (eaList ++ [eb0]).length by simp]
                                at hEb0M2
                              have hW := vkCad3d_proj_write_tor4
                                (posBv := BitVec.ofNat 64 eaList.length + 1#64)
                                (acc := eaList ++ [eb0]) (cap := evCapBv.toNat) (mask := 2)
                                (s := sb)
                                (by rw [hBPos1, vkCad3d_bv64_ofNat_toNat (by
                                      dsimp only [eaList] at *; omega)])
                                (by rw [hEvsLen] at hCapFit
                                    dsimp only [naM, nbM, eaList] at hCapFit ⊢
                                    rw [hEbEq] at hCapFit; simp at hCapFit ⊢; omega)
                                hCap58 (by decide) ⟨hEvB.2.2.2.2.2.1, hEvB.2.2.2.2.2.2.1,
                                  hEvB.2.2.2.2.2.2.2.1, hEvB.2.2.2.2.2.2.2.2⟩ hEb0M2
                              have hW1 := hW.2.2.2.2.2; have hW2 := hW1.2.2.2.2.2
                              have hW3 := hW2.2.2.2.2.2
                              have hL1 := hMfr _ _ (fperm% hW.2.2.2.2.1)
                              have hL2 := hMfr _ _ (fperm% hW1.2.2.2.2.1)
                              have hL3 := hMfr _ _ (fperm% hW2.2.2.2.2.1)
                              pj_l64 hLaB.2.2.2.2.1; pj_l64 hLaB.2.2.2.2.2; pj_l64 hLaB.2.2.2.2.1
                              pj_l64 hLaB.2.2.2.2.2; pj_l64 hLaB.2.2.2.1
                              rw [vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_sub]
                              pj_ev4s hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1; pj_l64 hL1.2.2.2.1
                              rw [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_sub]
                              pj_ev4s hW1.1 hW1.2.1 hW1.2.2.1 hW1.2.2.2.1; pj_l64 hL2.2.2.2.1
                              rw [vkCad3d_bv64_ofInt_add]
                              pj_ev4s hW2.1 hW2.2.1 hW2.2.2.1 hW2.2.2.2.1; pj_l64 hL3.2.2.2.1
                              rw [vkCad3d_bv64_ofInt_add]
                              pj_ev4s hW3.1 hW3.2.1 hW3.2.2.1 hW3.2.2.2.1
                              apply hJpb2; dsimp only [Arg.val, EM, PjEvMem]
                              let t4 : List VkCad3dRatEventModel :=
                                [{ num := sb.cx - (sb.r1 + sb.r2), den := 1,
                                   srcMask := 2, kind := 1 },
                                 { num := sb.cx - (sb.r1 - sb.r2), den := 1,
                                   srcMask := 2, kind := 1 },
                                 { num := sb.cx + (sb.r1 - sb.r2), den := 1,
                                   srcMask := 2, kind := 1 },
                                 { num := sb.cx + (sb.r1 + sb.r2), den := 1,
                                   srcMask := 2, kind := 1 }]
                              exact vkCad3d_proj_tor4_join (pre := eaList) (e0 := eb0) (tail := t4)
                                (by dsimp only [ebList, eb0, t4]
                                    rw [hEbEq]; simp [List.append_assoc])
                                rfl (by simpa [t4, List.length_append] using hW3.2.2.2.2)
                            · have hEbEq : ebList = [eb0] := by
                                dsimp only [ebList, vkCad3dProjectSurfEvents, eb0]
                                simp only [hNCS, show sb.kind ≠ vkabSurfTorus from fun h =>
                                  hc ((hKeB 4 (by decide)).mpr h), ↓reduceIte]
                              apply hJpb2; rw [hEbEq]
                              exact ⟨hBPos1, by
                                dsimp only [Arg.val, EM, PjEvMem]
                                rw [List.length_append, List.length_singleton]; fperm hEb0M⟩
                  · intro _Jpa hJpa
                    have hEa0M := by
                      simpa only [List.nil_append, List.length_nil, Nat.zero_add,
                        List.length_singleton] using hEa0.2.2.2.2
                    have hLa0 := hMfr _ _ (fperm% hEa0M); clear hStartM' hEa0
                    apply wp_join_group (ts := []) (P := fun () ml =>
                      (VkCad3dRatEventArrayAt evPtr [ea0] ⋆
                        VkCad3dRatEventSlots (evPtr + BitVec.ofNat 64 (32 * 1))
                          (evCapBv.toNat - 1) ⋆ (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) ml ∧
                      (sa.kind = vkabSurfCylinder ∨ sa.kind = vkabSurfSphere))
                    · rintro _JaOr ⟨⟩ ml ⟨hEa0M', hCS⟩; dsimp only [Blocks.get_here]
                      have hEa0M2 : (VkCad3dRatEventArrayAt evPtr ([] ++ [ea0]) ⋆
                          VkCad3dRatEventSlots
                            (evPtr + BitVec.ofNat 64 (32 * ([] ++ [ea0]).length))
                            (evCapBv.toNat - ([] ++ [ea0]).length) ⋆
                          (VkCad3dProjInfoSlot infoPtr ⋆ Eq mR)) ml := hEa0M'
                      have hLa0 := hMfr _ ml (fperm% hEa0M2)
                      have hEaEq := vkCad3d_proj_cs2_eq sa 1 hCS
                      have hW := vkCad3d_proj_write_cs2 (posBv := 1#64) (acc := [] ++ [ea0])
                        (cap := evCapBv.toNat) (mask := 1) (s := sa) rfl
                        (by rw [hEvsLen] at hCapFit; dsimp only [naM] at hCapFit
                            rw [hEaEq] at hCapFit; simp at hCapFit ⊢; omega)
                        hCap58 (by decide) ⟨hEvA.2.1, hEvA.2.2.1⟩ hEa0M2
                      have hL1 := hMfr _ _ (fperm% hW.2.2.2.2.1)
                      c0_hfast_nogrp; pj_l64 hLa0.1; pj_l64 hLa0.2.1; rw [vkCad3d_bv64_ofInt_sub]
                      pj_ev4s hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
                      pj_l64 hL1.1; pj_l64 hL1.2.1; rw [vkCad3d_bv64_ofInt_add]
                      have hW1 := hW.2.2.2.2.2; pj_ev4s hW1.1 hW1.2.1 hW1.2.2.1 hW1.2.2.2.1
                      apply hJpa; dsimp only [Arg.val, EM, PjEvMem]
                      exact vkCad3d_proj_cs2_join (pre := []) (by
                        dsimp only [eaList, ea0]; rw [hEaEq]; rfl) rfl hW1.2.2.2.2
                    · intro _JaOr hJaOr; c0_hfast_nogrp
                      · exact hJaOr _ _ ⟨hEa0M, Or.inl ((hKeA 1 (by decide)).mp hc)⟩
                      · exact hJaOr _ _ ⟨hEa0M, Or.inr ((hKeA 3 (by decide)).mp hc)⟩
                      · rename_i hN1
                        have hNCS : ¬ (sa.kind = vkabSurfCylinder ∨ sa.kind = vkabSurfSphere) :=
                          fun h => h.elim (fun h1 => hN1 ((hKeA 1 (by decide)).mpr h1))
                            (fun h3 => hc ((hKeA 3 (by decide)).mpr h3))
                        apply wp_join_group (ts := [i64]) (P := fun (posA, ()) mA =>
                          posA = BitVec.ofNat 64 eaList.length ∧ EM eaList mA)
                        · rintro _Jpa2 ⟨_, ⟨⟩⟩ mA hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                          exact hJpa _ _ hP
                        · intro _Jpa2 hJpa2; c0_hfast_nogrp
                          · have hEaEq :=
                              vkCad3d_proj_tor4_eq sa 1 hNCS ((hKeA 4 (by decide)).mp hc)
                            have hW := vkCad3d_proj_write_tor4 (posBv := 1#64) (acc := [] ++ [ea0])
                              (cap := evCapBv.toNat) (mask := 1) (s := sa) rfl
                              (by rw [hEvsLen] at hCapFit; dsimp only [naM] at hCapFit
                                  rw [hEaEq] at hCapFit; simp at hCapFit ⊢; omega)
                              hCap58 (by decide) ⟨hEvA.2.2.2.2.2.1, hEvA.2.2.2.2.2.2.1,
                                hEvA.2.2.2.2.2.2.2.1, hEvA.2.2.2.2.2.2.2.2⟩ hEa0M
                            have hW1 := hW.2.2.2.2.2; have hW2 := hW1.2.2.2.2.2
                            have hW3 := hW2.2.2.2.2.2
                            have hL1 := hMfr _ _ (fperm% hW.2.2.2.2.1)
                            have hL2 := hMfr _ _ (fperm% hW1.2.2.2.2.1)
                            have hL3 := hMfr _ _ (fperm% hW2.2.2.2.2.1)
                            pj_l64 hLa0.2.1; pj_l64 hLa0.2.2.1; pj_l64 hLa0.2.1; pj_l64 hLa0.2.2.1
                            pj_l64 hLa0.1; rw [vkCad3d_bv64_ofInt_add, vkCad3d_bv64_ofInt_sub]
                            pj_ev4s hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1; pj_l64 hL1.1
                            rw [vkCad3d_bv64_ofInt_sub, vkCad3d_bv64_ofInt_sub]
                            pj_ev4s hW1.1 hW1.2.1 hW1.2.2.1 hW1.2.2.2.1; pj_l64 hL2.1
                            rw [vkCad3d_bv64_ofInt_add]
                            pj_ev4s hW2.1 hW2.2.1 hW2.2.2.1 hW2.2.2.2.1; pj_l64 hL3.1
                            rw [vkCad3d_bv64_ofInt_add]
                            pj_ev4s hW3.1 hW3.2.1 hW3.2.2.1 hW3.2.2.2.1
                            apply hJpa2; dsimp only [Arg.val, EM, PjEvMem]
                            exact vkCad3d_proj_tor4_join (pre := []) (by
                              dsimp only [eaList, ea0]; rw [hEaEq]; rfl) rfl hW3.2.2.2.2
                          · have hEaEq : eaList = [ea0] := by
                              dsimp only [eaList, vkCad3dProjectSurfEvents, ea0]
                              simp only [hNCS, show sa.kind ≠ vkabSurfTorus from fun h =>
                                hc ((hKeA 4 (by decide)).mpr h), ↓reduceIte]
                            apply hJpa2; rw [hEaEq]
                            exact ⟨rfl, by dsimp only [Arg.val, EM, PjEvMem]; simpa using
                              (fperm% hEa0M : (VkCad3dRatEventArrayAt evPtr ([] ++ [ea0]) ⋆
                               VkCad3dRatEventSlots _ _ ⋆ VkCad3dProjInfoSlot infoPtr ⋆ Eq mR) _)⟩
                · intro _Jb2 hJb2
                  exact pj_zlead_wp hValB hkb32 lscb luzb lvzb lwzb lrb1 lrb2 hJb2
              · intro _Ja2 hJa2
                exact pj_zlead_wp hValA hka32 lsca luza lvza lwza lra1 lra2 hJa2
            · intro _Jrad hJrad
              have hRadNone : ¬ ((sa.kind = vkabSurfSphere ∨ sa.kind = vkabSurfCylinder) ∧
                  (sb.kind = vkabSurfSphere ∨ sb.kind = vkabSurfCylinder)) →
                  m = m ∧ (0#64 : BitVec 64) = BitVec.ofNat 64 hasRadM ∧
                  (0#64 : BitVec 64) = BitVec.ofInt 64 radNumM ∧
                  (1#64 : BitVec 64) = BitVec.ofNat 64 radDenM := fun hF => by
                have hN := vkCad3d_proj_rad_none hF
                dsimp only [hasRadM, radNumM, radDenM]; rw [hN]; exact ⟨rfl, rfl, rfl, rfl⟩
              apply wp_join_group (ts := []) (P := fun () ml =>
                m = ml ∧ (sa.kind = vkabSurfSphere ∨ sa.kind = vkabSurfCylinder))
              · rintro _ ⟨⟩ _ ⟨rfl, hAok⟩; dsimp only [Blocks.get_here]
                apply wp_join_group (ts := []) (P := fun () ml =>
                  m = ml ∧ (sb.kind = vkabSurfSphere ∨ sb.kind = vkabSurfCylinder))
                · rintro _ ⟨⟩ _ ⟨rfl, hBok⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  pj_l64 lcxa; pj_l64 lcxb
                  · have hNe : sa.cx ≠ sb.cx := fun h => hc (by rw [h])
                    pj_l64 lcxb; pj_l64 lcxa; pj_l64 lcxb; pj_l64 lcxb; pj_l64 lcxa
                    pj_l64 lcxa; pj_l64 lra1; pj_l64 lra1; pj_l64 lrb1; pj_l64 lrb1
                    apply wp_join_group (ts := [i64, i64]) (P := fun (rn, rd, ()) ml =>
                      m = ml ∧ 1#64 = BitVec.ofNat 64 hasRadM ∧
                      rn = BitVec.ofInt 64 radNumM ∧ rd = BitVec.ofNat 64 radDenM)
                    · rintro _ ⟨_, _, ⟨⟩⟩ _ h; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      exact hJrad _ _ h
                    · intro _ hJdx; c0_hfast_nogrp
                      · rw [vkCad3d_bv64_ofInt_sub] at hc
                        have hPos :=
                          (vkCad3d_bv64_slt_iff (a := 0) ⟨by decide, by decide⟩ hRadB.1).mp hc
                        have hEq :=
                          vkCad3d_proj_rad_pos_eq sa sb hAok hBok hNe hPos (hRadB.2.2.2.1 hPos).1
                        exact hJdx _ _ ⟨rfl, hEq.1, hEq.2.1, hEq.2.2⟩
                      · rw [vkCad3d_bv64_ofInt_sub] at hc
                        have hNotPos :=
                          vkCad3d_bv64_slt_false (a := 0) ⟨by decide, by decide⟩ hRadB.1 hc
                        have hEq := vkCad3d_proj_rad_neg_eq sa sb hAok hBok hNe (by omega)
                          (hRadB.2.2.2.2 (by omega)).1
                        exact hJdx _ _ ⟨rfl, hEq.1, hEq.2.1, hEq.2.2⟩
                  · have hNone : vkCad3dPairRadPlane sa sb = none := by
                      unfold vkCad3dPairRadPlane
                      simp [(vkCad3d_bv64_ofInt_eq_iff hcaR hcbR).mp hc]
                    apply hJrad; dsimp only [hasRadM, radNumM, radDenM]; rw [hNone]
                    exact ⟨rfl, rfl, rfl, rfl⟩
                · intro _ hJ; c0_hfast_nogrp
                  · exact hJ _ _ ⟨rfl, Or.inl ((hKeB 3 (by decide)).mp hc)⟩
                  · exact hJ _ _ ⟨rfl, Or.inr ((hKeB 1 (by decide)).mp hc)⟩
                  · rename_i hB3
                    exact hJrad _ _ (hRadNone fun ⟨_, hb⟩ => hb.elim
                      (fun h => hB3 ((hKeB 3 (by decide)).mpr h))
                      (fun h => hc ((hKeB 1 (by decide)).mpr h)))
              · intro _ hJ; c0_hfast_nogrp
                · exact hJ _ _ ⟨rfl, Or.inl ((hKeA 3 (by decide)).mp hc)⟩
                · exact hJ _ _ ⟨rfl, Or.inr ((hKeA 1 (by decide)).mp hc)⟩
                · rename_i hA3
                  exact hJrad _ _ (hRadNone fun ⟨ha, _⟩ => ha.elim
                    (fun h => hA3 ((hKeA 3 (by decide)).mpr h))
                    (fun h => hc ((hKeA 1 (by decide)).mpr h)))
          · intro _ hJ; c0_hfast_nogrp
            · exact hJ _ _ ⟨rfl, by dsimp only [nbM]; rw [hNbL]; simp [(hKeB 4 (by decide)).mp hc]⟩
            · exact hJ _ _ ⟨rfl, by
                dsimp only [nbM, nb1M]; rw [hNbL]
                simp [show sb.kind ≠ vkabSurfTorus from fun h => hc ((hKeB 4 (by decide)).mpr h)]⟩
        · intro _ hJ; c0_hfast_nogrp
          · exact hJ _ _ ⟨rfl, by simp [nb1M, (hKeB 1 (by decide)).mp hc]⟩
          · exact hJ _ _ ⟨rfl, by simp [nb1M, (hKeB 3 (by decide)).mp hc]⟩
          · rename_i hN1; exact hJ _ _ ⟨rfl, by
              simp [nb1M, show ¬ (sb.kind = vkabSurfCylinder ∨ sb.kind = vkabSurfSphere) from
                fun h => h.elim (fun h1 => hN1 ((hKeB 1 (by decide)).mpr h1))
                  (fun h3 => hc ((hKeB 3 (by decide)).mpr h3))]⟩
      · intro _ hJ; c0_hfast_nogrp
        · exact hJ _ _ ⟨rfl, by dsimp only [naM]; rw [hNaL]; simp [(hKeA 4 (by decide)).mp hc]⟩
        · exact hJ _ _ ⟨rfl, by
            dsimp only [naM, na1M]; rw [hNaL]
            simp [show sa.kind ≠ vkabSurfTorus from fun h => hc ((hKeA 4 (by decide)).mpr h)]⟩
    · intro _ hJ; c0_hfast_nogrp
      · exact hJ _ _ ⟨rfl, by simp [na1M, (hKeA 1 (by decide)).mp hc]⟩
      · exact hJ _ _ ⟨rfl, by simp [na1M, (hKeA 3 (by decide)).mp hc]⟩
      · rename_i hN1; exact hJ _ _ ⟨rfl, by
          simp [na1M, show ¬ (sa.kind = vkabSurfCylinder ∨ sa.kind = vkabSurfSphere) from
            fun h => h.elim (fun h1 => hN1 ((hKeA 1 (by decide)).mpr h1))
              (fun h3 => hc ((hKeA 3 (by decide)).mpr h3))]⟩

#assert_std3 vkCad3d_word64Slots_four_eq
#assert_std3 vkCad3d_word64Slots_six_eq
#assert_std3 vkCad3d_word64Slots_four_store
#assert_std3 vkCad3d_word64Slots_six_store
#assert_std3 vkCad3d_project_z_pair_wp

end LeanQbe.T.Examples.BRep.Proofs
