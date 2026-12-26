/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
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
# VKernelCad3DAutonomousCoreWp — Tier-1 WP Proofs (`23`–`25`) & Autonomous SL Kit

100% Tier-1 full functional `Γ`-parametric FrameCalc V2.10 (`framecalc.check true`,
`framecalc.foldPk true`, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
WP proofs for Group-5 core arithmetic & sorting primitives + shared separation-logic kit:
* `23`. `vkCad3d_isqrt64_wp`
* `24`. `vkCad3d_floor_div_wp`
* `25`. `vkCad3d_sort_dedup_i64_wp`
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

/-! ## 1. Reusable Autonomous Array / Slot / Struct Separation-Logic Kit -/

public theorem vkCad3d_i64Arr_append (base : BitVec 64) (xs ys : List Int) :
    VkCad3dI64ArrayAt base (xs ++ ys) =
      (VkCad3dI64ArrayAt base xs ⋆
       VkCad3dI64ArrayAt (base + BitVec.ofNat 64 (8 * xs.length)) ys) :=
  vkCad3d_gen_arr_append (s := 8) (fun _ => rfl) (fun _ _ _ => rfl) xs ys

public theorem vkCad3d_i64Arr_snoc (base : BitVec 64) (xs : List Int) (v : Int) :
    VkCad3dI64ArrayAt base (xs ++ [v]) =
      (VkCad3dI64ArrayAt base xs ⋆
       (fun m => vkCad3dInI64 v ∧ cell64 (base + BitVec.ofNat 64 (8 * xs.length))
         (BitVec.ofInt 64 v) m)) :=
  vkCad3d_gen_arr_snoc (s := 8) (A := fun p x m => vkCad3dInI64 x ∧ cell64 p (BitVec.ofInt 64 x) m)
    (F := VkCad3dI64ArrayAt) (fun _ => rfl) (fun _ _ _ => rfl) xs v

public theorem vkCad3d_i64Arr_focus {base : BitVec 64} {xs : List Int} {i : Nat}
    (hi : i < xs.length) :
    VkCad3dI64ArrayAt base xs =
      (VkCad3dI64ArrayAt base (xs.take i) ⋆
       (fun m => vkCad3dInI64 (xs[i]'hi) ∧
         cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofInt 64 (xs[i]'hi)) m) ⋆
       VkCad3dI64ArrayAt (base + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1))) :=
  vkCad3d_gen_arr_focus (s := 8) (A := fun p x m => vkCad3dInI64 x ∧ cell64 p (BitVec.ofInt 64 x) m)
    (F := VkCad3dI64ArrayAt) (fun _ => rfl) (fun _ _ _ => rfl) hi

public theorem vkCad3d_i64Arr_set {base : BitVec 64} {xs : List Int} {i : Nat}
    (hi : i < xs.length) (v : Int) :
    VkCad3dI64ArrayAt base (xs.set i v) =
      (VkCad3dI64ArrayAt base (xs.take i) ⋆
       (fun m => vkCad3dInI64 v ∧
         cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofInt 64 v) m) ⋆
       VkCad3dI64ArrayAt (base + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1))) :=
  vkCad3d_gen_arr_set (s := 8) (A := fun p x m => vkCad3dInI64 x ∧ cell64 p (BitVec.ofInt 64 x) m)
    (F := VkCad3dI64ArrayAt) (fun _ => rfl) (fun _ _ _ => rfl) hi v

public theorem vkCad3d_i64Arr_load {base : BitVec 64} {xs : List Int} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dI64ArrayAt base xs ⋆ R) m) :
    vkCad3dInI64 (xs[i]'hi) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofInt 64 (xs[i]'hi)) := by
  rw [vkCad3d_i64Arr_focus hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => vkCad3dInI64 (xs[i]'hi) ∧
      cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofInt 64 (xs[i]'hi)) mx) ⋆ _) m)
  exact ⟨hRg, loadVal_cell64 (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)⟩

public theorem vkCad3d_i64Arr_store_at {base idxBv : BitVec 64} {xs : List Int} {idx : Nat}
    (v : Int) {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hi : idx < xs.length) (hRg : vkCad3dInI64 v)
    (hm : (VkCad3dI64ArrayAt base xs ⋆ R) m) :
    let p := base + idxBv * 8#64
    storeOk m i64 p ∧
    (VkCad3dI64ArrayAt base (xs.set idx v) ⋆ R) (storeMem m i64 p (BitVec.ofInt 64 v)) := by
  rw [vkCad3d_i64Arr_focus hi] at hm
  have hP : base + idxBv * 8#64 = base + BitVec.ofNat 64 (8 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  obtain ⟨m1, m2, hu, hdj, ⟨_, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => vkCad3dInI64 (xs[idx]'hi) ∧
      cell64 (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofInt 64 (xs[idx]'hi)) mx) ⋆ _) m)
  rw [← hP] at hC
  obtain ⟨sOk, hSt⟩ := store_cell64 (BitVec.ofInt 64 v) (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩)
  refine ⟨sOk, ?_⟩
  rw [vkCad3d_i64Arr_set hi v]
  obtain ⟨ma, mb, hua, hdja, hCa, hRa⟩ := sep_iff.mp hSt
  rw [hP] at hCa
  have hOut : ((fun mx => vkCad3dInI64 v ∧
      cell64 (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofInt 64 v) mx) ⋆
      (VkCad3dI64ArrayAt base (xs.take idx) ⋆
       (VkCad3dI64ArrayAt (base + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)) ⋆ R)))
      (storeMem m i64 (base + idxBv * 8#64) (BitVec.ofInt 64 v)) :=
    sep_iff.mpr ⟨ma, mb, hua, hdja, And.intro hRg hCa, hRa⟩
  fperm hOut

public theorem vkCad3d_i64Arr_to_slots {base : BitVec 64} {xs : List Int}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCad3dI64ArrayAt base xs ⋆ R) m) :
    (VkCad3dWord64Slots base xs.length ⋆ R) m := by
  induction xs generalizing base m R with
  | nil => simpa [VkCad3dI64ArrayAt, VkCad3dWord64Slots] using hm
  | cons v rest ih =>
    simp only [VkCad3dI64ArrayAt, List.length_cons, VkCad3dWord64Slots] at hm ⊢
    have h1 := ih (base := base + 8#64) (R := (fun mx => vkCad3dInI64 v ∧ cell64 base _ mx) ⋆ R)
      (by fperm hm)
    obtain ⟨m1, m2, hu, hdj, ⟨_, hC⟩, hRest⟩ := sep_iff.mp (fperm% h1 :
      ((fun mx => vkCad3dInI64 v ∧ cell64 base (BitVec.ofInt 64 v) mx) ⋆
       (VkCad3dWord64Slots (base + 8#64) rest.length ⋆ R)) m)
    have hEx : ((fun mx => ∃ w : BitVec 64, cell64 base w mx) ⋆
        (VkCad3dWord64Slots (base + 8#64) rest.length ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofInt 64 v, hC⟩, hRest⟩
    fperm hEx

public theorem vkCad3d_i64Arr_slots_join {base : BitVec 64} {xs : List Int} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dI64ArrayAt base xs ⋆
           VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) rem ⋆ R) m) :
    (VkCad3dWord64Slots base (xs.length + rem) ⋆ R) m := by
  rw [vkCad3d_word64Slots_append]
  have h1 := vkCad3d_i64Arr_to_slots (fperm% hm :
    (VkCad3dI64ArrayAt base xs ⋆
      (VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) rem ⋆ R)) m)
  fperm h1

public theorem vkCad3d_i64Arr_push_slot {base posBv : BitVec 64} {xs : List Int} {cap : Nat}
    (v : Int) {R : Mem 64 → Prop} {m : Mem 64}
    (hPos : posBv.toNat = xs.length) (hLt : xs.length < cap) (hRg : vkCad3dInI64 v)
    (hm : (VkCad3dI64ArrayAt base xs ⋆
           VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) (cap - xs.length) ⋆ R) m) :
    let p := base + posBv * 8#64
    storeOk m i64 p ∧
    (VkCad3dI64ArrayAt base (xs ++ [v]) ⋆
     VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * (xs.length + 1)))
       (cap - (xs.length + 1)) ⋆ R) (storeMem m i64 p (BitVec.ofInt 64 v)) := by
  have hRem : cap - xs.length = (cap - (xs.length + 1)) + 1 := by omega
  rw [hRem] at hm
  simp only [VkCad3dWord64Slots] at hm
  have hP : base + posBv * 8#64 = base + BitVec.ofNat 64 (8 * xs.length) := by
    rw [vkCad3d_bv64_mul_off, hPos]
  obtain ⟨m1, m2, hu, hdj, ⟨w0, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w : BitVec 64, cell64 (base + BitVec.ofNat 64 (8 * xs.length)) w mx) ⋆
     (VkCad3dI64ArrayAt base xs ⋆
      VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * xs.length) + 8#64)
        (cap - (xs.length + 1)) ⋆ R)) m)
  rw [← hP] at hC
  obtain ⟨sOk, hSt⟩ := store_cell64 (BitVec.ofInt 64 v) (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)
  refine ⟨sOk, ?_⟩
  rw [vkCad3d_i64Arr_snoc]
  obtain ⟨ma, mb, hua, hdja, hCa, hRa⟩ := sep_iff.mp hSt
  rw [hP] at hCa
  have hPtr : base + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
      base + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hPtr] at hRa
  have hOut : ((fun mx => vkCad3dInI64 v ∧
      cell64 (base + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofInt 64 v) mx) ⋆
      (VkCad3dI64ArrayAt base xs ⋆
       VkCad3dWord64Slots (base + BitVec.ofNat 64 (8 * (xs.length + 1)))
         (cap - (xs.length + 1)) ⋆ R))
      (storeMem m i64 (base + posBv * 8#64) (BitVec.ofInt 64 v)) :=
    sep_iff.mpr ⟨ma, mb, hua, hdja, And.intro hRg hCa, hRa⟩
  fperm hOut

public theorem vkCad3d_word2_store {p v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dWord64Slots p 2 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    (∃ P, (P ⋆ R) m0) ∧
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
  exact ⟨s0, s1, ⟨_, by fperm h0⟩, by fperm h1⟩

public theorem vkCad3d_word4_store {p v0 v1 v2 v3 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dWord64Slots p 4 ⋆ R) m) :
    let m0 := storeMem m i64 p v0
    let m1 := storeMem m0 i64 (p + 8#64) v1
    let m2 := storeMem m1 i64 (p + 16#64) v2
    let m3 := storeMem m2 i64 (p + 24#64) v3
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    storeOk m1 i64 (p + 16#64) ∧ storeOk m2 i64 (p + 24#64) ∧
    (∃ P, (P ⋆ R) m0) ∧ (∃ P, (P ⋆ R) m1) ∧ (∃ P, (P ⋆ R) m2) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
     cell64 (p + 24#64) v3 ⋆ R) m3 := by
  have h4 : VkCad3dWord64Slots p 4 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆
       (fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ (fun mx => ∃ w, cell64 (p + 24#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h4] at hm
  obtain ⟨ma0, mb0, u0, d0, ⟨_, c0⟩, r0⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨s0, h0⟩ := store_cell64 v0 (sep_iff.mpr ⟨ma0, mb0, u0, d0, c0, r0⟩)
  obtain ⟨ma1, mb1, u1, d1, ⟨_, c1⟩, r1⟩ := sep_iff.mp
    (fperm% h0 : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, h1⟩ := store_cell64 v1 (sep_iff.mpr ⟨ma1, mb1, u1, d1, c1, r1⟩)
  obtain ⟨ma2, mb2, u2, d2, ⟨_, c2⟩, r2⟩ := sep_iff.mp
    (fperm% h1 : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, h2⟩ := store_cell64 v2 (sep_iff.mpr ⟨ma2, mb2, u2, d2, c2, r2⟩)
  obtain ⟨ma3, mb3, u3, d3, ⟨_, c3⟩, r3⟩ := sep_iff.mp
    (fperm% h2 : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) _)
  obtain ⟨s3, h3⟩ := store_cell64 v3 (sep_iff.mpr ⟨ma3, mb3, u3, d3, c3, r3⟩)
  exact ⟨s0, s1, s2, s3, ⟨_, by fperm h0⟩, ⟨_, by fperm h1⟩, ⟨_, by fperm h2⟩, by fperm h3⟩

public theorem vkCad3d_zroot_to_slot (p : BitVec 64) (r : VkCad3dZRootModel)
    (m : Mem 64) (h : VkCad3dZRootAt p r m) : VkCad3dWord64Slots p 2 m := by
  have h2 : VkCad3dWord64Slots p 2 =
      ((fun mx => ∃ w, cell64 p w mx) ⋆ (fun mx => ∃ w, cell64 (p + 8#64) w mx)) := by
    simp only [VkCad3dWord64Slots]
    funext mx; exact propext ⟨fun h' => by fperm h', fun h' => by fperm h'⟩
  rw [h2]; rcases h with ⟨_, _, hC⟩
  obtain ⟨m0, m1, hu, hdj, hc0, hc1⟩ := sep_iff.mp hC
  exact sep_iff.mpr ⟨m0, m1, hu, hdj, ⟨_, hc0⟩, ⟨_, hc1⟩⟩

public theorem vkCad3d_zArr_append (base : BitVec 64) (xs ys : List VkCad3dZRootModel) :
    VkCad3dZRootArrayAt base (xs ++ ys) =
      (VkCad3dZRootArrayAt base xs ⋆
       VkCad3dZRootArrayAt (base + BitVec.ofNat 64 (16 * xs.length)) ys) :=
  vkCad3d_gen_arr_append (s := 16) (fun _ => rfl) (fun _ _ _ => rfl) xs ys

public theorem vkCad3d_zArr_snoc (base : BitVec 64) (xs : List VkCad3dZRootModel)
    (r : VkCad3dZRootModel) :
    VkCad3dZRootArrayAt base (xs ++ [r]) =
      (VkCad3dZRootArrayAt base xs ⋆
       VkCad3dZRootAt (base + BitVec.ofNat 64 (16 * xs.length)) r) :=
  vkCad3d_gen_arr_snoc (s := 16) (fun _ => rfl) (fun _ _ _ => rfl) xs r

public theorem vkCad3d_zArr_focus {base : BitVec 64} {xs : List VkCad3dZRootModel} {i : Nat}
    (hi : i < xs.length) :
    VkCad3dZRootArrayAt base xs =
      (VkCad3dZRootArrayAt base (xs.take i) ⋆
       VkCad3dZRootAt (base + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆
       VkCad3dZRootArrayAt (base + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1))) :=
  vkCad3d_gen_arr_focus (s := 16) (fun _ => rfl) (fun _ _ _ => rfl) hi

public theorem vkCad3d_zArr_set {base : BitVec 64} {xs : List VkCad3dZRootModel} {i : Nat}
    (hi : i < xs.length) (r : VkCad3dZRootModel) :
    VkCad3dZRootArrayAt base (xs.set i r) =
      (VkCad3dZRootArrayAt base (xs.take i) ⋆
       VkCad3dZRootAt (base + BitVec.ofNat 64 (16 * i)) r ⋆
       VkCad3dZRootArrayAt (base + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1))) :=
  vkCad3d_gen_arr_set (s := 16) (fun _ => rfl) (fun _ _ _ => rfl) hi r

public theorem vkCad3d_zSlots_add (base : BitVec 64) (a b : Nat) :
    VkCad3dZRootSlots base (a + b) =
      (VkCad3dZRootSlots base a ⋆
       VkCad3dZRootSlots (base + BitVec.ofNat 64 (16 * a)) b) :=
  vkCad3d_gen_slots_add (s := 16) (fun _ => rfl) (fun _ _ => rfl) a b

public theorem vkCad3d_zArr_slots_join {base : BitVec 64} {xs : List VkCad3dZRootModel} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dZRootArrayAt base xs ⋆
           VkCad3dZRootSlots (base + BitVec.ofNat 64 (16 * xs.length)) rem ⋆ R) m) :
    (VkCad3dZRootSlots base (xs.length + rem) ⋆ R) m :=
  vkCad3d_gen_arr_slots_join (s := 16) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) vkCad3d_zroot_to_slot hm

public theorem vkCad3d_zArr_push_slot {base posBv : BitVec 64} {xs : List VkCad3dZRootModel}
    {cap : Nat} (r : VkCad3dZRootModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hPos : posBv.toNat = xs.length) (hLt : xs.length < cap)
    (hRg : vkCad3dInI64 r.zVal ∧ r.surfId < 2 ^ 64)
    (hm : (VkCad3dZRootArrayAt base xs ⋆
           VkCad3dZRootSlots (base + BitVec.ofNat 64 (16 * xs.length)) (cap - xs.length) ⋆ R) m) :
    let p := base + posBv * 16#64
    let m0 := storeMem m i64 p (BitVec.ofInt 64 r.zVal)
    let m1 := storeMem m0 i64 (p + 8#64) (BitVec.ofNat 64 r.surfId)
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    (∃ P, (P ⋆ R) m0) ∧
    (VkCad3dZRootArrayAt base (xs ++ [r]) ⋆
     VkCad3dZRootSlots (base + BitVec.ofNat 64 (16 * (xs.length + 1)))
       (cap - (xs.length + 1)) ⋆ R) m1 := by
  rw [vkCad3d_gen_slots_uncons (s := 16) (Sl := fun p => VkCad3dWord64Slots p 2)
    (S := VkCad3dZRootSlots) (fun _ _ => rfl) hLt] at hm
  have hP : base + posBv * 16#64 = base + BitVec.ofNat 64 (16 * xs.length) := by
    rw [vkCad3d_bv64_mul_off, hPos]
  rw [← hP] at hm
  obtain ⟨s0, s1, ⟨P0, hP0⟩, hm1⟩ := vkCad3d_word2_store
    (v0 := BitVec.ofInt 64 r.zVal) (v1 := BitVec.ofNat 64 r.surfId)
    (fperm% hm : (VkCad3dWord64Slots (base + posBv * 16#64) 2 ⋆ _) m)
  refine ⟨s0, s1, ⟨_, by fperm hP0⟩, ?_⟩
  rw [vkCad3d_zArr_snoc, ← hP]
  obtain ⟨ma, mb, hu, hdj, hC, hRest⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 (base + posBv * 16#64) _ ⋆ cell64 (base + posBv * 16#64 + 8#64) _) ⋆ _) _)
  have hAt : VkCad3dZRootAt (base + posBv * 16#64) r ma := ⟨hRg.1, hRg.2, hC⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hu, hdj, hAt, hRest⟩
  fperm hOut

public theorem vkCad3d_zArr_load {base : BitVec 64} {xs : List VkCad3dZRootModel} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCad3dZRootArrayAt base xs ⋆ R) m) :
    vkCad3dInI64 (xs[i]'hi).zVal ∧ (xs[i]'hi).surfId < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * i)) = some (BitVec.ofInt 64 (xs[i]'hi).zVal) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (16 * i) + 8#64) =
      some (BitVec.ofNat 64 (xs[i]'hi).surfId) := by
  rw [vkCad3d_zArr_focus hi] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨a1, a2, hC⟩, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dZRootAt (base + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆ _) m)
  have hFull := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨a1, a2,
    loadVal_cell64 (fperm% hFull : (cell64 (base + BitVec.ofNat 64 (16 * i)) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (base + BitVec.ofNat 64 (16 * i) + 8#64) _ ⋆ _) m)⟩

public theorem vkCad3d_zArr_store_at {base idxBv : BitVec 64} {xs : List VkCad3dZRootModel}
    {idx : Nat} (r : VkCad3dZRootModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hIdx : idxBv.toNat = idx) (hi : idx < xs.length)
    (hRg : vkCad3dInI64 r.zVal ∧ r.surfId < 2 ^ 64)
    (hm : (VkCad3dZRootArrayAt base xs ⋆ R) m) :
    let p := base + idxBv * 16#64
    let m0 := storeMem m i64 p (BitVec.ofInt 64 r.zVal)
    let m1 := storeMem m0 i64 (p + 8#64) (BitVec.ofNat 64 r.surfId)
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧
    (VkCad3dZRootArrayAt base (xs.set idx r) ⋆ R) m1 := by
  rw [vkCad3d_zArr_focus hi] at hm
  have hP : base + idxBv * 16#64 = base + BitVec.ofNat 64 (16 * idx) := by
    rw [vkCad3d_bv64_mul_off, hIdx]
  let Tail := VkCad3dZRootArrayAt base (xs.take idx) ⋆
    VkCad3dZRootArrayAt (base + BitVec.ofNat 64 (16 * (idx + 1))) (xs.drop (idx + 1)) ⋆ R
  obtain ⟨m1, m2, hu, hdj, hAt, hR⟩ := sep_iff.mp (fperm% hm :
    (VkCad3dZRootAt (base + BitVec.ofNat 64 (16 * idx)) (xs[idx]'hi) ⋆ Tail) m)
  have hSl : (VkCad3dWord64Slots (base + idxBv * 16#64) 2 ⋆ Tail) m := by
    rw [hP]; exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkCad3d_zroot_to_slot _ _ _ hAt, hR⟩
  obtain ⟨s0, s1, _, hm1⟩ := vkCad3d_word2_store
    (v0 := BitVec.ofInt 64 r.zVal) (v1 := BitVec.ofNat 64 r.surfId) hSl
  refine ⟨s0, s1, ?_⟩
  rw [vkCad3d_zArr_set hi r]
  obtain ⟨ma, mb, hua, hdja, hC, hRa⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 (base + idxBv * 16#64) (BitVec.ofInt 64 r.zVal) ⋆
      cell64 (base + idxBv * 16#64 + 8#64) (BitVec.ofNat 64 r.surfId)) ⋆ Tail) _)
  rw [hP] at hC
  have hOut : (VkCad3dZRootAt (base + BitVec.ofNat 64 (16 * idx)) r ⋆ Tail) _ :=
    sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hRg.1, hRg.2, hC⟩, hRa⟩
  fperm hOut

/-! ## 2. Function `23`: `vkCad3d_isqrt64_wp` -/

/-- 23. `brep_vkcad3d_isqrt64`: exact floor integer square root for all `u64`. -/
public theorem vkCad3d_isqrt64_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dIsqrt64Spec xs m Q X →
      Func.wp Γ brep_vkcad3d_isqrt64.body xs m Q X := by
  dsimp only [brep_vkcad3d_isqrt64, vkCad3dIsqrt64Spec]
  rintro ⟨nBv, ⟨⟩⟩ m Q X hQ
  dsimp only at hQ
  let target := vkCad3dIsqrt64 nBv.toNat
  have hQ' : VkCad3dHold (Q (BitVec.ofNat 64 target, ()) m) := ⟨hQ⟩
  unfold Func.wp brep_vkcad3d_isqrt64_body
  c0_hfast_nogrp
  have hInit : VkCad3dHold (∃ (k r : Nat), k ≤ 32 ∧ r < 2 ^ (32 - k) ∧
      (0#64 : BitVec 64).toNat = r * 4 ^ k ∧
      (4611686018427387904#64 : BitVec 64).toNat = (if k = 0 then 0 else 4 ^ (k - 1)) ∧
      vkCad3dIsqrt64Aux k (0#64 : BitVec 64).toNat nBv.toNat
        (if k = 0 then 0 else 4 ^ (k - 1)) = target) :=
    ⟨32, 0, Nat.le_refl _, by decide, by simp, by decide, rfl⟩
  floop_inv
    (inv := fun (resBv, bitBv, remBv, ()) m' =>
      m' = m ∧ VkCad3dHold (∃ (k r : Nat), k ≤ 32 ∧ r < 2 ^ (32 - k) ∧
        resBv.toNat = r * 4 ^ k ∧
        bitBv.toNat = (if k = 0 then 0 else 4 ^ (k - 1)) ∧
        vkCad3dIsqrt64Aux k resBv.toNat remBv.toNat
          (if k = 0 then 0 else 4 ^ (k - 1)) = target))
    (μ := fun (_, bitBv, _, ()) => bitBv.toNat)
  · fjump; exact ⟨rfl, hInit⟩
  · rename_i ihL hHold
    rcases hHold.val with ⟨k, r, hk32, hrLt, hResEq, hBitEq, hAuxEq⟩
    c0_hfast_nogrp
    · -- Loop body: `0 < bitBv.toNat`, so `k = j + 1`
      have hkPos : 0 < k := by
        cases k with
        | zero => simp at hBitEq; rw [hBitEq] at hc; exact absurd hc (by decide)
        | succ _ => exact Nat.zero_lt_succ _
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hBitJ : bitBv.toNat = 4 ^ j := by simpa using hBitEq
      have h4pow : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4pos : 0 < 4 ^ j := Nat.pow_pos (by decide)
      have h4pos1 : 0 < 4 ^ (j + 1) := Nat.pow_pos (by decide)
      have hResLt : resBv.toNat + bitBv.toNat < 2 ^ 64 := by
        have h1 : 2 ^ (32 - (j + 1)) * 4 ^ (j + 1) = 2 ^ (33 + j) := by
          have : 4 ^ (j + 1) = 2 ^ (2 * (j + 1)) := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
          rw [this, ← Nat.pow_add]; congr 1; omega
        have h2 : resBv.toNat < 2 ^ (33 + j) := by
          rw [hResEq, ← h1]; exact Nat.mul_lt_mul_of_pos_right hrLt h4pos1
        have h3 : 4 ^ j ≤ 2 ^ 62 := by
          have : 4 ^ j = 2 ^ (2 * j) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
          rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
        by_cases h31 : j = 31
        · subst h31
          have hr0 : r = 0 := by omega
          rw [hResEq, hr0, Nat.zero_mul, hBitJ]; decide
        · have h5 : 2 ^ (33 + j) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hCandToNat : (resBv + bitBv).toNat = resBv.toNat + bitBv.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hResLt]
      have hShr1 : (resBv >>> (1 : Nat)).toNat = resBv.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hHalf : resBv.toNat / 2 = 2 * r * 4 ^ j := by
        rw [hResEq, h4pow,
          show r * (4 * 4 ^ j) = 2 * (2 * r * 4 ^ j) by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]; congr 1; omega,
          Nat.mul_div_cancel_left _ (by decide)]
      have hBitNext : (bitBv >>> (2 : Nat)).toNat = if j = 0 then 0 else 4 ^ (j - 1) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, hBitJ]
        cases j with
        | zero => decide
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hBitDec : (bitBv >>> (2 : Nat)).toNat < bitBv.toNat := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, hBitJ]
        exact Nat.div_lt_self h4pos (by decide)
      have hStepUnfold : vkCad3dIsqrt64Aux (j + 1) resBv.toNat remBv.toNat (4 ^ j) =
          let (res', rem') := vkCad3dIsqrt64Step resBv.toNat remBv.toNat (4 ^ j)
          vkCad3dIsqrt64Aux j res' rem' (if j = 0 then 0 else 4 ^ (j - 1)) := by
        have hDiv4 : 4 ^ j / 4 = if j = 0 then 0 else 4 ^ (j - 1) := by
          cases j with
          | zero => rfl
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        change (let (res', rem') := vkCad3dIsqrt64Step resBv.toNat remBv.toNat (4 ^ j)
          vkCad3dIsqrt64Aux j res' rem' (4 ^ j / 4)) = _
        rw [hDiv4]
      have hAux' : vkCad3dIsqrt64Aux (j + 1) resBv.toNat remBv.toNat (4 ^ j) = target := by
        simpa using hAuxEq
      rw [hStepUnfold] at hAux'
      have hPowStep : 2 ^ (32 - j) = 2 * 2 ^ (32 - (j + 1)) := by
        rw [show 32 - j = (32 - (j + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      -- Join after `if (rem >= cand)`
      apply wp_join_group (ts := [i64, i64])
        (P := fun (res', rem', ()) m' =>
          m' = m ∧ VkCad3dHold (∃ r', r' < 2 ^ (32 - j) ∧
            res'.toNat = r' * 4 ^ j ∧
            vkCad3dIsqrt64Aux j res'.toNat rem'.toNat (if j = 0 then 0 else 4 ^ (j - 1)) = target))
      · rintro _J ⟨res', rem', ⟨⟩⟩ m' ⟨rfl, hH'⟩
        dsimp only [Blocks.get_here]; c0_hfast_nogrp
        rcases hH'.val with ⟨r', hr', hRes', hAux''⟩
        exact ihL _ _ hBitDec ⟨rfl, ⟨j, r', by omega, hr', hRes', hBitNext, hAux''⟩⟩
      · intro _J hJ; c0_hfast_nogrp
        · -- `rem >= cand`
          have hGe : resBv.toNat + bitBv.toNat ≤ remBv.toNat := by
            rw [Nat.mod_eq_of_lt hResLt] at hc; exact hc
          have hGe' : resBv.toNat + 4 ^ j ≤ remBv.toNat := by rwa [← hBitJ]
          have hResAddLt : (resBv >>> (1 : Nat)).toNat + bitBv.toNat < 2 ^ 64 := by omega
          have hResNew : ((resBv >>> (1 : Nat)) + bitBv).toNat = (2 * r + 1) * 4 ^ j := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt hResAddLt, hShr1, hHalf, hBitJ,
              Nat.add_mul, Nat.one_mul]
          have hRemNew : (remBv - (resBv + bitBv)).toNat =
              remBv.toNat - (resBv.toNat + bitBv.toNat) := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hCandToNat]; exact hGe)),
              hCandToNat]
          unfold vkCad3dIsqrt64Step at hAux'
          simp only [hGe', ↓reduceIte] at hAux'
          refine hJ _ m ⟨rfl, ⟨2 * r + 1, by omega, hResNew, ?_⟩⟩
          rw [hResNew, hRemNew, hBitJ]
          have : resBv.toNat / 2 + 4 ^ j = (2 * r + 1) * 4 ^ j := by
            rw [hHalf, Nat.add_mul, Nat.one_mul]
          rwa [← this]
        · -- `rem < cand`
          have hNotGe : ¬ resBv.toNat + 4 ^ j ≤ remBv.toNat := by
            rw [Nat.mod_eq_of_lt hResLt, hBitJ] at hc; omega
          unfold vkCad3dIsqrt64Step at hAux'
          simp only [hNotGe, ↓reduceIte] at hAux'
          exact hJ _ m ⟨rfl, ⟨2 * r, by omega, by rw [hShr1, hHalf], by rw [hShr1]; exact hAux'⟩⟩
    · -- Loop exit: `bitBv.toNat = 0`, so `k = 0`
      have h0N : (0 : BitVec 64).toNat = 0 := rfl
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hBitEq
          have hPos : 0 < 4 ^ m := Nat.pow_pos (by decide)
          omega
      subst hk0
      simp only [vkCad3dIsqrt64Aux] at hAuxEq
      have hResEqBv : resBv = BitVec.ofNat 64 target :=
        BitVec.eq_of_toNat_eq (by rw [← hAuxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt resBv.isLt])
      rw [hResEqBv]; exact hQ'.val

/-! ## 3. Function `24`: `vkCad3d_floor_div_wp` -/

/-- 24. `brep_vkcad3d_floor_div`: exact floor division `floor(num / den)` for `|num| < 2^62`. -/
public theorem vkCad3d_floor_div_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dFloorDivSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_floor_div.body xs m Q X := by
  dsimp only [brep_vkcad3d_floor_div, vkCad3dFloorDivSpec]
  rintro ⟨numBv, denBv, ⟨⟩⟩ m Q X ⟨hLo, hHi, hQ⟩
  dsimp only at hLo hHi hQ
  unfold Func.wp brep_vkcad3d_floor_div_body
  c0_hfast_nogrp
  · -- `den == 0`
    have hDen0 : denBv.toNat = 0 := by rw [hc]; rfl
    unfold vkCad3dFloorDiv at hQ; simp only [hDen0, ↓reduceIte] at hQ
    exact hQ
  · -- `den != 0`, `num >= 0`
    rename_i hDenNeBv
    have hDenNe : denBv.toNat ≠ 0 := fun h0 => hDenNeBv (BitVec.eq_of_toNat_eq h0)
    have hNn : 0 ≤ numBv.toInt := by
      rw [BitVec.sle, show (0 : BitVec 64).toInt = 0 from rfl, decide_eq_true_eq] at hc; exact hc
    have hNumToNat : numBv.toNat = numBv.toInt.natAbs := by
      rw [BitVec.toInt_eq_toNat_cond] at hNn ⊢; split at hNn <;> omega
    unfold vkCad3dFloorDiv at hQ; simp only [hDenNe, ↓reduceIte, hNn] at hQ
    have hDivEq : numBv / denBv =
        BitVec.ofInt 64 ((numBv.toInt.natAbs / denBv.toNat : Nat) : Int) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, hNumToNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).symm
    rw [hDivEq]; exact hQ
  · -- `den != 0`, `num < 0`
    rename_i hDenNeBv
    have hDenNe : denBv.toNat ≠ 0 := fun h0 => hDenNeBv (BitVec.eq_of_toNat_eq h0)
    have hNeg : numBv.toInt < 0 := by
      rw [BitVec.sle, show (0 : BitVec 64).toInt = 0 from rfl, decide_eq_false_iff_not] at hc; omega
    have hNn : ¬ 0 ≤ numBv.toInt := by omega
    have hMagLt : numBv.toInt.natAbs < 2 ^ 62 := by omega
    have hMagToNat : ((0 : BitVec 64) - numBv).toNat = numBv.toInt.natAbs := by
      have h1 : (0 : BitVec 64) - numBv = BitVec.ofInt 64 (-numBv.toInt) := by
        have hEq := vkCad3d_bv64_neg_ofInt numBv.toInt
        rwa [BitVec.ofInt_toInt] at hEq
      rw [h1, show -numBv.toInt = (numBv.toInt.natAbs : Int) by omega,
        BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let mag := numBv.toInt.natAbs
    let q := mag / denBv.toNat
    let r := mag - q * denBv.toNat
    have hQLe : q ≤ mag := Nat.div_le_self mag denBv.toNat
    have hQEq : (((0 : BitVec 64) - numBv) / denBv).toNat = q := by
      rw [BitVec.toNat_udiv, hMagToNat]
    have hMulLt : q * denBv.toNat ≤ mag := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le mag denBv.toNat
    have hQMulEq : (((0 : BitVec 64) - numBv) / denBv * denBv).toNat = q * denBv.toNat := by
      rw [BitVec.toNat_mul, hQEq, Nat.mod_eq_of_lt (by omega)]
    have hREq :
        (((0 : BitVec 64) - numBv) - ((0 : BitVec 64) - numBv) / denBv * denBv).toNat = r := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hMagToNat, hQMulEq]; exact hMulLt)),
        hMagToNat, hQMulEq]
    unfold vkCad3dFloorDiv at hQ; simp only [hDenNe, ↓reduceIte, hNn] at hQ
    let q' := if r ≠ 0 then q + 1 else q
    apply wp_join_group (ts := [i64])
      (P := fun (qBv, ()) m' => m' = m ∧ qBv = BitVec.ofInt 64 (q' : Int))
    · rintro _J ⟨qBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      dsimp only [Blocks.get_here]; c0_hfast_nogrp
      rw [vkCad3d_bv64_neg_ofInt (q' : Int)]; exact hQ
    · intro _J hJ; c0_hfast_nogrp
      · -- `r != 0`
        have hrNe : r ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hREq, h0]; rfl))
        have hQ1ToNat : (((0 : BitVec 64) - numBv) / denBv + (1 : BitVec 64)).toNat = q + 1 := by
          rw [BitVec.toNat_add, hQEq, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine hJ _ m ⟨rfl, ?_⟩
        simp only [q', hrNe, ne_eq, not_false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [hQ1ToNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · -- `r == 0`
        have hr0 : r = 0 := by rw [← hREq, hc]; rfl
        refine hJ _ m ⟨rfl, ?_⟩
        simp only [q', hr0, ne_eq, not_true_eq_false, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [hQEq, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## 4. Function `25`: `vkCad3d_sort_dedup_i64_wp` -/

private theorem sd_insertDown_len (xs : List Int) (j : Nat) :
    (vkCad3dInsertDownI64 xs j).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ k ih => unfold vkCad3dInsertDownI64; dsimp only; split; rw [ih]; simp; rfl

private theorem sd_sortI64_len (xs : List Int) : (vkCad3dSortI64 xs).length = xs.length := by
  unfold vkCad3dSortI64; split
  · rfl
  · have hAux : ∀ (rem i : Nat) (l : List Int), (vkCad3dSortI64Aux l i rem).length = l.length := by
      intro rem; induction rem with
      | zero => intro _ _; rfl
      | succ r ih => intro i l; unfold vkCad3dSortI64Aux; rw [ih, sd_insertDown_len]
    exact hAux _ _ _

private theorem sd_insertDown_succ (l : List Int) (k : Nat)
    (hk1 : k + 1 < l.length) :
    vkCad3dInsertDownI64 l (k + 1) =
      if l[k + 1]'hk1 < l[k]'(by omega) then
        vkCad3dInsertDownI64 ((l.set k (l[k + 1]'hk1)).set (k + 1) (l[k]'(by omega))) k
      else l := by
  change (let prv := l.getD k 0; let cur := l.getD (k + 1) 0
    if cur < prv then vkCad3dInsertDownI64 ((l.set k cur).set (k + 1) prv) k else l) = _
  dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < l.length),
    List.getElem?_eq_getElem hk1, Option.getD_some]

private theorem sd_insertDown_swap (l : List Int) (j : Nat)
    (hj : j < l.length) (hjm : j - 1 < l.length) (hpos : 0 < j)
    (hlt : l[j]'hj < l[j - 1]'hjm) :
    vkCad3dInsertDownI64 l j =
      vkCad3dInsertDownI64 ((l.set (j - 1) (l[j]'hj)).set j (l[j - 1]'hjm)) (j - 1) := by
  cases j with
  | zero => omega
  | succ k =>
    have h1 := sd_insertDown_succ l k hj
    simp only [Nat.succ_sub_one] at hlt ⊢
    simp only [hlt, ↓reduceIte] at h1
    exact h1

private theorem sd_insertDown_stop (l : List Int) (j : Nat)
    (hj : j < l.length) (hjm : j - 1 < l.length) (hpos : 0 < j)
    (hge : ¬ l[j]'hj < l[j - 1]'hjm) :
    vkCad3dInsertDownI64 l j = l := by
  cases j with
  | zero => omega
  | succ k =>
    have h1 := sd_insertDown_succ l k hj
    simp only [Nat.succ_sub_one] at hge ⊢
    simp only [hge, ↓reduceIte] at h1
    exact h1

private theorem sd_getElem_congr {l : List Int} {a b : Nat} (ha : a < l.length) (hb : b < l.length)
    (h : a = b) : l[a]'ha = l[b]'hb := by subst h; rfl

/-- 25. `brep_vkcad3d_sort_dedup_i64`: exact in-place insertion sort & dedup of `i64[0..n)`. -/
public theorem vkCad3d_sort_dedup_i64_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dSortDedupI64Spec xs m Q X →
      Func.wp Γ brep_vkcad3d_sort_dedup_i64.body xs m Q X := by
  dsimp only [brep_vkcad3d_sort_dedup_i64, vkCad3dSortDedupI64Spec]
  rintro ⟨arrPtr, nBv, ⟨⟩⟩ m Q X ⟨xs, R, hLen, hLt60, hm0, hQ⟩
  dsimp only at hLen hLt60 hm0 hQ
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have hQ' : VkCad3dHold (∀ m' : Mem 64,
      (VkCad3dI64ArrayAt arrPtr (vkCad3dSortDedupI64 xs) ⋆
       VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * (vkCad3dSortDedupI64 xs).length))
         (xs.length - (vkCad3dSortDedupI64 xs).length) ⋆ R) m' →
      Q (BitVec.ofNat 64 (vkCad3dSortDedupI64 xs).length, ()) m') := ⟨hQ⟩
  unfold Func.wp brep_vkcad3d_sort_dedup_i64_body
  c0_hfast_nogrp
  · -- `n <= 1`: `vkCad3dSortDedupI64 xs = xs`
    have hLe1 : xs.length ≤ 1 := by rw [h1N, hLen] at hc; exact hc
    have hId : vkCad3dSortDedupI64 xs = xs := by
      cases xs with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hLe1
    rw [hId, Nat.sub_self, show VkCad3dWord64Slots _ 0 = emp from rfl] at hQ'
    have hN : nBv = BitVec.ofNat 64 xs.length :=
      BitVec.eq_of_toNat_eq (by rw [hLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hN]; exact hQ'.val m (by fperm hm0)
  · -- `n > 1`: Stage A (insertion sort) then Stage B (in-place dedup)
    have hGt1 : 1 < xs.length := by rw [h1N, hLen] at hc; omega
    -- Outer insertion-sort loop: `i = 1..n`
    let sorted := vkCad3dSortI64 xs
    have hInitSort : vkCad3dSortI64Aux xs 1 (xs.length - 1) = sorted := by
      unfold sorted vkCad3dSortI64; simp only [show ¬ xs.length ≤ 1 by omega, ↓reduceIte]
    floop_inv
      (inv := fun (iBv, ()) mO =>
        1 ≤ iBv.toNat ∧ iBv.toNat ≤ xs.length ∧
        VkCad3dHold (∃ cur : List Int, cur.length = xs.length ∧
          vkCad3dSortI64Aux cur iBv.toNat (xs.length - iBv.toNat) = sorted ∧
          (VkCad3dI64ArrayAt arrPtr cur ⋆ R) mO))
      (μ := fun (iBv, ()) => xs.length - iBv.toNat)
    · fjump; exact ⟨by decide, by omega, ⟨xs, rfl, hInitSort, hm0⟩⟩
    · rename_i mO ihO hi1 hiLe hHoldO
      rcases hHoldO.val with ⟨cur, hCurLen, hSortEq, hmO⟩
      c0_hfast_nogrp
      · -- Outer body: `i < n`
        have hiLt : iBv.toNat < xs.length := by omega
        have hi1ToNat := vkCad3d_bv64_add1_toNat (x := iBv) (by omega)
        -- Inner swap-down loop: `j = i..0`
        floop_inv
          (inv := fun (jBv, ()) mI =>
            jBv.toNat ≤ iBv.toNat ∧
            VkCad3dHold (∃ curJ : List Int, curJ.length = xs.length ∧
              vkCad3dInsertDownI64 curJ jBv.toNat = vkCad3dInsertDownI64 cur iBv.toNat ∧
              (VkCad3dI64ArrayAt arrPtr curJ ⋆ R) mI))
          (μ := fun (jBv, ()) => jBv.toNat)
        · fjump; exact ⟨Nat.le_refl _, ⟨cur, hCurLen, rfl, hmO⟩⟩
        · rename_i mI ihI hjLe hHoldI
          rcases hHoldI.val with ⟨curJ, hCurJLen, hInsEq, hmI⟩
          c0_hfast_nogrp
          · -- Inner body: `j > 0`
            have hjPos : 0 < jBv.toNat := by omega
            have hjSub1 : (jBv - 1#64).toNat = jBv.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ jBv.toNat; omega))]
              rfl
            have hjLt : jBv.toNat < curJ.length := by omega
            have hjmLt : jBv.toNat - 1 < curJ.length := by omega
            have hP1 : arrPtr + (jBv - 1#64) * 8#64 =
                arrPtr + BitVec.ofNat 64 (8 * (jBv.toNat - 1)) := by
              rw [vkCad3d_bv64_mul_off, hjSub1]
            have hP2 : arrPtr + jBv * 8#64 = arrPtr + BitVec.ofNat 64 (8 * jBv.toNat) := by
              rw [vkCad3d_bv64_mul_off]
            obtain ⟨hRgPrev, hLoadPrev⟩ := vkCad3d_i64Arr_load hjmLt hmI
            obtain ⟨hRgCur, hLoadCur⟩ := vkCad3d_i64Arr_load hjLt hmI
            rw [← hP1] at hLoadPrev; rw [← hP2] at hLoadCur
            apply wp_join_group (ts := [i64])
              (P := fun (j', ()) m' =>
                j'.toNat < jBv.toNat ∧ j'.toNat ≤ iBv.toNat ∧
                VkCad3dHold (∃ curJ' : List Int, curJ'.length = xs.length ∧
                  vkCad3dInsertDownI64 curJ' j'.toNat = vkCad3dInsertDownI64 cur iBv.toNat ∧
                  (VkCad3dI64ArrayAt arrPtr curJ' ⋆ R) m'))
            · rintro _Ji ⟨j', ⟨⟩⟩ m' ⟨hDec, hLe', hH'⟩
              dsimp only [Blocks.get_here]; c0_hfast_nogrp
              exact ihI _ _ hDec ⟨hLe', hH'⟩
            · intro _Ji hJi; c0_hfast_nogrp
              apply vkCad3d_wp_load64 hLoadPrev; c0_hfast_nogrp
              apply vkCad3d_wp_load64 hLoadCur; c0_hfast_nogrp
              · -- `arr[j - 1] > arr[j]` (swap!)
                have hLtVal : curJ[jBv.toNat]'hjLt < curJ[jBv.toNat - 1]'hjmLt :=
                  (vkCad3d_bv64_slt_iff hRgCur hRgPrev).mp hc
                apply vkCad3d_wp_load64 hLoadPrev
                apply vkCad3d_wp_load64 hLoadCur
                obtain ⟨s1, hm1⟩ := vkCad3d_i64Arr_store_at
                  (curJ[jBv.toNat]'hjLt) hjSub1 hjmLt hRgCur hmI
                apply vkCad3d_wp_store64 s1; c0_hfast_nogrp
                obtain ⟨s2, hm2⟩ := vkCad3d_i64Arr_store_at (curJ[jBv.toNat - 1]'hjmLt) rfl
                  (by rw [List.length_set]; exact hjLt) hRgPrev hm1
                apply vkCad3d_wp_store64 s2; c0_hfast_nogrp
                have hjSub1' : (jBv - (1 : BitVec 64)).toNat = jBv.toNat - 1 := hjSub1
                refine hJi _ _ ⟨by rw [hjSub1']; omega, by rw [hjSub1']; omega,
                  ⟨_, by simp [hCurJLen], ?_, hm2⟩⟩
                rw [hjSub1', ← sd_insertDown_swap curJ jBv.toNat hjLt hjmLt hjPos hLtVal]
                exact hInsEq
              · -- `arr[j - 1] <= arr[j]`: set `j = 0` and terminate inner loop
                have hNotLt : ¬ curJ[jBv.toNat]'hjLt < curJ[jBv.toNat - 1]'hjmLt :=
                  vkCad3d_bv64_slt_false hRgCur hRgPrev hc
                refine hJi _ mI ⟨by omega, Nat.zero_le _, ⟨curJ, hCurJLen, ?_, hmI⟩⟩
                change curJ = vkCad3dInsertDownI64 cur iBv.toNat
                rw [← sd_insertDown_stop curJ jBv.toNat hjLt hjmLt hjPos hNotLt]
                exact hInsEq
          · -- Inner exit (`j = 0`): advance outer loop `i → i + 1`
            have h0N : (0 : BitVec 64).toNat = 0 := rfl
            have hj0 : jBv.toNat = 0 := by
              have : ¬ (0 : BitVec 64).toNat < jBv.toNat := hc
              omega
            have hCurJEq : curJ = vkCad3dInsertDownI64 cur iBv.toNat := by
              rw [hj0] at hInsEq; exact hInsEq
            apply ihO _ _ (by dsimp only; rw [hi1ToNat]; omega); dsimp only
            refine ⟨by omega, by omega, ⟨curJ, hCurJLen, ?_, hmI⟩⟩
            have hRem : xs.length - iBv.toNat = (xs.length - (iBv.toNat + 1)) + 1 := by omega
            rw [hRem] at hSortEq; unfold vkCad3dSortI64Aux at hSortEq
            rw [hi1ToNat, hCurJEq]; exact hSortEq
      · -- Outer exit (`i = n`): `cur = sorted`, now run Stage B dedup loop!
        have hiEq : iBv.toNat = xs.length := by omega
        have hCurSorted : cur = sorted := by
          rw [hiEq, Nat.sub_self] at hSortEq; exact hSortEq
        subst hCurSorted
        have hS0 : 0 < sorted.length := by omega
        have hCons : ∃ s0 st, sorted = s0 :: st := by
          cases hs : sorted with
          | nil => rw [hs] at hS0; simp at hS0
          | cons s0 st => exact ⟨s0, st, rfl⟩
        obtain ⟨s0, st, hSortedEq⟩ := hCons
        have hDrop1 : sorted.drop 1 = st := by rw [hSortedEq]; rfl
        have hmDedup0 : (VkCad3dI64ArrayAt arrPtr [s0] ⋆
            VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * 1)) 0 ⋆
            VkCad3dI64ArrayAt (arrPtr + BitVec.ofNat 64 (8 * 1)) (sorted.drop 1) ⋆ R) mO := by
          rw [hSortedEq] at hmO; rw [hDrop1]
          simp only [VkCad3dI64ArrayAt, VkCad3dWord64Slots] at hmO ⊢
          fperm hmO
        have hDedupInit : vkCad3dDedupI64Aux [s0] (sorted.drop 1) =
            vkCad3dSortDedupI64 xs := by
          unfold vkCad3dSortDedupI64
          change vkCad3dDedupI64Aux [s0] (sorted.drop 1) = vkCad3dDedupI64Aux [] sorted
          rw [hDrop1, hSortedEq]; rfl
        floop_inv
          (inv := fun (jBv, wBv, ()) mD =>
            1 ≤ wBv.toNat ∧ wBv.toNat ≤ jBv.toNat ∧ jBv.toNat ≤ sorted.length ∧
            VkCad3dHold (∃ acc : List Int, acc.length = wBv.toNat ∧
              vkCad3dDedupI64Aux acc (sorted.drop jBv.toNat) = vkCad3dSortDedupI64 xs ∧
              (VkCad3dI64ArrayAt arrPtr acc ⋆
               VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * wBv.toNat))
                 (jBv.toNat - wBv.toNat) ⋆
               VkCad3dI64ArrayAt (arrPtr + BitVec.ofNat 64 (8 * jBv.toNat))
                 (sorted.drop jBv.toNat) ⋆
               R) mD))
          (μ := fun (jBv, _, ()) => sorted.length - jBv.toNat)
        · fjump
          refine ⟨by decide, by decide, by omega, ⟨[s0], rfl, hDedupInit, hmDedup0⟩⟩
        · rename_i mD ihD hw1 hwLe hjLe hHoldD
          rcases hHoldD.val with ⟨acc, hAccLen, hDedupEq, hmD⟩
          c0_hfast_nogrp
          · -- Dedup body: `j < n`
            have hjLt : jBv.toNat < sorted.length := by
              rw [hLen, ← sd_sortI64_len xs] at hc; exact hc
            have hj1 := vkCad3d_bv64_add1_toNat (x := jBv) (by omega)
            have hwSub1 : (wBv - 1#64).toNat = wBv.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ wBv.toNat; omega))]; rfl
            have hwmLt : wBv.toNat - 1 < acc.length := by omega
            have hDropCons : sorted.drop jBv.toNat =
                sorted[jBv.toNat]'hjLt :: sorted.drop (jBv.toNat + 1) :=
              List.drop_eq_getElem_cons hjLt
            rw [hDropCons] at hmD hDedupEq
            simp only [VkCad3dI64ArrayAt] at hmD
            have hPtrNext : arrPtr + BitVec.ofNat 64 (8 * jBv.toNat) + 8#64 =
                arrPtr + BitVec.ofNat 64 (8 * (jBv.toNat + 1)) := by
              rw [BitVec.add_assoc]; congr 1; wnf_omega
            rw [hPtrNext] at hmD
            have hPPrev : arrPtr + (wBv - 1#64) * 8#64 =
                arrPtr + BitVec.ofNat 64 (8 * (wBv.toNat - 1)) := by
              rw [vkCad3d_bv64_mul_off, hwSub1]
            have hPCur : arrPtr + jBv * 8#64 = arrPtr + BitVec.ofNat 64 (8 * jBv.toNat) := by
              rw [vkCad3d_bv64_mul_off]
            obtain ⟨hRgLast, hLoadLast⟩ := vkCad3d_i64Arr_load hwmLt
              (fperm% hmD : (VkCad3dI64ArrayAt arrPtr acc ⋆ _) mD)
            obtain ⟨m1, m2, hu, hdj, ⟨hRgCur, hCCur⟩, hRestCur⟩ := sep_iff.mp (fperm% hmD :
              ((fun mx => vkCad3dInI64 (sorted[jBv.toNat]'hjLt) ∧
                cell64 (arrPtr + BitVec.ofNat 64 (8 * jBv.toNat))
                  (BitVec.ofInt 64 (sorted[jBv.toNat]'hjLt)) mx) ⋆ _) mD)
            have hLoadCur : loadVal mD i64 (arrPtr + jBv * 8#64) =
                some (BitVec.ofInt 64 (sorted[jBv.toNat]'hjLt)) := by
              rw [hPCur]; exact loadVal_cell64 (sep_iff.mpr ⟨m1, m2, hu, hdj, hCCur, hRestCur⟩)
            rw [← hPPrev] at hLoadLast
            have hLastOpt : acc.getLast? = some (acc[wBv.toNat - 1]'hwmLt) := by
              rw [List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by omega : acc.length - 1 < acc.length)]
              exact congrArg some (sd_getElem_congr _ _ (by omega))
            have hmGap : (VkCad3dI64ArrayAt arrPtr acc ⋆
                VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * wBv.toNat))
                  (jBv.toNat + 1 - wBv.toNat) ⋆
                VkCad3dI64ArrayAt (arrPtr + BitVec.ofNat 64 (8 * (jBv.toNat + 1)))
                  (sorted.drop (jBv.toNat + 1)) ⋆ R) mD := by
              have hSlot1 : (fun mx => ∃ w,
                  cell64 (arrPtr + BitVec.ofNat 64 (8 * jBv.toNat)) w mx) m1 :=
                ⟨_, hCCur⟩
              have h1 : (VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * jBv.toNat)) 1 ⋆
                  (VkCad3dI64ArrayAt arrPtr acc ⋆
                   VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * wBv.toNat))
                     (jBv.toNat - wBv.toNat) ⋆
                   VkCad3dI64ArrayAt (arrPtr + BitVec.ofNat 64 (8 * (jBv.toNat + 1)))
                     (sorted.drop (jBv.toNat + 1)) ⋆ R)) mD := by
                simp only [VkCad3dWord64Slots]
                have h2 : ((fun mx => ∃ w, cell64 (arrPtr + BitVec.ofNat 64 (8 * jBv.toNat)) w mx) ⋆
                    (VkCad3dI64ArrayAt arrPtr acc ⋆
                     (VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * wBv.toNat))
                        (jBv.toNat - wBv.toNat) ⋆
                      (VkCad3dI64ArrayAt (arrPtr + BitVec.ofNat 64 (8 * (jBv.toNat + 1)))
                        (sorted.drop (jBv.toNat + 1)) ⋆ R)))) mD :=
                  sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot1, hRestCur⟩
                fperm h2
              have hJoin := vkCad3d_word64Slots_append
                (arrPtr + BitVec.ofNat 64 (8 * wBv.toNat)) (jBv.toNat - wBv.toNat) 1
              have hPtrJ : arrPtr + BitVec.ofNat 64 (8 * wBv.toNat) +
                  BitVec.ofNat 64 (8 * (jBv.toNat - wBv.toNat)) =
                  arrPtr + BitVec.ofNat 64 (8 * jBv.toNat) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le hwLe]
              rw [hPtrJ,
                show jBv.toNat - wBv.toNat + 1 = jBv.toNat + 1 - wBv.toNat by omega] at hJoin
              rw [hJoin]; fperm h1
            apply wp_join_group (ts := [i64])
              (P := fun (w', ()) m' =>
                1 ≤ w'.toNat ∧ w'.toNat ≤ jBv.toNat + 1 ∧
                VkCad3dHold (∃ acc' : List Int, acc'.length = w'.toNat ∧
                  vkCad3dDedupI64Aux acc' (sorted.drop (jBv.toNat + 1)) = vkCad3dSortDedupI64 xs ∧
                  (VkCad3dI64ArrayAt arrPtr acc' ⋆
                   VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * w'.toNat))
                     (jBv.toNat + 1 - w'.toNat) ⋆
                   VkCad3dI64ArrayAt (arrPtr + BitVec.ofNat 64 (8 * (jBv.toNat + 1)))
                     (sorted.drop (jBv.toNat + 1)) ⋆ R) m'))
            · rintro _Jd ⟨w', ⟨⟩⟩ m' ⟨hw1', hwLe', hH'⟩
              dsimp only [Blocks.get_here]; c0_hfast_nogrp
              apply ihD _ _ (by dsimp only; rw [hj1]; omega); dsimp only
              rw [hj1]; exact ⟨hw1', hwLe', by omega, hH'⟩
            · intro _Jd hJd; c0_hfast_nogrp
              apply vkCad3d_wp_load64 hLoadLast; c0_hfast_nogrp
              apply vkCad3d_wp_load64 hLoadCur; c0_hfast_nogrp
              · -- `arr[w - 1] != arr[j]`: copy `arr[w] = arr[j]`, `w++`
                have hNeq : acc[wBv.toNat - 1]'hwmLt ≠ sorted[jBv.toNat]'hjLt := fun heq =>
                  hc (congrArg (BitVec.ofInt 64) heq)
                have hw1ToNat := vkCad3d_bv64_add1_toNat (x := wBv) (by omega)
                apply vkCad3d_wp_load64 hLoadCur
                obtain ⟨sW, hmW⟩ := vkCad3d_i64Arr_push_slot (cap := jBv.toNat + 1)
                  (sorted[jBv.toNat]'hjLt) hAccLen.symm (by omega) hRgCur
                  (by rw [hAccLen]; fperm hmGap)
                apply vkCad3d_wp_store64 sW; c0_hfast_nogrp
                refine hJd _ _ ⟨by omega, by omega, ⟨acc ++ [sorted[jBv.toNat]'hjLt],
                  by rw [List.length_append, List.length_singleton, hAccLen, hw1ToNat], ?_,
                  by rw [hw1ToNat, ← hAccLen]; fperm hmW⟩⟩
                have hStep :
                    vkCad3dDedupI64Aux acc
                      (sorted[jBv.toNat]'hjLt :: sorted.drop (jBv.toNat + 1)) =
                    vkCad3dDedupI64Aux (acc ++ [sorted[jBv.toNat]'hjLt])
                      (sorted.drop (jBv.toNat + 1)) := by
                  change (match acc.getLast? with
                    | none => vkCad3dDedupI64Aux [sorted[jBv.toNat]'hjLt]
                        (sorted.drop (jBv.toNat + 1))
                    | some l => if l = sorted[jBv.toNat]'hjLt
                      then vkCad3dDedupI64Aux acc (sorted.drop (jBv.toNat + 1))
                      else vkCad3dDedupI64Aux (acc ++ [sorted[jBv.toNat]'hjLt])
                        (sorted.drop (jBv.toNat + 1))) = _
                  rw [hLastOpt]; dsimp only; simp only [hNeq, ↓reduceIte]
                rw [← hStep]; exact hDedupEq
              · -- `arr[w - 1] == arr[j]`: skip duplicate!
                have hEqV : acc[wBv.toNat - 1]'hwmLt = sorted[jBv.toNat]'hjLt :=
                  (vkCad3d_bv64_ofInt_eq_iff hRgLast hRgCur).mp hc
                refine hJd _ mD ⟨hw1, by omega, ⟨acc, hAccLen, ?_, hmGap⟩⟩
                have hStep :
                    vkCad3dDedupI64Aux acc
                      (sorted[jBv.toNat]'hjLt :: sorted.drop (jBv.toNat + 1)) =
                    vkCad3dDedupI64Aux acc (sorted.drop (jBv.toNat + 1)) := by
                  change (match acc.getLast? with
                    | none => vkCad3dDedupI64Aux [sorted[jBv.toNat]'hjLt]
                        (sorted.drop (jBv.toNat + 1))
                    | some l => if l = sorted[jBv.toNat]'hjLt
                      then vkCad3dDedupI64Aux acc (sorted.drop (jBv.toNat + 1))
                      else vkCad3dDedupI64Aux (acc ++ [sorted[jBv.toNat]'hjLt])
                        (sorted.drop (jBv.toNat + 1))) = _
                  rw [hLastOpt]; dsimp only; simp only [hEqV, ↓reduceIte]
                rw [← hStep]; exact hDedupEq
          · -- Dedup exit (`j = n`): `acc = vkCad3dSortDedupI64 xs`!
            have hjEq : jBv.toNat = sorted.length := by
              have hSL : sorted.length = xs.length := sd_sortI64_len xs
              omega
            rw [hjEq, List.drop_length] at hDedupEq hmD
            have hAccEq : acc = vkCad3dSortDedupI64 xs := hDedupEq
            have hWbv : wBv = BitVec.ofNat 64 (vkCad3dSortDedupI64 xs).length :=
              BitVec.eq_of_toNat_eq (by
                rw [← hAccEq, ← hAccLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            rw [hWbv]
            refine hQ'.val mD ?_
            simp only [VkCad3dI64ArrayAt] at hmD
            rw [← hAccLen, sd_sortI64_len, hAccEq] at hmD
            fperm hmD

#assert_std3 vkCad3d_i64Arr_append
#assert_std3 vkCad3d_i64Arr_snoc
#assert_std3 vkCad3d_i64Arr_focus
#assert_std3 vkCad3d_i64Arr_load
#assert_std3 vkCad3d_i64Arr_set
#assert_std3 vkCad3d_i64Arr_store_at
#assert_std3 vkCad3d_i64Arr_to_slots
#assert_std3 vkCad3d_i64Arr_slots_join
#assert_std3 vkCad3d_i64Arr_push_slot
#assert_std3 vkCad3d_word2_store
#assert_std3 vkCad3d_word4_store
#assert_std3 vkCad3d_zroot_to_slot
#assert_std3 vkCad3d_zArr_append
#assert_std3 vkCad3d_zArr_snoc
#assert_std3 vkCad3d_zArr_focus
#assert_std3 vkCad3d_zArr_set
#assert_std3 vkCad3d_zSlots_add
#assert_std3 vkCad3d_zArr_slots_join
#assert_std3 vkCad3d_zArr_push_slot
#assert_std3 vkCad3d_zArr_load
#assert_std3 vkCad3d_zArr_store_at
#assert_std3 vkCad3d_isqrt64_wp
#assert_std3 vkCad3d_floor_div_wp
#assert_std3 vkCad3d_sort_dedup_i64_wp

end LeanQbe.T.Examples.BRep.Proofs
