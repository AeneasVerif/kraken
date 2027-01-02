/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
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
# FrameCalc V2.10 Layer 1 Vertex-Star CCW Sort & DCEL Linker WP Proof (`10`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalArrLinkWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for Fn `10`:
10. `vkce_arrange_link_verts_wp`
Also exports reusable separation-logic array access/update lemmas for `VkceWord64ArrayAt`,
`VkceWord64Slots`, `VkceUvHeArrayAt`, and `VkceUvHeSlots` shared with Fn `11` (`ArrWp`).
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Separation-Logic Array Access & Update Lemmas -/

private structure VkceArrHold (P : Prop) : Prop where
  val : P

private theorem vkce_add_stride (base : BitVec 64) (s k : Nat) :
    base + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) =
      base + BitVec.ofNat 64 (s * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  rw [← BitVec.ofNat_add (n := 64)]; congr 1
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

public theorem vkce_word64Slots_to_array {base : BitVec 64} {n : Nat} {m : Mem 64}
    (h : VkceWord64Slots base n m) :
    ∃ xs : List Nat, xs.length = n ∧ VkceWord64ArrayAt base xs m := by
  induction n generalizing base m with
  | zero => exact ⟨[], rfl, h⟩
  | succ k ih =>
    obtain ⟨m1, m2, hu, hdj, ⟨w, hw⟩, hrest⟩ := sep_iff.mp h
    obtain ⟨xs, hlen, hxs⟩ := ih hrest
    refine ⟨w.toNat :: xs, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w.isLt, ?_⟩, hxs⟩⟩
    rwa [BitVec.ofNat_toNat]

public theorem vkce_word64Array_to_slots {base : BitVec 64} {xs : List Nat} {m : Mem 64}
    (h : VkceWord64ArrayAt base xs m) : VkceWord64Slots base xs.length m := by
  induction xs generalizing base m with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨m1, m2, hu, hdj, ⟨_, hc⟩, hrest⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofNat 64 x, hc⟩, ih hrest⟩

public theorem vkce_word64Array_load {base : BitVec 64} {xs : List Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (VkceWord64ArrayAt base xs ⋆ R) m) {k : Nat} (hk : k < xs.length) :
    xs[k] < 2 ^ 64 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * k)) = some (BitVec.ofNat 64 xs[k]) := by
  induction xs generalizing base k R m with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      obtain ⟨ma, mb, hu, hdj, hA, hR⟩ := sep_iff.mp h
      obtain ⟨m1, m2, hu1, hdj1, ⟨hxLt, hc⟩, hrest⟩ := sep_iff.mp hA
      have h0 : (cell64 base (BitVec.ofNat 64 x) ⋆ (VkceWord64ArrayAt (base + 8#64) rest ⋆ R)) m :=
        by
        have ht : ((cell64 base (BitVec.ofNat 64 x) ⋆ VkceWord64ArrayAt (base + 8#64) rest) ⋆
          R) m :=
          sep_iff.mpr ⟨ma, mb, hu, hdj, sep_iff.mpr ⟨m1, m2, hu1, hdj1, hc, hrest⟩, hR⟩
        fperm ht
      exact ⟨hxLt, loadVal_cell64 h0⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h' : (VkceWord64ArrayAt (base + 8#64) rest ⋆
          ((fun m' => x < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 x) m') ⋆ R)) m := by
        unfold VkceWord64ArrayAt at h; fperm h
      have res := ih h' hk'
      rw [vkce_add_stride base 8 k'] at res
      simpa using res

public theorem vkce_word64Array_store {base : BitVec 64} {xs : List Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (VkceWord64ArrayAt base xs ⋆ R) m) {k v : Nat}
    (hk : k < xs.length) (hv : v < 2 ^ 64) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * k)) ∧
    (VkceWord64ArrayAt base (xs.set k v) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * k)) (BitVec.ofNat 64 v)) := by
  induction xs generalizing base k R m with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero]
      obtain ⟨ma, mb, hu, hdj, hA, hR⟩ := sep_iff.mp h
      obtain ⟨m1, m2, hu1, hdj1, ⟨_, hc⟩, hrest⟩ := sep_iff.mp hA
      have h0 : (cell64 base (BitVec.ofNat 64 x) ⋆ (VkceWord64ArrayAt (base + 8#64) rest ⋆ R)) m :=
        by
        have ht : ((cell64 base (BitVec.ofNat 64 x) ⋆ VkceWord64ArrayAt (base + 8#64) rest) ⋆
          R) m :=
          sep_iff.mpr ⟨ma, mb, hu, hdj, sep_iff.mpr ⟨m1, m2, hu1, hdj1, hc, hrest⟩, hR⟩
        fperm ht
      obtain ⟨hs, h1⟩ := store_cell64 (BitVec.ofNat 64 v) h0
      refine ⟨hs, ?_⟩
      obtain ⟨mc, md, huc, hdjc, hcv, hrestR⟩ := sep_iff.mp h1
      have h2 : ((fun mx => v < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 v) mx) ⋆
          (VkceWord64ArrayAt (base + 8#64) rest ⋆ R)) (storeMem m i64 base (BitVec.ofNat 64 v)) :=
        sep_iff.mpr ⟨mc, md, huc, hdjc, ⟨hv, hcv⟩, hrestR⟩
      unfold VkceWord64ArrayAt; fperm h2
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h' : (VkceWord64ArrayAt (base + 8#64) rest ⋆
          ((fun m' => x < 2 ^ 64 ∧ cell64 base (BitVec.ofNat 64 x) m') ⋆ R)) m := by
        unfold VkceWord64ArrayAt at h; fperm h
      obtain ⟨hs, h1⟩ := ih h' hk'
      rw [vkce_add_stride base 8 k'] at hs h1
      refine ⟨hs, ?_⟩
      simp only [List.set_cons_succ, VkceWord64ArrayAt]; fperm h1

public theorem vkce_heAt_to_slots {p : BitVec 64} {he : VkceUvHeModel} {m : Mem 64}
    (h : VkceUvHeAt p he m) : VkceWord64Slots p 8 m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hcells⟩
  have hAddC : ∀ a b : BitVec 64, p + a + b = p + (a + b) := fun a b => BitVec.add_assoc ..
  have hPk : ∀ {q : BitVec 64} {w : BitVec 64} {n : Nat} {mx : Mem 64},
      (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) mx → VkceWord64Slots q (n + 1) mx := by
    intro q w n mx h0
    obtain ⟨m1, m2, hu, hdj, hc, hr⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨w, hc⟩, hr⟩
  have hPack : ∀ {q : BitVec 64} {w : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {mx : Mem 64},
      (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n ⋆ P) mx →
      (VkceWord64Slots q (n + 1) ⋆ P) mx := by
    intro q w n P mx h0
    have h1 : ((cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) ⋆ P) mx := by fperm h0
    obtain ⟨m1, m2, hu, hdj, ha, hp⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, hPk ha, hp⟩
  have s0 : (cell64 (p + 56#64) (BitVec.ofNat 64 he.dirSense) ⋆
    VkceWord64Slots (p + 56#64 + 8#64) 0 ⋆
      cell64 p (BitVec.ofNat 64 he.v0) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 he.v1) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 he.twin) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 he.next) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 he.prev) ⋆
        cell64 (p + 40#64) (BitVec.ofNat 64 he.faceLoop) ⋆
      cell64 (p + 48#64) (BitVec.ofNat 64 he.segId)) m := by
    unfold VkceWord64Slots; fperm hcells
  have s1 := hPack (fperm% s0 : (cell64 (p + 56#64) _ ⋆ VkceWord64Slots (p + 56#64 + 8#64) 0 ⋆ _) m)
  have s2 := hPack (by rw [hAddC]; fperm s1 : (cell64 (p + 48#64) _ ⋆
    VkceWord64Slots (p + 48#64 + 8#64) 1 ⋆ _) m)
  have s3 := hPack (by rw [hAddC]; fperm s2 : (cell64 (p + 40#64) _ ⋆
    VkceWord64Slots (p + 40#64 + 8#64) 2 ⋆ _) m)
  have s4 := hPack (by rw [hAddC]; fperm s3 : (cell64 (p + 32#64) _ ⋆
    VkceWord64Slots (p + 32#64 + 8#64) 3 ⋆ _) m)
  have s5 := hPack (by rw [hAddC]; fperm s4 : (cell64 (p + 24#64) _ ⋆
    VkceWord64Slots (p + 24#64 + 8#64) 4 ⋆ _) m)
  have s6 := hPack (by rw [hAddC]; fperm s5 : (cell64 (p + 16#64) _ ⋆
    VkceWord64Slots (p + 16#64 + 8#64) 5 ⋆ _) m)
  have s7 := hPack (by rw [hAddC]; fperm s6 : (cell64 (p + 8#64) _ ⋆
    VkceWord64Slots (p + 8#64 + 8#64) 6 ⋆ _) m)
  have s8 : (cell64 p (BitVec.ofNat 64 he.v0) ⋆ VkceWord64Slots (p + 8#64) 7) m := by fperm s7
  exact hPk s8

public theorem vkce_heArray_to_slots {base : BitVec 64} {hes : List VkceUvHeModel} {m : Mem 64}
    (h : VkceUvHeArrayAt base hes m) : VkceUvHeSlots base hes.length m := by
  induction hes generalizing base m with
  | nil => exact h
  | cons he rest ih =>
    obtain ⟨m1, m2, hu, hdj, hhe, hrest⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, vkce_heAt_to_slots hhe, ih hrest⟩

public theorem vkce_heArray_focus {base : BitVec 64} {hes : List VkceUvHeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkceUvHeArrayAt base hes ⋆ R) m)
    {k : Nat} (hk : k < hes.length) :
    ∃ F : Mem 64 → Prop,
      (VkceUvHeAt (base + BitVec.ofNat 64 (64 * k)) hes[k] ⋆ F) m ∧
      ∀ he' m', (VkceUvHeAt (base + BitVec.ofNat 64 (64 * k)) he' ⋆ F) m' →
        (VkceUvHeArrayAt base (hes.set k he') ⋆ R) m' := by
  induction hes generalizing base k R m with
  | nil => simp at hk
  | cons he rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero,
        List.getElem_cons_zero, List.set_cons_zero]
      refine ⟨VkceUvHeArrayAt (base + 64#64) rest ⋆ R, by unfold VkceUvHeArrayAt at h; fperm h, ?_⟩
      intro he' m' hm'; unfold VkceUvHeArrayAt; fperm hm'
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h' : (VkceUvHeArrayAt (base + 64#64) rest ⋆ (VkceUvHeAt base he ⋆ R)) m := by
        unfold VkceUvHeArrayAt at h; fperm h
      obtain ⟨F, hF, hPut⟩ := ih h' hk'
      rw [vkce_add_stride base 64 k'] at hF hPut
      refine ⟨F, hF, fun he' m' hm' => ?_⟩
      have h1 := hPut he' m' hm'
      simp only [List.set_cons_succ, VkceUvHeArrayAt]; fperm h1

public theorem vkce_heArray_load {base : BitVec 64} {hes : List VkceUvHeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkceUvHeArrayAt base hes ⋆ R) m)
    {k : Nat} (hk : k < hes.length) :
    let p := base + BitVec.ofNat 64 (64 * k)
    let he := hes[k]'hk
    he.v0 < 2 ^ 64 ∧ he.v1 < 2 ^ 64 ∧ he.twin < 2 ^ 64 ∧ he.next < 2 ^ 64 ∧
    he.prev < 2 ^ 64 ∧ he.faceLoop < 2 ^ 64 ∧ he.segId < 2 ^ 64 ∧ he.dirSense < 2 ^ 64 ∧
    loadVal m i64 p = some (BitVec.ofNat 64 he.v0) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 he.v1) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 he.twin) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 he.next) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 he.prev) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 he.faceLoop) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 he.segId) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 he.dirSense) := by
  obtain ⟨F, hF, _⟩ := vkce_heArray_focus h hk
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, r2, r3, r4, r5, r6, r7, hc⟩, hFm⟩ := sep_iff.mp hF
  have hAll : ((cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 hes[k].next) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 hes[k].prev) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 hes[k].faceLoop) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hFm⟩
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7,
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k)) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) _ ⋆ _) m)⟩

public theorem vkce_heArray_store_next {base : BitVec 64} {hes : List VkceUvHeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkceUvHeArrayAt base hes ⋆ R) m)
    {k v : Nat} (hk : k < hes.length) (hv : v < 2 ^ 64) :
    storeOk m i64 (base + BitVec.ofNat 64 (64 * k) + 24#64) ∧
    (VkceUvHeArrayAt base (hes.set k { hes[k] with next := v }) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 v)) := by
  obtain ⟨F, hF, hPut⟩ := vkce_heArray_focus h hk
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, r2, _, r4, r5, r6, r7, hc⟩, hFm⟩ := sep_iff.mp hF
  have hAll : ((cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 hes[k].next) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 hes[k].prev) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 hes[k].faceLoop) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hFm⟩
  obtain ⟨hs, h1⟩ :=
    store_cell64 (BitVec.ofNat 64 v) (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) +
      24#64) _ ⋆ _) m)
  refine ⟨hs, hPut _ _ ?_⟩
  obtain ⟨ma, mb, hua, hdja, hcs, hFa⟩ := sep_iff.mp (fperm% h1 : ((
    cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 v) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 hes[k].prev) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 hes[k].faceLoop) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨r0, r1, r2, hv, r4, r5, r6, r7, hcs⟩, hFa⟩

public theorem vkce_heArray_store_prev {base : BitVec 64} {hes : List VkceUvHeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkceUvHeArrayAt base hes ⋆ R) m)
    {k v : Nat} (hk : k < hes.length) (hv : v < 2 ^ 64) :
    storeOk m i64 (base + BitVec.ofNat 64 (64 * k) + 32#64) ∧
    (VkceUvHeArrayAt base (hes.set k { hes[k] with prev := v }) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 v)) := by
  obtain ⟨F, hF, hPut⟩ := vkce_heArray_focus h hk
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, r2, r3, _, r5, r6, r7, hc⟩, hFm⟩ := sep_iff.mp hF
  have hAll : ((cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 hes[k].next) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 hes[k].prev) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 hes[k].faceLoop) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hFm⟩
  obtain ⟨hs, h1⟩ :=
    store_cell64 (BitVec.ofNat 64 v) (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) +
      32#64) _ ⋆ _) m)
  refine ⟨hs, hPut _ _ ?_⟩
  obtain ⟨ma, mb, hua, hdja, hcs, hFa⟩ := sep_iff.mp (fperm% h1 : ((
    cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 hes[k].next) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 v) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 hes[k].faceLoop) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨r0, r1, r2, r3, hv, r5, r6, r7, hcs⟩, hFa⟩

public theorem vkce_heArray_store_faceLoop {base : BitVec 64} {hes : List VkceUvHeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (VkceUvHeArrayAt base hes ⋆ R) m)
    {k v : Nat} (hk : k < hes.length) (hv : v < 2 ^ 64) :
    storeOk m i64 (base + BitVec.ofNat 64 (64 * k) + 40#64) ∧
    (VkceUvHeArrayAt base (hes.set k { hes[k] with faceLoop := v }) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 v)) := by
  obtain ⟨F, hF, hPut⟩ := vkce_heArray_focus h hk
  obtain ⟨m1, m2, hu, hdj, ⟨r0, r1, r2, r3, r4, _, r6, r7, hc⟩, hFm⟩ := sep_iff.mp hF
  have hAll : ((cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 hes[k].next) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 hes[k].prev) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 hes[k].faceLoop) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hc, hFm⟩
  obtain ⟨hs, h1⟩ :=
    store_cell64 (BitVec.ofNat 64 v) (fperm% hAll : (cell64 (base + BitVec.ofNat 64 (64 * k) +
      40#64) _ ⋆ _) m)
  refine ⟨hs, hPut _ _ ?_⟩
  obtain ⟨ma, mb, hua, hdja, hcs, hFa⟩ := sep_iff.mp (fperm% h1 : ((
    cell64 (base + BitVec.ofNat 64 (64 * k)) (BitVec.ofNat 64 hes[k].v0) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 8#64) (BitVec.ofNat 64 hes[k].v1) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 16#64) (BitVec.ofNat 64 hes[k].twin) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 24#64) (BitVec.ofNat 64 hes[k].next) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 32#64) (BitVec.ofNat 64 hes[k].prev) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 40#64) (BitVec.ofNat 64 v) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 48#64) (BitVec.ofNat 64 hes[k].segId) ⋆
    cell64 (base + BitVec.ofNat 64 (64 * k) + 56#64) (BitVec.ofNat 64 hes[k].dirSense)) ⋆ F) _)
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨r0, r1, r2, r3, r4, hv, r6, r7, hcs⟩, hFa⟩

/-! ## 2. Exact Angle-Order Transitivity & Right-to-Left Insertion Sort Equivalence -/

private theorem vkce_cmpAngle_values (u1 v1 u2 v2 : Int) :
    vkceCmpAngle u1 v1 u2 v2 = -1 ∨ vkceCmpAngle u1 v1 u2 v2 = 0 ∨ vkceCmpAngle u1 v1 u2 v2 = 1 :=
      by
  unfold vkceCmpAngle vkceCmpMul128 vkceIntSign
  dsimp only
  by_cases h1 : vkceHalfPlane u1 v1 < vkceHalfPlane u2 v2
  · simp [h1]
  · by_cases h2 : vkceHalfPlane u2 v2 < vkceHalfPlane u1 v1
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      by_cases h3 : u1 * v2 - v1 * u2 < 0
      · simp only [h3, ↓reduceIte]; exact Or.inr (Or.inr rfl)
      · by_cases h4 : 0 < u1 * v2 - v1 * u2
        · rw [ite_eq_right h3, ite_eq_left h4]; exact Or.inl rfl
        · rw [ite_eq_right h3, ite_eq_right h4]; exact Or.inr (Or.inl rfl)

private theorem vkce_cmpAngle_trans_lt {u1 v1 u2 v2 u3 v3 : Int}
    (h12 : vkceCmpAngle u1 v1 u2 v2 < 0) (h23 : vkceCmpAngle u2 v2 u3 v3 < 0) :
    vkceCmpAngle u1 v1 u3 v3 < 0 := by
  unfold vkceCmpAngle vkceCmpMul128 vkceIntSign at h12 h23 ⊢
  dsimp only at h12 h23 ⊢
  have hp : ∀ u v, vkceHalfPlane u v = 0 ∨ vkceHalfPlane u v = 1 := fun u v => by
    unfold vkceHalfPlane; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hp u1 v1 with h1 | h1 <;> rcases hp u2 v2 with h2 | h2 <;> rcases hp u3 v3 with h3 | h3
  · simp only [h1, h2, h3, Nat.lt_irrefl, ↓reduceIte] at h12 h23 ⊢
    have hc12 : 0 < u1 * v2 - v1 * u2 := by
      split at h12
      · omega
      · split at h12 <;> omega
    have hc23 : 0 < u2 * v3 - v2 * u3 := by
      split at h23
      · omega
      · split at h23 <;> omega
    have hv1 : 0 < v1 ∨ (v1 = 0 ∧ 0 < u1) := by
      unfold vkceHalfPlane at h1; by_cases hc : 0 < v1 ∨ (v1 = 0 ∧ 0 < u1)
      · exact hc
      · rw [ite_eq_right hc] at h1; omega
    have hv2 : 0 < v2 ∨ (v2 = 0 ∧ 0 < u2) := by
      unfold vkceHalfPlane at h2; by_cases hc : 0 < v2 ∨ (v2 = 0 ∧ 0 < u2)
      · exact hc
      · rw [ite_eq_right hc] at h2; omega
    have hv3 : 0 < v3 ∨ (v3 = 0 ∧ 0 < u3) := by
      unfold vkceHalfPlane at h3; by_cases hc : 0 < v3 ∨ (v3 = 0 ∧ 0 < u3)
      · exact hc
      · rw [ite_eq_right hc] at h3; omega
    have hId : v2 * (u1 * v3 - v1 * u3) = v3 * (u1 * v2 - v1 * u2) + v1 * (u2 * v3 - v2 * u3) := by
      grind
    have hPos : 0 < u1 * v3 - v1 * u3 := by
      rcases hv2 with hv2p | ⟨hv2z, hu2p⟩
      · rcases hv1 with hv1p | ⟨hv1z, hu1p⟩
        · have : 0 < v1 * (u2 * v3 - v2 * u3) := Int.mul_pos hv1p hc23
          have : 0 ≤ v3 * (u1 * v2 - v1 * u2) := Int.mul_nonneg (by rcases hv3 with h | ⟨h,
            _⟩ <;> omega) (by omega)
          have hP : 0 < v2 * (u1 * v3 - v1 * u3) := by omega
          by_cases hLe : u1 * v3 - v1 * u3 ≤ 0
          · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ v2) hLe; omega
          · omega
        · rcases hv3 with hv3p | ⟨hv3z, hu3p⟩
          · have : 0 < v3 * (u1 * v2 - v1 * u2) := Int.mul_pos hv3p hc12
            have hP : 0 < v2 * (u1 * v3 - v1 * u3) := by
              rw [hId, hv1z] at *
              simp only [Int.zero_mul, Int.add_zero] at *; exact this
            by_cases hLe : u1 * v3 - v1 * u3 ≤ 0
            · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ v2) hLe; omega
            · omega
          · rw [hv3z] at hc23
            have := Int.mul_pos hv2p hu3p; omega
      · rw [hv2z] at hc12
        have := Int.mul_nonneg (by rcases hv1 with h | ⟨h,
          _⟩ <;> omega : 0 ≤ v1) (by omega : 0 ≤ u2); omega
    have hN : ¬ u1 * v3 - v1 * u3 < 0 := by omega
    rw [ite_eq_right hN, ite_eq_left hPos]; omega
  · simp [h1, h3]
  · simp [h1, h2] at h12; simp [h2, h3] at h23
  · simp [h1, h3]
  · simp [h1, h2] at h12
  · simp [h1, h2] at h12
  · simp [h2, h3] at h23
  · simp only [h1, h2, h3, Nat.lt_irrefl, ↓reduceIte] at h12 h23 ⊢
    have hc12 : 0 < u1 * v2 - v1 * u2 := by
      split at h12
      · omega
      · split at h12 <;> omega
    have hc23 : 0 < u2 * v3 - v2 * u3 := by
      split at h23
      · omega
      · split at h23 <;> omega
    have hv1 : v1 < 0 ∨ (v1 = 0 ∧ u1 ≤ 0) := by
      unfold vkceHalfPlane at h1; by_cases hc : 0 < v1 ∨ (v1 = 0 ∧ 0 < u1)
      · rw [ite_eq_left hc] at h1; omega
      · omega
    have hv2 : v2 < 0 ∨ (v2 = 0 ∧ u2 ≤ 0) := by
      unfold vkceHalfPlane at h2; by_cases hc : 0 < v2 ∨ (v2 = 0 ∧ 0 < u2)
      · rw [ite_eq_left hc] at h2; omega
      · omega
    have hv3 : v3 < 0 ∨ (v3 = 0 ∧ u3 ≤ 0) := by
      unfold vkceHalfPlane at h3; by_cases hc : 0 < v3 ∨ (v3 = 0 ∧ 0 < u3)
      · rw [ite_eq_left hc] at h3; omega
      · omega
    have hId : (-v2) * (u1 * v3 - v1 * u3) = (-v3) * (u1 * v2 - v1 * u2) + (-v1) * (u2 * v3 -
      v2 * u3) := by
      grind
    have hPos : 0 < u1 * v3 - v1 * u3 := by
      rcases hv2 with hv2n | ⟨hv2z, hu2le⟩
      · rcases hv1 with hv1n | ⟨hv1z, hu1le⟩
        · have : 0 < (-v1) * (u2 * v3 - v2 * u3) := Int.mul_pos (by omega) hc23
          have : 0 ≤ (-v3) * (u1 * v2 - v1 * u2) := Int.mul_nonneg (by rcases hv3 with h | ⟨h,
            _⟩ <;> omega) (by omega)
          have hP : 0 < (-v2) * (u1 * v3 - v1 * u3) := by omega
          by_cases hLe : u1 * v3 - v1 * u3 ≤ 0
          · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ -v2) hLe; omega
          · omega
        · rcases hv3 with hv3n | ⟨hv3z, hu3le⟩
          · have : 0 < (-v3) * (u1 * v2 - v1 * u2) := Int.mul_pos (by omega) hc12
            have hP : 0 < (-v2) * (u1 * v3 - v1 * u3) := by
              rw [hId, hv1z] at *;
              simp only [Int.neg_zero, Int.zero_mul, Int.add_zero] at *; exact this
            by_cases hLe : u1 * v3 - v1 * u3 ≤ 0
            · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ -v2) hLe; omega
            · omega
          · rw [hv3z] at hc23
            have h1 : 0 ≤ (-v2) * (-u3) := Int.mul_nonneg (by omega) (by omega)
            have h2 : (-v2) * (-u3) = v2 * u3 := Int.neg_mul_neg ..
            omega
      · rw [hv2z] at hc12
        have h1 : 0 ≤ (-v1) * (-u2) := Int.mul_nonneg (by rcases hv1 with h | ⟨h,
          _⟩ <;> omega : 0 ≤ -v1) (by omega)
        have h2 : (-v1) * (-u2) = v1 * u2 := Int.neg_mul_neg ..
        omega
    have hN : ¬ u1 * v3 - v1 * u3 < 0 := by omega
    rw [ite_eq_right hN, ite_eq_left hPos]; omega

private theorem vkce_cmpAngle_zero_lt {u1 v1 u2 v2 u3 v3 : Int}
    (h12 : vkceCmpAngle u1 v1 u2 v2 < 0) (h23 : vkceCmpAngle u2 v2 u3 v3 = 0) :
    vkceCmpAngle u1 v1 u3 v3 ≤ 0 := by
  by_cases h31 : vkceCmpAngle u3 v3 u1 v1 < 0
  · exfalso
    have h21 : vkceCmpAngle u2 v2 u1 v1 = -vkceCmpAngle u1 v1 u2 v2 := vkce_cmp_angle_antisymm ..
    have h32 : vkceCmpAngle u3 v3 u2 v2 = -vkceCmpAngle u2 v2 u3 v3 := vkce_cmp_angle_antisymm ..
    -- If u3 < u1 and u1 < u2, then by transitivity u3 < u2, contradicting u2 == u3!
    have hlt := vkce_cmpAngle_trans_lt h31 h12
    omega
  · have := vkce_cmp_angle_antisymm u1 v1 u3 v3; omega

private theorem vkce_cmpAngle_lt_zero {u1 v1 u2 v2 u3 v3 : Int}
    (h12 : vkceCmpAngle u1 v1 u2 v2 = 0) (h23 : vkceCmpAngle u2 v2 u3 v3 < 0) :
    vkceCmpAngle u1 v1 u3 v3 ≤ 0 := by
  by_cases h31 : vkceCmpAngle u3 v3 u1 v1 < 0
  · exfalso
    have hlt := vkce_cmpAngle_trans_lt h23 h31
    have := vkce_cmp_angle_antisymm u2 v2 u1 v1
    omega
  · have := vkce_cmp_angle_antisymm u1 v1 u3 v3; omega

private def vkceHeCmp (segs : List VkceUvSegModel) (hes : List VkceUvHeModel) (a b : Nat) : Int :=
  let (du1, dv1) := vkceHeDir segs (hes.getD a default)
  let (du2, dv2) := vkceHeDir segs (hes.getD b default)
  vkceCmpAngle du1 dv1 du2 dv2

private def vkceStarSorted (segs : List VkceUvSegModel) (hes : List VkceUvHeModel)
    (l : List Nat) : Prop :=
  ∀ i j, (hi : i < l.length) → (hj : j < l.length) → i < j → vkceHeCmp segs hes l[i] l[j] < 0

/-- Exact right-to-left scan position matching C0's `while (pos > 0)` loop. -/
private theorem vkce_insertAngle_r2l_stop {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {acc : List Nat} {keyH : Nat} {pos : Nat}
    (hSort : vkceStarSorted segs hes acc) (hPosLe : pos ≤ acc.length)
    (hGtRight : ∀ j, (hj : j < acc.length) → pos ≤ j → 0 < vkceHeCmp segs hes acc[j] keyH)
    (hStop : ∀ hPos : 0 < pos, vkceHeCmp segs hes (acc[pos - 1]'(by omega)) keyH < 0) :
    vkceInsertAngle segs hes keyH acc = some (acc.take pos ++ [keyH] ++ acc.drop pos) ∧
    vkceStarSorted segs hes (acc.take pos ++ [keyH] ++ acc.drop pos) := by
  induction acc generalizing pos with
  | nil =>
    have h0 : pos = 0 := by simpa using hPosLe
    subst h0
    refine ⟨rfl, fun i j hi hj hij => by simp at hi hj; omega⟩
  | cons hd tl ih =>
    have hSortTl : vkceStarSorted segs hes tl := fun i j hi hj hij =>
      hSort (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    cases pos with
    | zero =>
      have hHdGt : 0 < vkceHeCmp segs hes hd keyH := hGtRight 0 (by simp) (Nat.zero_le _)
      refine ⟨?_, ?_⟩
      · unfold vkceInsertAngle; dsimp only
        have hEq1 : vkceHeCmp segs hes hd keyH =
            vkceCmpAngle (vkceHeDir segs (hes.getD hd default)).1 (vkceHeDir segs (hes.getD hd
              default)).2
              (vkceHeDir segs (hes.getD keyH default)).1 (vkceHeDir segs (hes.getD keyH default)).2
                := rfl
        rw [← hEq1]
        simp [show vkceHeCmp segs hes hd keyH ≠ 0 by omega,
          show ¬ vkceHeCmp segs hes hd keyH < 0 by omega]
      · simp only [List.take_zero, List.nil_append, List.drop_zero, List.cons_append]
        intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < (hd :: tl).length := by simpa using hj
            have hGt := hGtRight j' hj' (Nat.zero_le _)
            have hAnti := vkce_cmp_angle_antisymm
              (vkceHeDir segs (hes.getD keyH default)).1 (vkceHeDir segs (hes.getD keyH default)).2
              (vkceHeDir segs (hes.getD ((hd :: tl)[j']'hj') default)).1
              (vkceHeDir segs (hes.getD ((hd :: tl)[j']'hj') default)).2
            change vkceCmpAngle (vkceHeDir segs (hes.getD keyH default)).1
              (vkceHeDir segs (hes.getD keyH default)).2
              (vkceHeDir segs (hes.getD ((hd :: tl)[j']'hj') default)).1
              (vkceHeDir segs (hes.getD ((hd :: tl)[j']'hj') default)).2 < 0
            unfold vkceHeCmp at hGt; dsimp only at hGt; omega
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact hSort i' j' (by simpa using hi) (by simpa using hj) (by omega)
    | succ p' =>
      have hpLe : p' ≤ tl.length := by simpa using hPosLe
      have hHdLt : vkceHeCmp segs hes hd keyH < 0 := by
        cases p' with
        | zero => exact hStop (Nat.succ_pos 0)
        | succ p'' =>
          have h1 := hSort 0 (p'' + 1) (by simp) (by simp; omega) (Nat.succ_pos p'')
          have h2 := hStop (Nat.succ_pos (p'' + 1))
          exact vkce_cmpAngle_trans_lt h1 h2
      have ⟨hRec, hSortRec⟩ := ih hSortTl hpLe
        (fun j hj hge => hGtRight (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hge))
        (fun hp => by
          have hS := hStop (Nat.succ_pos p')
          have hEq : (hd :: tl)[p' + 1 - 1]'(by simp; omega) = tl[p' - 1]'(by omega) := by
            cases p' with | zero => omega | succ p'' => rfl
          rwa [hEq] at hS)
      refine ⟨?_, ?_⟩
      · unfold vkceInsertAngle; dsimp only
        have hEq1 : vkceHeCmp segs hes hd keyH =
            vkceCmpAngle (vkceHeDir segs (hes.getD hd default)).1 (vkceHeDir segs (hes.getD hd
              default)).2
              (vkceHeDir segs (hes.getD keyH default)).1 (vkceHeDir segs (hes.getD keyH default)).2
                := rfl
        rw [← hEq1]; simp [show vkceHeCmp segs hes hd keyH ≠ 0 by omega, hHdLt, hRec]
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < (tl.take p' ++ [keyH] ++ tl.drop p').length := by simpa using hj
            have hGetElem : (tl.take p' ++ [keyH] ++ tl.drop p')[j']'hj' =
                if h1 : j' < p' then tl[j']'(by omega)
                else if h2 : j' = p' then keyH
                else tl[j' - 1]'(by
                  have hL : (tl.take p' ++ [keyH] ++ tl.drop p').length = tl.length + 1 := by
                    simp only [List.length_append, List.length_take, List.length_cons,
                      List.length_nil, List.length_drop]; omega
                  rw [hL] at hj'; omega) := by
              simp only [List.append_assoc]
              by_cases h1 : j' < p'
              · rw [dite_eq_left h1, List.getElem_append_left (by simp; omega), List.getElem_take]
              · rw [dite_eq_right h1, List.getElem_append_right (by simp; omega)]
                by_cases h2 : j' = p'
                · subst h2; rw [dite_eq_left rfl]
                  have hZ : j' - (tl.take j').length = 0 := by simp; omega
                  simp only [List.singleton_append, hZ, List.getElem_cons_zero]
                · rw [dite_eq_right h2]
                  have hSub : j' - (tl.take p').length = (j' - 1 - p') + 1 := by simp; omega
                  have hIdx : p' + (j' - 1 - p') = j' - 1 := by omega
                  simp only [List.singleton_append, hSub, List.getElem_cons_succ, List.getElem_drop,
                    hIdx]
            change vkceHeCmp segs hes hd ((tl.take p' ++ [keyH] ++ tl.drop p')[j']'hj') < 0
            rw [hGetElem]
            split
            · exact hSort 0 (j' + 1) (by simp) (by simp; omega) (Nat.succ_pos j')
            · split
              · exact hHdLt
              · exact hSort 0 (j' - 1 + 1) (by simp) (by
                  simp only [List.length_append, List.length_take, List.length_cons,
                    List.length_nil, List.length_drop] at hj'
                  simp only [List.length_cons]; omega) (Nat.succ_pos _)
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact hSortRec i' j' (by simpa using hi) (by simpa using hj) (by omega)

private theorem vkce_insertAngle_r2l_zero {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {acc : List Nat} {keyH : Nat} {pos : Nat}
    (hSort : vkceStarSorted segs hes acc) (hPosLt : pos < acc.length)
    (hZero : vkceHeCmp segs hes (acc[pos]'hPosLt) keyH = 0) :
    vkceInsertAngle segs hes keyH acc = none := by
  induction acc generalizing pos with
  | nil => simp at hPosLt
  | cons hd tl ih =>
    have hSortTl : vkceStarSorted segs hes tl := fun i j hi hj hij =>
      hSort (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    cases pos with
    | zero =>
      unfold vkceInsertAngle; dsimp only
      have hEq1 : vkceHeCmp segs hes hd keyH =
          vkceCmpAngle (vkceHeDir segs (hes.getD hd default)).1 (vkceHeDir segs (hes.getD hd
            default)).2
            (vkceHeDir segs (hes.getD keyH default)).1 (vkceHeDir segs (hes.getD keyH default)).2 :=
              rfl
      rw [← hEq1]; simp at hZero; simp [hZero]
    | succ p' =>
      have hHdLe : vkceHeCmp segs hes hd keyH ≤ 0 :=
        vkce_cmpAngle_zero_lt (hSort 0 (p' + 1) (by simp) hPosLt (Nat.succ_pos p')) hZero
      have hRec := ih hSortTl (by simpa using hPosLt) hZero
      unfold vkceInsertAngle; dsimp only
      have hEq1 : vkceHeCmp segs hes hd keyH =
          vkceCmpAngle (vkceHeDir segs (hes.getD hd default)).1 (vkceHeDir segs (hes.getD hd
            default)).2
            (vkceHeDir segs (hes.getD keyH default)).1 (vkceHeDir segs (hes.getD keyH default)).2 :=
              rfl
      rw [← hEq1]
      by_cases hz : vkceHeCmp segs hes hd keyH = 0
      · simp [hz]
      · simp [hz, show vkceHeCmp segs hes hd keyH < 0 by omega, hRec]

/-! ## 3. Filter, FoldlM, & `vkceLinkStar` Pure Invariants -/

private theorem vkce_filter_range_succ (n : Nat) (p : Nat → Bool) :
    (List.range (n + 1)).filter p =
      (List.range n).filter p ++ if p n then [n] else [] := by
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

private theorem vkce_foldlM_take_succ {α β : Type} (f : β → α → Option β) (init : β)
    (xs : List α) {i : Nat} (hi : i < xs.length) (acc : β)
    (hPrev : (xs.take i).foldlM f init = some acc) :
    (xs.take (i + 1)).foldlM f init = f acc (xs[i]'hi) := by
  rw [List.take_succ_eq_append_getElem hi, List.foldlM_append, hPrev]
  change f acc (xs[i]'hi) >>= pure = f acc (xs[i]'hi)
  cases f acc (xs[i]'hi) <;> rfl

private theorem vkce_foldlM_none_of_prefix {α β : Type} (f : β → α → Option β) (init : β)
    (xs : List α) {i : Nat} (_hi : i ≤ xs.length)
    (hNone : (xs.take i).foldlM f init = none) :
    xs.foldlM f init = none := by
  have hSp : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
  rw [hSp, List.foldlM_append, hNone]; rfl

private def VkceHeBasicInv (segsLen nVerts : Nat) (hes : List VkceUvHeModel) : Prop :=
  ∀ h, (hh : h < hes.length) →
    hes[h].v0 < nVerts ∧ hes[h].v1 < nVerts ∧ hes[h].twin < hes.length ∧
    hes[h].segId < segsLen ∧ hes[h].dirSense ≤ 1

private theorem vkce_he_set_next_basic {sL nV : Nat} {hes : List VkceUvHeModel} {idx val : Nat}
    (hInv : VkceHeBasicInv sL nV hes) (hIdx : idx < hes.length) :
    VkceHeBasicInv sL nV (hes.set idx { hes[idx] with next := val }) := by
  intro h hh
  have hh' : h < hes.length := by simpa using hh
  by_cases heq : h = idx
  · subst heq; simp only [List.getElem_set_self, List.length_set]; exact hInv h hh'
  · simp only [List.getElem_set_ne (Ne.symm heq), List.length_set]; exact hInv h hh'

private theorem vkce_he_set_prev_basic {sL nV : Nat} {hes : List VkceUvHeModel} {idx val : Nat}
    (hInv : VkceHeBasicInv sL nV hes) (hIdx : idx < hes.length) :
    VkceHeBasicInv sL nV (hes.set idx { hes[idx] with prev := val }) := by
  intro h hh
  have hh' : h < hes.length := by simpa using hh
  by_cases heq : h = idx
  · subst heq; simp only [List.getElem_set_self, List.length_set]; exact hInv h hh'
  · simp only [List.getElem_set_ne (Ne.symm heq), List.length_set]; exact hInv h hh'

private theorem vkce_seg_frame {P : Mem 64 → Prop} {m mR : Mem 64} {pSegs : BitVec 64}
    {segs : List VkceUvSegModel} (hSep : (P ⋆ Eq mR) m) (hS : VkceUvSegRoArrayAt pSegs segs mR) :
    VkceUvSegRoArrayAt pSegs segs m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hSep
  intro k hk
  rcases hS k hk with ⟨r0, r1, r2, r3, r4, r5, l0, l1, l2, l3, l4, l5⟩
  exact ⟨r0, r1, r2, r3, r4, r5,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

private theorem vkce_heDir_bv {segs : List VkceUvSegModel} {he : VkceUvHeModel}
    (hSegLt : he.segId < segs.length)
    (hUv : vkceInUv (segs[he.segId]'hSegLt).u0 ∧ vkceInUv (segs[he.segId]'hSegLt).v0 ∧
           vkceInUv (segs[he.segId]'hSegLt).u1 ∧ vkceInUv (segs[he.segId]'hSegLt).v1) :
    let s := segs[he.segId]'hSegLt
    let du0 := BitVec.ofInt 64 s.u1 - BitVec.ofInt 64 s.u0
    let dv0 := BitVec.ofInt 64 s.v1 - BitVec.ofInt 64 s.v0
    let du := if he.dirSense = 0 then du0 else 0#64 - du0
    let dv := if he.dirSense = 0 then dv0 else 0#64 - dv0
    du.toInt = (vkceHeDir segs he).1 ∧ dv.toInt = (vkceHeDir segs he).2 := by
  dsimp only; unfold vkceInUv vkceUvBound at hUv; unfold vkceHeDir
  have hGetD : segs.getD he.segId default = segs[he.segId]'hSegLt := by
    simp [List.getD_eq_getElem?_getD, hSegLt]
  rw [hGetD]
  have hdu0 : BitVec.ofInt 64 (segs[he.segId]'hSegLt).u1 -
    BitVec.ofInt 64 (segs[he.segId]'hSegLt).u0 =
      BitVec.ofInt 64 ((segs[he.segId]'hSegLt).u1 - (segs[he.segId]'hSegLt).u0) :=
        vkce_bv64_ofInt_sub ..
  have hdv0 : BitVec.ofInt 64 (segs[he.segId]'hSegLt).v1 -
    BitVec.ofInt 64 (segs[he.segId]'hSegLt).v0 =
      BitVec.ofInt 64 ((segs[he.segId]'hSegLt).v1 - (segs[he.segId]'hSegLt).v0) :=
        vkce_bv64_ofInt_sub ..
  rw [hdu0, hdv0]
  by_cases h0 : he.dirSense = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩, vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩⟩
  · simp only [h0, ↓reduceIte]
    have hNeg : ∀ z : Int, (0#64 : BitVec 64) - BitVec.ofInt 64 z = BitVec.ofInt 64 (-z) := fun z =>
      by
      change BitVec.ofInt 64 0 - BitVec.ofInt 64 z = _; rw [vkce_bv64_ofInt_sub, Int.zero_sub]
    rw [hNeg, hNeg]
    have hEq1 : -((segs[he.segId]'hSegLt).u1 - (segs[he.segId]'hSegLt).u0) =
        (segs[he.segId]'hSegLt).u0 - (segs[he.segId]'hSegLt).u1 := by omega
    have hEq2 : -((segs[he.segId]'hSegLt).v1 - (segs[he.segId]'hSegLt).v0) =
        (segs[he.segId]'hSegLt).v0 - (segs[he.segId]'hSegLt).v1 := by omega
    rw [hEq1, hEq2]
    exact ⟨vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩, vkce_bv64_ofInt_toInt ⟨by omega, by omega⟩⟩

private theorem vkce_list_set_take_eq {α : Type} (ord acc : List α) {pos i : Nat} (key : α)
    (hLen : i < ord.length) (hAccLen : acc.length = i) (hPosLe : pos ≤ i)
    (hL : ∀ idx, (hi : idx < pos) → ord[idx]'(by omega) = acc[idx]'(by omega))
    (hR : ∀ idx, (hi1 : pos < idx) → (hi2 : idx ≤ i) →
      ord[idx]'(by omega) = acc[idx - 1]'(by omega)) :
    (ord.set pos key).take (i + 1) = acc.take pos ++ [key] ++ acc.drop pos := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    rw [List.getElem_take]
    have hRhs : (acc.take pos ++ [key] ++ acc.drop pos)[idx]'h2 =
        if hlt : idx < pos then acc[idx]'(by omega)
        else if heq : idx = pos then key
        else acc[idx - 1]'(by
          have hL : (acc.take pos ++ [key] ++ acc.drop pos).length = acc.length + 1 := by
            simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
              List.length_drop]; omega
          rw [hL] at h2; omega) := by
      simp only [List.append_assoc]
      by_cases hlt : idx < pos
      · rw [dite_eq_left hlt, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega)]
        by_cases heq : idx = pos
        · subst heq; rw [dite_eq_left rfl]
          have hZ : idx - (acc.take idx).length = 0 := by simp; omega
          simp only [List.singleton_append, hZ, List.getElem_cons_zero]
        · rw [dite_eq_right heq]
          have hSub : idx - (acc.take pos).length = (idx - 1 - pos) + 1 := by simp; omega
          have hEqIdx : pos + (idx - 1 - pos) = idx - 1 := by omega
          simp only [List.singleton_append, hSub, List.getElem_cons_succ, List.getElem_drop, hEqIdx]
    rw [hRhs]
    by_cases hlt : idx < pos
    · rw [dite_eq_left hlt, List.getElem_set_ne (by omega)]; exact hL idx hlt
    · rw [dite_eq_right hlt]
      by_cases heq : idx = pos
      · subst heq; rw [dite_eq_left rfl, List.getElem_set_self]
      · rw [dite_eq_right heq, List.getElem_set_ne (by omega)]
        exact hR idx (by omega) (by simp only [List.length_take, List.length_set] at h1; omega)

/-! ## 4. Helpers & Function `10`: `brep_vkce_arrange_link_verts` WP Proof -/

private theorem vkce_arrlink_load_scr {pHes oPtr pScr vPtr visPtr : BitVec 64}
    {vCap nVerts nHes nLoops pad : Nat} {mR mx : Mem 64}
    {hes : List VkceUvHeModel} {ord : List Nat}
    (hm : (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ord ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) mx) :
    loadVal mx i64 (pScr + 16#64) = some oPtr ∧
    loadVal mx i64 (pScr + 32#64) = some (BitVec.ofNat 64 nVerts) := by
  have hHdr : (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆
      (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ord ⋆ Eq mR)) mx := by fperm hm
  obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, _, _, hc⟩, hF⟩ := sep_iff.mp hHdr
  have hAll : ((cell64 pScr vPtr ⋆ cell64 (pScr + 8#64) (BitVec.ofNat 64 vCap) ⋆
    cell64 (pScr + 16#64) oPtr ⋆ cell64 (pScr + 24#64) visPtr ⋆
    cell64 (pScr + 32#64) (BitVec.ofNat 64 nVerts) ⋆
    cell64 (pScr + 40#64) (BitVec.ofNat 64 nHes) ⋆
    cell64 (pScr + 48#64) (BitVec.ofNat 64 nLoops) ⋆
    cell64 (pScr + 56#64) (BitVec.ofNat 64 pad)) ⋆ _) mx :=
    sep_iff.mpr ⟨m1, m2, hu1, hdj1, hc, hF⟩
  exact ⟨loadVal_cell64 (fperm% hAll : (cell64 (pScr + 16#64) _ ⋆ _) mx),
         loadVal_cell64 (fperm% hAll : (cell64 (pScr + 32#64) _ ⋆ _) mx)⟩

private theorem vkce_arrlink_pack_out {pHes oPtr pScr vPtr visPtr : BitVec 64}
    {vCap nVerts nHes nLoops pad : Nat} {R : Mem 64 → Prop} {mR mx : Mem 64}
    {hes : List VkceUvHeModel} {ord : List Nat}
    (hRmR : R mR) (hOL : ord.length = nHes)
    (hm : (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ord ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) mx) :
    (VkceUvHeArrayAt pHes hes ⋆ VkceWord64Slots oPtr nHes ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ R) mx := by
  have h1 : (VkceWord64ArrayAt oPtr ord ⋆ (Eq mR ⋆
      (VkceUvHeArrayAt pHes hes ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad))) mx := by
    fperm hm
  obtain ⟨m1, m2, hu1, hdj1, hO, h2⟩ := sep_iff.mp h1
  obtain ⟨m3, m4, hu2, hdj2, rfl, hRest⟩ := sep_iff.mp h2
  have hOS := vkce_word64Array_to_slots hO; rw [hOL] at hOS
  have hFin : (VkceWord64Slots oPtr nHes ⋆ (R ⋆
      (VkceUvHeArrayAt pHes hes ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad))) mx :=
    sep_iff.mpr ⟨m1, m2, hu1, hdj1, hOS, sep_iff.mpr ⟨mR, m4, hu2, hdj2, hRmR, hRest⟩⟩
  fperm hFin

private theorem vkce_arrlink_pack_fail {pHes oPtr pScr vPtr visPtr : BitVec 64}
    {vCap nVerts nHes nLoops pad : Nat} {R : Mem 64 → Prop} {mR mx : Mem 64}
    {hes : List VkceUvHeModel} {ord : List Nat}
    (hRmR : R mR) (hHL : hes.length = nHes) (hOL : ord.length = nHes)
    (hm : (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ord ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) mx) :
    (VkceUvHeSlots pHes nHes ⋆ VkceWord64Slots oPtr nHes ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ R) mx := by
  have h1 : (VkceUvHeArrayAt pHes hes ⋆ (VkceWord64Slots oPtr nHes ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ R)) mx := by
    have := vkce_arrlink_pack_out hRmR hOL hm; fperm this
  obtain ⟨m1, m2, hu1, hdj1, hH, hRest⟩ := sep_iff.mp h1
  have hHS := vkce_heArray_to_slots hH; rw [hHL] at hHS
  have hFin : (VkceUvHeSlots pHes nHes ⋆ (VkceWord64Slots oPtr nHes ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ R)) mx :=
    sep_iff.mpr ⟨m1, m2, hu1, hdj1, hHS, hRest⟩
  fperm hFin

/-- Helper 10a: Loop C (DCEL `next`/`prev` linking around sorted star `accB`). -/
private theorem vkce_arrlink_dcel_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pHes oPtr pScr vPtr visPtr degBv : BitVec 64}
    {vCap nVerts nHes nLoops pad : Nat} {mR m0 : Mem 64}
    {segs : List VkceUvSegModel} {hes : List VkceUvHeModel} {ordB accB : List Nat}
    {cont : Expr Val Cont [i64]}
    (hnHesLt : nHes ≤ 1024)
    (hHL : hes.length = nHes) (hOBLen : ordB.length = nHes)
    (hAccLe : accB.length ≤ nHes) (hAccDeg : accB.length = degBv.toNat)
    (hBas : VkceHeBasicInv segs.length nVerts hes)
    (hPreB : ∀ idx, (hi : idx < accB.length) → ordB.getD idx 0 = accB[idx]'hi ∧
      accB[idx]'hi < hes.length)
    (hMem0 : (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ordB ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) m0)
    (hCont : ∀ mEnd,
      (vkceLinkStar hes accB).length = nHes →
      VkceHeBasicInv segs.length nVerts (vkceLinkStar hes accB) →
      (VkceUvHeArrayAt pHes (vkceLinkStar hes accB) ⋆ VkceWord64ArrayAt oPtr ordB ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) mEnd →
      wp Γ Q X cont mEnd) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jc => Blocks.cons
          (fun k =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                        args := (Arg.var k.1, Arg.var degBv, ()) } fun cmp =>
            Expr.jnz (Arg.var cmp.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k.1,
                Arg.imm 8, ()) } fun off0 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var oPtr,
                 Arg.var off0.1, ()) } fun ptr0 =>
               Expr.load i64 (Arg.var ptr0.1) fun eCur =>
               Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var degBv,
                 Arg.imm 1, ()) } fun degm1 =>
               Expr.group (sig := [[i64]])
                 (fun _ => Blocks.cons
                   (fun prevIdx =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                       (Arg.var prevIdx.1, Arg.imm 8, ()) } fun off1 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var oPtr,
                       Arg.var off1.1, ()) } fun ptr1 =>
                     Expr.load i64 (Arg.var ptr1.1) fun eCw =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var eCur,
                       Arg.imm 64, ()) } fun off2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes,
                       Arg.var off2.1, ()) } fun ptr2 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ptr2.1,
                       Arg.imm 16, ()) } fun ptrTwin =>
                     Expr.load i64 (Arg.var ptrTwin.1) fun inH =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var inH,
                       Arg.imm 64, ()) } fun off3 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes,
                       Arg.var off3.1, ()) } fun ptr3 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ptr3.1,
                       Arg.imm 24, ()) } fun ptrNext =>
                     Expr.store (t := i64) (Arg.var eCw) (Arg.var ptrNext.1) <|
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var eCw,
                       Arg.imm 64, ()) } fun off4 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pHes,
                       Arg.var off4.1, ()) } fun ptr4 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ptr4.1,
                       Arg.imm 32, ()) } fun ptrPrev =>
                     Expr.store (t := i64) (Arg.var inH) (Arg.var ptrPrev.1) <|
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var k.1,
                       Arg.imm 1, ()) } fun k1 =>
                     Expr.jump Jc.1 (Arg.var k1.1, ()))
                   Blocks.nil)
                 (fun Jp =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                     (Arg.var k.1, Arg.imm 0, ()) } fun cgt =>
                   Expr.jnz (Arg.var cgt.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var k.1,
                       Arg.imm 1, ()) } fun km1 =>
                      Expr.jump Jp.1 (Arg.var km1.1, ()))
                     (Expr.jump Jp.1 (Arg.var degm1.1, ()))))
              cont)
          Blocks.nil)
        (fun Jc => Expr.jump Jc.1 (Arg.imm 0, ()))) m0 := by
  have hMem0H : VkceArrHold _ := ⟨hMem0⟩; clear hMem0
  apply vkce_wp_while_nat (ts := [i64])
    (I := fun (kBv, ()) mC =>
      kBv.toNat ≤ accB.length ∧
      ∃ hesC : List VkceUvHeModel,
        hesC.length = nHes ∧
        VkceHeBasicInv segs.length nVerts hesC ∧
        vkceLinkStar.go accB accB.length (accB.length - kBv.toNat) kBv.toNat hesC =
          vkceLinkStar hes accB ∧
        (VkceUvHeArrayAt pHes hesC ⋆ VkceWord64ArrayAt oPtr ordB ⋆
          VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) mC)
    (V := fun (kBv, ()) _ => accB.length - kBv.toNat)
  · refine ⟨by simp [Arg.val], hes, hHL, hBas, by simp [Arg.val, vkceLinkStar], hMem0H.val⟩
  · rintro _Jc ⟨kBv, ⟨⟩⟩ mC ⟨hkLe, hesC, hHCLen, hBasC, hGoC, hMemC⟩ ihC
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : kBv.toNat < accB.length := by omega
          have hFuelC : accB.length - kBv.toNat = (accB.length - (kBv.toNat + 1)) + 1 := by omega
          rw [hFuelC] at hGoC; unfold vkceLinkStar.go at hGoC
          have hLoadCur := vkce_word64Array_load (fperm% hMemC : (VkceWord64ArrayAt oPtr ordB ⋆
            _) mC) (k := kBv.toNat) (by omega)
          rw [← vkce_bv64_mul_off oPtr kBv 8] at hLoadCur
          have hCurEq : ordB[kBv.toNat]'(by omega) = accB[kBv.toNat]'hkLt := by
            have hP := (hPreB kBv.toNat hkLt).1
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
              Option.getD_some] at hP
          rw [hCurEq] at hLoadCur
          let eCur := accB[kBv.toNat]'hkLt
          have hCurLt : eCur < hesC.length := by have := (hPreB kBv.toNat hkLt).2; omega
          have hMemCH : VkceArrHold _ := ⟨hMemC⟩; clear hMemC
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadCur.2
            fsteps_nogrp; ftactic =>
              let prevIdx : Nat := if kBv.toNat = 0 then accB.length - 1 else kBv.toNat - 1
              have hPrevLt : prevIdx < accB.length := by dsimp only [prevIdx]; split <;> omega
              apply wp_join_group (ts := [i64])
                (P := fun (pBv, ()) mP => mC = mP ∧ pBv = BitVec.ofNat 64 prevIdx)
              · rintro _ ⟨pBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                have hLoadCw :=
                  vkce_word64Array_load (fperm% hMemCH.val : (VkceWord64ArrayAt oPtr ordB ⋆
                    _) mC) (k := prevIdx) (by omega)
                have hCwOff : oPtr + BitVec.ofNat 64 prevIdx * 8#64 = oPtr +
                  BitVec.ofNat 64 (8 * prevIdx) := by
                  rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
                rw [← hCwOff] at hLoadCw
                have hCwEq : ordB[prevIdx]'(by omega) = accB[prevIdx]'hPrevLt := by
                  have hP := (hPreB prevIdx hPrevLt).1
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at hP
                rw [hCwEq] at hLoadCw
                let eCw := accB[prevIdx]'hPrevLt
                have hCwLt : eCw < hesC.length := by have := (hPreB prevIdx hPrevLt).2; omega
                have hLoadCurHe :=
                  vkce_heArray_load (fperm% hMemCH.val : (VkceUvHeArrayAt pHes hesC ⋆ _) mC) hCurLt
                dsimp only at hLoadCurHe
                have hCurOff : pHes + BitVec.ofNat 64 eCur * 64#64 = pHes +
                  BitVec.ofNat 64 (64 * eCur) := by
                  rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
                rw [← hCurOff] at hLoadCurHe
                let inH := (hesC[eCur]'hCurLt).twin
                have hInLt : inH < hesC.length := (hBasC eCur hCurLt).2.2.1
                obtain ⟨hStNext, hMemC1⟩ :=
                  vkce_heArray_store_next (fperm% hMemCH.val : (VkceUvHeArrayAt pHes hesC ⋆
                    _) mC) hInLt (v := eCw) (by omega)
                have hInOff : pHes + BitVec.ofNat 64 inH * 64#64 = pHes +
                  BitVec.ofNat 64 (64 * inH) := by
                  rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
                rw [← hInOff] at hStNext hMemC1
                let hesC1 := hesC.set inH { hesC[inH]'hInLt with next := eCw }
                have hCwLt1 : eCw < hesC1.length := by simp [hesC1, hCwLt]
                obtain ⟨hStPrev, hMemC2⟩ := vkce_heArray_store_prev hMemC1 hCwLt1 (v :=
                  inH) (by omega)
                have hCwHeOff : pHes + BitVec.ofNat 64 eCw * 64#64 = pHes +
                  BitVec.ofNat 64 (64 * eCw) := by
                  rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
                rw [← hCwHeOff] at hStPrev hMemC2
                have hMemC2' : (VkceUvHeArrayAt pHes (hesC1.set eCw { hesC1[eCw]'hCwLt1 with prev :=
                  inH }) ⋆ VkceWord64ArrayAt oPtr ordB ⋆
                  VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR)
                  (storeMem (storeMem mC i64 (pHes + BitVec.ofNat 64 inH * 64#64 +
                    24#64) (BitVec.ofNat 64 eCw))
                    i64 (pHes + BitVec.ofNat 64 eCw * 64#64 + 32#64) (BitVec.ofNat 64 inH)) := by
                      fperm hMemC2
                have hMC2H : VkceArrHold _ := ⟨hMemC2'⟩; clear hMemC1 hMemC2 hMemC2'
                sym =>
                  fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadCw.2
                  fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadCurHe.2.2.2.2.2.2.2.2.2.2.1
                  fsteps_nogrp; ftactic => apply vkce_wp_store64 hStNext
                  fsteps_nogrp; ftactic => apply vkce_wp_store64 hStPrev
                  fsteps_nogrp; ftactic =>
                    have hk1 : (kBv + (1 : BitVec 64)).toNat = kBv.toNat + 1 :=
                      vkce_bv64_add1_toNat (x := kBv) (by omega)
                    have hBasC2 : VkceHeBasicInv segs.length nVerts (hesC1.set eCw {
                      hesC1[eCw]'hCwLt1 with prev := inH }) :=
                      vkce_he_set_prev_basic (vkce_he_set_next_basic hBasC hInLt) hCwLt1
                    refine ⟨⟨by rw [hk1]; omega, _, by simp [hesC1, hHCLen], hBasC2, ?_, hMC2H.val⟩,
                      by rw [hk1]; omega⟩
                    rw [hk1]
                    have g1 : accB.getD kBv.toNat 0 = eCur := by simp [List.getD_eq_getElem?_getD,
                      hkLt, eCur]
                    have g2 : accB.getD (if kBv.toNat = 0 then accB.length - 1 else kBv.toNat -
                      1) 0 = eCw := by
                      change accB.getD prevIdx 0 = eCw
                      simp [List.getD_eq_getElem?_getD, hPrevLt, eCw]
                    have g3 : hesC.getD eCur default = hesC[eCur]'hCurLt := by
                      simp [List.getD_eq_getElem?_getD, hCurLt]
                    have g4 : hesC.getD inH default = hesC[inH]'hInLt := by
                      simp [List.getD_eq_getElem?_getD, hInLt]
                    have g5 : hesC1.getD eCw default = hesC1[eCw]'hCwLt1 := by
                      simp [List.getD_eq_getElem?_getD, hCwLt1]
                    dsimp only at hGoC
                    rw [g1, g2, g3, g4] at hGoC
                    change vkceLinkStar.go accB accB.length (accB.length - (kBv.toNat +
                      1)) (kBv.toNat + 1)
                      (hesC1.set eCw { hesC1.getD eCw default with prev :=
                        inH }) = vkceLinkStar hes accB at hGoC
                    rw [g5] at hGoC; exact hGoC
              · intro _ _; sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hPos : 0 < kBv.toNat := by
                        rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc; exact hc
                      refine ⟨rfl, ?_⟩
                      dsimp only [prevIdx]; rw [ite_eq_right (by omega : kBv.toNat ≠ 0)]
                      apply BitVec.eq_of_toNat_eq
                      have := kBv.isLt
                      rw [BitVec.toNat_sub, vkce_bv64_ofNat_toNat (by omega),
                        show (1 : BitVec 64).toNat = 1 from rfl]; omega
                  · ftactic =>
                      have h0 : kBv.toNat = 0 := by
                        rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc; omega
                      refine ⟨rfl, ?_⟩
                      dsimp only [prevIdx]; rw [ite_eq_left h0]
                      apply BitVec.eq_of_toNat_eq
                      have := degBv.isLt
                      rw [BitVec.toNat_sub, vkce_bv64_ofNat_toNat (by omega),
                        show (1 : BitVec 64).toNat = 1 from rfl]; omega
      · ftactic =>
          have hkEq : kBv.toNat = accB.length := by omega
          rw [hkEq, Nat.sub_self] at hGoC; unfold vkceLinkStar.go at hGoC
          rw [hGoC] at hHCLen hBasC hMemC
          exact hCont mC hHCLen hBasC hMemC

/-- Loop A helper: collect all outgoing half-edges `h < nHes` with `hes[h].v0 == v` into `ord`. -/
private theorem vkce_arrlink_collect_star_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pHes oPtr pScr vPtr visPtr nHes vBv : BitVec 64}
    {vCap nVerts nLoops pad : Nat} {hes : List VkceUvHeModel} {ord : List Nat}
    {mR ml : Mem 64} {cont : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hnHesLt : nHes.toNat ≤ 1024) (hHL : hes.length = nHes.toNat) (hOL : ord.length = nHes.toNat)
    (hMemV : (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ord ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆ Eq mR) ml)
    (hCont : ∀ (p : Tup Val [i64, i64]) (ordA : List Nat) (mA : Mem 64),
      let outHes := (List.range nHes.toNat).filter (fun h => (hes.getD h default).v0 == vBv.toNat)
      p.1.toNat = outHes.length → ordA.length = nHes.toNat →
      (∀ idx, (hi : idx < outHes.length) → ordA.getD idx 0 = outHes[idx]'hi) →
      (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ordA ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆ Eq mR) mA →
      wp Γ Q X (cont p) mA) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Ja => Blocks.cons
          (fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                        args := (Arg.var p.2.1, Arg.var nHes, ()) } fun ch =>
            Expr.jnz (Arg.var ch.1)
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons
                  (fun d' =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p.2.1, Arg.imm 1, ()) } fun h1 =>
                    Expr.jump Ja.1 (Arg.var d'.1, Arg.var h1.1, ()))
                  Blocks.nil)
                (fun Jif =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.2.1, Arg.imm 64, ()) } fun oh =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pHes, Arg.var oh.1, ()) } fun ah =>
                  Expr.load i64 (Arg.var ah.1) fun hv0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                              args := (Arg.var hv0, Arg.var vBv, ()) } fun cv =>
                  Expr.jnz (Arg.var cv.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p.1, Arg.imm 8, ()) } fun oo =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var oPtr, Arg.var oo.1, ()) } fun ao =>
                     Expr.store (t := i64) (Arg.var p.2.1) (Arg.var ao.1) <|
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p.1, Arg.imm 1, ()) } fun d1 =>
                     Expr.jump Jif.1 (Arg.var d1.1, ()))
                    (Expr.jump Jif.1 (Arg.var p.1, ()))))
              (cont p))
          Blocks.nil)
        (fun Ja => Expr.jump Ja.1 (Arg.imm 0, Arg.imm 0, ()))) ml := by
  have hMemVH : VkceArrHold _ := ⟨hMemV⟩; clear hMemV
  have hContH : VkceArrHold _ := ⟨hCont⟩; clear hCont
  apply vkce_wp_while_nat (ts := [i64, i64])
    (I := fun (degBv, hBv, ()) mA =>
      hBv.toNat ≤ nHes.toNat ∧
      let pfx := (List.range hBv.toNat).filter (fun h => (hes.getD h default).v0 == vBv.toNat)
      degBv.toNat = pfx.length ∧
      ∃ ordA : List Nat, ordA.length = nHes.toNat ∧
        (∀ idx, (hi : idx < pfx.length) → ordA.getD idx 0 = pfx[idx]'hi) ∧
        (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ordA ⋆
          VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆
          Eq mR) mA)
    (V := fun (_, hBv, ()) _ => nHes.toNat - hBv.toNat)
  · refine ⟨by simp [Arg.val], by simp [Arg.val], ord, hOL,
      fun _ hi => by simp [Arg.val] at hi, hMemVH.val⟩
  · rintro _Ja ⟨degBv, hBv, ⟨⟩⟩ mA ⟨hhLe, hDegEq, ordA, hOALen, hPfxEq, hMemA⟩ ihA
    have hPfxLe : ((List.range hBv.toNat).filter
        (fun h => (hes.getD h default).v0 == vBv.toNat)).length ≤ hBv.toNat := by
      have := List.length_filter_le
        (fun h => (hes.getD h default).v0 == vBv.toNat) (List.range hBv.toNat)
      simpa using this
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hhLt : hBv.toNat < nHes.toNat := hc
          have hLoadH := vkce_heArray_load
            (fperm% hMemA : (VkceUvHeArrayAt pHes hes ⋆ _) mA) (by omega : hBv.toNat < hes.length)
          dsimp only at hLoadH
          rw [← vkce_bv64_mul_off pHes hBv 64] at hLoadH
          have hMemAH : VkceArrHold _ := ⟨hMemA⟩; clear hMemA
          let pfx' :=
            (List.range (hBv.toNat + 1)).filter (fun h => (hes.getD h default).v0 == vBv.toNat)
          have hPfx'Le : pfx'.length ≤ hBv.toNat + 1 := by
            have := List.length_filter_le
              (fun h => (hes.getD h default).v0 == vBv.toNat) (List.range (hBv.toNat + 1))
            simpa [pfx'] using this
          apply wp_join_group (ts := [i64])
            (P := fun (dB, ()) mA' =>
              dB.toNat = pfx'.length ∧
              ∃ ordA' : List Nat, ordA'.length = nHes.toNat ∧
                (∀ idx, (hi : idx < pfx'.length) → ordA'.getD idx 0 = pfx'[idx]'hi) ∧
                (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ordA' ⋆
                  VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆
                  Eq mR) mA')
          · rintro _ ⟨dB, ⟨⟩⟩ mA' ⟨hD', ordA', hOL', hP', hM'⟩
            sym =>
              fsteps_nogrp; ftactic =>
                have hh1 : (hBv + (1 : BitVec 64)).toNat = hBv.toNat + 1 :=
                  vkce_bv64_add1_toNat (x := hBv) (by omega)
                refine ⟨⟨by rw [hh1]; omega, by rw [hh1]; exact hD', ordA', hOL',
                  by rw [hh1]; exact hP', hM'⟩, by rw [hh1]; omega⟩
          · intro _ _; sym =>
              fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadH.2.2.2.2.2.2.2.2.1
              fsteps_nogrp
              · ftactic =>
                  have hEqV : (hes[hBv.toNat]'(by omega)).v0 = vBv.toNat := by
                    have := congrArg BitVec.toNat hc
                    rw [vkce_bv64_ofNat_toNat hLoadH.1] at this; exact this
                  have hMemOrd : (VkceWord64ArrayAt oPtr ordA ⋆ (VkceUvHeArrayAt pHes hes ⋆
                      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
                        nVerts nHes.toNat nLoops pad ⋆ Eq mR)) mA := by
                    have := hMemAH.val; fperm this
                  obtain ⟨hSt, hMemA1⟩ := vkce_word64Array_store hMemOrd
                    (k := degBv.toNat) (v := hBv.toNat) (by omega) (by omega)
                  rw [← vkce_bv64_mul_off oPtr degBv 8] at hSt hMemA1
                  have hBvEq : BitVec.ofNat 64 hBv.toNat = hBv := BitVec.eq_of_toNat_eq (by simp)
                  rw [hBvEq] at hMemA1
                  have hMemA1' : (VkceUvHeArrayAt pHes hes ⋆
                      VkceWord64ArrayAt oPtr (ordA.set degBv.toNat hBv.toNat) ⋆
                      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
                        nVerts nHes.toNat nLoops pad ⋆ Eq mR)
                      (storeMem mA i64 (oPtr + degBv * 8#64) hBv) := by
                    fperm hMemA1
                  have hM1H : VkceArrHold _ := ⟨hMemA1'⟩; clear hMemOrd hMemA1 hMemA1'
                  sym =>
                    fsteps_nogrp; ftactic => apply vkce_wp_store64 hSt
                    fsteps_nogrp; ftactic =>
                      have hPfxStep : pfx' = (List.range hBv.toNat).filter
                          (fun h => (hes.getD h default).v0 == vBv.toNat) ++ [hBv.toNat] := by
                        dsimp only [pfx']; rw [vkce_filter_range_succ]
                        have hGd : hes.getD hBv.toNat default = hes[hBv.toNat]'(by omega) := by
                          simp [List.getD_eq_getElem?_getD, show hBv.toNat < hes.length by omega]
                        rw [hGd, hEqV]; simp
                      have hd1 : (degBv + (1 : BitVec 64)).toNat = degBv.toNat + 1 :=
                        vkce_bv64_add1_toNat (x := degBv) (by omega)
                      refine ⟨by rw [hd1, hPfxStep]; simp [hDegEq],
                        ordA.set degBv.toNat hBv.toNat, by simp [hOALen], ?_, hM1H.val⟩
                      intro idx hidx
                      have hidx' : idx < ((List.range hBv.toNat).filter
                          (fun h => (hes.getD h default).v0 == vBv.toNat) ++
                          [hBv.toNat]).length := by rwa [← hPfxStep]
                      have hEqGet : pfx'[idx]'hidx = ((List.range hBv.toNat).filter
                          (fun h => (hes.getD h default).v0 == vBv.toNat) ++
                          [hBv.toNat])[idx]'hidx' := by simp only [hPfxStep]
                      rw [hEqGet, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simp [hOALen]; omega), Option.getD_some]
                      by_cases hlt : idx < degBv.toNat
                      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
                        have hP := hPfxEq idx (by omega)
                        rwa [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by omega), Option.getD_some] at hP
                      · have heq : idx = degBv.toNat := by
                          simp only [List.length_append, List.length_cons, List.length_nil] at hidx'
                          omega
                        subst heq
                        rw [List.getElem_set_self, List.getElem_append_right (by omega)]
                        simp [hDegEq]
              · ftactic =>
                  have hNeV : (hes[hBv.toNat]'(by omega)).v0 ≠ vBv.toNat := fun h =>
                    hc (by rw [h]; exact BitVec.eq_of_toNat_eq (by simp))
                  have hPfxStep : pfx' = (List.range hBv.toNat).filter
                      (fun h => (hes.getD h default).v0 == vBv.toNat) := by
                    dsimp only [pfx']; rw [vkce_filter_range_succ]
                    have hGd : hes.getD hBv.toNat default = hes[hBv.toNat]'(by omega) := by
                      simp [List.getD_eq_getElem?_getD, show hBv.toNat < hes.length by omega]
                    rw [hGd]; simp [hNeV]
                  refine ⟨by rw [hPfxStep]; exact hDegEq, ordA, hOALen, ?_, hMemAH.val⟩
                  intro idx hidx
                  have hidx' : idx < ((List.range hBv.toNat).filter
                      (fun h => (hes.getD h default).v0 == vBv.toNat)).length := by
                    rwa [← hPfxStep]
                  have hEqGet : pfx'[idx]'hidx = ((List.range hBv.toNat).filter
                      (fun h => (hes.getD h default).v0 == vBv.toNat))[idx]'hidx' := by
                    simp only [hPfxStep]
                  rw [hEqGet]; exact hPfxEq idx hidx'
      · ftactic =>
          have hhEq : hBv.toNat = nHes.toNat := by omega
          exact hContH.val (degBv, hBv, ()) ordA mA (by simpa [hhEq] using hDegEq) hOALen
            (by simpa [hhEq] using hPfxEq) hMemA

private theorem vkce_arrlink_insert_post {segs : List VkceUvSegModel}
    {hes : List VkceUvHeModel} {outHes accB ordE : List Nat}
    {i posEnd keyH nHes : Nat}
    (hiLt : i < outHes.length) (hOutLe : outHes.length ≤ nHes)
    (hAccEqI : accB.length = i) (hOELen : ordE.length = nHes)
    (hPosLe : posEnd ≤ i) (hiLtN : i < nHes) (hKeyEq : keyH = outHes[i]'hiLt)
    (hKeyLt : keyH < hes.length)
    (hFoldB : (outHes.take i).foldlM (fun acc h => vkceInsertAngle segs hes h acc) [] = some accB)
    (hSortB : vkceStarSorted segs hes accB)
    (hPreB : ∀ idx, (hi : idx < accB.length) → ordE.length = nHes → accB[idx]'hi < hes.length)
    (hEL : ∀ idx, idx < posEnd → ordE.getD idx 0 = accB.getD idx 0)
    (hER : ∀ idx, posEnd < idx → idx ≤ i → ordE.getD idx 0 = accB.getD (idx - 1) 0)
    (hESuf : ∀ idx, i < idx → (h2 : idx < outHes.length) → ordE.getD idx 0 = outHes[idx]'h2)
    (hEGt : ∀ j, (hj : j < accB.length) → posEnd ≤ j → 0 < vkceHeCmp segs hes (accB[j]'hj) keyH)
    (hEStop : ∀ _ : 0 < posEnd, vkceHeCmp segs hes (accB.getD (posEnd - 1) 0) keyH < 0) :
    let accNew := accB.take posEnd ++ [keyH] ++ accB.drop posEnd
    (ordE.set posEnd keyH).length = nHes ∧ accNew.length = min (i + 1) outHes.length ∧
    (outHes.take (i + 1)).foldlM (fun acc h => vkceInsertAngle segs hes h acc) [] = some accNew ∧
    vkceStarSorted segs hes accNew ∧
    (∀ idx, (hi : idx < accNew.length) →
      (ordE.set posEnd keyH).getD idx 0 = accNew[idx]'hi ∧ accNew[idx]'hi < hes.length) ∧
    (∀ idx, i + 1 ≤ idx → (hi2 : idx < outHes.length) →
      (ordE.set posEnd keyH).getD idx 0 = outHes[idx]'hi2) := by
  intro accNew
  have hEStop' : ∀ _ : 0 < posEnd, vkceHeCmp segs hes (accB[posEnd - 1]'(by omega)) keyH < 0 :=
    fun hP => by
      have h := hEStop hP
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  have ⟨hInsEq, hSortNew⟩ := vkce_insertAngle_r2l_stop hSortB (by omega) hEGt hEStop'
  have hTakeNew := vkce_list_set_take_eq ordE accB keyH (by omega) hAccEqI hPosLe
    (fun idx h1 => by
      have h := hEL idx h1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h)
    (fun idx h1 h2 => by
      have h := hER idx h1 h2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h)
  have hLenNew : accNew.length = i + 1 := by dsimp only [accNew]; simp; omega
  refine ⟨by simp [hOELen], by omega,
    by rw [vkce_foldlM_take_succ _ _ _ hiLt accB hFoldB, ← hKeyEq]; exact hInsEq,
    hSortNew, ?_, ?_⟩
  · intro idx hidx
    have hEqIdx : (ordE.set posEnd keyH).getD idx 0 = accNew[idx]'hidx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOELen]; omega),
        Option.getD_some]
      have hT := congrArg (fun l => l[idx]?) hTakeNew
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp [hOELen]; omega),
        List.getElem?_eq_getElem hidx] at hT
      exact Option.some.inj hT
    refine ⟨hEqIdx, ?_⟩
    have hMemNew : accNew[idx]'hidx ∈ accNew := List.getElem_mem hidx
    dsimp only [accNew] at hMemNew
    simp only [List.mem_append, List.mem_singleton] at hMemNew
    rcases hMemNew with (hInT | hEqKey) | hInD
    · obtain ⟨j, hj, hEqJ⟩ := List.getElem_of_mem (List.mem_of_mem_take hInT)
      dsimp only [accNew]; rw [← hEqJ]; exact hPreB j hj hOELen
    · dsimp only [accNew]; rw [hEqKey]; exact hKeyLt
    · obtain ⟨j, hj, hEqJ⟩ := List.getElem_of_mem (List.mem_of_mem_drop hInD)
      dsimp only [accNew]; rw [← hEqJ]; exact hPreB j hj hOELen
  · intro idx h1 h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOELen]; omega),
      Option.getD_some, List.getElem_set_ne (by omega)]
    have h := hESuf idx (by omega) h2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h

private theorem vkce_arrlink_shift_step {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {outHes accB ordP : List Nat} {i pos cmpH keyH nHes : Nat}
    (hPosGt0 : 0 < pos) (hPLe : pos ≤ i) (hiLtN : i < nHes) (hOutLe : outHes.length ≤ nHes)
    (hAccEqI : accB.length = i)
    (hOPLen : ordP.length = nHes) (hCmpEq : cmpH = accB[pos - 1]'(by omega))
    (hGt0 : 0 < vkceHeCmp segs hes cmpH keyH)
    (hPL : ∀ idx, idx < pos → ordP.getD idx 0 = accB.getD idx 0)
    (hPR : ∀ idx, pos < idx → idx ≤ i → ordP.getD idx 0 = accB.getD (idx - 1) 0)
    (hPSuf : ∀ idx, i < idx → (h2 : idx < outHes.length) → ordP.getD idx 0 = outHes[idx]'h2)
    (hPGt : ∀ j, (hj : j < accB.length) → pos ≤ j → 0 < vkceHeCmp segs hes (accB[j]'hj) keyH) :
    (ordP.set pos cmpH).length = nHes ∧
    (∀ idx, idx < pos - 1 → (ordP.set pos cmpH).getD idx 0 = accB.getD idx 0) ∧
    (∀ idx, pos - 1 < idx → idx ≤ i → (ordP.set pos cmpH).getD idx 0 = accB.getD (idx - 1) 0) ∧
    (∀ idx, i < idx → (h2 : idx < outHes.length) →
      (ordP.set pos cmpH).getD idx 0 = outHes[idx]'h2) ∧
    (∀ j, (hj : j < accB.length) → pos - 1 ≤ j → 0 < vkceHeCmp segs hes (accB[j]'hj) keyH) := by
  refine ⟨by simp [hOPLen], ?_, ?_, ?_, ?_⟩
  · intro idx h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOPLen]; omega),
      Option.getD_some, List.getElem_set_ne (by omega)]
    have h := hPL idx (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · intro idx h1 h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOPLen]; omega),
      Option.getD_some]
    by_cases heq : idx = pos
    · subst heq
      rw [List.getElem_set_self, hCmpEq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      have h := hPR idx (by omega) h2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · intro idx h1 h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hOPLen]; omega),
      Option.getD_some, List.getElem_set_ne (by omega)]
    have h := hPSuf idx h1 h2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · intro j hj hge
    by_cases heq : j = pos - 1
    · subst heq; rwa [← hCmpEq]
    · exact hPGt j hj (by omega)

private theorem vkce_arrlink_init_ord {pHes oPtr pScr vPtr visPtr : BitVec 64}
    {vCap nVerts nHes nLoops pad : Nat} {hes0 : List VkceUvHeModel} {mR m : Mem 64}
    (hMem0 : (VkceUvHeArrayAt pHes hes0 ⋆ VkceWord64Slots oPtr nHes ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) m) :
    ∃ ord0 : List Nat, ord0.length = nHes ∧
      (VkceUvHeArrayAt pHes hes0 ⋆ VkceWord64ArrayAt oPtr ord0 ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR) m := by
  have h1 : (VkceWord64Slots oPtr nHes ⋆ (VkceUvHeArrayAt pHes hes0 ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR)) m := by
    fperm hMem0
  obtain ⟨mo, mrest, huo, hdjo, hOrdSlots, hRestM⟩ := sep_iff.mp h1
  obtain ⟨ord0, hOrd0Len, hOrd0Arr⟩ := vkce_word64Slots_to_array hOrdSlots
  refine ⟨ord0, hOrd0Len, ?_⟩
  have h2 : (VkceWord64ArrayAt oPtr ord0 ⋆ (VkceUvHeArrayAt pHes hes0 ⋆
      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes nLoops pad ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mo, mrest, huo, hdjo, hOrd0Arr, hRestM⟩
  fperm h2

private theorem vkce_arrlink_loopb_init {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {outHes ordA : List Nat} {nHes : Nat} (_hOALen : ordA.length = nHes)
    (hPfxOut : ∀ idx, (hi : idx < outHes.length) → ordA.getD idx 0 = outHes[idx]'hi)
    (hOutMem : ∀ idx, (hi : idx < outHes.length) → outHes[idx]'hi < hes.length) :
    (outHes.length = 0 ∧ (1 : BitVec 64).toNat = 1 ∨
      1 ≤ (1 : BitVec 64).toNat ∧ (1 : BitVec 64).toNat ≤ outHes.length) ∧
    ∃ accB : List Nat,
      accB.length = min (1 : BitVec 64).toNat outHes.length ∧
      (outHes.take (1 : BitVec 64).toNat).foldlM
        (fun acc h => vkceInsertAngle segs hes h acc) [] = some accB ∧
      vkceStarSorted segs hes accB ∧
      (∀ idx, (hi : idx < accB.length) → ordA.getD idx 0 = accB[idx]'hi ∧
        accB[idx]'hi < hes.length) ∧
      (∀ idx, (1 : BitVec 64).toNat ≤ idx → (hi2 : idx < outHes.length) →
        ordA.getD idx 0 = outHes[idx]'hi2) := by
  cases hOut : outHes with
  | nil =>
    exact ⟨Or.inl ⟨by simp, by decide⟩, [], by simp, by simp, fun _ _ hi => by simp at hi,
      fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons h0 tl =>
    have h0Lt : h0 < hes.length := by have := hOutMem 0 (by simp [hOut]); simpa [hOut] using this
    refine ⟨Or.inr ⟨by decide, by simp⟩, [h0], by simp, by simp [vkceInsertAngle],
      fun i j hi hj hij => by simp at hi hj; omega, ?_, ?_⟩
    · intro idx hi
      have h0i : idx = 0 := by simp at hi; omega
      subst h0i
      have hP0 := hPfxOut 0 (by rw [hOut]; exact Nat.succ_pos _)
      simp only [hOut, List.getElem_cons_zero] at hP0; exact ⟨hP0, h0Lt⟩
    · intro idx _ hi2
      have hPi := hPfxOut idx (by rw [hOut]; exact hi2); simp only [hOut] at hPi; exact hPi

private theorem vkce_arrlink_he_seg_loads {pSegs pHes : BitVec 64}
    {segs : List VkceUvSegModel} {hes : List VkceUvHeModel} {nVerts hIdx : Nat}
    {F : Mem 64 → Prop} {mR m : Mem 64}
    (hhLt : hIdx < hes.length) (hHesB : hes.length ≤ 1024) (hSegsB : segs.length ≤ 512)
    (hBas : VkceHeBasicInv segs.length nVerts hes)
    (hSegsRo : VkceUvSegRoArrayAt pSegs segs mR)
    (hMem : (VkceUvHeArrayAt pHes hes ⋆ F ⋆ Eq mR) m) :
    let he := hes[hIdx]'hhLt
    let hSegLt : he.segId < segs.length := (hBas hIdx hhLt).2.2.2.1
    he.segId < segs.length ∧
    (he.v0 < 2 ^ 64 ∧ he.v1 < 2 ^ 64 ∧ he.twin < 2 ^ 64 ∧ he.next < 2 ^ 64 ∧
      he.prev < 2 ^ 64 ∧ he.faceLoop < 2 ^ 64 ∧ he.segId < 2 ^ 64 ∧ he.dirSense < 2 ^ 64 ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64) = some (BitVec.ofNat 64 he.v0) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 8#64) = some (BitVec.ofNat 64 he.v1) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 16#64) = some (BitVec.ofNat 64 he.twin) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 24#64) = some (BitVec.ofNat 64 he.next) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 32#64) = some (BitVec.ofNat 64 he.prev) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 40#64) =
        some (BitVec.ofNat 64 he.faceLoop) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 48#64) =
        some (BitVec.ofNat 64 he.segId) ∧
      loadVal m i64 (pHes + BitVec.ofNat 64 hIdx * 64#64 + 56#64) =
        some (BitVec.ofNat 64 he.dirSense)) ∧
    VkceUvSegRoAt (pSegs + BitVec.ofNat 64 he.segId * 48#64) (segs[he.segId]'hSegLt) m := by
  intro he hSegLt
  have hLoadHe := vkce_heArray_load (fperm% hMem : (VkceUvHeArrayAt pHes hes ⋆ _) m) hhLt
  dsimp only at hLoadHe
  have hHeOff : pHes + BitVec.ofNat 64 hIdx * 64#64 = pHes + BitVec.ofNat 64 (64 * hIdx) := by
    rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
  rw [← hHeOff] at hLoadHe
  have hSegsM := vkce_seg_frame (fperm% hMem : (_ ⋆ Eq mR) m) hSegsRo
  have hLoadSeg := hSegsM he.segId hSegLt
  have hSegOff : pSegs + BitVec.ofNat 64 he.segId * 48#64 =
      pSegs + BitVec.ofNat 64 (48 * he.segId) := by
    rw [vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
  rw [← hSegOff] at hLoadSeg
  exact ⟨hSegLt, hLoadHe, hLoadSeg⟩

private theorem vkce_arrlink_cmp_info {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {cmpH keyH : Nat} (hCmpLt : cmpH < hes.length) (hKeyLt : keyH < hes.length) :
    vkceCmpAngle (vkceHeDir segs (hes[cmpH]'hCmpLt)).1 (vkceHeDir segs (hes[cmpH]'hCmpLt)).2
      (vkceHeDir segs (hes[keyH]'hKeyLt)).1 (vkceHeDir segs (hes[keyH]'hKeyLt)).2 =
      vkceHeCmp segs hes cmpH keyH ∧
    (vkceHeCmp segs hes cmpH keyH = -1 ∨ vkceHeCmp segs hes cmpH keyH = 0 ∨
      vkceHeCmp segs hes cmpH keyH = 1) ∧
    vkceInI64 (vkceHeCmp segs hes cmpH keyH) := by
  have hGd : vkceCmpAngle (vkceHeDir segs (hes[cmpH]'hCmpLt)).1
      (vkceHeDir segs (hes[cmpH]'hCmpLt)).2 (vkceHeDir segs (hes[keyH]'hKeyLt)).1
      (vkceHeDir segs (hes[keyH]'hKeyLt)).2 = vkceHeCmp segs hes cmpH keyH := by
    unfold vkceHeCmp
    have g1 : hes.getD cmpH default = hes[cmpH]'hCmpLt := by
      simp [List.getD_eq_getElem?_getD, hCmpLt]
    have g2 : hes.getD keyH default = hes[keyH]'hKeyLt := by
      simp [List.getD_eq_getElem?_getD, hKeyLt]
    rw [g1, g2]
  have hVals := vkce_cmpAngle_values (vkceHeDir segs (hes[cmpH]'hCmpLt)).1
    (vkceHeDir segs (hes[cmpH]'hCmpLt)).2 (vkceHeDir segs (hes[keyH]'hKeyLt)).1
    (vkceHeDir segs (hes[keyH]'hKeyLt)).2
  rw [hGd] at hVals
  exact ⟨hGd, hVals, by rcases hVals with h | h | h <;> rw [h] <;> constructor <;> decide⟩

private theorem vkce_arrlink_sort_none_of_zero {segs : List VkceUvSegModel}
    {hes : List VkceUvHeModel} {accB : List Nat} {nHes v i pos : Nat}
    (hHL : hes.length = nHes) (hPosGt0 : 0 < pos) (hPosLe : pos ≤ accB.length)
    (hSortB : vkceStarSorted segs hes accB)
    (hiLt : i < ((List.range nHes).filter (fun h => (hes.getD h default).v0 == v)).length)
    (hFoldB : (((List.range nHes).filter (fun h => (hes.getD h default).v0 == v)).take i).foldlM
      (fun acc h => vkceInsertAngle segs hes h acc) [] = some accB)
    (hZero : vkceHeCmp segs hes (accB[pos - 1]'(by omega))
      (((List.range nHes).filter (fun h => (hes.getD h default).v0 == v))[i]'hiLt) = 0) :
    vkceSortVertexStar segs hes v = none := by
  let outHes := (List.range nHes).filter (fun h => (hes.getD h default).v0 == v)
  have hiLt' : i < outHes.length := hiLt
  have hInsNone := vkce_insertAngle_r2l_zero hSortB (pos := pos - 1) (by omega) hZero
  have hFoldNone : outHes.foldlM (fun acc h => vkceInsertAngle segs hes h acc) [] = none :=
    vkce_foldlM_none_of_prefix _ _ _ (by omega : i + 1 ≤ outHes.length)
      (by rw [vkce_foldlM_take_succ _ _ _ hiLt' accB hFoldB]; exact hInsNone)
  unfold vkceSortVertexStar; rw [hHL]; exact hFoldNone

private theorem vkce_arrlink_cmp_lt0 {c : Int} (hVals : c = -1 ∨ c = 0 ∨ c = 1)
    (hI64 : vkceInI64 c) (hNe0 : BitVec.ofInt 64 c ≠ 0#64)
    (hNotGt : (0 : BitVec 64).slt (BitVec.ofInt 64 c) = false) : c < 0 := by
  rcases hVals with h | h | h
  · omega
  · exfalso; exact hNe0 (by rw [h]; rfl)
  · have hT := (vkce_bv64_slt_iff (⟨by decide, by decide⟩ : vkceInI64 0) hI64).mpr (by omega)
    change (0 : BitVec 64).slt _ = true at hT; rw [hT] at hNotGt; cases hNotGt

#assert_std3 vkce_word64Slots_to_array
#assert_std3 vkce_word64Array_to_slots
#assert_std3 vkce_word64Array_load
#assert_std3 vkce_word64Array_store
#assert_std3 vkce_heAt_to_slots
#assert_std3 vkce_heArray_to_slots
#assert_std3 vkce_heArray_focus
#assert_std3 vkce_heArray_load
#assert_std3 vkce_heArray_store_next
#assert_std3 vkce_heArray_store_prev
#assert_std3 vkce_heArray_store_faceLoop

/-- 10. `brep_vkce_arrange_link_verts`: per-vertex CCW sort & DCEL `next`/`prev` linker WP. -/
public theorem vkce_arrange_link_verts_wp (Γ : Env)
    (hCmpAngle : Γ.Has "brep_vkce_cmp_angle" vkceCmpAngleSpec) :
    ∀ xs m Q X, vkceArrangeLinkVertsSpec xs m Q X →
      Func.wp Γ brep_vkce_arrange_link_verts.body xs m Q X := by
  dsimp [brep_vkce_arrange_link_verts, vkceArrangeLinkVertsSpec]
  rintro ⟨pSegs, pHes, nHes, pScr, ⟨⟩⟩ m Q X hPre
  dsimp only at hPre
  obtain ⟨segs, hes0, vPtr, oPtr, visPtr, vCap, nVerts, nLoops, pad, R, mR, hRmR,
    hHesLen, hSegs1, hSegsMax, hnHesEq, hnVertsLe, hSegsUv, hHes0Basic, _hTwin, hSegsRo, hMem0,
      hPost⟩ := hPre
  have hnHesLt : nHes.toNat ≤ 1024 := by unfold vkceMaxSegs at hSegsMax; omega
  have hBasic0 : VkceHeBasicInv segs.length nVerts hes0 := fun h hh => by
    have := hHes0Basic (hes0[h]'hh) (List.getElem_mem hh)
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  obtain ⟨ord0, hOrd0Len, hMemArr0⟩ := vkce_arrlink_init_ord hMem0; clear hMem0
  generalize hResEq : vkceLinkAllVerts segs hes0 nVerts = linkRes at hPost
  have hPostOk : VkceArrHold (∀ hes1, linkRes = some hes1 →
      ∀ m', (VkceUvHeArrayAt pHes hes1 ⋆ VkceWord64Slots oPtr nHes.toNat ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆ R) m' →
        Q (1#64, ()) m') := ⟨fun hes1 heq => by rw [heq] at hPost; exact hPost⟩
  have hPostNone : VkceArrHold (linkRes = none →
      ∀ m', (VkceUvHeSlots pHes nHes.toNat ⋆ VkceWord64Slots oPtr nHes.toNat ⋆
        VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆ R) m' →
        Q (7#64, ()) m') := ⟨fun heq => by rw [heq] at hPost; exact hPost⟩
  clear hPost; obtain ⟨lOrd0, lNv0⟩ := vkce_arrlink_load_scr hMemArr0
  have hMem0H : VkceArrHold _ := ⟨hMemArr0⟩; clear hMemArr0
  unfold Func.wp brep_vkce_arrange_link_verts_body; dsimp only
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lNv0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lOrd0
    fsteps_nogrp; ftactic =>
      apply vkce_wp_while_nat (ts := [i64])
        (I := fun (vBv, ()) ml => vBv.toNat ≤ nVerts ∧
          ∃ (hes : List VkceUvHeModel) (ord : List Nat),
            hes.length = nHes.toNat ∧ ord.length = nHes.toNat ∧
            VkceHeBasicInv segs.length nVerts hes ∧
            vkceLinkAllVerts.go segs (nVerts - vBv.toNat) vBv.toNat hes = linkRes ∧
            (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ord ⋆
              VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat nLoops pad ⋆
                Eq mR) ml)
        (V := fun (vBv, ()) _ => nVerts - vBv.toNat)
      · refine ⟨by simp [Arg.val], hes0, ord0, hHesLen, hOrd0Len, hBasic0,
          by simpa [Arg.val, vkceLinkAllVerts] using hResEq, hMem0H.val⟩
      · rintro _Jv ⟨vBv, ⟨⟩⟩ ml ⟨hvLe, hes, ord, hHL, hOL, hBas, hGoEq, hMemV⟩ ihV
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvLt : vBv.toNat < nVerts := by rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
              have hFuel : nVerts - vBv.toNat = (nVerts - (vBv.toNat + 1)) + 1 := by omega
              rw [hFuel] at hGoEq; unfold vkceLinkAllVerts.go at hGoEq
              apply vkce_arrlink_collect_star_wp hnHesLt hHL hOL hMemV
              rintro ⟨degBv, _, ⟨⟩⟩ ordA mA; dsimp only; intro hDegOut0 hOALen hPfxOut hMemA
              let outHes := (List.range nHes.toNat).filter (fun h =>
                (hes.getD h default).v0 == vBv.toNat)
              have hDegOut : degBv.toNat = outHes.length := hDegOut0
              have hOutLe : outHes.length ≤ nHes.toNat := by
                have := List.length_filter_le (fun h =>
                  (hes.getD h default).v0 == vBv.toNat) (List.range nHes.toNat)
                simpa [outHes] using this
              have hOutMem : ∀ idx, (hi : idx < outHes.length) → outHes[idx]'hi < hes.length :=
                fun idx hi => by
                have hIn := List.mem_filter.mp (List.getElem_mem hi)
                have := List.mem_range.mp hIn.1; omega
              have hMemA0H : VkceArrHold _ := ⟨hMemA⟩; clear hMemA
              -- Loop B: insertion sort `ordA[0..deg)` in strict CCW order
              apply vkce_wp_while_nat (ts := [i64])
                (I := fun (iBv, ()) mB =>
                  (outHes.length = 0 ∧ iBv.toNat = 1 ∨ 1 ≤ iBv.toNat ∧
                    iBv.toNat ≤ outHes.length) ∧
                  ∃ (ordB : List Nat) (accB : List Nat),
                    ordB.length = nHes.toNat ∧
                    accB.length = min iBv.toNat outHes.length ∧
                    (outHes.take iBv.toNat).foldlM (fun acc h =>
                      vkceInsertAngle segs hes h acc) [] = some accB ∧
                    vkceStarSorted segs hes accB ∧
                    (∀ idx, (hi : idx < accB.length) → ordB.getD idx 0 = accB[idx]'hi ∧
                      accB[idx]'hi < hes.length) ∧
                    (∀ idx, (hi1 : iBv.toNat ≤ idx) → (hi2 : idx < outHes.length) →
                      ordB.getD idx 0 = outHes[idx]'hi2) ∧
                    (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ordB ⋆
                      VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts nHes.toNat
                        nLoops pad ⋆ Eq mR) mB)
                (V := fun (iBv, ()) _ => outHes.length - iBv.toNat)
              · obtain ⟨hB0, acc0, hAL0, hF0, hS0, hP0, hSf0⟩ :=
                  vkce_arrlink_loopb_init hOALen hPfxOut hOutMem
                exact ⟨hB0, ordA, acc0, hOALen, hAL0, hF0, hS0, hP0, hSf0, hMemA0H.val⟩
              · rintro _Jb ⟨iBv, ⟨⟩⟩ mB ⟨hIBnds, ordB, accB, hOBLen, hAccLen, hFoldB,
                  hSortB, hPreB, hSufB, hMemB⟩ ihB
                sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hiLt : iBv.toNat < outHes.length := by omega
                              have hi1 : 1 ≤ iBv.toNat := by
                                rcases hIBnds with ⟨h0, _⟩ | ⟨h1, _⟩
                                · omega
                                · exact h1
                              have hAccEqI : accB.length = iBv.toNat := by omega
                              have hKeyEq : ordB[iBv.toNat]'(by omega) = outHes[iBv.toNat]'hiLt :=
                                by
                                have hS := hSufB iBv.toNat (Nat.le_refl _) hiLt
                                rwa [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some] at hS
                              let keyH := outHes[iBv.toNat]'hiLt
                              have hKeyLt : keyH < hes.length := hOutMem iBv.toNat hiLt
                              have hLoadKey := vkce_word64Array_load
                                (fperm% hMemB : (VkceWord64ArrayAt oPtr ordB ⋆ _) mB)
                                (k := iBv.toNat) (by omega)
                              rw [← vkce_bv64_mul_off oPtr iBv 8, hKeyEq] at hLoadKey
                              obtain ⟨hKSegLt, hLoadKHe, hLoadKSeg⟩ := vkce_arrlink_he_seg_loads
                                hKeyLt (by omega) (by omega) hBas hSegsRo (fperm% hMemB)
                              have hKDir := vkce_heDir_bv hKSegLt
                                (hSegsUv _ (List.getElem_mem hKSegLt))
                              have hMemBH : VkceArrHold _ := ⟨hMemB⟩; clear hMemB
                              sym =>
                                fsteps_nogrp; ftactic => apply vkce_wp_load64 hLoadKey.2
                                fsteps_nogrp
                                ftactic =>
                                  apply vkce_wp_load64 hLoadKHe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                ftactic => apply vkce_wp_load64 hLoadKSeg.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                ftactic => apply vkce_wp_load64 hLoadKSeg.2.2.2.2.2.2.1
                                fsteps_nogrp
                                ftactic => apply vkce_wp_load64 hLoadKSeg.2.2.2.2.2.2.2.2.2.1
                                fsteps_nogrp
                                ftactic => apply vkce_wp_load64 hLoadKSeg.2.2.2.2.2.2.2.1
                                fsteps_nogrp; ftactic =>
                                  apply wp_join_group (ts := [i64, i64])
                                    (P := fun (kduB, kdvB, ()) mK => mB = mK ∧
                                      kduB.toInt = (vkceHeDir segs (hes[keyH]'hKeyLt)).1 ∧
                                      kdvB.toInt = (vkceHeDir segs (hes[keyH]'hKeyLt)).2)
                                  · rintro _ ⟨kduB, kdvB, ⟨⟩⟩ _ ⟨rfl, hKdu, hKdv⟩
                                    -- Inner `while (pos > 0)` loop (with `break` exit join on
                                    -- `pos`)
                                    apply wp_join_group (ts := [i64])
                                      (P := fun (posEnd, ()) mE =>
                                        posEnd.toNat ≤ iBv.toNat ∧
                                        ∃ ordE : List Nat, ordE.length = nHes.toNat ∧
                                          (∀ idx, idx < posEnd.toNat →
                                            ordE.getD idx 0 = accB.getD idx 0) ∧
                                          (∀ idx, posEnd.toNat < idx → idx ≤ iBv.toNat →
                                            ordE.getD idx 0 = accB.getD (idx - 1) 0) ∧
                                          (∀ idx, iBv.toNat < idx → (h2 : idx < outHes.length) →
                                            ordE.getD idx 0 = outHes[idx]'h2) ∧
                                          (∀ j, (hj : j < accB.length) → posEnd.toNat ≤ j →
                                            0 < vkceHeCmp segs hes (accB[j]'hj) keyH) ∧
                                          (∀ hP : 0 < posEnd.toNat,
                                            vkceHeCmp segs hes (accB.getD (posEnd.toNat -
                                              1) 0) keyH < 0) ∧
                                          (VkceUvHeArrayAt pHes hes ⋆ VkceWord64ArrayAt oPtr ordE ⋆
                                            VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts
                                              nHes.toNat nLoops pad ⋆ Eq mR) mE)
                                    · rintro _ ⟨posEnd, ⟨⟩⟩ mE ⟨hPosLe, ordE, hOELen, hEL, hER,
                                        hESuf, hEGt, hEStop, hMemE⟩
                                      have hMemEO : (VkceWord64ArrayAt oPtr ordE ⋆
                                        (VkceUvHeArrayAt pHes hes ⋆
                                          VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts
                                            nHes.toNat nLoops pad ⋆ Eq mR)) mE := by fperm hMemE
                                      obtain ⟨hStK, hMemE1⟩ := vkce_word64Array_store hMemEO (k :=
                                        posEnd.toNat) (v := keyH) (by omega) (by omega)
                                      rw [← vkce_bv64_mul_off oPtr posEnd 8] at hStK hMemE1
                                      have hMemE1' : (VkceUvHeArrayAt pHes hes ⋆
                                        VkceWord64ArrayAt oPtr (ordE.set posEnd.toNat keyH) ⋆
                                          VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nVerts
                                            nHes.toNat nLoops pad ⋆ Eq mR)
                                          (storeMem mE i64 (oPtr +
                                            posEnd * 8#64) (BitVec.ofNat 64 keyH)) := by
                                              fperm hMemE1
                                      have hME1H : VkceArrHold _ := ⟨hMemE1'⟩;
                                        clear hMemE hMemEO hMemE1 hMemE1'
                                      sym =>
                                        fsteps_nogrp; ftactic => apply vkce_wp_store64 hStK
                                        fsteps_nogrp; ftactic =>
                                          have hi1B : (iBv + (1 : BitVec 64)).toNat = iBv.toNat +
                                            1 := vkce_bv64_add1_toNat (x := iBv) (by omega)
                                          have hPost := vkce_arrlink_insert_post hiLt hOutLe
                                            hAccEqI hOELen hPosLe (by omega) rfl hKeyLt hFoldB
                                            hSortB (fun j hj _ => (hPreB j hj).2)
                                            hEL hER hESuf hEGt hEStop
                                          refine ⟨⟨Or.inr ⟨by rw [hi1B]; omega, by
                                            rw [hi1B];
                                            omega⟩,
                                            ordE.set posEnd.toNat keyH,
                                            accB.take posEnd.toNat ++ [keyH] ++
                                              accB.drop posEnd.toNat,
                                            hPost.1, by rw [hi1B]; exact hPost.2.1,
                                            by rw [hi1B]; exact hPost.2.2.1, hPost.2.2.2.1,
                                            hPost.2.2.2.2.1,
                                            by rw [hi1B]; exact hPost.2.2.2.2.2, hME1H.val⟩,
                                            by rw [hi1B]; omega⟩
                                    · intro _Jbr _hJbr
                                      apply vkce_wp_while_nat (ts := [i64])
                                        (I := fun (posBv, ()) mP =>
                                          posBv.toNat ≤ iBv.toNat ∧
                                          ∃ ordP : List Nat, ordP.length = nHes.toNat ∧
                                            (∀ idx, idx < posBv.toNat →
                                              ordP.getD idx 0 = accB.getD idx 0) ∧
                                            (∀ idx, posBv.toNat < idx → idx ≤ iBv.toNat →
                                              ordP.getD idx 0 = accB.getD (idx - 1) 0) ∧
                                            (∀ idx, iBv.toNat < idx → (h2 : idx < outHes.length) →
                                              ordP.getD idx 0 = outHes[idx]'h2) ∧
                                            (∀ j, (hj : j < accB.length) → posBv.toNat ≤ j →
                                              0 < vkceHeCmp segs hes (accB[j]'hj) keyH) ∧
                                            (VkceUvHeArrayAt pHes hes ⋆
                                              VkceWord64ArrayAt oPtr ordP ⋆
                                              VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr
                                                nVerts nHes.toNat nLoops pad ⋆ Eq mR) mP)
                                        (V := fun (posBv, ()) _ => posBv.toNat)
                                      · dsimp only [vals, Arg.val]
                                        refine ⟨Nat.le_refl _, ordB, hOBLen,
                                          fun idx h1 => by
                                            simpa [List.getD_eq_getElem?_getD,
                                              show idx < accB.length by omega] using
                                              (hPreB idx (by omega)).1,
                                          fun _ h1 h2 => by omega,
                                          fun idx h1 h2 => hSufB idx (by omega) h2,
                                          fun _ _ hge => by omega, hMemBH.val⟩
                                      · rintro _Jp ⟨posBv, ⟨⟩⟩ mP ⟨hPLe, ordP, hOPLen, hPL, hPR,
                                          hPSuf, hPGt, hMemP⟩ ihP
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hPPos : 0 < posBv.toNat := by
                                                rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc
                                                exact hc
                                              have hPm1Bv : posBv - 1#64 =
                                                BitVec.ofNat 64 (posBv.toNat - 1) := by
                                                apply BitVec.eq_of_toNat_eq
                                                have := posBv.isLt
                                                rw [BitVec.toNat_sub,
                                                  vkce_bv64_ofNat_toNat (by omega)]; simp; omega
                                              have hCmpEq : ordP[posBv.toNat - 1]'(by omega) =
                                                accB[posBv.toNat - 1]'(by omega) := by
                                                have h := hPL (posBv.toNat - 1) (by omega)
                                                rwa [List.getD_eq_getElem?_getD,
                                                  List.getElem?_eq_getElem (by omega),
                                                    Option.getD_some,
                                                  List.getD_eq_getElem?_getD,
                                                    List.getElem?_eq_getElem (by omega),
                                                      Option.getD_some] at h
                                              let cmpH := accB[posBv.toNat - 1]'(by omega)
                                              have hCmpLt : cmpH < hes.length :=
                                                (hPreB (posBv.toNat - 1) (by omega)).2
                                              have hLoadCmp :=
                                                vkce_word64Array_load (fperm% hMemP :
                                                  (VkceWord64ArrayAt oPtr ordP ⋆ _) mP) (k :=
                                                    posBv.toNat - 1) (by omega)
                                              have hOffPm1 : oPtr + (posBv -
                                                (1 : BitVec 64)) * 8#64 = oPtr +
                                                  BitVec.ofNat 64 (8 * (posBv.toNat - 1)) := by
                                                change oPtr + (posBv - 1#64) * 8#64 = _
                                                rw [hPm1Bv, vkce_bv64_mul_off,
                                                  vkce_bv64_ofNat_toNat (by omega)]
                                              rw [← hOffPm1, hCmpEq] at hLoadCmp
                                              obtain ⟨hCSegLt, hLoadCHe, hLoadCSeg⟩ :=
                                                vkce_arrlink_he_seg_loads hCmpLt (by omega)
                                                  (by omega) hBas hSegsRo (fperm% hMemP)
                                              have hCDir :=
                                                vkce_heDir_bv hCSegLt (hSegsUv _ (List.getElem_mem
                                                  hCSegLt))
                                              have hMemPH : VkceArrHold _ := ⟨hMemP⟩; clear hMemP
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => apply vkce_wp_load64 hLoadCmp.2
                                                fsteps_nogrp; ftactic =>
                                                  apply vkce_wp_load64
                                                    hLoadCHe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                fsteps_nogrp; ftactic =>
                                                  apply vkce_wp_load64 hLoadCSeg.2.2.2.2.2.2.2.2.1
                                                fsteps_nogrp; ftactic =>
                                                  apply vkce_wp_load64 hLoadCSeg.2.2.2.2.2.2.1
                                                fsteps_nogrp; ftactic =>
                                                  apply vkce_wp_load64 hLoadCSeg.2.2.2.2.2.2.2.2.2.1
                                                fsteps_nogrp; ftactic =>
                                                  apply vkce_wp_load64 hLoadCSeg.2.2.2.2.2.2.2.1
                                                fsteps_nogrp; ftactic =>
                                                  apply wp_join_group (ts := [i64, i64])
                                                    (P := fun (cduB, cdvB, ()) mC => mP = mC ∧
                                                      cduB.toInt =
                                                        (vkceHeDir segs (hes[cmpH]'hCmpLt)).1 ∧
                                                      cdvB.toInt =
                                                        (vkceHeDir segs (hes[cmpH]'hCmpLt)).2)
                                                  · rintro _ ⟨cduB, cdvB, ⟨⟩⟩ _ ⟨rfl, hCdu, hCdv⟩
                                                    sym =>
                                                      fsteps_nogrp; ftactic =>
                                                        apply wp_call_of_spec; apply hCmpAngle;
                                                          dsimp only [vals, Arg.val,
                                                            vkceCmpAngleSpec]
                                                        rw [hCdu, hCdv, hKdu, hKdv]
                                                        obtain ⟨hCmpGd, hCmpVals, hCmpI64⟩ :=
                                                          vkce_arrlink_cmp_info (segs := segs)
                                                            hCmpLt hKeyLt
                                                        rw [hCmpGd]
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hZero : vkceHeCmp segs hes cmpH
                                                                keyH = 0 :=
                                                                (vkce_bv64_ofInt_eq_iff hCmpI64 (⟨by
                                                                  decide,
                                                                    by decide⟩ : vkceInI64 0)).mp hc
                                                              have hSortNone :=
                                                                vkce_arrlink_sort_none_of_zero hHL
                                                                  hPPos (by omega) hSortB hiLt
                                                                  hFoldB hZero
                                                              rw [hSortNone] at hGoEq
                                                              dsimp only at hGoEq
                                                              exact hPostNone.val hGoEq.symm mP
                                                                (vkce_arrlink_pack_fail hRmR hHL
                                                                  hOPLen hMemPH.val)
                                                          · ftactic =>
                                                              rename_i hNe0B
                                                              have hGt0 : 0 <
                                                                vkceHeCmp segs hes cmpH keyH :=
                                                                (vkce_bv64_slt_iff (⟨by decide,
                                                                  by decide⟩ : vkceInI64 0)
                                                                    hCmpI64).mp hc
                                                              have hMemPO : (VkceWord64ArrayAt oPtr
                                                                ordP ⋆ (VkceUvHeArrayAt pHes hes ⋆
                                                                  VkceUvArrScratchHdrAt pScr vPtr
                                                                    vCap oPtr visPtr nVerts
                                                                      nHes.toNat nLoops pad ⋆
                                                                        Eq mR)) mP := by
                                                                have := hMemPH.val; fperm this
                                                              obtain ⟨hStC, hMemP1⟩ :=
                                                                vkce_word64Array_store hMemPO (k :=
                                                                  posBv.toNat) (v :=
                                                                    cmpH) (by omega) (by omega)
                                                              rw [← vkce_bv64_mul_off oPtr posBv 8]
                                                                at hStC hMemP1
                                                              have hMemP1' : (VkceUvHeArrayAt pHes
                                                                hes ⋆ VkceWord64ArrayAt oPtr
                                                                  (ordP.set posBv.toNat cmpH) ⋆
                                                                  VkceUvArrScratchHdrAt pScr vPtr
                                                                    vCap oPtr visPtr nVerts
                                                                      nHes.toNat nLoops pad ⋆ Eq mR)
                                                                  (storeMem mP i64 (oPtr +
                                                                    posBv * 8#64) (BitVec.ofNat 64
                                                                      cmpH)) := by fperm hMemP1
                                                              have hMP1H : VkceArrHold _ :=
                                                                ⟨hMemP1'⟩
                                                              clear hMemPO hMemP1 hMemP1'
                                                              sym =>
                                                                fsteps_nogrp; ftactic =>
                                                                  apply vkce_wp_store64 hStC
                                                                fsteps_nogrp; ftactic =>
                                                                  have hPm1Nat : (posBv -
                                                                    (1 : BitVec 64)).toNat =
                                                                      posBv.toNat - 1 := by
                                                                    change (posBv - 1#64).toNat = _
                                                                    rw [hPm1Bv,
                                                                      vkce_bv64_ofNat_toNat (by
                                                                        omega)]
                                                                  have hSh :=
                                                                    vkce_arrlink_shift_step
                                                                      (by omega) hPLe (by omega)
                                                                      hOutLe hAccEqI hOPLen rfl
                                                                      hGt0 hPL hPR hPSuf hPGt
                                                                  refine ⟨⟨by rw [hPm1Nat]; omega,
                                                                    ordP.set posBv.toNat cmpH,
                                                                    hSh.1,
                                                                    by rw [hPm1Nat]; exact hSh.2.1,
                                                                    by
                                                                      rw [hPm1Nat];
                                                                      exact hSh.2.2.1,
                                                                    hSh.2.2.2.1,
                                                                    by
                                                                      rw [hPm1Nat];
                                                                      exact hSh.2.2.2.2,
                                                                    hMP1H.val⟩,
                                                                    by rw [hPm1Nat]; omega⟩
                                                          · ftactic =>
                                                              rename_i hNe0B
                                                              have hLt0 := vkce_arrlink_cmp_lt0
                                                                hCmpVals hCmpI64 hNe0B hc
                                                              refine ⟨hPLe, ordP, hOPLen, hPL, hPR,
                                                                hPSuf, hPGt, fun _ => ?_,
                                                                  hMemPH.val⟩
                                                              rw [List.getD_eq_getElem?_getD,
                                                                List.getElem?_eq_getElem (by omega),
                                                                  Option.getD_some]; exact hLt0
                                                  · intro _ _; sym =>
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkce_wp_load64
                                                          hLoadCHe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hNe0 : (hes[cmpH]'hCmpLt).dirSense ≠
                                                            0 := fun h0 => hc (by rw [h0]; rfl)
                                                          dsimp only at hCDir
                                                          simp only [hNe0, ↓reduceIte] at hCDir
                                                          exact ⟨rfl, hCDir⟩
                                                      · ftactic =>
                                                          have h0 : (hes[cmpH]'hCmpLt).dirSense =
                                                            0 := by
                                                            have := congrArg BitVec.toNat hc
                                                            rwa [vkce_bv64_ofNat_toNat
                                                              hLoadCHe.2.2.2.2.2.2.2.1] at this
                                                          dsimp only at hCDir
                                                          simp only [h0, ↓reduceIte] at hCDir
                                                          exact ⟨rfl, hCDir⟩
                                          · ftactic =>
                                              have hP0 : posBv.toNat = 0 := by
                                                rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc
                                                omega
                                              exact ⟨hPLe, ordP, hOPLen, hPL, hPR, hPSuf, hPGt,
                                                fun hP => by omega, hMemP⟩
                                  · intro _ _; sym =>
                                      fsteps_nogrp; ftactic =>
                                        apply vkce_wp_load64 hLoadKHe.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hNe0 : (hes[keyH]'hKeyLt).dirSense ≠ 0 :=
                                            fun h0 => hc (by rw [h0]; rfl)
                                          dsimp only at hKDir; simp only [hNe0, ↓reduceIte] at hKDir
                                          exact ⟨rfl, hKDir⟩
                                      · ftactic =>
                                          have h0 : (hes[keyH]'hKeyLt).dirSense = 0 := by
                                            have := congrArg BitVec.toNat hc
                                            rwa [vkce_bv64_ofNat_toNat
                                              hLoadKHe.2.2.2.2.2.2.2.1] at this
                                          dsimp only at hKDir; simp only [h0, ↓reduceIte] at hKDir
                                          exact ⟨rfl, hKDir⟩
                          · ftactic =>
                              have hTakeAll : outHes.take iBv.toNat = outHes :=
                                List.take_of_length_le (by omega)
                              rw [hTakeAll] at hFoldB
                              have hSortEq : vkceSortVertexStar segs hes vBv.toNat = some accB := by
                                unfold vkceSortVertexStar; rw [hHL]; exact hFoldB
                              rw [hSortEq] at hGoEq; dsimp only at hGoEq
                              have hAccLenDeg : accB.length = degBv.toNat := by omega
                              apply vkce_arrlink_dcel_loop_wp hnHesLt hHL hOBLen (by omega)
                                hAccLenDeg hBas hPreB hMemB
                              intro mEnd hEndLen hEndBas hEndMem
                              sym =>
                                fsteps_nogrp; ftactic =>
                                  have hv1 : (vBv + (1 : BitVec 64)).toNat = vBv.toNat + 1 :=
                                    vkce_bv64_add1_toNat (x := vBv) (by omega)
                                  refine ⟨⟨by rw [hv1]; omega, vkceLinkStar hes accB, ordB, hEndLen,
                                    hOBLen, hEndBas,
                                    by rw [hv1]; exact hGoEq, hEndMem⟩, by rw [hv1]; omega⟩
          · ftactic =>
              have hvEq : vBv.toNat = nVerts := by rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
              rw [hvEq, Nat.sub_self] at hGoEq; unfold vkceLinkAllVerts.go at hGoEq
              exact hPostOk.val hes hGoEq.symm ml (vkce_arrlink_pack_out hRmR hOL hMemV)

#assert_std3 vkce_arrange_link_verts_wp

end LeanQbe.T.Examples.BRep.Proofs
